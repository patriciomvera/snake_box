import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s22748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 1144037460319125600) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 96767358402586) (lf 4228243487) (lf 4228243487)) (lf 1876069)) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 6641602578041397330052) (lf 7822203205952626606120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899512329) (lf 1605700) (lf 4899512329) (lf 4899512329)) (lf 8121131109)) (node (node (lf 29139004497941) (lf 878300894926897196) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 9372081013107238862932) (lf 11879686309) (lf 11879686309)) (lf 14832804037) (lf 1153061709118554302)) (node (node (lf 32437673631771) (lf 1135033563021803622) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 122055186694156) (lf 1564839) (lf 1564839)) (lf 68725987057749) (lf 3277077))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 53328528793625) (lf 9297915703657241051164) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705568800) (lf 140747824168986) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 130857387704518)) (node (node (lf 9887652997285959254020) (lf 117660831580246) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419427) (lf 9372080988917983051816) (lf 11745419427) (lf 11745419427)) (node (lf 1925327) (lf 130856648556636) (lf 1925327) (lf 1925327)) (lf 16443547861)) (node (node (lf 7822230218758660702340) (lf 1026927929504596020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403519221903) (lf 96766150443016) (lf 131403519221903) (lf 131403519221903)) (lf 14967038151) (lf 8658067521)) (node (node (lf 51129237069845) (lf 1035913685866692636) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 90169483231246) (lf 12416622761) (lf 12416622761)) (lf 53332690034775) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (node (lf 123705863905425) (lf 9297942725255005323292) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197630113) (lf 122056528871456) (lf 141300197630113) (lf 141300197630113)) (lf 7449960495)) (node (node (lf 927837190414786694) (lf 1116999920173121560) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318121824421) (lf 9150548925446248644652) (lf 97318121824421) (lf 97318121824421)) (lf 5302181903) (lf 8523833403)) (node (node (lf 14429708439) (lf 1116999922857476160) (lf 14429708439) (lf 14429708439)) (node (lf 4362477613) (lf 5682263784414951669772) (lf 4362477613) (lf 4362477613)) (lf 15101239449) (lf 1157564759124410560)) (node (node (lf 88521223348365) (lf 1134999474738790440) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325083) (lf 6493947549655459119124) (lf 12819325083) (lf 12819325083)) (lf 9371954918370892693662) (lf 3506485))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 1351717) (lf 9372080982320913285148) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 8191345257408394657840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 909361)) (node (node (lf 792721505079378056) (lf 1144021518205829148) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 15772115117) (lf 9150539925943575281722) (lf 15772115117) (lf 15772115117)) (lf 14698586323) (lf 141304224768221)) (node (node (lf 88520954929289) (lf 1035944475614822484) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 7305649320498383061004) (lf 1482805) (lf 1482805)) (lf 6241869907) (lf 3227913)) (node (node (lf 52231030448159) (lf 1008916277358231624) (lf 52231030448159) (lf 52231030448159)) (node (lf 16980123805) (lf 108861583835156) (lf 16980123805) (lf 16980123805)) (lf 17248821469) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 9150395792063801491480) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 107762474844186) (lf 12953575599) (lf 12953575599)) (lf 134705543946405)) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 9150422822457658785832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 120959567364166) (lf 13490495625) (lf 13490495625)) (lf 8389566549)) (node (node (lf 83417800140907063963435012) (lf 1026927928967725100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 5682236760618164142088) (lf 1433647) (lf 1433647)) (lf 14295802005) (lf 2105473)) (node (node (lf 102815008792731) (lf 1144052856904466556) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 140746884644876) (lf 1515577) (lf 1515577)) (lf 12839366271999406669852) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 10625756967207516225564) (lf 7379472334386467536924) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575601) (lf 7305703374689027883040) (lf 12953575601) (lf 12953575601)) (lf 1925227)) (node (node (lf 918820095555379332) (lf 136352529252472) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503515783) (lf 9297942734051098345516) (lf 15503515783) (lf 15503515783)) (node (lf 1053962173398220994) (lf 130856782774366) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 206716776947828)) (node (node (lf 1677910035) (lf 1144021519816441908) (lf 1677910035) (lf 1677910035)) (node (lf 16040583343) (lf 108860778528776) (lf 16040583343) (lf 16040583343)) (lf 15101255893) (lf 8657838145)) (node (node (lf 51129505521677) (lf 756691608480841758) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 108861181181966) (lf 12953526425) (lf 12953526425)) (lf 69825364418591) (lf 3375401))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 8264866511433774596240) (lf 9297996768450533867548) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1614019) (lf 107763145932836) (lf 1614019) (lf 1614019)) (lf 7449731119)) (node (node (lf 88520417992845) (lf 878294296783290396) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318121808009) (lf 9298194935630231552044) (lf 97318121808009) (lf 97318121808009)) (lf 14966972615) (lf 16980599003)) (node (node (lf 18143619768329) (lf 963880284506996808) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526737) (lf 81373255860236) (lf 97318524526737) (lf 97318524526737)) (lf 16711950537) (lf 1157563659344150720)) (node (node (lf 121506840682637) (lf 1008900884195442732) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953542837) (lf 7231844334202947633172) (lf 12953542837) (lf 12953542837)) (lf 53332690051105) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140078370853) (lf 7822194193255813709854) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 122057602613296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 958547)) (node (node (lf 5570256915) (lf 1116999920575774750) (lf 5570256915) (lf 5570256915)) (node (lf 128655344107682) (lf 9372080998813587701818) (lf 128655344107682) (lf 128655344107682)) (lf 8043744303020015894674) (lf 17249050869)) (node (node (lf 101715631349909) (lf 1117010368419266646) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622757) (lf 96766418878476) (lf 12416622757) (lf 12416622757)) (lf 14967087323) (lf 3244301)) (node (node (lf 52231030431759) (lf 1008922874427998292) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135012671697354908) (lf 122055723565076) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 1153045214564941984) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 6346436651858344083484) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 120956614574106) (lf 12819325087) (lf 12819325087)) (lf 1099004218327990436)) (node (node (lf 7379454317793767399556) (lf 107213659177000) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154452519) (lf 8486457129393218813992) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 1622086) (lf 876635) (lf 876635)) (lf 7852433461)) (node (node (lf 83418980840616371656237060) (lf 954870335063883822) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11142328850567662002214) (lf 81372987424776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 134705007206549) (lf 8658083961)) (node (node (lf 981886983952629915) (lf 774704907478728732) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 81373390077966) (lf 8120639541) (lf 8120639541)) (lf 139103053717709) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910169) (lf 8412490002516081475612) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 8117450185926272122912) (lf 141300197744801) (lf 141300197744801)) (lf 16040943843)) (node (node (lf 1171471) (lf 878294296514854936) (lf 1171471) (lf 1171471)) (node (lf 26940786647049) (lf 9297996777246626889772) (lf 26940786647049) (lf 26940786647049)) (node (lf 120960037978252) (lf 2097280) (lf 120960037978252) (lf 120960037978252)) (lf 17249018101)) (node (node (lf 5838725143) (lf 1135014320964337722) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715618958) (lf 122054918258696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101255881) (lf 141304358969569)) (node (node (lf 10805813403) (lf 1008893187614048286) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 120955809267726) (lf 16711622809) (lf 16711622809)) (lf 123710025195679) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 8265006124671490523280) (lf 8412670146501176623132) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613893) (lf 122056797306916) (lf 1613893) (lf 1613893)) (lf 140203773452463)) (node (node (lf 97317584773263) (lf 900827138327379996) (lf 97317584773263) (lf 97317584773263)) (node (lf 828759099802173604) (lf 9297996778346138517550) (lf 828759099802173604) (lf 828759099802173604)) (lf 14966972559) (lf 9372081034554964132026)) (node (node (lf 10330320810210796666888) (lf 1117002671837872200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751766673) (lf 6051225687487578062860) (lf 106114751766673) (lf 106114751766673)) (lf 1117015867253227720) (lf 3252619)) (node (node (lf 14832345237) (lf 900822189719748666) (lf 14832345237) (lf 14832345237)) (node (lf 12550840477) (lf 90169885884436) (lf 12550840477) (lf 12550840477)) (lf 6510321697) (lf 3440955))) (node (node (node (lf 9740205152083657170950) (lf 3391869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 55528894341157) (lf 9298113863140357341214) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 140749300564016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1666398940121808978)) (node (node (lf 14161191059) (lf 878307491728326696) (lf 14161191059) (lf 14161191059)) (node (lf 164929965760548) (lf 9371954905720602493000) (lf 164929965760548) (lf 164929965760548)) (lf 51132995510293) (lf 14093889002893577404478)) (node (node (lf 12416393365) (lf 1117015865977405536) (lf 12416393365) (lf 12416393365)) (node (lf 1098979476296204436) (lf 8117459182130410602508) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14967070931) (lf 3162383)) (node (node (lf 88521357615247) (lf 1008923973939626070) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 140747421515796) (lf 1564735) (lf 1564735)) (lf 6778806307) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 18144022470681) (lf 7895963154052764991516) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 122056126218266) (lf 17114325151) (lf 17114325151)) (lf 1612349146651181094)) (node (node (lf 1155085) (lf 107214867136570) (lf 1155085) (lf 1155085)) (node (lf 11342766243) (lf 9298167911833444024360) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 122060555403356) (lf 1794253) (lf 1794253)) (lf 16712114357)) (node (node (lf 117110136283269) (lf 878307492533633076) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040468655) (lf 87970057289736) (lf 16040468655) (lf 16040468655)) (lf 1540282755446358038) (lf 8658067577)) (node (node (lf 18143888236565) (lf 954848892573876252) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 84671925010446) (lf 3825541145) (lf 3825541145)) (lf 9298167940976811278492) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 6862972507520915324956) (lf 106113677893777) (lf 106113677893777)) (node (lf 17248559281) (lf 8191345248612301635616) (lf 17248559281) (lf 17248559281)) (lf 2056427)) (node (node (lf 87420906365063) (lf 954870333587488792) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920688686960707141640) (lf 8265096202707324796972) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 909391) (lf 2056315)) (node (node (lf 14429659287) (lf 1008911876090257472) (lf 14429659287) (lf 14429659287)) (node (lf 3288719401) (lf 140746616209416) (lf 3288719401) (lf 3288719401)) (lf 14430052505) (lf 141304224751809)) (node (node (lf 121506572230805) (lf 774711504548495400) (lf 121506572230805) (lf 121506572230805)) (node (lf 172631513350203) (lf 130851414065166) (lf 172631513350203) (lf 172631513350203)) (lf 9371954918371161194702) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 107763951239216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1144045712696787118)) (node (node (lf 97317584773257) (lf 1116978477548142603) (lf 97317584773257) (lf 97317584773257)) (node (lf 828759099802157192) (lf 9298276001523035996206) (lf 828759099802157192) (lf 828759099802157192)) (lf 184724396556360) (lf 14020102025499227619420)) (node (node (lf 10330428900450345582600) (lf 1144024269602144328) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 797232803100295312) (lf 7231844329804901122060) (lf 797232803100295312) (lf 797232803100295312)) (lf 1117015867253129368) (lf 3547567)) (node (node (lf 52229017165851) (lf 1116994971833925690) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953493661) (lf 107762072190996) (lf 12953493661) (lf 12953493661)) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436579) (lf 7822194198753371848744) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 120959433146436) (lf 1646665) (lf 1646665)) (lf 1859795)) (node (node (lf 1220629) (lf 1026927928699289640) (lf 1220629) (lf 1220629)) (node (lf 11879686285) (lf 9150621005030519259220) (lf 11879686285) (lf 11879686285)) (lf 14832804051) (lf 141304358887647)) (node (node (lf 12416393353) (lf 1117018065000661092) (lf 12416393353) (lf 12416393353)) (node (lf 1396149973103722518) (lf 120955675049996) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16846119067) (lf 3326223)) (node (node (lf 122606352326807) (lf 1026943870007279712) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 90170288537626) (lf 8523358271) (lf 8523358271)) (lf 15772459235) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 105014032031887) (lf 1135032460087623780) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 96767358402586) (lf 8523341871) (lf 8523341871)) (lf 64328208785445)) (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113757855906) (lf 9297942731852075089960) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 130855037943876) (lf 13490512069) (lf 13490512069)) (lf 8121131093)) (node (node (lf 46731190542357) (lf 900827139401121836) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 9298276032309361573990) (lf 97318390243469) (lf 97318390243469)) (lf 16443482325) (lf 1153061709118423230)) (node (node (lf 85232590831888008332066826) (lf 1144040762276560998) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 1146892) (lf 1564823) (lf 1564823)) (lf 53332555767837) (lf 3326229))) (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (node (lf 53330676293663) (lf 9371702679952213475356) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664705503264) (lf 130852219371546) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 130857387704486)) (node (node (lf 95117487743109) (lf 123158389719136) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503515811) (lf 6641611587432091074604) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 130856648556636) (lf 1794243) (lf 1794243)) (lf 16443547829)) (node (node (lf 7822230220957683957892) (lf 1035935128759353396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745419407) (lf 107761266884616) (lf 11745419407) (lf 11745419407)) (lf 14967038103) (lf 70926889394241)) (node (node (lf 51129237069837) (lf 1116978479159509020) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 96766553096206) (lf 12416622745) (lf 12416622745)) (lf 69825498701911) (lf 3326241))) (node (node (node (lf 13221601413) (lf 3441003) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454617) (lf 9371729701549977747484) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1310752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8523735143)) (node (node (lf 927837191354318991) (lf 1135014318682636312) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 92919941079177) (lf 9298122878036193493036) (lf 92919941079177) (lf 92919941079177)) (lf 7449862223) (lf 8255266875)) (node (node (lf 14429642887) (lf 1135014321366990912) (lf 14429642887) (lf 14429642887)) (node (lf 4362477609) (lf 5903624713299868942348) (lf 4362477609) (lf 4362477609)) (lf 16711852233) (lf 9482770506747171569856)) (node (node (lf 10805813397) (lf 837764098355052588) (lf 10805813397) (lf 10805813397)) (node (lf 1532059) (lf 8117261028144852451348) (lf 1532059) (lf 1532059)) (lf 9371950412022486253726) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 24741763391523) (lf 6346436652957855711262) (lf 24741763391523) (lf 24741763391523)) (node (lf 8412670172895966150788) (lf 120958090969136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1056817)) (node (node (lf 792721505079361672) (lf 878300893987373086) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 102266259734690) (lf 9298113878533520130106) (lf 102266259734690) (lf 102266259734690)) (lf 14295916691) (lf 17249050875)) (node (node (lf 10805780631) (lf 1117009268907638868) (lf 10805780631) (lf 10805780631)) (node (lf 1387172460663054372) (lf 90169349013516) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 8255152219) (lf 3326217)) (node (node (lf 17044242358287) (lf 1117002668415320136) (lf 17044242358287) (lf 17044242358287)) (node (lf 12148121757) (lf 120956211920916) (lf 12148121757) (lf 12148121757)) (lf 15101304993) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 7010483411371519295630) (lf 9371846792941266337816) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575583) (lf 107762474844186) (lf 12953575583) (lf 12953575583)) (lf 134155788370116)) (node (node (lf 7379454313395251101828) (lf 107212585435160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113757855876) (lf 9297996775047603634216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 110514207752328) (lf 120959567364166) (lf 110514207752328) (lf 110514207752328)) (lf 8389566517)) (node (node (lf 83418980732527781374738436) (lf 1116999921515298860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941189316623) (lf 78074452492296) (lf 26941189316623) (lf 26941189316623)) (lf 16443416725) (lf 70927023841401)) (node (node (lf 102815008776339) (lf 900803498022076440) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543157) (lf 5682263785514463297550) (lf 4362543157) (lf 4362543157)) (lf 12839492374438441861148) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 10625756967207516209176) (lf 7822194192156302082076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575585) (lf 8117360113933724549152) (lf 12953575585) (lf 12953575585)) (lf 7449960547)) (node (node (lf 918828891648401540) (lf 138551552508028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1384489) (lf 7822257251347178405932) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 140752387571806) (lf 14832738501) (lf 14832738501)) (lf 1693423836756607032)) (node (node (lf 2080579607) (lf 900827140340645946) (lf 2080579607) (lf 2080579607)) (node (lf 16040452239) (lf 120955406614536) (lf 16040452239) (lf 16040452239)) (lf 14430150857) (lf 141304359002361)) (node (node (lf 51129237020685) (lf 837756401773658142) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711688377) (lf 108861181181966) (lf 16711688377) (lf 16711688377)) (lf 105785658228184424664186958) (lf 3408169))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671624773784) (lf 9371783744745506291740) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630403) (lf 107763145932836) (lf 1630403) (lf 1630403)) (lf 69826438324327)) (node (node (lf 97316511015053) (lf 878300893853155356) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716168319113) (lf 9298276000423524368428) (lf 101716168319113) (lf 101716168319113)) (lf 16040714439) (lf 17114816747)) (node (node (lf 18143619751945) (lf 1008916280780783688) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 81373255860236) (lf 106114751783081) (lf 106114751783081)) (lf 15101141145) (lf 3162371)) (node (node (lf 14832378013) (lf 1026915282704957484) (lf 14832378013) (lf 14832378013)) (node (lf 12953542829) (lf 8117288049742616723476) (lf 12953542829) (lf 12953542829)) (lf 8657838175) (lf 3522871))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 24741763391493) (lf 9150359766565317345310) (lf 24741763391493) (lf 24741763391493)) (node (lf 98531217785703672605851654) (lf 8781650074967428808752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007715)) (node (node (lf 10109185061857406386195) (lf 1135014319085289502) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 128655344124066) (lf 9371846814931498893376) (lf 128655344124066) (lf 128655344124066)) (lf 1744981) (lf 17249050845)) (node (node (lf 10805780629) (lf 1135024766928781398) (lf 10805780629) (lf 10805780629)) (node (lf 12416622741) (lf 8117450174931155845132) (lf 12416622741) (lf 12416622741)) (lf 14832853203) (lf 3260685)) (node (node (lf 86441664234464075638292494) (lf 1117009265485086804) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1135012671697289372) (lf 1212436) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 1859683) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 6420223628153316507676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 120956614574106) (lf 17114325179) (lf 17114325179)) (lf 1099004218327990436)) (node (node (lf 106507) (lf 107213927612460) (lf 106507) (lf 106507)) (node (lf 6912548903) (lf 9150539916047970631720) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 130855172161606) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16980582645)) (node (node (lf 99516071190675) (lf 1026927929101942830) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 84671522357256) (lf 11879702695) (lf 11879702695)) (lf 9003002017000365523092) (lf 70927023808577)) (node (node (lf 981886983818403986) (lf 783712106733486108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 6493947546356924235790) (lf 4362543145) (lf 4362543145)) (lf 9298167940976811344076) (lf 3326235))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910161) (lf 9150359765465805717532) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953526449) (lf 107762877497376) (lf 12953526449) (lf 12953526449)) (lf 16846282987)) (node (node (lf 9961593097067773902854) (lf 878300893584719896) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31338833158153) (lf 9371783753541599313964) (lf 31338833158153) (lf 31338833158153)) (lf 1695823) (lf 16712114361)) (node (node (lf 10268893331) (lf 900827140743299136) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 1114120) (lf 1450033) (lf 1450033)) (lf 16711950551) (lf 141304358969537)) (node (node (lf 121506840682651) (lf 1116979578671136798) (lf 121506840682651) (lf 121506840682651)) (node (lf 9150449853405299277976) (lf 122055320911886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 140202833862815) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1343524) (lf 55531042054213) (lf 55531042054213)) (lf 1144045712696983758)) (node (node (lf 88520417976457) (lf 954870333855924252) (lf 88520417976457) (lf 88520417976457)) (node (lf 792726454291169416) (lf 9371846805035894243374) (lf 792726454291169416) (lf 792726454291169416)) (lf 16040714383) (lf 2072701)) (node (node (lf 10330428900450345598996) (lf 1135017070347386952) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751733905) (lf 8117261023746805940236) (lf 106114751733905) (lf 106114751733905)) (lf 1008923978503880856) (lf 3326211)) (node (node (lf 14832345229) (lf 954865385248292922) (lf 14832345229) (lf 14832345229)) (node (lf 12550774941) (lf 96766955749396) (lf 12550774941) (lf 12550774941)) (lf 8657838113) (lf 3473723))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 88253503491431971867082756) (lf 9298194927933650157598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 130853695766576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056437)) (node (node (lf 10403111059) (lf 900827139132686376) (lf 10403111059) (lf 10403111059)) (node (lf 164929965760524) (lf 9371972920119112007752) (lf 164929965760524) (lf 164929965760524)) (lf 12544308438262509879316) (lf 14093889002893577273406)) (node (node (lf 101715631349897) (lf 1135030264486920288) (lf 101715631349897) (lf 101715631349897)) (node (lf 516153) (lf 108861046964236) (lf 516153) (lf 516153)) (lf 16846151899) (lf 3211535)) (node (node (lf 105014166282395) (lf 1117010364996714582) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 8117288053041151606810) (lf 4362592315) (lf 4362592315)) (lf 7181492323) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 35736342749213) (lf 8264898035527627112476) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 9445732849527552720922) (lf 1581121) (lf 1581121)) (lf 1612349146650951718)) (node (node (lf 1206980094170578948) (lf 107215269789760) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745435815) (lf 9298194933431208296488) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 122060555403356) (lf 1925325) (lf 1925325)) (lf 16980549861)) (node (node (lf 6641530511650192507012) (lf 900827139937992756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524477583) (lf 87970057289736) (lf 97318524477583) (lf 97318524477583)) (lf 1540278906820018198) (lf 70926889590881)) (node (node (lf 18143888236557) (lf 963856091828633628) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 84671925010446) (lf 8120639529) (lf 8120639529)) (lf 9298154428528259072156) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938193) (lf 7822203199355556839452) (lf 123705863938193) (lf 123705863938193)) (node (lf 17248559265) (lf 120957017227296) (lf 17248559265) (lf 17248559265)) (lf 1957999)) (node (node (lf 96217938927759) (lf 1008913529116033048) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920724715757726105608) (lf 9150539918246993887276) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 647183) (lf 8523849851)) (node (node (lf 10671546515) (lf 1008913531800387648) (lf 10671546515) (lf 10671546515)) (node (lf 4362477615) (lf 6051171644292049518604) (lf 4362477615) (lf 4362477615)) (lf 16711868569) (lf 141304224555201)) (node (node (lf 10537361549) (lf 900812294115098664) (lf 10537361549) (lf 10537361549)) (node (lf 1414197357364863002) (lf 130851414065166) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 8265145767599913156766) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 9298194926834138529820) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 8117459201921619902512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144045712428351662)) (node (node (lf 720655664502898824) (lf 1116978477548462108) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11745468579) (lf 9371846808334429126708) (lf 11745468579) (lf 11745468579)) (lf 5839167571) (lf 1711438235534573660)) (node (node (lf 88520954929301) (lf 963886881576763476) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544912) (lf 8117288045344570212364) (lf 864788446912544912) (lf 864788446912544912)) (lf 1117015867118911640) (lf 3383707)) (node (node (lf 18144022421519) (lf 1135009370343440442) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980123829) (lf 107762072190996) (lf 16980123829) (lf 16980123829)) (lf 17248821471) (lf 3375425))) (node (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (node (lf 125906229469349) (lf 9150359772062875484200) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 120959433146436) (lf 4899528773) (lf 4899528773)) (lf 137455329886418)) (node (node (lf 15944596496403) (lf 1116999921246863400) (lf 15944596496403) (lf 15944596496403)) (node (lf 1417381) (lf 9298194957620464107604) (lf 1417381) (lf 1417381)) (lf 14295916741) (lf 141304358887615)) (node (node (lf 6789122479188201341064) (lf 1135032463510175844) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564857) (lf 8781641047976964751372) (lf 1564857) (lf 1564857)) (lf 1810525) (lf 3391763)) (node (node (lf 105014166282383) (lf 1035951069262037088) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 7231916395095520575514) (lf 4228341807) (lf 4228341807)) (lf 15369789603) (lf 3178833))))) (node (node (node (node (node (lf 286727) (lf 3424597) (lf 286727) (lf 286727)) (node (lf 122606218076303) (lf 1135033559599251558) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 8781442897289941483546) (lf 8523341855) (lf 8523341855)) (lf 1603345245797105700)) (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 7084360464600666636328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 140750642741316) (lf 110514274869385) (lf 110514274869385)) (lf 8121131061)) (node (node (lf 46732801155093) (lf 954870334929666092) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686285) (lf 9372081032898448162936) (lf 11879686285) (lf 11879686285)) (lf 14832803989) (lf 1153061708313116862)) (node (node (lf 85232590957989897477251082) (lf 1135043458626453624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1368215) (lf 130851279847436) (lf 1368215) (lf 1368215)) (lf 68725987057693) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 6420241642551826022428) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268019740704) (lf 140747824168986) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 127008761233574)) (node (node (lf 95118293082253) (lf 125357412974692) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419399) (lf 7822203208151649861676) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 140752253354076) (lf 1925315) (lf 1925315)) (lf 16443416757)) (node (node (lf 7822230220957885309060) (lf 1116999922052169780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 107761266884616) (lf 16040452263) (lf 16040452263)) (lf 14430036119) (lf 8658034785)) (node (node (lf 18143888187405) (lf 1134992877669023772) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 107761669537806) (lf 16711622837) (lf 16711622837)) (lf 53332690001951) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3539307) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454609) (lf 7822257242551085383708) (lf 123708011454609) (lf 123708011454609)) (node (lf 565315) (lf 130852622024736) (lf 565315) (lf 565315)) (lf 7449927727)) (node (node (lf 927837191354310790) (lf 1144021517937393688) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318121824393) (lf 9298167914032467279916) (lf 97318121824393) (lf 97318121824393)) (lf 6375989263) (lf 17114833147)) (node (node (lf 7895918115861830975622) (lf 1144021520621748288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 7231790286609372577804) (lf 97318524526761) (lf 97318524526761)) (lf 14295834777) (lf 1157564759124213952)) (node (node (lf 121506840682645) (lf 900814493138354220) (lf 121506840682645) (lf 121506840682645)) (node (lf 2056379) (lf 84672327663636) (lf 2056379) (lf 2056379)) (lf 1843297) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 55528088969251) (lf 9150341752166807830558) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630279) (lf 120958090969136) (lf 1630279) (lf 1630279)) (lf 202318730346544)) (node (node (lf 1812111379) (lf 900827138461597726) (lf 1812111379) (lf 1812111379)) (node (lf 128654538801314) (lf 9298194943326812946490) (lf 128654538801314) (lf 128654538801314)) (lf 14698602707) (lf 16980599005)) (node (node (lf 10268893321) (lf 1135023667417153620) (lf 10268893321) (lf 10268893321)) (node (lf 1387172460663054356) (lf 8117360102938608271372) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 6241869851) (lf 3178765)) (node (node (lf 52228882915343) (lf 1135017066924834888) (lf 52228882915343) (lf 52228882915343)) (node (lf 16979959965) (lf 120956211920916) (lf 16979959965) (lf 16979959965)) (lf 141302345474209) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 6346391615862070296604) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 108861986488346) (lf 17114341567) (lf 17114341567)) (lf 134155788370084)) (node (node (lf 7379454317793297612932) (lf 107212853870620) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368103) (lf 9371846801737359360040) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 122059079008326) (lf 745551) (lf 745551)) (lf 7852564565)) (node (node (lf 83418980840614172431630340) (lf 1135014320024813612) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 61026184060943) (lf 78074452492296) (lf 61026184060943) (lf 61026184060943)) (lf 134705007206597) (lf 8658083965)) (node (node (lf 837756402579759250) (lf 711654512695427100) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 7231790287708884205582) (lf 3825639465) (lf 3825639465)) (lf 12839492372788973043740) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 88521357631641) (lf 7895981168451274506268) (lf 88521357631641) (lf 88521357631641)) (node (lf 17248559295) (lf 8191147090228696973344) (lf 17248559295) (lf 17248559295)) (lf 8255299691)) (node (node (lf 918828892453732493) (lf 139651064135806) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 22542605918217) (lf 7896044227642150830124) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931085) (lf 130856782774366) (lf 13758931085) (lf 13758931085)) (lf 206716307144760)) (node (node (lf 5838675991) (lf 1035935129162006586) (lf 5838675991) (lf 5838675991)) (node (lf 131403384938639) (lf 120955406614536) (lf 131403384938639) (lf 131403384938639)) (lf 16711868629) (lf 141304359002337)) (node (node (lf 88521223397525) (lf 900806796556959774) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416524441) (lf 8781541969884674048014) (lf 12416524441) (lf 12416524441)) (lf 105784551419033653416149022) (lf 3424553))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773776) (lf 9371846795140289593372) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 108862657576996) (lf 1728707) (lf 1728707)) (lf 61030076833839)) (node (node (lf 88520417992841) (lf 878304192388087836) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716705222793) (lf 9372062976718496792620) (lf 101716705222793) (lf 101716705222793)) (lf 13893165199) (lf 17114816731)) (node (node (lf 31337759285257) (lf 1026930679290298440) (lf 31337759285257) (lf 31337759285257)) (node (lf 97318524493969) (lf 9445399575458545303564) (lf 97318524493969) (lf 97318524493969)) (lf 16711950489) (lf 3195139)) (node (node (lf 10537312397) (lf 1116987275252531244) (lf 10537312397) (lf 10537312397)) (node (lf 12953542813) (lf 87970862596116) (lf 12953542813) (lf 12953542813)) (lf 6510338081) (lf 3359035))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 55528357437477) (lf 9297942726354516951070) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 1441840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1007699)) (node (node (lf 10134659219) (lf 878296496611885096) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 9371900862525073948744) (lf 1417261) (lf 1417261)) (lf 51132995625029) (lf 16980549853)) (node (node (lf 101715094446217) (lf 1144031966183538774) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148056213) (lf 107761535320076) (lf 12148056213) (lf 12148056213)) (lf 16846135515) (lf 3293453)) (node (node (lf 86441664369572614550798358) (lf 1135023663994601556) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135009372759752860) (lf 130851816718356) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 6913040483) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 6862945485923151052828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 9445723842328297963546) (lf 12819226783) (lf 12819226783)) (lf 134155788124324)) (node (node (lf 122891) (lf 107214061830190) (lf 122891) (lf 122891)) (node (lf 6912532515) (lf 9298113868637915480104) (lf 6912532515) (lf 6912532515)) (node (lf 1695949) (lf 130855172161606) (lf 1695949) (lf 1695949)) (lf 16712114405)) (node (node (lf 99516071190661) (lf 1116999921649516590) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 84671522357256) (lf 12819243183) (lf 12819243183)) (lf 1761367) (lf 8658083937)) (node (node (lf 981886983952621714) (lf 837755302262030364) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 7231817309306648477710) (lf 4362543129) (lf 4362543129)) (lf 8265136760400524181660) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954577) (lf 9297933718055750565916) (lf 123705863954577) (lf 123705863954577)) (node (lf 17248559289) (lf 107762877497376) (lf 17248559289) (lf 17248559289)) (lf 1958123)) (node (node (lf 9961593105863866925062) (lf 878307490654584856) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 89462576903014139050622984) (lf 9298059827641410191404) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 647239) (lf 17249018041)) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 130851011411976) (lf 26941189365801) (lf 26941189365801)) (lf 15101255833) (lf 141304358772929)) (node (node (lf 86322065875085) (lf 1134993977180651550) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 122055320911886) (lf 1531963) (lf 1531963)) (lf 140202699612319) (lf 3440943))) (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (node (lf 2617548835) (lf 9298113862040845713436) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910847266882) (lf 130852890460196) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1144045712696983726)) (node (node (lf 97316510998665) (lf 1008913529384468508) (lf 97316510998665) (lf 97316510998665)) (node (lf 828755251310133384) (lf 9150539919346505515054) (lf 828755251310133384) (lf 828755251310133384)) (lf 647241) (lf 14020102025499227619420)) (node (node (lf 10330428896601853558792) (lf 1144024264971190283) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7084346957107568115856) (lf 84671790792716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1117015867253227672) (lf 3416479)) (node (node (lf 1302559) (lf 963872584503050298) (lf 1302559) (lf 1302559)) (node (lf 16980074653) (lf 96766955749396) (lf 16980074653) (lf 16980074653)) (lf 12987084341976450695200) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517145063587) (lf 9372080983420424912926) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466154191170060422) (lf 140749300564016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007267)) (node (node (lf 14161240211) (lf 954870334661230632) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 9371981927318366765128) (lf 11879686309) (lf 11879686309)) (lf 12544308434414017740820) (lf 141304358985967)) (node (node (lf 10805780617) (lf 1144037463741677664) (lf 10805780617) (lf 10805780617)) (node (lf 466983) (lf 108861046964236) (lf 466983) (lf 466983)) (lf 14967070875) (lf 3244303)) (node (node (lf 122606352326811) (lf 1135024763506229334) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 87971265249306) (lf 4362592303) (lf 4362592303)) (lf 7181459491) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (node (lf 53328528793629) (lf 8486258964412544385052) (lf 53328528793629) (lf 53328528793629)) (node (lf 11806208975238511067168) (lf 1261594) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 131407143526599)) (node (node (lf 1206988890263601156) (lf 109964250185800) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766215) (lf 9298275998224501112872) (lf 11342766215) (lf 11342766215)) (node (lf 1695939) (lf 9445732885811436437596) (lf 1695939) (lf 1695939)) (lf 16980549845)) (node (node (lf 7822122132367603810436) (lf 954870335466537012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403519221927) (lf 90169080578056) (lf 131403519221927) (lf 131403519221927)) (lf 14967038163) (lf 70926889590849)) (node (node (lf 51129505521691) (lf 1008892088102420508) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 9445426598155821203470) (lf 8120639513) (lf 8120639513)) (lf 9298167940976408625308) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454621) (lf 7895990175650529263644) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 120957017227296) (lf 106115288670369) (lf 106115288670369)) (lf 7449960551)) (node (node (lf 783713206245908614) (lf 1026927927625547800) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 10920724719606218145800) (lf 9298113870836938735660) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6375989319) (lf 8389615723)) (node (node (lf 14429642899) (lf 1026927930309902400) (lf 14429642899) (lf 14429642899)) (node (lf 35737416605737) (lf 8117206980551277395980) (lf 35737416605737) (lf 35737416605737)) (lf 15101239497) (lf 141303956119745)) (node (node (lf 121506572230797) (lf 963862688898400296) (lf 121506572230797) (lf 121506572230797)) (node (lf 172631513325594) (lf 140747018862606) (lf 172631513325594) (lf 172631513325594)) (lf 9371954918371161194654) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 9298275991627431346204) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 108863462883376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9372022478413690945710)) (node (node (lf 792713258540826760) (lf 1116999920441557020) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12550791341) (lf 9298059835337991585850) (lf 12550791341) (lf 12550791341)) (lf 6107619411) (lf 1711436586065756252)) (node (node (lf 84122774184073) (lf 1008922877850550356) (lf 84122774184073) (lf 84122774184073)) (node (lf 864788446912512144) (lf 87970325725196) (lf 864788446912512144) (lf 864788446912512144)) (lf 1794139) (lf 3178761)) (node (node (lf 34636831121423) (lf 1008911879311720512) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953428125) (lf 8117459186528457113620) (lf 12953428125) (lf 12953428125)) (lf 15101321377) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 3359103) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229502117) (lf 9297933724652820332584) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 122058944790596) (lf 40136939708425) (lf 40136939708425)) (lf 2007157)) (node (node (lf 46730922074131) (lf 1135014319756378152) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611185293) (lf 9298276022413756923988) (lf 11611185293) (lf 11611185293)) (lf 14295916693) (lf 140204578824415)) (node (node (lf 1269787) (lf 1144039662764933220) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 9445723834631716569100) (lf 1515687) (lf 1515687)) (lf 53332555816989) (lf 3178773)) (node (node (lf 122606352326799) (lf 1117015862554853472) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 8117360110635189665818) (lf 4228341791) (lf 4228341791)) (lf 15772475619) (lf 3211601))))) (node (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 122606218043535) (lf 1135043455203901560) (lf 122606218043535) (lf 122606218043535)) (node (lf 96114251527134608856825886) (lf 8191237158922709663770) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 125909316706469)) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 7822257249148155150376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 130855037943876) (lf 13490512009) (lf 13490512009)) (lf 8389566565)) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611185293) (lf 76974940848136) (lf 11611185293) (lf 11611185293)) (lf 16443416773) (lf 1148555359906676926)) (node (node (lf 85232590957988797898440714) (lf 1144050657881211000) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 104465954029718) (lf 140746884644876) (lf 104465954029718) (lf 104465954029718)) (lf 68725718556701) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 10625756950164884652056) (lf 6862963500321660567580) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664302850080) (lf 7231916398394055458848) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 1071983720075411622)) (node (node (lf 774704907479523460) (lf 126456924602470) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503581351) (lf 9150368781461153497132) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 1818718) (lf 1925339) (lf 1925339)) (lf 2039929)) (node (node (lf 1237015) (lf 1135014320561684532) (lf 1237015) (lf 1237015)) (node (lf 12819226767) (lf 108860778528776) (lf 12819226767) (lf 12819226767)) (lf 999917328870719638) (lf 8658034753)) (node (node (lf 51129505521685) (lf 1144000076923781148) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526441) (lf 107761669537806) (lf 12953526441) (lf 12953526441)) (lf 69825498701855) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 7084274890716363292816) (lf 9150422815860589019164) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 581699) (lf 130852622024736) (lf 581699) (lf 581699)) (lf 8523735087)) (node (node (lf 79724190736521) (lf 878288799225069596) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716705222821) (lf 9150620983040286703660) (lf 101716705222821) (lf 101716705222821)) (lf 7449731087) (lf 16980599019)) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 8117234002149041668108) (lf 106114751783085) (lf 106114751783085)) (lf 16711852185) (lf 1157564758855778496)) (node (node (lf 10805813389) (lf 954857688666898476) (lf 10805813389) (lf 10805813389)) (node (lf 16845856923) (lf 84672327663636) (lf 16845856923) (lf 16845856923)) (lf 6510338141) (lf 3408183))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 55528357404707) (lf 9297915704756752678942) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687899719) (lf 8781641067768174051376) (lf 56630687899719) (lf 56630687899719)) (lf 1007733)) (node (node (lf 1812127763) (lf 954870333990141982) (lf 1812127763) (lf 1812127763)) (node (lf 128655344124076) (lf 9298276008120105762874) (lf 128655344124076) (lf 128655344124076)) (lf 14430134419) (lf 141304224719069)) (node (node (lf 88520954912905) (lf 1144030866671910996) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363716797751741415444) (lf 96766418878476) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6376087579) (lf 3195149)) (node (node (lf 52228882882575) (lf 1144024266179592264) (lf 52228882882575) (lf 52228882882575)) (node (lf 864793395117523100) (lf 9445723839029763080212) (lf 864793395117523100) (lf 864793395117523100)) (lf 17248821409) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 9297870667660967264284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 108861986488346) (lf 12819325103) (lf 12819325103)) (lf 125909249589412)) (node (node (lf 7379454317793767399558) (lf 107212988088350) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2751782947) (lf 8265096200508301541416) (lf 2751782947) (lf 2751782947)) (node (lf 647179) (lf 122059079008326) (lf 647179) (lf 647179)) (lf 7852564533)) (node (node (lf 83418980840616371454885892) (lf 900827139535339566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 61026049777679) (lf 81372987424776) (lf 61026049777679) (lf 61026049777679)) (lf 121510330671253) (lf 70927023841377)) (node (node (lf 981871590655615122) (lf 756690508969213980) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 81373390077966) (lf 3825639449) (lf 3825639449)) (lf 12839492374438441811996) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954589) (lf 8264916049926136627228) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 96767761055776) (lf 106115691323553) (lf 106115691323553)) (lf 1630370142700265570)) (node (node (lf 918828892453707908) (lf 878287699444989976) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786663433) (lf 9150422824656682041388) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738445) (lf 1949806) (lf 14832738445) (lf 14832738445)) (lf 206716776947768)) (node (node (lf 5838659603) (lf 1116999922454822970) (lf 5838659603) (lf 5838659603)) (node (lf 131404458745999) (lf 122054918258696) (lf 131404458745999) (lf 131404458745999)) (lf 14430150809) (lf 141304359002305)) (node (node (lf 88521223397517) (lf 963857191340261406) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622825) (lf 120955809267726) (lf 16711622825) (lf 16711622825)) (lf 105785658228184424664121374) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 8265006124671624741008) (lf 8265096193911231774748) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1859779) (lf 120957285662756) (lf 1859779) (lf 1859779)) (lf 69826438291503)) (node (node (lf 97316511015049) (lf 878307490923020316) (lf 97316511015049) (lf 97316511015049)) (node (lf 6789194545579406164104) (lf 9372080991117006307372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16040845519) (lf 17114816699)) (node (node (lf 31338296188937) (lf 1035937878545055816) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783057) (lf 5903651734897633214476) (lf 106114751783057) (lf 106114751783057)) (lf 16711753881) (lf 3227907)) (node (node (lf 121506572181645) (lf 1135001673762045996) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123835) (lf 87970862596116) (lf 16980123835) (lf 16980123835)) (lf 8657838173) (lf 3391803))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 55528894308389) (lf 9371846796239801221150) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093634) (lf 130853695766576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 811091)) (node (node (lf 10403094675) (lf 878300894658461736) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 9371909869724328706120) (lf 26941055082509) (lf 26941055082509)) (lf 64327672045637) (lf 2089087)) (node (node (lf 10268876937) (lf 1026943873429831776) (lf 10268876937) (lf 10268876937)) (node (lf 16443154597) (lf 107761535320076) (lf 16443154597) (lf 16443154597)) (lf 14832853147) (lf 3326221)) (node (node (lf 88521357615255) (lf 1144030863249358932) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671294636188) (lf 130851816718356) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 7181475939) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 7822176177757792567324) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 122056126218266) (lf 17114325167) (lf 17114325167)) (lf 1892455)) (node (node (lf 221195) (lf 107214464483380) (lf 221195) (lf 221195)) (node (lf 6912598055) (lf 9371900844932887904296) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 140750776959046) (lf 1679555) (lf 1679555)) (lf 16712114389)) (node (node (lf 117110136316053) (lf 1135014320159031342) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702671) (lf 8781343808202534502408) (lf 11879702671) (lf 11879702671)) (lf 52232641470535) (lf 8658083905)) (node (node (lf 1286173) (lf 900805697045331996) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 8117261024846317568014) (lf 8120705081) (lf 8120705081)) (lf 9298167940976811344028) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454623) (lf 9371720694350722990108) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953460897) (lf 108862389141536) (lf 12953460897) (lf 12953460897)) (lf 1925347)) (node (node (lf 9961593105864873598986) (lf 900827138058944536) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10920724719606218145828) (lf 9371846803936382615596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 778319) (lf 140754200461496)) (node (node (lf 10268893319) (lf 963877535526600768) (lf 10268893319) (lf 10268893319)) (node (lf 3288719405) (lf 130851011411976) (lf 3288719405) (lf 3288719405)) (lf 16711868617) (lf 141304224751841)) (node (node (lf 10537361557) (lf 1144001176435408926) (lf 10537361557) (lf 10537361557)) (node (lf 172627486793754) (lf 1163278) (lf 172627486793754) (lf 172627486793754)) (lf 140202699579551) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (node (lf 6644080675) (lf 9298122869240100470812) (lf 6644080675) (lf 6644080675)) (node (lf 11953868501719538221060) (lf 107763951239216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1076488969238724782)) (node (node (lf 97317584773261) (lf 1026927927893983260) (lf 97317584773261) (lf 97317584773261)) (node (lf 828759099802173576) (lf 9298194936729743179822) (lf 828759099802173576) (lf 828759099802173576)) (lf 794697) (lf 1711438235534573684)) (node (node (lf 10330428900450345598984) (lf 1144024264971190339) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446912544936) (lf 6051252709085342334988) (lf 864788446912544936) (lf 864788446912544936)) (lf 1117010369560772760) (lf 3514795)) (node (node (lf 18144022454287) (lf 1008908580776837178) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953493677) (lf 8117450179329202356244) (lf 12953493677) (lf 12953493677)) (lf 15101321437) (lf 3211583))) (node (node (node (lf 92919001325703) (lf 3473789) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905424130211) (lf 6862963506918730334248) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 108864805060676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056419)) (node (node (lf 945840594210685075) (lf 1008913530189774888) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1450157) (lf 9372081006510169096264) (lf 1450157) (lf 1450157)) (lf 102762974726246480931749908) (lf 141304358985951)) (node (node (lf 12416458905) (lf 1035953271707844708) (lf 12416458905) (lf 12416458905)) (node (lf 466967) (lf 120955675049996) (lf 466967) (lf 466967)) (lf 14698569883) (lf 3260687)) (node (node (lf 88521357582479) (lf 1144031962760986710) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 87971265249306) (lf 4362592287) (lf 4362592287)) (lf 15504023779) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342749209) (lf 9150341751067296202780) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664705568816) (lf 130852219371546) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 131407143297191)) (node (node (lf 1206988891270258698) (lf 116561319952468) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503532199) (lf 9372062974519473537064) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 1802332) (lf 1794255) (lf 1794255)) (lf 16980549813)) (node (node (lf 7822230220957885309074) (lf 1008913530995081268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015240155279) (lf 96766150443016) (lf 105015240155279) (lf 105015240155279)) (lf 14430134471) (lf 8658067553)) (node (node (lf 15944730714125) (lf 1026906486611935260) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 87970459942926) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 3244321))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (node (lf 106113677861009) (lf 9150368772665060474908) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695649) (lf 122056528871456) (lf 141300197695649) (lf 141300197695649)) (lf 8523735147)) (node (node (lf 927828394321764486) (lf 1035935126880305176) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 10920724719606218129416) (lf 9371900847131911159852) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7449731143) (lf 8389615675)) (node (node (lf 10671546503) (lf 1035935129564659776) (lf 10671546503) (lf 10671546503)) (node (lf 3288703017) (lf 78074720927756) (lf 3288703017) (lf 3288703017)) (lf 16711950549) (lf 1157564759124410592)) (node (node (lf 14832345243) (lf 1008898685172187176) (lf 14832345243) (lf 14832345243)) (node (lf 1564859) (lf 5903651739295679725588) (lf 1564859) (lf 1564859)) (lf 9371954918371161129118) (lf 3473717))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 1859747) (lf 9372062967922403770396) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 108863462883376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1056879)) (node (node (lf 792721505079378060) (lf 1135014318951071772) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12550774947) (lf 9371846811632964010042) (lf 12550774947) (lf 12550774947)) (lf 14430150867) (lf 1711438235534524508)) (node (node (lf 10268893333) (lf 1026937276360065108) (lf 10268893333) (lf 10268893333)) (node (lf 864788446778294416) (lf 87970325725196) (lf 864788446778294416) (lf 864788446778294416)) (lf 6376104027) (lf 3211529)) (node (node (lf 52229017165839) (lf 963880281084444744) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980123821) (lf 108861583835156) (lf 16980123821) (lf 16980123821)) (lf 141302345490593) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 9371720700947792756776) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528713) (lf 122058944790596) (lf 4899528713) (lf 4899528713)) (lf 8389599349)) (node (node (lf 46731190509587) (lf 1144021519011135528) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417357) (lf 9372062998708729348180) (lf 1417357) (lf 1417357)) (lf 121510330785941) (lf 140203773386943)) (node (node (lf 17044376608787) (lf 1117019164512288870) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515671) (lf 122055186694156) (lf 1515671) (lf 1515671)) (lf 68725718605909) (lf 3227925)) (node (node (lf 122608365609119) (lf 1135030261064368224) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 8191147086930162090010) (lf 8523341883) (lf 8523341883)) (lf 15504007331) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p22748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112465d4e0b81a201842668cd89a97024c0cf80e51a960282704c2f51a01381e3f2875e9c0b0124255850d0c12118a701c5e31b69380626584a89bcb15b46f24d99807636626dac4ab1b692a162648d32887b125424f859481e703440f88a85049a004c079842f087a02f46ffc31b070d35d626885690bb235d26fec4d30642195a6c8c4d31b2137ee01e84ab08921404244845c9bf3035c2578df09bef10f46f740b580a60254223875f0ee61fbc036806f016602d4234812d08020a443e14df5812a1d7c3b9806d0166051c0ea82489bdf015c6f74df381ae12bc0e48df185f202b26f6c0d31bd937be02c83869b3f035c2578d9e8f87363c03683990f8533ee25580d719f51ed61bc87c910c61ed41884d079a0e0ada6f6c4af039200dc05447638fb21d8a048c4ab19f5023e047800b012137ae22484ab0a02012422e4de98c6a0c64172428b80a2363a141c28b001e0a0a196c05f065a03026f3c201070d37962b5867a8f970de43f087ca8f2321b43c84de385fa36a26c5c6371b15211e3af876790da1d9a40ec81d108e1fa26f0cbeb09e23202193c327070d377e02a8039010d377637d832f0cb1376e35a81710aa937661958cbc9baf096c174483b90c620ea6eac63505cd374e26f867a9b5f175c6d74073802a0a12038c073000201c26e8c4190e05373e3b58dcd8f4208aa3bfc85b0efd1e3e3c7886b0fc5204643188109b97097c00f479b8f1e21ac3cd4dc980aa031c0604db1865636c2428c055006e031c04547a38fb21e8a319c6330c6219ea401c8511005371e00d84a89b8b15d40c84d8b84be0baa2efc5df1b15370e37c865899ff12ac67f4db3808236ca6e0c44f0cf536f631a8dbc9b7f15a46d64dbd85fa34026ddc25b05c5353e0d780a90932063a247c48f091a353a6dcc167011136de00681928edf1f643b74db58a0216526d9c2fd015d1e8642387a0903721b440d4db18c6a19626d7c5050b2936b631a84a89b57030c062805501c536a61958da78c6a34026d2c055018e02fa6d1c055019a02fa6d0c63505d5367e0e480a89b3b008c04e4d9b89360c8c12e82e49b33096c00f4d97859602326cac1cb04a1364e0688d91864203026c7c02300dd363608e83d90241362e37c85be9b1300f404646e98dc61ba433d4d8780b612142394d858d6a15626c1c2fb04b60a126c0c16b1aff142408e4d7d86020d52218c431087e0e1a6bdc43b0e9135e6358867a9aef0cac0604d7583fa16ea6a3c02f1a8d35ce02384ab0a1e11726b8c0930056069404d4d6f83ee07ec1c34d6d852632ca2e0c4ad015d16f62e0849f0b7934562098d149ad700f424484609ad30ebc16b4d678d761c3432386f09acb01b43b8c77110d61d726b1c37f06f608523fcc7f9092535863f287fc9abf00bc6aec09d1ab713646acc76f0fb220023b0c85b0ec1355e0c083ba9aab0dfc1bd820a90fb21fc43e4d53875e1ada6a8c56703ca060a1c1c3830885353e07281829a9b351404e47e590da1f926a5c1831a93331c3b24d478136115c6a2c76f0fb21faa6a1c7f110b61dd20abc06702ad1f7e3ef87e110f535060b780888f7b218c3de4d3f820a0d923e6c87f0f99317662e847b18ad1eee14f86248eab1d543dd83649a7b04c426d851a9a7708441b24d3982ea0222699c5210b75349627c867a99a70e44692480d8d0633043568d3310191f0e15b837919a61ea23acc7590f8534de43988029a6b34b40aa4d3390fe2172695c39b1a5534c669382bc8f5f213c3d74d2f8fba218643188609a5b1d5c4334d2b857a34a63568d278f5e213c4324d258d5a0d8c108cd1710bd0836106838304212d3e0d08b4e8f3b089c3b3886d0f39348e3ac87de907b1034221478990c61e22409c813109e20f2690c6951a320df435b4d1f8d320e9435b485190e61e1a3adc75b10a219c268ecd050f09346e68b87869a3317dc3124d1790e61eea68ac6cf0e051f163ad87c506f11eb643187ac906f21fc41b4d1382a60de466987849a231a4c35b484d909e21325dfc1a9177d1c163518370863b105c382831d070d2f2e0d1819b17951e2e32284670c351d5e3ab878a9a1f1b3c33d4d0d82de0232685c3fb1a131afc1dc4d07906e21fc3d44d0590fe2032681c5e302d607141284d0184b60b923c0c8470f012a162b7818e8fb70e5c1c88a84884b0fd4212837919a61f6a30ac2a30bfe188a307c60f0cea185267fc1c50a1e165267ec0ef031d33ee0e48cf9808602a267bc6a10c1533d61d682d699e7070401f80a899e3148423847e790b61f9a677c4af007e073c0544cbb808632ea239c44b08e533b602184ad01551ede18180aa85b3213c3db42d385a60df416c4ceb854e33a62fb862299cf0c6432b4751813a1da43a887e708b133963b58825908e20723d3c8250f4d0f061e081f30319338e1868cda99c315d4254409d8126027266fc035056211f466ec05100dd336e04a80b499b30c5c0604cd78752110a429c5190ce2203c43988528fdb21ac3f64cd586f21ee4669c87f0f8933460a58226999f014c05a4ccd8eca332e4358770999305841c34cc790d61e3a662c79110da1dca661c5810d121b62415c82d1055330626d8518997f0a7c1c34cbd89a6031265dc4ad08bd194632882a70c4d32e614f8622996f17b43024cb584e20d8a659c5ed0c3128261c583951411) (ReplayFast.packedGroup 6 0x39923f8c7f10ffd3bd66ac809a9de715942494d4783fa351a6cbc16d1b2d3bc6009808c9ddf15d41094eed81aa39026dac54b1b693bae0b8811c9dcf032c7734ee985560d62773c2f9062e02ac060849b002a0b92772c7e508b13b362b98ecc9dc7014c26080b29dc3149423848538ac61584014847d08d201b4096845708b211a423584ef0bda214a6d7c569039e36ba761c5091d8536966d284151b913b7e2d6851508e13b0602d844b090e20b2671c0371d81131e2638ce29dbb0e443554edb8bfa11da76bced702153b662cc85950d3a1b1c33d4ed7800601b276ac0e51d65104e36784130e010d7620d835c9cab00cc72a4ed390421b5a3bbc1df0b921dda768ccc91d323b3e3bc881e9d9b18e42544ecb85f20382247c04f091d3b26012804f1d221d7c3ae87911996123a763c1d702d13b162808ec389061172760c0d505f202aa75fc5d70b253af6100820310c60e1c0b68dde99b3015466c416582f205941c34e1d8aca3acc2e48cc71c3937fe34d860c8f0702fc6ff80c0864f1e0c40f432386460c9a75dc20704120e1a6ffc4151bfd33262e48cc899b3033c66c4eb9837203bc0c94eb78ebe1d9c6d84eb584f2007a759c1d90ace060a758c5e10b2539960d28e651d213abe1978daa9d5b017402f83869d57012424c85790aee383c2314de78406379a403c4db0bda13cc302882f100d3aa626d851909e634dc4074ea79b32181c7028de50956112428284d10bae12a42c986c71c1e03c428e4ea58f96205c28c8cc10ac216223cdc79b044d33863198ce09d4705c4750c15f070d1dde74c82270f421dda686c0391a1921fe0dc887e9d3f00ec044808d0592037a74ec065070d3a662628e98891f075c24780b29d3703940854e9983be02ca74bc0ef007214140b7811c8a3b14742744e9580a613040eb819b199b02cc666809a9d27013c0364d459a8a026a748c14b00d93a3e31a8ce09d1b00dc06980a89d171e043b54e8985de0272743c1e5109d3a161d382d09d070c4c1724e8181de046c73fc275003d39f60fe84d11b4539ee06680551aef134c6bb4e798a0a047a6c9c4d31b2535166a284589cef11ac1848e758c2e195a092c12504e539ce24988229aff011c6bf4e718a8e094272dc4c51cb5398617782b11cc20a2a737c46b1a86333a092c361023f0494006811e9cdb36744238d8e9cd705dc1284e6980a2008c3b287690fda1d843f3846b0516116422b8e678bda0a4c30c868d107320e43fb86049c67067c7194e65908e026a731c2ef19be39864238d9c9cbf06ac27888549cbb1f943b08e479c8e36726c0c0471b01396e0f280b29cb333346674e3f807a38fa72bc863010d395627884568e0f104c36787068f93181441787c89ca71114028847d0ea61fac22b4e519c0e115a727c175010d393627d85070cf533262af858882e705cc6644e4b8ede026a724c7650135391e017847d051609b422c4e458fde390e3b3809a9c83010418180a69c7f121402d80889c7b1be42dc4e3b81ca06840c14e39870e38de09d813f003d38d666580b29c6703940c14e3185560d72717c013011138b617c8de89c571f8c2b2877a99c3133c6704e298d421832713c48908b9389629784709c4714842374e219c0e116270fc175011d387640c85889c33035c70c4e1b85f2029a67cc4ad19f1386617c8cec9c2f110406c824e9c2b19742de86170a2a11b2444c7d51111384e0d6887e9c23003c1724e0f8c0e182433d45df8aea177a6fbc6950bee18320b0c16110c5061e2b280e5030d37762178df69b63008c04d4d998956011c28784629aa3159c4274169809e02ca0adc15b02d20e1a6a5c4cb08e1351e068832109a6030a699c04f19b533c625082e499a713340308d769797133403080c490ff03bc08e48738ad615b4303867a861b0c34667487183ca20cc436c003016521ae00c811a90c70b14166838690b7133403080be90af132442b485980b6112c6cc48578ad234ca3e1c0230f8521560498d468ea300bc3a8484f8056352a422c68519a5210e2698ddc8bbf133c2ef4833812e3542418c19f179520b62648cf088af111422b4455888a115222cc44508b111b6223846c830f025c0c34185812e0612235c44708d5060e04b8182816f025405b40b3812a02ca234c44708d1026e049809a813f024c04f40a1812602823f0c4d31b611f563f087d48f331f843cc478d8fc21e323ebc8630fad0de64318378900b218c41847d990c620123a9c7d90ea51e4e3ec87928f071f643c147798fb21de2249c86d0925002643680088f4b21b43d24815905a2052404c82d101120be42788328f63213c3d840eb90e603aa410c87310e11fde439882e8f9f21cc3e747b390fe1eca3a7c85b0e9d1fc642d87f08ef721ac3bd474b90d61d2a3fac86b104119c642c86708faf215433847c990ae19c2317c8450c5d1f1e421862e89271fdc249477b8fea124a203c7d7080d0de63e483788e9b1f1c1bc40eb8ef603aa004c74d00111d4e3a980088e9f1d3c004474b8e960022667c4c1012a333a706c03d08bd35ae2248d6a9acf100c6b347db87361f6a23bc44b08ed11be225846e94130e5c50444e9889a13a222ec44908b911d6225847488e3112c238445b8892116a231c44908c51186224846088bf112422f4e0588923812196c4d3065935ce2248d729977)) (q (ReplayFast.packedGroup 6 0x387a7e6c49b05d13f2e252801e9c230be47084f7388963dca782cf0500d901ce00580729f93005430a84729f8f016c2394779904e1de40594fc585c600640c94fc3828e17141274d6f832a006417142c580aa0b341628d6f0179365621b8d949f83071c70d4fbf85fe3ef60e380a69f770db41404d0185f634027dcc2c304b20a020a4c4b502913ede01e84609ebf0e441b34f5b89a6018430e84729dcf0f0c1734dc78af20f1c6e347c989823d6a316c62d0f9139de0298ccb0fda39dc66d4e1181960c5c70880ab0016003c67880c09c230c5c24a849b1c223b9a1f6c361076a1b4c1f641838aca06740c14e27806e12b47134dc98052120422b4da59b9236947af4f75805e115a76fc55f0fea332c2e48e9903be013476f4f5b8fda332c0298f5b016614547ba4fb5809e1f0c1368d8e9f67096c1e182e89f6301442354e4b8b16392c40f4faf828e0942794c44b090620b274ecd4901350dde1c78f2882b304c4660415182b20ddc0a8406380c63a727d6c4ad08b93c660de8f1885af3eac1c282d69f5701fc1d6817a9f5304fc3b24fa788f632427d2c569099216e2689c481009e12ec3b2876919961d8466d80b300de1574095840105220e646894fa3809e12ec783cf0700d934a669482b69f43136c2794d5b9ab6026a700c44b1c013e7e0cd8f469f3b018426684709f37114c6404f998fee217a6e3cdc703253e3e241845a9f17120426c44638956118a7bcc045024200641434f7189823d6a7acc4bb09b13a1e0f281689c6f010417e80aa9c43265c4cc8453133d372e4f089e908a627e26b2c1d1023d358e34186aa9a8b12bc0e980ae997b383c024846297bf013c782806e90e31694754404b8dd6012a373c0291c421572051c1170145012e0258d7a826704dc099801e8ad71404119455d890200a40364511805e0272286c4bb19b50fae25d8325809e359466d42df8dd61d22025c04b0a8e08ca16dc32506520e1a119c1cb042b1bac2cb413f998e332c26288708097072c0254119805e351203dc13d003d012e03d81190ad615bc251843b0dd60bec17f82510496165c06680b903ee04fc35285110a1a0fa407b804b05be007a09fc6eb0b2e0bfc17d832b1ef20b7c2b5856f0946140428280f70096007a08cc32b094e127c172801504be030465e82330dd60fbc2cb86a51bc9028e352837080f73dc42b78569094601ec051811908220b7c71b82148233028c03d8f710dce15bc2b484a31f1e085409f813b1ef20b6c00f40a380f63dc42b78569094610ec37583ef07d6165c3528411042a04fc09d8dcb1bc901ee2b4856f1ee2358c007807b1bd210ec37583ef04a2165c08c86a501460dc401d80dc80f70bdc17f82ed1ee215a42b7800f1f2e08540a0800b03aa127c21d86eb04a2165c7ac80dd0aba01ec238455d89d615bc2b4855d1f163a1c60e8b831a9a213c23d8bde8dcf1b9c28185969eb33d64021803d01b93e5e20a84111b413e5635d8f310db23e4e41088809f23140c6f24f8f882a3de27c6c4bb016d028e24c8db301460dc41f74f8b807200fc06e4f898066115a76ec6851db93e1e35f86d69f0b1a2c1b286df0eb221ea7c1c7cd10dd3a1e6048ba516da31f47438bd89a9b00bc6a684569f03009c7bfc04f00dd3df62538499015e003c1744f7b808a046a3a8c4450ea133166658cce906733144194f799b1637927bbc00d0016051271ac04f1c6a1d927bac1d50b753dce030882c9ee310ec1254ce583563d3467285889edf3d5423d8f6d8ffa1f9472a440f85d20b942078325070d3dae2af84b709253da629684709ecf1da43b387e70ffa115c26c84eb0b8a165a7b2c4bb02d13d8e029846a8b3b1f0c6ce45978b2e12642ce4ec983323b227b0c02f1e113d7e044808b053605926f8c1d31be13d7618b843706b53d6e02984689c77159471d4f59887609427abc457103a16223e1c023009e34cc0598d8f00da1004095833505221f0a7aac47b1df93d4e1b5811a9caf036472b4f51893612641e181931e9f00641744f4d805606ac04d4f4b80a211a27a4c1a31e8f00bc04d448f82960664072810b0efa332c663848e85c3002c009856f037a12a40c982e1015d3d16044808b026a218a7a1c0ef0786064a7a0c4d31b913cfe34086a88f0b0a6c16846c9825a0e3c0a987850f0e341468b85190cd20d92150c01f05420e1a363c6c70d9212a279ec47b09b13cee25781c90b293ce631a8e089e6f1b041dd4f358d12161c36c4f3380c213340604f318d761bc2797c689072a34fa796c68302a634b43554f2b87ee1082794c10502a53c9e06b80ac9e4b15a426784a89e47000404d4f21860602ba78fc1a91dea3bf23dbc0410f6d3c76332884b1e3720ec40886190cde1462429c0510abe214a3dfc7af0f7d3c5e15b8f170c0905260288e65005211143af87ef0ffa01b423484d902921734112809b10aa1da475487e70d1a1162079c1b301e53c662b785949e2f1fdc3d54f15894e1652789c6ab1a5f34bc20f4f11807e073c0574e91804a3a42787c575036a33f2786cf0b1ab23bf2785c0231e1306a404d4f079df613620b1c17702c60e1a71ec4cf1c793c1671a875c9e0707f4126444188820d7a780ce350ff520063bc88009dff1fec66581689dfb174426c4efb8ec620023a6c00901d61d3277cc6f90b793bde0288e658046) (q (ReplayFast.packedGroup 6 0x12d48428f8a839f19840a590a30ebe1d743f287ed1b9213ac657901d09a6074c647832b0c6a12d473a8fb0824b00a43fe87ff0f4a1f943b08dc909d6429c85482b100e201bc0a3800517d63c440e782ed024942a67ea8bd0a14f1ffc3b0814b00e242961588c52a147410c03882b11899376e2ed8ddaa143378c83d509f833a3aca84ecf551935426e6d78beaa13312d40288fb100de0abc41c5097994e41b460e509580c2148423b5093850e006409150918246006414440fd81fa1d2a41cc5ed10721862847c809107d423617f80aa9a4f349c355508b8a9615142c94f4197063d04844d07b18d9192e32585aea10f073405350858b9a329a0aec03902ba03b408e42cb85960b0c1c35083836e064a840c815198141fe3778740a0fb04d41c34de584b641f209dc0c1093a1284268801f05d602f409d8de4a0fb0bec7dd4da985f636a283dc661195d1d0e2668055090e11cc30f84710a4a00ec0bc808d059632fc6f3832e8b6f16dc3a14d6586da359242cc209065f0cbc5e5418b899a2164195825b179604ec0c550798df21f827f0c5651fc141de2e185350b7d3f860ce85889efb12bc7f04eaf837e178410a41d38bae12bc2b481d30b2905e60bc81651bce3aba7a8c1d90ace16b26dbc2ff078606ec7a88f7d1b6e02ba835c1a720d53dee07781b71ef541ae2788cc89f2f15bc0c84f91812e41aa0cac57503293ae62f08f189b573ae42668fa69b43182c351828083170cac6d08dab03163e5c1074eb988f212045998da517053796208818b041d369602a80c7006e3692376cbf30b2a1bb46f24bf38b323e442cb4bbf8ade3ae218fc31f0186102c1ad483190622efc0d281ab17e52efe4188bbf17853ad613f8eb4a0eb112c245889c8f070344030885b03ee1e0a0fdc0d1063e07ec05e478f9caa1e3c71d4ddf82ce377a103c05d040e148c076815f028930ee61d8bcd83562f32839c1a9199141c625f8f4aa0df358480e506d896e41ae2b3877a86d30b1c1b450698ace07640c2458f8b16163c246845309b1381e240804505060a2415580191ef6048c0a384eb00e2381c6e4506783aa1bbc2d750658ade3d0a831c0190319418626881fd0185417e008801d05010da61b48282832b03bc0ca505d82820e1a82dc74b0eb9058606c8160858b03341624e538052394a805c6912015416634386d685c312bc1704f55896a3d52373c4810dcd3cb61ce8f2c9c3b067470e42118722084265ac68719693ffe38c8ffe891f0094247404b8bca012a7f7c3af0f09397e2228e5e8f170a5c3c54fb980763ee26a7c0c91a9d3f0606b8fc09ec713047b14fb387fe3fba7afc6851ebd3cde17d8fb2846717941194df1895e37c22b8c3ff1e6d14762b8851c9b5f12bc6d74ec3808e3b0a2efc1f50bbd061e0d081869e2312bc7884fe3895e3f8a7d6c0431f59028e1d180a286df19ec1b78288a0af036421b835ea0ab1d2c3ae806e9ac3358422c41b983723a5a7a9c40906613a062af85ac87cf191c2d741ef80b6121c686844b007203bc00f82991d0106b60778173086e06b47a183c305ee129c80a82e907ce0b9c0f78015001e0dac150474f8e9e1dd20b8c1711ea520b6225882c9d0300e40778db902ce06b406c808d02360e8474082d0a0a70c6477350518072059c709504f889603bc7e4801e997317dc65c504d890e34327ddc0451f75412e2228854a09312b43db45c180861702823c14b021141162428e0ca08701442ae50419eda3bf275fc4b508fe3ec21e0c5691d7d05ce0d883c082c305cc0448161011505ce02c805702e6218c047503f85ee0efc18a82e2a07b157c6724db9807236e281dc165011934e602a80cd1a7140e643087d0a06f13242545035831e127c05f5033861234ca6fac04f1be940c6089801ea05f12dc2e384d8a03b12dc80e4dc1889a370276ac1991da936460658d909d37066474d4fd79fae333a816c0611e513ba61848ee8a057111c2af84bd0ef540a62d98702a04f15bc0d98e02a04b131476f5023807a121422e4ec589563b1277fc4bb1dfe3bf2810c7e30fd6332c3b18cdb067201ba78cc4af1e31407e72a8152a03b173426c501b808614047d6477983be13142e4855f0ef140662908552a02f12ec77e4ff789d63dd232dc3ff0d820ee444486f08cab196c250865484233fdc1088edca02b03bc0c64f3986323ce2809c6bf0db140463478364a01f067c0d08b789f0f1a1c7c3500d8b4a0562805c1070b063e82804c2970c8a32ca803c681200b0e6c355500387361aba800c12d02a534263e68d089fff19fc3554ffd85220ada7fdc68b06c53fe634583649fef1a141b14ff58d761bca71ac4bb1c6a36c27f9c82110bd3fc637585989fdf1b0437946698cd2146275bc023009e3adc0374fed87421a8c13d83709cef130473b48a39146007a6a7c1f1035e353c0548013092a02fa6a0c0391a813fae34a8d528ef31de42d64fe9875a0e1a7a0c32b1e813f9e01d836905960a027f2c2ff1a893f8e0e98db29fc306f40574e89805a3a227efc2ed1b513f76376867a9fb70e1c19183bf05c53d0e0db8f429fb3149430f83869faf0c246de4e87898a3a1a6dfc44b1b7d3f560e984af007e3f4e17f80ae99a3069c6684fd1899a018442d847103aa14542d64fcf870a0b3a6cbc03b1b2d388e2648e229f4b14847d24e1f81b2) (ReplayFast.packedGroup 6 0xbc04c80db038610dc5db817f08b21f8c3f587e719961d8c3ff8b33009e3a4c25d8f590166051c2e28b2682ff00bc22280931666314c25d826704da3adc0d6817f18393ba67bf8ee91a65092e0278f7f09763ba466d415b8fce1ffc7ac85c50976070c21b87eb0ec61f8c665802f02b60d5c7a182ab1efe2cb40d18b1482b70c241898315016e07540ad824aa12f12ec6e88b1ca0b71d74145417f809e2f7c037817f20b5376e0ef8ee29967185c6ed48139ec63dc47718ccf052e32cc409900ca10307547714ce78c6a339a7b0d0171ab335647b0503588b2115c3009034a0c3333c3228f62a06b13ac022830106da07448484fd9825a3aa27dac09d0ece1ff43b28ccb097634940b482211eb13d0e7a184a71dcd3e5e18b8bca9ef710e41ab4f7789761ff43fd87ff0ece332c3b08db102d208647494f5d8fda3d2a6bec0d11af93c1617b82e49df303447ae436986020da2694c39b1a5135f621b8d7c9d67034418b906086ab034421b831706a907d60fa8a849d3b0bdc6f44e7b802a003c044447580b611d273ac5e31cd305d406c8d949c5738ac72a4e5d809e3c120d6cf43094606b2700c7e50ff61ffc22c8ccb0ec23ed26e8c75f0ee61f0a139c5e304e5368e840883e9a4b36744238e929a1b13ac709435f886e0d7a37dc4cb0e921d1435a86fb19a7018c2388fd908e520b6031882c86bf0c041af4b2783aa092a4c5c44b1c021964792856d1ba11e9e2818d248edb0db47bd4743833e026a370c7670136066c8328bf8842b074410a41b383663e5a2c5c5e30a0a165a291c47d051503f607e806c89ab12f47c8412583363a7409241798bb63be2092c19b1d6503362918f76800b31b400284811666001426a84d708f2049404984450f4e13347608ca702f240d40668da303e2314c74487650fea3f44248909682f31e9c00284791d82329c26a84d70cc60494228817920f5062e34d861282f3133402a84710a3e14542398ec101323d6c658861f18861db40c587650ed61fd44128f51183a1d0c0bc86e10bc214a464f81a920e6157c2c58de10b561b4c01c8d0d01de1bbc1688121073e1d02370c55b09d641cc64f85030cf61bd4370873e83170264744818a8fc311ec2408b268f4f3e9c002418b8316314a3b6c51f0a4a133403085370d6a1ac423986330c3e210c1c343b38ffa1ffc72e83b2800b001463642738396165a002c1250fc2262c6698e690cc641ec0178cb11666314c73a90a51d120bbc653876d0ed21d9c6a687a70ec21ff42758d8f00e240bc0028147193e09cc1b081051cf62faa734ce69166539ee0e2811e99a7262c0928cd31cf641ea83ccbeb1fbf067c60e4e978c720b9273dcfdf214239d4653802f013a35343b384eb0ffa40bc1198c9e9ceb179c73a4cd399a641ea731c1f1203d334e09287e116663f7c31d8261005e02746a687650ed21fb43b087e708b21a3484c8c90931704943f0809901c6262c73d8cd30cc2315464a8e63166d334e6698e6998a6398c6484cd38cc62ca458d8b1d167212d41778d5f0b9a41e4598498b931641ea64bc39f070d262e3f081250132038c66981250132038c196863b04c200bc228848b192e262c67a89bb192212d419f8b331cd2027264bc63b04c22ccc6218c91192e089425a8e691b611f863f08c6c9cf73ccc195907a8fc31f8473d907a8fc30494017909f1d821f846178c691d2e3bd677a901c8fc341ec84f8ec1024a02643318ca7096e062c3f0509fa13e31b274bc197033606940d48c0317aa3a5c632509fa13e41ea850c6631961427e0928c91096a36a433187e18fc232c46218c530df20bbc84ecca70b9a357a7dec0411f79426e1b5811ea06b00ec69c4d4fa06a353a847c4d103fa031280fcf37078606c42538190824b04945c1901f18d9207672a881d20cd421628a81d51d01407e80f907aa06b002c00680c903e206bc81a50678aca13c40d085889f7b0c1c7de501f819235dc0058fbe9fb7205c3c6901e9ceb07f473a4f7982d63d060e1836d023d081e0288029040e01ba316cfa1211e35b2103cf4b08d6410c09682068c5718ac3164e758df214842de43e987de0b741f44853888a1fb4429877a9ccf205428c44fd80da01bc0a382ab1ef1073e27e81ce9b5714146b241259e8236ac0928b829a0f35b4149814f1a0d376e1848654824b04946364dbf9df63e2a6cdc5930a5a1cfa64bc4b507663e2a42cc61f08ed0ece02884b500521ff43fd87ff0fca1fb43b08dc908b23ec4733806e839f03c428e412598862ccc8508125039d081e66088131ad9073e0e7901d194e073c64b8c530562366c3f5876300e2051c0a58061099a148416984770cc641ec6588beb10b2187c1038387086a0dac35a83b29b37325c33084511b9213ac26680610a42327c6578de108ee2164103861f0cc60e1c6ed8cb0992f407464b909d191d325e33186611b363d5464a9079192d366e65190791949073e01487fd0ffe1d8462982b100e201bc001814b028e1f946e481cf09d61e446538d9b17ca36dc84f8bc6839f052c0a38dc909d6073a6cdc03f05fe0734057811f023a366c1b5801901da3f6a0e7cbeb007e081c17f81ce8f4b134c19587e120ce03120e7c1cd015e047c08e849b06d6006419182e4824b42845998125039e12bc80e8661099a329c6df8cae839f073c80e909b191e)))) (q (q (ReplayFast.packedGroup 6 0x2e0c23f84bf1e1a327c0238d730a1e12ac3708197033630742b78db510fd1b86011847f00a236c432f87650ed21d9c65887ed0ec21ff42f0907100da407428a8147194e155426885690e560f02162c2c5190119360a3887e89fb127c2cd43d180460db40228051051601b4155814710d63eea162ce110c7e13f4014847d058a0ed43a981490dc2313a162c4fd005211f402884bf058a2de477e87fd0ff61ffc3f287ed0ec2372422c8ebf00de13ac18b82f71e862d8c5aa826d04de025c42986290c9a0b9c42a83d115450b1625f844703a20c5c832850516aa2154314849b0c6e1bb42e285d71f160b145c0485585ee3c141738019001e09741df8123023a0dac75044fd88fa12fc27e8f0d1705192e0ec864a908f00fc5fb42158bc2085227ec30109fa211c5bb44fd88fa01440a487e509f9211e180805103a221543008c490dcd13f61b6802908b2115c085860109d6065c27e88471e8d31260a38daa97b300a423e809d0ece0522413c4eb1f5918fe708863e858f03d416347938ffa1ffc3b387e50ec236c46e48103208518fe5c180cf188618fc59942df88720b7a3a9c3b5012611ec01a844700a23bdc0a487670fca02747238dc908b21d743b0860304ce1fb43ff874b20e24074097c12f1d5118fe23f8ef717d514761e0851d0dc90d5623f8ef683ef03bc84141bf8ade06fc3a940cf83ee0b24067813b85ea0d52067c1f700760154067831704b604ea100c03d091234e20fdc4791fa107de708820103f607da261c56703b2066c04984c3024a026c00387650fea41b431f85ae83ef080402a80cf03ee12246a041f783ee2db41008055019e0c5c05e8039027609743c98cd909a207dc6a0847918fa30cc6248c09005a066c77a4793819e3af2162c4d50ff508061008055019e336418b84a1058a381c72744ff807a12240b042019c220802101c793104d080610082ed03ee01540678317018202f42508d59190108065c18201062e015406780bd03aa0304268803d091237ec7a2820309fd0d7601e848919e108060fb8b6d062e015406780bd03aa030426881f717b230cc63e81a51ae217346a8876b18121e8410182010452218c1ae4d59891200f47a2841105cd33c60b2808892032404137890897ef0c1484341f79c2207da436c47b192507de0fb8b82859b06a45fb41f7859a07dc0fdc0cf1bbe0c5c16241f780aa0b340fd80cf02ea21b4176831719e202f400781f71cad21b643682cd1cfa01540678317017a07540f884fe90db39d4166484f82ea179c70b44b3833606945e343b59ab23d52166c84f00aa033c66c83170942134405e84b305da33c4173800f04ba0ed443682cd1886329c6f3901d183a1ff40cd879120d121b617682e70822021c09a886c8967336426884b3109e42746214cf199b20c5c6784e07801e3c12436cee7041d213e06783171e663e9a372c6e51fb913fe6538beb183a327c2af884e81e313fc078811c82170db4085485586da381a085c045021518ae02d904c89d3013c74843e39dde064a192c3e302410b1e27c84e883070b1c160838682b7075c43681828217116422b860109d6424207fce550fd220943c084f10f1e039483381d51f86042a07dc15b176e2fac1998e5f193e03ec59980ff0ee61fbc3fe8f590b8a0c947348c42864b3d6422281a5203a046442a8ca71c860a3e7608c9081ff397c64f87671ae239d462140fb97d6397c64f84bb005e0a3c315832505da3e2c83c80fb0b8a15bc07f4e01896a3cf2147c02f013a1da43f384591a9a1114689868d013a1da43b0876501260a3a192c02f088a0c926e8cccb206518ae0178e010ff90ece25a8f8b096a00bc04987fd0ff61ffc3b387e50ec2391c1d9845908ae214c34684ed0c551d4e1e18fc4851f34940278f7f073203f4132828e864b046442a809b0ed21d843b2868d0126013c75b8e9301fa09b482b40ff81fe115a07dc04f005e111404987eb0fca1d8c6e88e931efe098c07d875281ff013c0cb802f088a024c275810301fe1654749832509361d7c184800904a60b9282bc14d051d1cae39585b884a310dc12850198bba4062103c4b51d7e081c31e88529ec3129c2cd415b82b63d8401c8bb702de00bc04e85f10ece32443fe805b090e3b040448ca701b23d9e80e8c428be300bc04e87690fce11643b387fd0eca1fb46658d4d1c863d62147c28f0be23c5a7b0c15b01f22edc5998d139b3a00bc7da8d12900713cc40181529dcb131472e4bf78336304a0bfcc3d03462fda0adcbb702b600bc25d8f61193e07448328c1d0336026c3b38f670ffa1bac7ac85d31961056e5db817f02b5390e830881282ff00e4176802f1886070c06c8167086e415c12885c51eb21ff43f2845709d6057408e8863003240fa0adc09902b6085c06d8bb7097600bc599817f1dca09847218dd09dcb12ec0178f77164e3e2a0bfc02f088a05fc772809b10aa1d9c27587fd202e3d6459685c50ba6085459c4ee5833606a458a9065165905fe25d82ed005e3ddc7ac817f08b22c9c04d8eb70ece09b484b4b27843a089472e417f8fc61fac66587631dd1056e176802f02b609841b6817f173e2c6425d8dd10ece1f9404d8459032e1804703417f86da070c13082ed005e2ccc5db8e07097618047728dd082b72c9c176802f18862edc21b817f08b20464681815a964f) (q (ReplayFast.packedGroup 6 0x125424c85be935f423c4fb89b70b4626ba4fbc5a50b4e27da84bc2310816083a848c409054a325a63bc23120d92e96189825d1f960baa42cc065099621625c3cc851d7a2e1a5bfc71921052dce41d861896bb2e945ae8ebd186631f48208c7696bb2d745bf904116e52e960678b3f1d7a2e92142c49b05cd096612c82849a530a446944f6189363d820acc5a902b1423e50089f10b5226c2843c2f51b75420e52e871114c141963f0906508fe31da83fc4490c1541b6205906ca0f3103464b42b58736349c15a507388961892838c409054e325a836c3e3041541a66b5817a87c70f8c0c642a985460aa2833c5870b0a2572154c2a9053941963f08b229a4b008c69250318b0232824f4c5870b0a27a2644cb7719122dac63c431b80be0c6c05e4fe99fb626742c089989fb726944f6858313fd2036098839b10193f3e5178a350b0228aa29cc53908e6149a14ec11520610a6614e82989f3f0eb47d5807f1f9d209e23c882699e703246794f2183ca39ba40fc1a31f3d1e8e2af85c7085d0f9e31a8f20816f077c2af84bb0ba21dcc41183e7016d089e83581a7103e1e8c1134f07834e3b42551c47f15451de626287789dcb077c7724ddd8c7a3ec26e7c4b5005211f40288e011e0e1ff43fd87ff0fca1fb43b084571e9601bc276812d07323f6c28c432d9e1606a46e740c7806e031c055413789a601541968089011630ec09b8fe89bab12ec3f187e719961fb43ff8ee31ee2169426c44558b02115218cc3191ba90a6614c801e99cb1a04355442f89e23392127c29b066107e6024825b1c120bd474b849b0c6e383c65e867b0d4a0a2207fc1a101fd033670f80cd03fe07e443140cd9c3e05d406c824f1bba10bc04480cd10c53c5624d8f149da73b4c42f4a7598a6318c1588b2a94db29b43238a74a0af16cc10750558d821bc2442c84d1109414e1378c52a09f0e041bd82cea09b07945ef415b8976056c80b4f9f805e395c71fd04b02321d9c71f8f9ea08b3b8c4008e009f3f1ff47004e45804639147b1413f833604fc3b28f9ea083014c74c4e3b83562a8a0fac5dd0aea07d2101ce3b04063a0281ec0511e0d40de3e49033894e39da71fc7650fda332c7214d3b811e022c02c81649973138c27081928fbf1c8420f87df1f0d1b6e35f86d71f060eea333c6db0cce1b7a213c40b046e084a211c42706e6108a342c6851a763b7223ac05b090a00f471f808b0a5e32e423a4e99a03a200474c4fff888e014423f90549ebb0be47884f3380c23ccc84780e299bb009c1588cdc8f3700f4242805b011907660ec879a887f179c21f4ea9872a3aa2162c2170589135622384d485c3005c17045d98bb23d721b3c69106cd15de1ff8e78858f15dc1634f778c6a3dda791c39b1ffd02d626080b49c2b133c70a4ed7804a3b5a0a4c3b502913b662538ed89dbf1d9c74447799dbe1de43b28f229fbb13ac0004f8b83e2034442d4f5d8ad23cea409cccb0fda204a780c0ef036a15d40ea818e9dab121c6a04e6f8976013c7808f8a9cd7035c0e0803f1c351d0e02986f9099e196432983090c2e39ba2b3c47f097a159c3a18d030eca16947ae479b9daa17340cc814b0f3510fe21f8e6a9fa31fd47e845f188f617c2712d0451f6e1254712415b8ffa056c3fd4bd989ce2f627e2c0cb00093e061588f809f8707047204f07896a11fc7834fb588fa39da7c8c4fb08b93dde17b90529edf00f4244808881ff00cc07f4e2f801a38ba6ebc2fb1bad3da61ee83cd05d13d5e0068013011538ce00a800f011536d61778c4e8eef069c3bb4001a0e606a4768881f00021dbc7844d4985fe17021e3c579078d340e0158e331a921d0a048c0c901211e760d2879d1ae120660ef85c70abe162440c881f19961e8c05b833b0451162e68181c51b6a0f6c2c54e1d81ca38727a8ce11000903f601280fc9def00f4706845d0d423bda7a2c5f71c993cf600280dc9e43133c32b47918aea112c81b415b8f22332c0ad4f058ee61fbc8304ef78c6e183277ac47920353bbe43d86d69dd306ec6d945ff854617fc3124ee783ae3b8a75ec0cf01f51c7638e82109d53087c79542bb86c61efc15d4367871e04141b34137826a04dc05f4ea18a863da2746c44909563c9261dc0c1082a02fa5a4cb4918762d725a4cb4916ee06945f14b49834e06a45a44e798d820ee2734c1c11d191e0e26687829caf068c04d40e9804611fc07482ed1f69139e23f84b51e1904f6273813d01ed381e0208f209bbf17847f84dc380c213342394db5838a05ac73c4cf3895a33ca6d5c4bb1a65356e2678dc29ab3033c0024d518b8e40f269cc47b0231344e2e88033208213c42468f5699e312046894cd9896a3dba624c47f1d212fde2848fac96d711ec07d40e9813212ec033802308fe036c7bb80e909b22c9c6d844c3860a1702092c4af19c503a601184bb0eca1da466587611dd1039e3b387e50ec6391a003c56703b2173425b8023098604940cd800701d2039c6d887650ed61d9c66387f51f221e843fe90691ea216bc3618229203a0fcc38b86f108fe220c408851a954700ac6ad487f8d16404a435c37307710f1e07783c721052156266848300c2011c82745fd8bfa188a429c6a30cf51d4e0d38b6a8e570c5c0dfc2f7037d1b8683f85aa858f147c163463f98860b1616280cf16650b16708863f058a) (ReplayFast.packedGroup 6 0xb8e4f48b78822308ac04f807d00be0f5c1ec83c907b6106c1d1814706c205ec8348ba502220b5601b80a684570e8c11f817b00f23eac1b883a3047e05ec03a807920d2027c02f83d907920f6c20d814706c20b54088cb5f16f22dbc5a584f10066069c5288111149e1dfc2e2879f04550a8e8388c9705460b8a16ac3d707b202bc24d849707920b9c174801905a90dc634c8d8306e126be7f99012859b0ffc37942a5a0263cd435d8ab2813f01f402f83d707b20f6c20d83a3028e0a9411f89af059a41a404c8b49013d116e22d8bd7034a30c222dc1a903562f2204fca29146228d4515809f08a61dac6198c790f42160411542cd935e0a9403e805f07ae0f641e481150226118411f82cd08b605fa166ca2914623e6c515417f859a05fa4f1c07f13a70d4c16949c981c6356406f49af935e0454089836d16da31b41778c52935f29d4152823f0746051c1b0906917d600ac6f08e8a88df00ac745445ba02a07dc63b84a701760b9a152c07d00be0f5c1ec83c908360e8c0a389c90b8a090c22d89d302f60454089836d08c226bc237901508160a941c349af9c4226bc0168c4a93a70f6422d89c9048601f47db816f13a6388464049d383522f324d7ce2101361dac6e68c3488df06a40bf40bd8816102405e445b9392090c1ec845b133e017c1ec83c9187a2cfc0cd81a50816304c80a8be488b70f241eb807d135e017c22d89e3181227aa22dc3db07920f5c03e805f08b61a044e98f3e88b701f44e4824307b60f241eb89e500be0f6422d8e2108de114c59f870b081a27ba4f2c3d907b627944cb870b167e10344f349d390be20844e98c0913ca31d44e849d393a627b463ac6bf0db93026229845a939326bc1eb83d907920f6c6048a03139a272c4e789c393921c6c63a89c298130f641ed89e91811293e52a8a4514a6293c7c38c759fe63cfa198cdd71b76360c31a840905360c8c1984c0980fa017c1eb83c91812116e63d846108b631860078fcc981326bc03e805f07b20f6c6e58e2108de0634118840b167d21ae33f86bf202621d443788610f9a21ac6b14b3f80be0f5c1e48c3d192e06945f28ac7822a2b1a0c6c3d707b20f2459f8191031a129c7a74b3f81320f641e48c13138a066c853836d187a1c6c59f8437177f10ec63a4b198d7e355c7c19012935f0e8c5df89af02f6271e21d8d1e938b2f948078c12935f0f6c1ec807d0a9a2c644f4853b00be0f5c08a8461135e27144e589c708a631ea4d7c36d0226045404c805f07ae0f2459f82a520f2325c20584290b7a26bc6304b19977e0f5c1e483a3047e05ec08a811316322efc11f809901c52efe34c807d074605bc1b8803b174a01fc6c14ba587461a640b7837107ae01cc68f842d059527de1ff86431f2901f61ec83db0a962efc4f489f7086e01f41eb83d9177e029c02f8ba51ad6121c0678c8896db0f5c5b64bbf93ee10dc03e8081174b0f5c21b83a302f6044c5b6c3c9163310a455cc2a5192d27de1eb83d907920e8c55c823f010201f40bd8ac71632110c20489f7211d2c662168c96958f044c1524ac590ea21843544ab987b60f642a589e914eb017c64f49b994ea26e2553caa720e22b1a03ec3a3022a01f40bd4a99800a3162152cb1904ba0a941714a039f9e2a645018ac49533161c2c28ab8936f2a644db85850b02285a54cca951532160c5104b3f9b6a2de258cc25d1f960ba24dbc9b71435280e2c18abc9387273c4e189cd0cfe404a27ec4a3003d11be4f68a0308a6279218dc2e705ab1024150405f87ae3e4c2a083db07b23d841e48f4f00bd030e2058427019e110a02fc3d71f26090c2a083db07b23d841e483a30bc2017c061844280bf0e8c7c983db07b2150402f854b1ec20f5c1e48429192e37bc43182d500f22e9216ace3305d1030e20482e680bf0f6c1ec8f930486150427e85c507ae0f241d1814702f6152c08a811306da36645df8f110a6a17842eb909705aa017c07184430812030c237405f87b60f641eb8f930486150427e83a30a9605ec6cc83c9177e3c442eb9097022a044c1b685350bc20b54214805f0b8a051c64b831b08df314c8508b19160e2db459f802708dd2c660168c0903362e7c6198b191e4230fa604cb1318122e64237c4811f45017e06d834f018a017c64b42d59fd210a465f846f05aa419414c835311393fa682784429f270f641ed859701460f641ed83c90586166473fc49b1bad0b0e2538dd684b30b0c12c4be7807601dc73f46f39f261bca500ca0113620ff44eb4a01936227fc4fe89d71402060433f870b0db52df609e80f709c61542039c03b00e6022a5a6d0af214d089e2e482268703017c1c049e993d23fa20cfc19f034606845a6419f96fa067c5f350afa15242ac0c090ad933a1c6c4d250ab93b61c6c4eb50a993621c6c4da50a7934627640c089b2a147267438d89a2934f26944ca89a707fe1b6a850c98f133e09b44c8438187020a840604e8b83563d347458110a13f064409e509d892e0a626abc3fd1aad426643a88610d55169e2d384051fe92346468801ea11f020411f80e29fb7266434189a2817b015405e4a4f949e1c6c5294885910a1992694c6830d12297252bc3351a51283e1cd8d62901b29745078a2114ae203452a4a8f82de0b3a27ec49509f927de14280ae93d3065c4f48fda936f2a3c2c38a988b7f))) (q (ReplayFast.packedGroup 6 0x17c2a087090e6a06641918a5d14aa2984694833110ba1aa2198c6c107fe1f3443e80f70de22904321907114b50c8e35f86d71a5219fc52942a387b60f241ec83d700be15043848735033221d4437887710c21f3442682a305c60cc435f8f2301ee28fc838832286631c242a0805f07b20f6c52e8a0f14a90c8e19f8f2314b2297c321866485c728cc7918a34854721bc43e83a307b60f241ec805f0a821c24216873503320a8c5108a61197e0ffc36086f10c86296a151c86f0f9a0f6c1e483d900be1504384873503320b8c437887d07460f6c1e483d900be1504384842d0e6a066465f82a314b2297c1ff86431e610a8e43a88610cfe1aa20ccca491496291452386bb1a522b1436b40ad8e12017c1ec83c907b60a9405681991492291c50a82591e45066621683d707920a8c0cc42e38aee288a0ccc0ad054a1cd4384854100be0f641ed8199143e287450b8a2314421a0c4fb4199815a1cd4384854100be0f641ed81991a52294c1718a5483330664802885d10be21f4410901314b6298432183ff20a9066652c8a5d13ee297a07bc3fb077102b607b80ad087217840cc431b867e0e6c507885d10ca20dc3d987af06362b448388ae50526190c30d82bd08fe152c56e431b867e191c148840306210c361ed83ff0d82355c2b88fb30de205f42cf909714da41c43218a72850b1b043e6887d1aae15c47d9828514e10b8e384839b059b19fc84c901281ef0a9439a87090a82017c1e483db01ee2a4c54b8a87152a0ffc33f8f950c86191c548907115010a96216802107ae0f247f6811502262ae207bc05f07920f6c07b42a18ae23ecc142c17d0b3e425a07bc7350e12176c14280f702fa060484b8a6510d6299a142ca8b15121a2435482599fe6199a07bc0f7153e2a8434186bf158a3cd207bc5710d821f443ea886110f63cd454e86830d5102b638482430a82017c01083d707b20f241ed80ad1fda178407b8b4904b109d634482a484b328cc5158a35144e284434189af200903de1d18243015a176c2a583d700423fb4382827f02f61a8c1ec83c90b82029c057885100ea125c24c84271d6a064407b86790c1502b601083d707b20db405685c10c1d02b62f0836d0226045421c83d7074602b44f1816f059e224c14c40ad86da10e412183d702de038c4dc409f8b82184a02fc09f07ae008402f811706da04542a783c9050a1a8c1e4845d1b16184a04fc0210d46017c089836d00f204541d1807d8812424415040798892113c309405f80420f5c1ec83c907461c1413f805f1cfe02ba02fc3a3138e00843828fed0a9e151c2a6853b02f6017c03a809f031a0f641ed859707ae0f240568d1f0e1201e413a807d04b109d65158a2f146a28b45138a370d76330c2d182cc84b3066450d8a23142a288450c83ff0d7e199c2d186f283330cfc631407d9fda280c0cc89b680f301cc03c807c83330cfc636418d881a1ccc22141118b2e2d22056c02107461c142a789c702f6017c4e4809f8872347a03ec45b16b21d4c5a2407984fe112422e8eab1d6a347c24d80f50e661b447074073906204445a98b4703322d6a02fc27f1fda0f5c1e4808b212236ea010c07d0a8e01f408b80a307ae0e8c0108437085205ec04f8c96804301f40518261022e13ac1eb83d907920f6c1d1814700f207dc010805f02f615042978217046210ec039407782621694056407386c201cc03b89ff13b626d44fa810d8b4a06041fe8131015b07b43cb879510221f3c28c866d1aad01de2c289f9136227c44eb89fd0d0206041fe81310d7e28041dd90790fa20a3440283790c0a0e6c2f689bf053e27ea039c9a51346267438d8bf108de2e2202fc02107b20f5c03e80a300f207dc08b86a500be0f241ed83a3013e41e40ba85410a8a01cc03b84e301ee144c0be8e0d0932064420584430e122d244cf89a30d02269a03bc07704ea00ec5f388a3111a1614455409f80760962010c3d700fa028c1e483a30662027c01083d907ae01f4051807903ee045c352805f07920f6c1d1803b009205ec2898541046210ec65c80ad07b20f6c4d18a07031a27f2056c9c5215a329204fc079013d008605683d907ae01f4051807903ee017c5b2805f00fa1a9405184eb07ae0f641e483a3028e0d846dd8dd7081241c4848832305b6128431b8639192e2cf45bd867b053632e426f8d8316a611dc01080e516e204341868ccb0ef907de02080a6815b01f408b805f17c9027e1eb89cd13960f6c4e7807d079215044e1407980fa045c05183a3047e3eac0bd80791b0501f61e480ad07ae0f6408a809f015e12640fb82e3047e01f4230836d028e0c6c0b780ac86e3126424a840b081a170a18dc31b01c23f14640431b8196310c6298c81176e3074599803503ae0b9a04fc09f17050b8e171807d015a04542308113013e0f5c1ec83c90746029c1b8831b16de38840ce8b5486e30dc4056811507ae0f64053809f16bd0dc61ec82e307b6090c4f4431ba02a07dc63b8de7093e128c1c042e380fa02b408a846106da044c04f805f07ae0f641e483a316f202bc24c81f718f602bc24d8497014e08fc0a38fc5189e30f46098bb1006a075c17382e316590b9e25d84811cb90b8e03a831a845710a4638411182222d3c5a14111834e06745a040ad8456027c02f811104860f5c1ec83c907b60b8c0538c610159) (q (ReplayFast.packedGroup 6 0x30b42e38c2a813f0e8c05e842d1bdd01d601086a307ae0f641d182d5006e02bc03a849702221c1407b809e82230f5c1ec8037015e126c1e48dd6817b066406183d707920a141d180bd07b20f5c06181f702260db4010827f059e02b41e483db053a0f8c7ab854502210a7603985970a8a34ea089c3a30186008413f82cf07ae0f24089854503320a742148d3a853b110c142c4091b7506661d18199018509d627e8eb504d7113422484970b32144a115c8d51d6906661e483d704d5044e1d180c306da008413f80ad00be0f5c1ec83c902260b540578eed010201d424b84990886154475a840b213d044e1d180c307ae0f2413583a30186008413f82cf015a017c1ec81130812110c69d847909122e1c4d187251339044e0618261059e019c056805f07ae0f641ed8112817b033c05e84428227264c4c789a51fb6268c4ce8991066a0a4438d82b481870e8c010816f0e0902b601080c31fda05bc01080c31fda044c08a854b04f61504056909d08ba183a056c3a30186008413d8243015a3fa42148c96818708ac1d183c9004201f438282c307460f641eb8243015a01f429a80210e0a09fc0bd8199018601cc1e4854b03263d5c135c2a31b7508ae1e483d9074601f401087050a820f6c7b08dd681ef17ec14e407d82260e8c01086a306da045403c807d06da008435183c901ed066616a80d51a8a02bc22183710bd103de6c5860c818703dc06183d900be0e8c12180ad0546268a061c05f07b215041e483db04d6030c5108a150e322b1419140c387b60f6402f854104d60e8c05680f70792066452480c316fe2984802833110b9030e1218409088614d4061831d0b3e20320ccc3db07b2017c1218541074602b42048443079206641899078833309ac5bf90050332217c410832281ef0f6407b8a1307b60f6452083c914721afc02f8a3f0cfe090c05683a3050a21743e6822b0666110c1f883b88457090c2a083d91476017c51f83db148219fc142885f1a6e21943d7885d07360f2451c86bf015a008435183a3045634ac15b806704c205ec29a80f9147a136c3ad84f50bd6100a115c3db07b22904146907914861c2c1158c9681ef09d4056854100be0f641e483db074603da135cd290cfe295207bc24301ee110c206826a854340e4685426b866e31c45bf90830e1a297a07bc333085209ac52e8a4914aa2884694829101ee217414240f787f61f343d980f70aee0c4435c82a114c109ae1528a5311b623645238a1f1a521afc1fd8d0b05221f4c3ea82d90f6221ec18882f105e61b74324864104d615fc3bd8e48854b1c641528a151a163e0c19142a59e4619fc42e886510be1f3442688211a161c640cc86d70cca1ae4150c63b0e0109d6056824300be0f5c1ec83c907b60e8c13a8a33146a289c508839b13220a8c51282e305422172151c409069e110a150c87d1ace0fec1488a370f8a14d40618a2d0262283214cc7d110c20a161cd86ac84eb02b42a0805f07ae0f2414c828504ea29e455d8aab1e4619fc38c89ae84eb0e8c1e483d700be090c2a080ad05320a14010868904ea103483c853508860a3419980c305421c641518f230736219442f87af1a6e208415b901304c22ab438280f91f410a8e53b8b1914c50a8613a9079051a1a2402f802107ae0f241d18a7b155e2b0435f84db14d6355c3e887ad0fb21f5c2f582a10e0a05ec130806705710a8635180f906da100c27b40c3881a090c2d980c30e06425c1e3817a84eb1a2402f83d7079209d45578acd0e1a0ffc7ca86470c862a9a13ac71904ea21d443788610f9a21f47918a7f14ee1aec1508d5714c50a662a0805f07ae0f241ed8a7d15962af4558839b0d060a645678711061a2174355429987b6090c2a083d7157a017c56586830736243405683a3081a41e429a8443051a2b0c1998d2b0d5a019c42e817b0a9620dc08a811305522ad403e8ac90f162aa2142c57b0486161c53c8abb15563c8c38c86bf10ba1f3443e8d5714d20a8455f85b30bd102b615280ad05460a142c38735085a10e438482430a82017c1eb83c9192e0a3418d80670702109c22d8299150e2b84237cf23073634c214cc46f0cfe2bfc14c857115f21f3c83888811ace2b52237c6bf0dae1b6c43a83ff10c22bfc7918a9688b706746174427867e0cdc54b8a87150241c432d864315210e0653c8abf15763c8c35d867f1da50c6e2168c9707ae1cd421c82a5015a0a8c14285870486150401086a3074605ec08a811306da01e403e82a90caa0c6c53c8aa5157e0ce43238c6e8637161c636833f066e2a02167c02102de3fb214cc3ff0c8615c44448f30850b1cd421687090a820f241ed83a305322b8c5808285152a32fc57d86430cb50a161ed85410e120a8c14c83c915c61cd4580828510ba017c8018afc85331cd4384805f07ae0f241ed82cf15622b9c574829906362a2a14cc3db07920b3c498843900420e8c13d8fed022a044c14c8a8e859f1cd4216824300be0f6c1678b050d060e0464b440388a218421c0c05f07b62c141eb8acf00420e8c14683811fda05ec5508067067e34aa1c0c3d707922b1a167c2a30e6a10b421c8709061a217432d805f07b6191c32182cf141e2b648388b02859f00841ed83a307022b5c54d827b05360b3c03f8a04870341c465f8a82861b1f3443e830c85470a8c1ed83c907b2) (ReplayFast.packedGroup 6 0x2b6c0bd8a6f0d262bdc358854d15e2160429d8aef0cfa06444388107149a403440787cf022e09cc569422d87ba2ada0bdc6b10d661a54579869915b61a5c576869315ee19f40bd822d15d6102c118844305060e3422d4283996a08bc55b83dd149908b634b8aed02f604d43498af70d322b6c34a8af30cfa0e2c7fd9011045e09bc07c8a4d151a08b47d589e682f704d429d8aef0d262bdc358854d15e21604359869515e61a6456d867d0f721f043ac87cd101221ec8058fa1149a03e4116817b00ce0bc40b2828d05062b4c08b836f15d62a341c583c685e31ac434c8adb0d262bdc205841115d62b7c1d8887e85071ac43498af704e62bac1d8866684e70f34263405f822e2b4c34c8adb0d2a2bcc57b8689141604141c783650f721f043ac8d050eae202402f81110a662bc42c0871f01bd0446505868909d625544ab8aef0aa6136c0968cc10a363e842e282f1097a157c73985ae80bf341434c8adb071e19d41dc811115ea2bc42998aef1a7a017c232828d0c49067e68f8adb032207541fb821f033e2bb434b853f0a5a354c5788aef0b7a2a342d2827315ee1c8c6554273871e1b240808a4d07ca2adc134833d083a1f743de88110cd20d8a0cfcd1f15b60e3c348819f06ed06460958131141614ec57741179a3e2b6c20483ab0332344434b869515da0644546834b0536110c1c382d102c6085c0938261022e282a0c8caf315da2bdc2048adb055609bc6298283068e110c1ee819104e629342c3810717c50ec61d8854d1a222bc43918af689bf342442e421b8b0e086a263cd0b15bd130e21c87090e7a1ce45788af70d16130c55b84df098e2b4c52683cd15be1afc36b88750f7a0d8c13082691fde2a32261c68b07ba0f2c5268adf0b0a404c43a87bd1ff208bc08084c289bf1a2c2638a4d079a2b7c68586bf0faa3bba263c5851f0a040408384c39416151c57644a187ea107a247c26904210b8e1d482e3088511de14982bc88b72a341a989e6866b0cd47fe442980c611da213c697033110165e18fdf16a5100e75680c487ff0e3c7fc43fb8b0e2f0a1f8c107020622ca1f1c8c9119609bc46b43c78d1e09bc15d43c58ce606621dcc29700bd0ede11f8cd6854f194c153865887471be471e85370e8d0e062ff8625089e007a1b8c7711efd0dbe14d814286cf366467f8e0510e50d662b686c70b350cc62f28ff0864b121c30e8fc686472fcc37684f90dc90c7e18482fb1b4d08be083836483130dec1bf822f0312083a18ec32502390c6e0e68db286270e4434242758562009c13a4311896a11fc77e430d8376130a179c1390a71084e205821285e31a1c35e85ef0ce102ce25d80b31002405a125c7eb0ec61f8c665824a85c71c2410842d981ae3f0a066c5dd01990b5626787e320660ad2167c47f1cc10b3602784bb005212048104207890240bc3f6820685871afc6ab42b98092383c1b742b588f61f8c3f387c90ffe171470042a99bca03b416542a58c720f146eb429d9876083a14cc0650c3e11ca142c48909a2369213fc2fd018d09e633088391d7d09d60278f7f0ee2131a0c1c3990f690176060805d06b20c7c0c1422b8202054c6968edc8437041c06f41b384363caa0cfcd1b1a7d06661d586b683230db4022909282b3105471c4143882a41f208bc3671a360dda08ac5730b71044e2d4840502b23fd440a888680f7050c03d4111825608841bb410d825a055207ac12d09b6041428d8d1d02a9037e34483650f821d64404887b09e619b436c40c386da0482056c55f0b8e392a051c5430a7a1d2204fcec9104e123a03ac04f00e901f62e48e8080ef161436c40759996143202fc40102561f12010c02100ea0e8c11f805e804301d41d1802100bf01f40bd402180420f5c1ec83a300be3ef405381150e09017e118809f015a017c01083a302d61c1403b852f1fda10ec1ec83c907b6028c0618b4d07b60f241ec843b1fda028c06189e901be281c4ed89c113da26d41fe83b707361a0c81c86ac81bf037c855871b0cfe1afc1de8299137d037e4ec89eb0d7e0ef43448f830db9030e4f4819f203e3052051c0f52146269203bc021074605ac38282611fda10ec1188217013e02b402f83d707b20f241ed8077134a268c4ca898f133626344c8867f073604c41fe86ad14ae21744c987c520e20a4c4d0407780ee275c4ec89db13aa26ac85585850b4a067c60a8dc5193901de03b89b1135226cc4da90a907361614166407783020ff40618077014627fa061c9f501471afc061409f80ea02b402f80210d460f641e483db0746165c051811704f209fc0bd85450a5e08fc118842b03662df413a82170b2e14040319065013d030e0c08d570fa2218406189fd13fe3c8c4df40c387fa01dc4de89f313ea0e6c05ec71b0d5d027e4e889df13c226b4086899680eb05d4056805f00420f641e483db017a01d4061809f01be09ec1b687090d46006c24b84a31bbe09ac0c980730456234c46e88df119a23246948a0f0b0226ba07ac9e901e9037e1ec83db015a030c1b6802104f209fc04f801f01be02f41e4805f00ea09ec2a2859701021c244f48b4901eb26644c789a51fb6268c4ca90131fe6283a06fc0bd07920f641eb802100be02b403a80c306da027c13f827904f61a8c06f85f905d1037e5be80f5011610e406f867b0af2064405d8dba81ef))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc07a891a847b004400b85ae846f244c47c890901ea24820cfc8f51222241407a891c831f14fc29a8feb06a60546452889d08a6227a08dc069084e32c408d83f7020e01a41d583b10bf206342518497003a164c0a8841d06023fac7dd82810d2a128c227844d0036343c1ec81930a7601cc2a341518a6a32c438f858512b9046e2a785431962046c68f871f123d046e1b080691962128c24b80110036164c090871f12ba22ec0828be320ce23541ee811b050210745e8827112dd03d61c6811680d30ddc658818f07060ddc0a8891900d21524499406986ee14cc49b853f126a14d4229893d1fd6138c478854d071a22d403480f482a3347c1c1410786ee32c40838151031f1c7c49d415186ee041c2bb810706ee0f9429f89350d1214cc49b82170a6a128c24b88cf0b36161c12088cf126a136c008801b089622d408e810317ba13cc40585490f1a24cc23e8150820f0f942518497020e14fc11e82450b36063c1d888ac831f10ac11e801b0a7e090c12282370756005c2998145070e0a340cf88991a3e063a0cfc4a5003a0f2c2078412831f006c008811d0946063c0cf88e31166232c48e818102060fea0cfc01b0022047424b80a90946063c0cf83f104d6161c45c88e7071e04ac1ff83fd19a909ae2028181111d067e46988c7115e0ff41c7812b19aa067a083c4a50946125c00e85ff05d20f342cc810682371c7c4834107894a007427b8cb107ca046c13581068bff0f94251849707ba0f5c2cc811b04d632c4083c71f11aa041c8338be48bf31c7c4ba45778476226a1f2c3e50e3232c21f2ccb106ee25042bb8408876332c41d883e48aef091445443e58e221c344c243b18dde32c41d883e50a7e15dc1e385f9124e17ee29a844b0a6615242a6896b12a6230c229838f12f63fac69088fd0bde26022fcc70d196117be034846701e915de386896487cb1c3438a8972878f129425186991b820f2436843b186ee32c4386894286ef32c41bb86ef078d0dde1bb83e5131232c4227844d089617bc7f586951a4223f468789810aee0e4c1a18293126214cc2a683f312d6230c09687c50f520af42a483b08bdf0f9429a8cb112f615dc2a4895308a614fc4b245eb850e414a2f4c95912fa114c4b3437786ee32c22e4c419205116be2a6808c8b0b114c4b74513889211343528512820f247c083895c87e30fc448e8101117115fe2b88715128915e634984bc8aef1c84394897287070e0c65845378946006c0c98537031d0906120889a8ae7113c22481568ae31ca438b897485030074008828105110f963908cb0867b0f9400e833c883b113c224841c8adb113c83f426b89461a5c13545478e3e235208dccb10022006c08d81230486151c2044347803a004434d8346898f129400e84c68a77125c00880a906a202ba29cc90d0e32242a29bc5b31a2914d62248c808a37113c224801d0022368430744fd894a00747b442838892004400b844b1c9e0a0a27bc3c905d113d6480826904da2482271c9431962112c1c18d210e3e24fc49d84670a6624da1d8c3b112a5131e1e783df05d1130e47e871911f512f63628dc087170e2c7fd445b8b022352210c4490896020c245441d8d2a1842208c54f010d0a067f582808817245438c8916881310244b8871912e5102638f872513090fde4a5871f12a50ee61dc87170e4e261a1e3c7170e4226221dcc9450e2225021d8c06911850e0e1bb89430e3225021bbc7270e4226121b9c8a90e3222aa1b7c1df19990d96251849d20ed0d8e66587ed20c10d2e3dd8656853f0a7c31343478d3e0a1a19ec3d505d10cd624b801101560f7405442f188f600bc22b8d4d0fc60cdc66242d788f638fc7a342c38736049a15fc44908960a0e8329074814f00e406a81b5014d09ce096839d1a6a1aaa12cc37f070508c632f8c72845b126c77b4223895614047c7421d854e34643294213875a0dba106c67f0d7601da0cfc10507fd06661368687200e219442f882f1042181433590588323161412c80bc82f7096c17d8fe682af1a5430541279a4e0afa088c39d1a6a1a0c356405f80be04440cc41178d1609a41b187bf066904460c8873d15e21ce457b8709022e0444505843902f62b6c1ec83c9149a2b7c2c286bf0cce21d443788790f121f3441582c31a1629bc56985d50b3e279c05d8127041a0dcc0be83ba824f17542cf821301c2049c0ab417b822205ec50541918e7a2bc40888a0b044a29341ec8adb02f70e3c261411780be10ec0cc411182221534578811715b60f640108a4d026a04e453785bd15de169410e854715da0f6c2c185971871045e08b805f0331045e08b873915ee1a2c384854d15e214ec2a38aef15da136c2c084f3101221e436f41178a8e017c08b87390331045e07c83ab15ee045c1c68a8d13ce01fc1a982d6822f2bb40838a4d01f2045c4f3826102f63e7c5468269045905ee1a98351151a09a455b41178a9a2bc438f8aed0b021a441b1875910f621fc1e68ade822308fc4f340df8e420d0c20f405f8d2e2bb434986b1022e037c02f8aea81bf1a6456d811714160e3c34b8aed020a1ac434a8af30d262bdc0cf8f2f0f721f043ac8d05101204442998af10b021c8c06f41178d621a6456d869715da153429d8af115de05ec537900d102e348c08b8aeb07160fdc1d882230841045e34b8aed0d32) (q (ReplayFast.packedGroup 6 0xafc050837700f2004400b808b010e0dcc13840ab906e190c6b640a181420f2400d84a307b2064c19a80f7015603d44468c2f16d2066c60140f5887603d207bc0791122028403c80f7067e0f5c44940a9894a125c227844d093a371c33d40a180f2028400e8011050e084c62940a1814202a403c80f707ba146a054c0790022005c15f808701160a0c25184970152422c0b78b491119028630080790156125c22480110896146c17680a1015209cc62b8c5d0ea109ce0558b66814301e428d819705da180405584970892183c71b8b6718ae004400b802f01421da43f3828108f2022c19842718a961d22109c0791122225c13788a4842312940088017093a006c22582a70702194a07bc8910686226a05ec44f089a214a042c8b51232250449b8273126901e624b8011211a084410983a100f20fa445583af010a0c9407b81971156084410983af074202ac05e889a831316cc0c440bd8892112c44980bd112e0d041388c5f18b234e45b44213810a01e414d80ab05a1084603c829b01563a14042c8ab00be1c2413080850ae609ec4548211112d02f644d88a90e3a225a042c8ab010a02f4083826100be1c24227844d1116226c45288a7072a1a1c65b88350fee20bc3ac885f10ee0e2c672889711521a6433d86b920b102f603c829b0156112405e8f53000a030662c8661190d02f603c826111560a6c05e408584c222ac03c829b0156005c24e8085042602fc7a980bd914a0304343863b00be129400e8011002e127400d8653114e1ccc39a8cb71152228c41c87f706ea217c05e4085810a01e4083829f082e0d94456429f853e01e414d80ab02ca35a214fc8ab00be1d04227807908961944130838e81ef226c02f870905ba0ec2060c44f20e501e624e84a50182196414f88ab115a2254453870d1ace220c41d8861201222942b988a91dba225c13d86a300f10306455805f01ee1cd4399805f0e12127400b80c10946112400e80110036225445188a90cfe0d2c14f82a1114e191414b86a910ba217c41b88212012186430d866b09ae2ee464182b508aa1b521a5c4a5089e1274225834a854319fc02f87090e0e226415086a8853f113c225829e81ef22ac02f80ab094a00740088017093a006c44d8895067603dc1f283f7020e1cc432b88a7114619142e68c6a87ef225419d83f511520e5c33f805f0e123c4a1f2c05f089e11341f240f7912a22ac02f844f089a03dc1f2c6f90dee19ec2ed889b0676017c05584a3092e0074008801700361d2445181070d2e229c2c9889f0c8a160463340f7912a226c19d805f093a005c06080ab094a128c24b801d0022006c07b83e51146041c32b88a70c8a31ac2e382bb18cd0f962f3805e81ef2e7c0558c2d0892309c2258c290946125c00e8011002e006c23d889d07ca1d2445185430b2603da1f2c44b18521124613847b113a375438485c50e62178429e854b208a22a4615889f1116079c72a8f2c84e704141394141889a112c0a08526878b0e7435543b3873a0e544a043658dde12942248011002e127422588a7113a0afc04483650426197444a864f10da320a1b2c8a70dde113400b849d0896223c1b282f31142119c2d48c8c810b1124225808509150ec64548899072e1aac1f984de87530ddc226844b0282149c2ed85b6871f0ddc38488ab114e22a4452889b0cfe0e5c2f686ab1f3218121bbc37700be250a1a2c05f07622622198c44b0fc102ae15f80cf0662112c22787bb092e1124008838f068a02ac6408b83073f3e9c07d438f914e129424e8895071b195c3228cae87070fcc3ef4331866222a415f83738022005c1c1433191560dcc02f889106661a9c33f874106620afc0338d2a8707104404543738872017a198c44f08960a4414988950ca2229a192c44f089219f4343867f0c2625e2189c05f0e122544189891a81bf0e4c1f980de81d3085c074414988fa052215ec5c50afd08c633182308577072c198422f8d2208ba14cc38f1a7d0a361ce9000850300bc22c426b8e1e169a134c4cb0649090e2eb88568483132c14c405f8da6017a11ec47b076502d601180b4846f132c4c5419f89821d0a0c7c5e11b3503a605880e8831b126c76c4181834e344a08bc025208d041e227844b0f7503d6455805f99621c6402f4069843206045fa405f9962017c07a840b00d2045c02f81070a6a0634658406980be22a407a806902a3129400e815081eb017c03480f5069e22a207ac05f1962041c29a80f5031b019c1b9811b81c63f1407040f580be01a465883b101ea10340838443073e2494345844b089e19444bf83a709860a4c1d488c10712096400d82bb04d214e41ee83cb11ba24bc08086bf07fe1ee43e68d5711d20dcc05d906c822f017c0348cb1076203d4206810708860e7c49283a911820e9c261838906720a4408b82bd0a721eac1ee8d17023623720a8c35105c9046e08083fe81eb1c644c3405f8236152402f40c589ea23e4477827111d9017e08d853f00d20ec429a844b018a0f1c02f85e912ce24a47f58d210a66153447f898312da23141c685ee818b046c29f80690756041c29a818d031e031429d8335014a0f641518281083a03d2062c10700d2046c1d5818d0a6a063c11e853f018a15cc0a840c5820e01a41d5811b002e127415180db018a0f142e440f5833e08dc2298903121e) (ReplayFast.packedGroup 6 0x48646288c1024222d207ac96301ea3b72086c141128222d449b8391021905065048141021a231409088c0828325b44b481218e263b7206fc4490896122a05ec0df0282021c05e8081024105063718cb0824315241dc40f592ce258c389893481bf01dc06f80bd01020ee206fc6931b8102f6251801b017a0f3c0c940bd87be01e412285c5010e11e424b84490022112c05789c906a6417c05e80c501be033c24540df80f2272422580fb16c22cec5a88b5703ae411205ec44f0892062a040c6c501be021c03c84490896122c040842101ea37041a380bd18a60314176801b0022048403c844b1ab232445f58bb707e217c41f180a5170504e62528497093a371c03941078796041a09ac92512c6261410d88dc823723ec47e88ef11ea23243ed821a82271a6c2b640f7818a314a050c0f70142261a083c3cd015d037e227844d04f502ae224860e80d31cd402f8079048a10341a883dd07960edc12c88df0a6e24c4461806920ae23aa043c01700ff112c7d34017810e252c00b89330e5232c403f819b0e8901fe00b8087129624cc3948cb100fe1d24227844902ae02ac03f8017010e252c499872919621d244a9844f003a0044226844b129a1a1c06f88f3072631b4083894f0ca2243c1fa87df1256343c34c8212820f25344798079094a127430b85ed05263c5c136890306920e3448740df8156005c043894b12661ca403c8107129e31b41a6890f2012191441b88490cc902ae03f8017010e252c499872919621d24227844d06660d0c19d88f3121e105c002824f0dea35e203fc0171266021c4a5872900ef066c6584017810e252c00b807f12b201dc00b808712961c546588079092e00441f083df087602bc4e4407780ee01e203fc72f097a32c4349872512a1005e03c801700ef0d3c06f401780ee254c02f80ab093a021c4a5844f089a005c225807f121e194421d90890df2050417988e5116e04061108c4280ff254c02f80ab0e66254433f80870e12252c21d807f116e0f1442f882118861744333407f80ee254c02f80ab0e6625440438497081a252c251844b028e14bc09c807f128e164c01088f30b02246c19c829118b60b8c137846f00a21b9a06fc15100f101de4a9805f01561ccc04380770ab201fe03c835300fe08fc08d407792a6017c0558733010e252c4a488f301be169403b88e481bf254c02f80ab0e6623cc043849d0946037c2dd80778ab2254c02f80ab0e6625441cd867f0e121aa442f882110ba1f34043894b003a004400b801b026a008403b86bf12560f340c888d080ef07544a9805f01561ccc4a8867f0e12021c4a5801d0022005c00d8101079a01dc46841019236017c384892b062621fc3c783bc81bf254c02f873312a219fc384894b0d52217c4108079089e15442ac823f187e174464c87a70d721b62055c0870946127405585b91292022c4a789591296168c252849d0ca6190c65440ab8156022c4a740ab92b2254c02f894b094a128c24b849d0c2e02ac296818f0ca6251c32190308157254c4ac805f0e12252c00e8011002e006c4a8867f0d52217442f887d104209ac47281410b3e3ecc106892b079a2342043c0ab12a2021c4ac87111962037c1cb839d072224cc45b891b0e7615040108953128e04e409a89490226239206fc95112b21c4465880df12661cec4a9867f0d763b4c35540df92a2256438886af10ba21a43e68d2307f21c4420f833b0682243c48182dd1cf224aa043c0870156254400e8011002e006c06f87090e5a1cd44a989330cfe0e5c355885d10be21a43e68d171a4608bc0d9821f06fe0dec1d083ad123622dc1ff8ea90202239446885b30312083c495817d0d7e0fcc1dd41b380f200740088017003608ec11a88d103662392117c07906660d34250890e843f021c055895101be1cd44998079094a113c24e844b043e01fc3dd8cf5129e0a6c32b890f06761914637421f8156254404380df0e6a24cc1cb872d0e12087c4a389530cfe113c22486ab10ba219441b882f045e33dc4a6422f8896113c3dd894f201232dc48782610f09087e45b893309d6310c10f85570752239206fc07919621c9c4998353048a0e9c41e40ab81562564398805f0af2254a055c6ef01bd021e479808712a202ac4a9805f0e121cf4398893312b20d0c1fc808b129e190c0ccc8851e6102ae043895100f2129400e8737196215e44ac8717126609141d582a3079e0baa043c8f3003a0044043894d0332254c0558cb10e4e24cc1ed82138bd6246a055c7090e5a401c4ac808b10ba02ac4a74199929a1714225805f0e323c8c4328c91109a037c39a8933068606643328c6d120612fc6af82f91705037e4ac808b0422253c3218cae810f021c658805f0e22254c4ac80bd8d3612f2043c8f30e12021c499873b0e6a254c4ac867f1e461aec42f88210dae254a043c70911e60e6c1a1808712a61cb44ac83f91a5e1aba043c41b0e120e6c353844f003a0044226801700361b4c791874110be21a468b8d2301be24ac3678d0f017a1a8448d8947091e08bc48183d311a101e61098cb1010e01e444d82830e4e15e44544283842632c4043889b0e2e22b213dc69f0cf509ce15e8571127509c6252833c842701e40cdc44f089a1ba207bc7150e2225c207ac69d09790286388872512e9022e227844b04221882043c4c700f3))) (q (ReplayFast.packedGroup 6 0xbfc063421983122edc6ac8c8083bb2e9c0678c588313310c6298c9f03120774599418998a62ccc6218189176e384463641bb861a06ec0708cf883bb0c443fd8ccb199e1fb475f829708fe12d47a587ff0ec21ff440d8eff03b607740298e990ba2009c7bf8e9305660864752421f97a22fe47878c5084372f6c6058f0f18fd084e2758fe0810f021c3ae421199360434609420f8c7e2cda106c47b00a200a481e8ebf00de341c22c41b39b92116403988130eb906760068ef0833711ec7aa80351ac1064e14b8f1c832300a4028847b096a1ff43fd87ff0fca1fb43b08dc908b23d2c8218e910c063f620b6c3630eb905760ae838702da426a0c7cb8f1c3a2e620c5c14b207906261888efb00e5057e3308c6282b311ec028903d1d7e01bc0a785ed052620e43308f1682af025c779412f825e1d2a0aac4cf01f105462af87a48283133c25a809d1aba1d942e290368273133c0884135891205bc7178d7e82670c2430b83e6824f07541848e14824716c42da874682433b7c629401180220d6208dc01102b101ee008807a822700440994111802236b2086c0111d1d041e00886c6820b004479240f980223b3207bc01119c103d600884a8803f004400f40e79066396a053c303014d037e01b8fe4818b11ec40e40bd8ff6332c7eb40af900240ba00ec1e50039005600a8e9c81571fbc07387f28153009c3fe87fb0ffe1f943b0845908ae01bc13280fc814b11fc1b187fa814702540138051096a11fc22387fd0ff61ffc66587ed0ec2333c7718ebf1e9601bc14b840102620acc1bc87cb0f2e210430c85f309263dac2b281ec8117171c71d408780a2332c3f6850d19663afa042cebb0805020e3ab815280ff0abc13c40778ab601dc2ac407983ca13140d18ccc80ef1a846e9407388fe3372034cb0703562c3a02fc3c30362418c175402183520dba008c53500f200440108083010d008606f8086803b171c8224017896a38043f8846a802301dc01083770892112c03f80170022176c2f3848b1ab2006e6488c43176e4104653401180ee00841bb87490d621d1400d80110dea370200dc07700420ddc251849700fe005c0518eb111fa23dc47a8581193d0046227844b0c42008403b83770e8a11343a486b11a1e01fc00b854f00be004445f893f130225dc496834307320e0a008c01100fe005c03b802106ee1d242a784a3092e028c758801b17d6327c149805f004201dc03c80c509e2029445c895f12ca241403483990bda1a1c1368f1680370044010807706ee01fc00b84a3092e028c7588beb1706397c64f4011889e008403b83770e8a11343a486b11a1e01fc00b854f0146006c00884a5003a0c741744069868624d202fc0ab00d2021c03b802106ee017c03c844f0892112c3a485e70a9614c4210848b00ce146c305827d04c201dc01083770e1201e433e8085141201cc0528301139101ce03b802106ee1c2408d8343058604d2034c07700420ddc358856c80bf01dc01083770146021a010c08700be0f6401083dd00220074144807900d2020c4e940218042113c2248cf680bf128c0398077092e1664010808b00be10ec64f8c43015e069c0ce8beb183a142c05440af892e0084043847909d600448258fd31705022e0108077011626142a1808681171a9c0438073004201dc251849708121514461839d0d5e022c2cc83d9015e249a045c0770042021c2a288c30a5625ac039897310ce1d5c045892707b2144c46f80f9044a0a32045c0770d4e021c010852b12d61514461812d00e610244b983610116237c057c0af07ba01a2057c079010e020c1a9884504c20b4a045c39d044a08aa039c0210a7a021a034c44920be183c07b4021894a0074008801b00d203d40af80211ed2048a034c0bd011601dc25184970022006c083873500d2017c4b28105124e0f241ec81930b3602bc03988de820b1cd402f80770bf601dc224844b010e2614298854b12d6122c461812d00ce0414088410789fa01dc08380c5818a259446f858312e5041e03b84a3092e164c64f40c5a0ce116c46940bd80ee01e425184970022006c122823f0472164c08e843b00be259446188df12e6040c2c18be2811701dc03c8345018a091404380bd0892112c03c848b01aa022a062c08700ee031439f8344818b01dc1a2810d0d6211e403b80df00f2020c1e380c5094a128c4e481070da23702083c4970022041a062c079003a00441a880d5019e15cc14480c501f62d8a086c43b068903d6008801b1b1901de138807681432c545968b1b02b62c32040cc8b0ba230da03bc19b01ea01dc04080870946125c008801b19620284139869307be37042a1854f015e165408e813911c21c5446a40f5810e03d403c84490896036424540f5810202f61089088811711e4224844b0916176c5ae4077810e152404583db01020ee403b408b8892021c225848b010e01e40418067017a152c04085490a7a14c41f080f5123224a448e892511de22cc50487130d060f14432808b0f5e0d0c23b892281eb03d442e885f10ce345c3ab810d02421a4408288c5118222d445887130722044c45e834304de049a090c967117224d447a895b07f20ecc09687c50526022c4b0410d82420ecc0aa810d025a256a090c8c111623d7c137811311790436348829881eb03d434881210766041408687550f0d) (q (ReplayFast.packedGroup 6 0x11a42ae806f1c0240bc09682ab0526173c78e80d306c603fc17c844081ff2e747598c1a80cf1dcc3f78e42803b031400e802900a2019c72a87eb0ec601bc8528c0080cf01645e2401d80a212d42238097003a395427880e503421e3c71587e30fd21fac7298cc70fda1e043b185f5030e11ac2348ed70d860ff431e8295025a05343e5862e803b085c00e80ff019204cc033845108ca4294169848b1375007602c801d1b9e2f4c330818918a503fe02c8b8e818b031464f40e780a6039a062c0c501ae064472a87e30fce332c3ff8e01205e17142e780d318323acc07f8175173630948408e1681ff1f8c584836305aa2c5a069c43701fd031602c810d02b22c840698e7d18c603145e08b931caa1f8c1b182d51809031609980c501fe173c5df4159821a01640ac8bfd178205c45ff415998ca04cc06285c718d104ce02c8bd2821b0014086815916162ebc5cd817501a6177402c8133172105660ac866100b2308c16a80bc82b3056464f817501a617740c8813382661e3a0c8c05917d50566595866102b2395416a8b3682b30164587410d821a2ed402c8159172e2e2c0b8cf6d205d056602c8baf0b8e20745c7410d821a306408680591662034c0ba8be9193603143c785c5026707540e38248821b043400e8c9e821b375402c80bd978e395460940599faa0162047cded010f026401840598132119401f808708f2006c0e080bd01a6059c6dc808f1c5e01640b88fbd108e0b4205ec47908ca2fdc83240a1860a07342e04087810e056404c8465003632046798bb6810f327c0ac809908ca006c04381911cd1021e04c84650036070401f80a10132119400d8159010e314c844809908ca006c09980bd1eb2173c0868cb0826702f48174087807e31b484482170c76066c0998f590b9e32c45998ca70df2021c03941338c761fec0518ccb0fda2cbc66781331ec5066e10b8053205e1fec0518ccb1646396c284816b1c262c4a0accc9f033605640d9cd59176d066e0ac809908ca006c734849b092a034c0b381c1033606cc2e282508367059c82281d5033f10dc123419b98da1984657819b0b9e171c658819f194d066e25a84d91cee1fea0acc09908ca006c64f8e6b000a2edc59990890382085c0cd815918a504360868ca6833718ec0518e0118da062601482cd0365057e5d18b0d00e62e820acc63500520bf46d984951cee1f8c085410d8382067c24d8db281f3034c7df40b98b8a37d2050c0d71c35006e01880a11706310c05c8c9f003612b40ed8ee91839006e62180b9193e17440588c8108f6336400d904502b62fac0ea8f0f183902e66f18bb6814f001463d40a1817200c45c18c43014212b464f8caf176e014c0ed8661183a31b482480d51c0e2ccc0da831117d61ffc3b08c4881430284640847b0035028662180f9193e32bc64080a1176e11ec66c866102b62fac63680a7183902862e88b0d164a411423d8cd903aa02847878b1081f3167c1308c4308fe014464f85d1062204343ff87611892066c5d340b9806203e45c180b9095a056413f8b3282b302e42568c4302be014418887ff0ec2312418d8bea8173057c62181590172062464040b99886174425a805106221ff43fd87ff0fda1d8475f8c490fea111c10c8bdb18fe157c05c8c0b0c96055a05cc25b05fa01040da80ef017207da0acc1590312321a0acc5d104c20c443fe87fb0ffe1f943f6876102b20ccc1068c8682b3001464340b99b66007c24c80b919f903e60188b8302b2310c0c880f919020a145994191895a320207cc0511902327c18887ff0ec231242688beb0a12073c07c8cbc82b3310c0af85d102b1057e650863f02bd05661308189021b38043ff87610ff61fb43fe87e508f600a40868dc908b213bc0ac40c18dde195201ac4d30221003628084ab07823a343188dff08c6003428e4031970600d401880c081bf15bc08840cb83ba2c92018cc430196064410a8beb18a600c406f8dfb203614045998479013e052c60e8ee51e32175c65340df80a608ac63f8ddb0eea1d8462480de842b014c23d8e990456329a0c8c0cb0322083c6d78053188611ec0e9ce99194d06460588f1119de019c76540cb8322083c0e98bb7019637c20e9cc43032208546368beb190214040e98ca703b2198c60e8eb91961085610a8cef01962eda10ac50518da198c10a8cb0845f00145db422b895e086e31a8104818300d462180c1195e314c10d80df81be2cca10dc05308fe09d46368f5d04362faa10fc66118d9086e0b68e90843318fc00240c185fe0302107cb331bf632020c4cd59031103060c88bb71c2203040218d4483233d445db4189841e001200bc02700a211fc25a903d002e38040a587fd0ff61ffc0c887e50fda1d848378dc91e9601bc301862c821b014423f84b50052380400b903d0ffa1fec0a587e50fda372422c84690d1a201a063c2f7078635ba01acb83193e062462180c7006a12b40868ce318d904360ed84ad00a619846578c1d021a329c6ed8e990ee611e47138bf7103613ac5f581a71991076e2e8815b104e3b9c7678fe0806b031c64f8c43043200d4640419b82b602cc0ea821a806b014c2e8847b033600d47aa9045002e3a643fe87fb03b61f9466587ed08ae333c7b88da32011086602985d1189611ec66c90451d32056c0ea821e818f062410c8bb7095a) (ReplayFast.packedGroup 6 0x97c6588de90cbe32ba041c01b020a0144016809d0ed21d8403684b50eca1fb4234846b0c2e39b415682b30ede0ccc10b80b91aba409c060808319ce134c2678bb2810718ec0968617012612d422385a10ff218a42f98dfd0c322e6441f85670105030602884b5005a02743b287ed08d2145400d8333017235740608bb71aea329a060c051096a1fb423480930b42023c5dc8c1f01a2159c2c58bec817b006c23f81051cea2c8a05cc053005a02746928e6d0eca0d8c15982ad1996333c771840102561ed2047c447011d006e636801b013101fe28887690ec21d943f6847b1a9a1d44346807f0a45006e629801b05de17c4117401b803631b2047c77b0fda377200dc661003632ba02ad0271fbd00c63b38f088037320404c801b18a6023c63684b508ca00c405c8c43176e134c244803d18a63a243b287f5193e08b42e881370cc632c402a8ca70df2176c6ad821d017616fc70640b984022eda018c03118a5015602a81508037320404c8c530036023e6368dfb00630b3c599401b993e31b404c801b096a00c46298e890cc61d940478c8518fa176c05c408f896a314c74487650cc6329c2448cb1045a176c37c808e81731be431a808e8063026400d8053096a157c2e38c531d1200b417787651aba332c3f687f508f2198c66d8ddb0612310c0188515190205d465885e70aa613ac2848d5117d502660048b82811f014c66587ed19b6049c771403188da16ac30b80c0803700c458f80311656006c018808f09ae198c00480b101ba014c25a8b1d16723a243b28ccb19b60c2419d86351ab62cc46ed8c430bce10ec4ee408f811e40bc58e802d05de0504597408f82421ff200dc01b0063014c31d84b508fe00c4011808f032e36c475b8e45199a1d943b4829319961fb43b08cdb1e9601b420083390262060a047c031001202c406e863b011e318c1678c5281230ce472c408f804611fc02984b509ce310c043808f205e13642e285cf1bea31c43b38e57021e1d74036843b1f5d023e273847f096a1ff43fd87ff01461d9c66587610b39021e2738c43004611fc02984b500b201cc26c85c51bea1d9c72b8d9d021e0cfc82d40738ffa1ffc3b387611b3a0cfc6c74059a05e171c3fd8d5d19960cdc66d403180122da40048b770062085c31d8c5308fe014c25a84471f02009c15880a30ebe1d745ef902f19961fb40878cdb1f623d2c0f18157061617cc05e86190cda399c41f40338172310a00dcb070013119400d84af00660164039804106061edc7be80d520ca0022039c09900e6006c04c81c9006101ce01880331bf2006a02cc0330036010c02c83031efa3bd40044059803600cc67d80868067006c04c80331bda039a019c03308f611fc59184792036006a019c01b001206f40198ded095e36cc0434033803600240de84af1b66016400480990066353c0184059803600240de84af1b66026400d8059012200c202cc0f71bf6006a019c073003600240de856f095e016404c8b91006613ac2ca85e3006100ce5d3815f00663942039c01b001206f42578db30036023c03940f7803600240de856f02b101ce00d84af001206f46d98171003600240de856f02fa12bc02c80990062085c03980f718b2178c2ca84eb1f121f8c6ea813281ef02640188187164a198459b801b001206f42b784af0bc6165427584f90a063e2407b8dd51661061e04c8031003600240de856f095e178c2ca84eb19020b347c44073896a2f445ed8b1117aa01cc13a81891b7d05c600d8009037a15bc058815999f2380c07040a7814e2ec204bc0d7035e390200dc09908ca006c00e815908ca419404b415981321194062801a82670d8c087cccb0fda01ba07fcbe517e240bc2ef8be8812f36dc004c10f0082002404b8d9f01fd043e04380971be6002204bc09718d9043654c8ba2820b37ec5994097812e03fe004809901cf3f8c0184097983a031400481c9095e36cc1998097000a320204bc0ff0012320404b8ded095e04140868ba10cc2039c62a821b18a104360288033088e01cc054875f0cc238043f286630b8a062422b8bbb177a13ac0258f3a820b00cc5868661166e18d40828b3103ca375482284570b9613ac1198b3881ff00240e484af1b660ccc02c80ff000a2f6a07fc059171e00246f6805901fe2c445e8827517dd03fe0048ded095e016425a8635020a2c445ed8bd117d200a4158904c80130264232801b018a002207cc0250ba2062a062c1c71a9102f666587ed199e3d8c18585f30c3220ec3e34009990202642328009003501be7718ccf1ec63dc42008297026207b478d879680cf00dc7e0401d806e03e2004cc9f001201047e0800900b2001400e8c03017a2e6c3308dd518460b5460c401d8aca06440198e5509e203940d087e30fd2331c3c08825038e0c1c0c3810f07da1632004c01d182603fc06b801d018a016404b8be501ca00247088bb08013111c028805917ca313c0548e0100520be41258dc908b2019c004825304ca01bc716875d06c6328a07fc01d18220314028801d01fe085c223809701ca00146328bb1189e039c0548e010052014425a8cdf05621984331875d1ffe17543f6825704aa20a45b9846a81cf039401480e71baa07946e4810305cd03fe02c8be2803b03140148051096a007419980d7032239543f187eb0fce1fb43b187ff08d6)))) (q (q (ReplayFast.packedGroup 6 0x310c80f800c80af11ec04c87e30ff63dd42c18e00805f00bc63c8099018611fc01780a70666003425a8f0d188601b40d181ab00ae2e540898b8c80af02640538333018601b423f84b51e1a310c017811501a2068c0cb84d9205e171421b8057049a07c46034115814e030c23f84b501323c346218051001a1ffc3b08d8f01d30aac09d406d8132008c028847f0126003413084b51b621d943b487670fda1d843fe8f4b1f62363c036902f05260e6409682b70f5220dc68285190cde1584047861881870304017c02f193d02e61129042802f02640068261002e3d1a017c0a7066600bc0828083813212d4061847b012615f42c185cf0b8e3dd43f187eb0fda023c3b18f4b1f62148c821812d05263c72017c09908f6397c0538045010600bc588408381320ed4621847b066601147a387670ffa40bc0748082813705ac04d40a78172029c63c8099001a06a40d18c43174e398c605410f98f602640d58bda814f02e408780a7005f0264017847b032e011400684b5076a068c0758c4305da042c3f5876307a22c4c089c16b0ed9043e053847b0132397c0028b90820b08f404c40eb9a9a160c6af40b981723202060c045164502e604c800d08f6412c27580b918863de406080a6819702647a387690ec211ec006826100a2363c19f8016818711ec04c8f470eca1d9c3fe87690fce1d8408c904b0126081a060c09908f6397c7a387650ece1ff43b487e70ec2046482580450126081c58740b9876a029a04dc1a30181011605c80cb008a0034164803b091214240b7819d0185011606580b9019e0034022803b0132026c6fd80f6813702640068beb176e00ac04d87650ece332c7828ccf08f20c2470481f909363e42065c0990172033c5b58c808173087c022ccaf017232bc0658dfb01d6011400640eb81d603f604c80f797d606ac64f40eb801a01140758099001a2fac015809b0eca332c18f8cce81d732bc0068da9176d032e64080eb0132003406582d718da32bc178866309d632c431a804504663cdc2598c4281d732040758c430196026407b82f109d611ec64f881f1bc2414460e40f7813211ec0068c65103e397c6018bd502ce1db2075c09901d6320c1da8ca281d7032c64080530132002423d802f076a3a6474a84b10421032e1178c8081831db45fd404586da011412d863505f6375c0bd8d011f720efc16d811b1bde0aa4089807b028902f60aa867a81733ce400640ab9c9a1bf408a40a58a123d02051c1fd02f102762b28d0281072dac065406981b205d47b74015802a364a02bc0d11e05006e23f816c801b003404c401788f612d43b287690fda1d843f38fb10a46410c7ba828105260e642f6868d1e2d0036629801b001a11ec07d802f012612d42238069076a0b1402b805117b202ac0a4801706aa11a43b387e50b9a3dd41408e470c06099c097875c80d30034621805700d2003423d801b01f614441768ef880d302ac23d84b500a211a404984470eca1da43b387610fce1ff429190431eea0a041598265025a081c26d860301fa200a02bc01b001a11ec75e8b32801b0034629404d8046014423f8093096a1d943b487670fda1d843fe8fb11e9601b46c7901d09b204b40a782930ba60adc78e87a9011e341426e8518801b006c25a802d001a3204026805700a63a5464f81a91e1233343b28ccb199e0c240ef81d500d1015e02b8c9e80d3329c05e8c1c80af139c05c8b32809b310c016809300360ccc00484b5088e327c04e82ed009a015c02980eb0182026c72b8f4d086e01a423f808309b2173c0518665014a043c42582ab0566098c3ae878906ae01b41848153199e04a43a740c180a6006c19984b50eca1da43b38ccb0fda1d843fe8ccf1dc62ccc23f806d1f623d2c26c8f0502560302075c053193e310c016800900f203ac04d806908fe020c817406980d206b458940eb8eca1d9c3fe902f08fe048202bcc4300ae039e5db8eb3194d015e0168c43193e013404984b5088e171c0828e571e9a2ccc23f8051207a40bc3fd87ff0fda1d847a58d8f025a145c159826302a61d2c0758786809b122406680b9194e12240ba80d9007a022402b804d1c5e387c03c80e701363d340cb813510c605cc5e240e7891205d406c803d0112013425a876519963b8c0ea884f024e03da05cc0cf176d027600d8c430666027405c80e7166504866658ccf00a600b4049807920562c4c3208f77166903de2448e1f02ea01e409080f6824f05d406c8197033d04862af85c709121dac41287650fea02b42c4870d09d616ac6b585151fd6155a07bc17501b212247178c2102e613fa04ec02d013a1d9c3b487610eca1fb400d8c9f18860ccc04984b501ce041407b847f00a239b47d88f4b00da357415982ad025a173c78e808f0c8a190c2b185650ac2146440788170f9e348c3cc87cb077a108c0f58406820b1d9c3fe902f08fe2cca07bcb0b01d33acc59740e7807a122406c817502c239ec81f40c18b9e064a05cc47f017102f62ba80c6814b3adc14581a3021e1d72051c47f012612d42238f050ece026c2be84930c8218f46678d431f61020e05280a2801b006c0418c43001a03a4107400d8036020c6408c43005a37ec2808bb7166618fc1aa8caf17d6011c0068ca70b9a001c81e864d1839020e00d80bd1902020c17681cb0956178c28083230466) (q (ReplayFast.packedGroup 6 0x41ec04c8cb0802f2e0c64f8063002e121402d8ca720f6310c65884cb1a9606a428a8779176e121402d8d4b0a2a0904265855f0b8e00f425b803b18a608b4744802d010e1d94725808d011e1fd436986b5074e1b82031c063002d01d602d8d4b04d2147c0534063890a016c83d8cb10996352c6c3861d0482179c28f85250862029a010c0230041005e653806301ba327c02c907b18862e0c5998bb70996008c00b4059996212dc21d907b17062ccc5db8023009e016403c8479183a09040d885e7087e01d41264063816a329c25b806301c6310c5c18c9f1666157c7858f0d0eca11e47e84063994e41ec5c18c9f196201fc0318bea80ff10ec03f84790bce029205acca70b8e327a054cf9d210a2f2a048c5e5039610ec0488e710465018e26584830bce3b0c284816b0482126c2ad88430d6a018a053c6e90df5029637d8f9d1eb6147c37440918bca1bac6bd4077899a01847ce8dc31d4214a429785f7012201da051c48319763eb46e1809b8bee38a2017c4870dd600bc21a842d011500ee02d84891a96149428f803b0a0e14bc319879b010e0b2a01dc489099609048118d6b093600ec04380628123041c294873f0d96024407a40998996012c08840958bb60e8a048c6cd0cf613942708556805f121c017408f80b6121c120903a811b121c031403b86f60df424381650075020e04186ff0b85022e2658cd280f714543bc406380c63b841c3403b80b600ec0468d4b04ee01ec165401f827a007a03ac1f300e9021e265832f0107106420a865880ff12dc0454075a0ba018c6a5402780aa009a039c1ff0dfe16f2036cd9d1cda1d9419c807480bb12ec02780230902016200bc4bb002d015e0e1909a8043013c010405583ca171c737402789021114013804f012a171c8178e6f0ffa1ffc05481e703d21f943b08dc908b23dfc27682b3055a09943a64053853a02fa028c479205d01360fd902e809312ec0ef85cd0b5900ce28a8d4a805f178437d401b80b63b5200bcf091e3e1d9423c90248023068c7d48f48801b395c7848bf48013014c04c802f004611fc004800d096a00cc00d8db1002e13645938c430092004464f40498012012425a802f08fe0264019801b1b62008c00b84d9164e310c02a8bea809300bc04c8033003603dc6d840338012003402b806d095635cc2878d990c0e01240cb80331ac90126006800900ae01b40088c4300a200bc04c8261009a36c2008c1c502d60124255850f01e2178c21e80111979014602b8053013200bc028847f0012003425a807309b2171464f8bb71d4e0d9c7b38ca680af015c017800901322fac1aa8c4300da12ac02e8fdf0ade0aec037ccaf0cbe32c202ec05700ba00bc04c8beb06aa310c036847f012612d46d88aa318da32bc5db87650b8a023c0798491183a1354073406d80a6327a02ec3332112015e02b8053005e002404c8beb06aa310c02e806d1fbd01761aa8c43004612d45518c6d193e2edc2e28d4701e60174653406da04e03f202bc05717d501762b38c1c80af00bc04c83551886014c00480571fbe409c64f4057805e02641aa8c4300a6002425a8aa30cc6171464f856b1961014e02b8053013206ac5f5405380a600bc83d806c80a700bc23f84b501323c346218009001a011404c802f08fe12d4029801b002e13642e780231cae3d347868c430af603fc5e3405380a6015e017847f096a02647868c43001201140064053805e11fc25a80991e1a310c5f58f4d011638ec3b285cf0fda3d2c28a8cb1194e028c5db404582d60292019c54b0645006e04c805108fe003413087650ed21d9c6658761199e363c19c80b4802f02646ce847f001a098425a87fb0ffe332c3b087c280133204017847f0132005c05880fb0132005c16b8197016200bc011847f008a002425a80dd00361ff40a480331c01006e04c802f08fe1f947ba84eb0ece1444176801705ae01bc0cb802300360034085805317aa08c47ef8eaf18e1014e2758099002e0b5c0cb802f00a2006c31d805317aa1e4c0818e010aba17143ae843d1e2a3ed200bc099005e003402b8b6b002e1fac3f287630292148c0748c42802f01740178333002e065c04c8023001a0c0400d8b6b08fe0a0481a860106d201fc70085c50106034421b835f1b2a09341ad82c10285020e621821906aa2fba02ec09916d600bc006832100ba1fac3f287630292148c62182ab1af9017604c801b16d60c84269802f0666005c0cb8023001a0c0423f84b51eea40d4275807f1c02171478a8dfd0c2e01747d880d10fe6310c3b180b880ff00bc04c879317d5015e04c801b005e014423f800d04c20014086807f0cc60cfc03980cb177a148c70081970dd61d7c2e285970fca3fda017c0451665006e01780a7003631e402b806f8cc2014a02bc09901622dac632405388fe014c04c82cd05e201cc2f882811c020cfc409875d0a45006e053847f005e026400684b51e1a020c0cb81a300ae0c0404883d10eba1d8400d8ccb0fda1ffc817806e80af00bc0538083032e015c23f84b501323c3462180b1008a003400480dd0122021c04d4091805e029c0418057021d021e3308086810711fc04c8db100da024475b405788fe12d404c82d701d6015c6658ccf020a0cdc04140a7814e011459640a7805e030404c82d700ae332c77181d5008a11ec40f8b13076a) (ReplayFast.packedGroup 6 0xd62408c470302056c77f8bef1e02308a019cc4303022faa010c48100aa310c78781d51dfd005606b802909020c0c16c8097049639545f48021178d0036005848100662e0c07d8321193e0054006803518863c2c0288ca6806b00246218c8f096e3c32006c0091922002c0198b83193e120407d801509a60c840148bcb212a0754102861f02fe003475d81190eca1dac3b38389198e1e8441287fd1886174478682290b1e123420d83830e4206146128f73012a1ad40914033804a002c5c18caf193e120425c8f0d0057310c705803a804b002c24080fb1705008e25580610c6a0cac6bb80351bb2038c02582368017002c6364011802206f416384af099214842eb879105c23b6c0c64011895e132429085690486008c07a8d55083210a410583850bf9002e640800b002200ec64f8ec5001e3a72011c5d71f49002e640803b0022327c25585011d8a120c1118deb001601bc37585e11d620b7c6fb849f08e5004e32f8012802f133403084831f3a0114071804317ee005a010c0af1d0d004663680111665007e01580328023320400f80111c22320400f80110076008c010902d004a17442e38c40804b2e0c01084831f3a14548168f9703aa009405d80410ed601443d08c4119a22fa2012cc4303523c2c02480250eca2fa43fa804c8043120c7ce8515205a034442d81d51f1600842e38c19170202745f4402181a2216c0ea8f8b016212e402c80211b6200943b287f5009a039a011c50900ae120c02384611b8640b425c863b10aa008c2e88b831e161d943fa8ceb0152329a011c63b16be3104011800d19d6014202bc78302ee015a02ccb8116aa080c5a540258ffa1fec3b387f51b6200945c040498ba2052c3ce4011807600440248e19037602845cf848319763eb4275863b00b2063c5d9404980760124008405989060174794404989063eb42758cbb095a010c02483050b82065c70c804f18863b4402c825b054a181c15c40599c5217dc7118ca680ab310c0ad8c1c80a7126c024c4831f2100465c1801101b62edc25c865f05ee310c6588f0b08721d946e8835a8067120c2648f290a421774711800b00ca33a4311845f0cee126454285b903fe1c0441681631b09004601d8b830cbe008c0498437042e12e45db8cb1009e0bdc2f3801117d606ac7a68ccd0eca1da43b781d519961d846998309061e19047bd80330556307475b806b0aca078c26b814d0ff2109449c4021834606ac5e3401f9902008402a801f0092014c6228483205a3e7428a8cad1e161d943fa81a90ba2008c25b855f015a01f42d581e10e1a066200fc01f00ab3204010803b00c236445c18321009200ec0308d91008201448168ca680a3171c25b87650ece1fd43fe8051015101060118d9d1e9a003402082ed1e85012600a804880a738445c2404d896e171c2af804c809300247058c92804b12dc2e38e80804332045db8caf004200940048c910046013c0158ca700f23ddc60e4025804a2e0a015c4830482132c2ee85211c4601cc30e816301564062010c02501b62edc6218caf009e12ec0048b83004600ac01081a91e1a333423c81d503ae32442658241183a2fac65380550aea011c2848195039e1484711849b010611842e1861d1d46343c34a8556804b386402480251886174402984bb02b63b1c23c87731f5a206c10940538012014c5d540259886027c01281d901f22ed402c8baa80bb388c0328ce8804b00245d685d1004a052c2418fad09d63f841938e9a80b3120c7d68cbb095a388c0aa8f4480ab3b0c5f54053895a3b0c5c84049861a00246068049095a3b0c5e2404997ea00246068049029600942e88b99009e3e8c3bb847919763eb460f8c171c5218747114049801230340a584ad183e2e6402784830eee32ec7d68c170c12181c27d80bc808b133403085250a42014a019c0c7094e017a015c5d102960cb420d8f4d0ed21d843b28ccb0056013c6d5806b061238c2017c0091751007663686630039007e0048c92803b004c004828e802f11c47e4801e8027001463640118906070c761804702d601142848d81092a11842ad80131bee11ca002c017190208bc00e8005194e2ccc240804f1d32310a002c01d000a004465884af0076198404c8cae80230044658401d9962001401d802f20f5004679e8090800b005c6408c9f000a329c008801d176e171c62181df1cde2cca00ec22f0092004465380170076121c02d80331036007402c848700b6365c3308063195d00764e48d41003901261178ca7002e004402a803b090e016c019881b1962012402ccbeb20d6310a024d07b0c56121c02d82411a960b441bd83a7039a01d4294815c8067157c4118c4320f600cc0244055939200ec00d801c80832f3c7848b4a803b2e0c6f080011885004665380050022007402c8bb70082171c5998029090201541668fa308ae307472a8beb028e343202cc005176e314c0138b32803b00140048ca7003a3cf402c401d97562dd402e8b2880230074653800500762edc2e3855f1706004421781ef17d500465c180111839018e6de83290115005e00b803b8012324200bc01700863b1400b84ad194e12dc2418bf719763eb435084eb0076310c64f8cb117d601dc0d38819176d00ee0628017802e37ec5c1803b002e12ac653907b18862ccc265800701be307201dc0170956))) (q (ReplayFast.packedGroup 5 0x38200ac00f001a010c762800f001a010c2568011002a120c761845d09d62edc0278c9f17d6329c78380c518850056007800d008612b42418e231976026c22e4011801e004417e800d19da03246f1800300160ccc6db80168023003c051800c801f2e0c00680030016003c31a80111d1a0012008c003001600140078003001600440068c9f176e007c62181a91c6a198c0ea802680230034001800b0666003c1958f33002a36a400840158006002c19980228023327c6538c5300a23a22007c00320f6002a006cc8100072ccc0018011001a003c0028569095e0ccc09c9088801f003c5c1400d80060064008800d002a00140148481097600243318021004a0ce47bf8bdf0ec207543ff8f590102009e29081791961009602784bb07d6336c66587fb1eb2310c64f82210165008601a8ca2802b000c00a80108033000c0028003002200641668dc909d61764007800900422dd2007c04f0902003c0364021859a372427585d9048607547b2877317061d9c0078d9c8033000c008800d001232442ee82cd1b9213ac2288521002a32bc0398859193e058c6f08555038200fc08e811f01da0e941c34015859a372464f8b8309e2003c67840058666198c002401180060ccc117400d801a2cca007c029090212ec19b833f06e234ca006c6610005001e18481be800731b40088e11001a0044001802b1706329c003872b1839000e0088003001a0c5c17a825b1c12421c74b849b0c6e175c3d3832307aa0f02001c0150012002c240800f00422f845ba8c4d1cca35c40a581a500061da408c87610efe0062010c00b001e005401080108033006408b402197063e5c10284b31e8e1da43bf8761090204640148beb18a630740a580e5021200661378070801f00ec17b80111f2e082400681d1001e0c5c26890950c2a0b9424d86370bae0c8a007c1d1062e13442b48e9d02220064007825d010a0dac2198eeb0b220fba00ac0111d66310a008cbb700220094006800b002a0be4788804f09023a640148021029613a47648fa30ebe17143f2845709d63c6460c4021809e120474c8be8802b009417c800d004a310c25781c91e4d004600a800d004a37cc2b484af00420024013811100222eb2013c4cf09922eb2010cdf30c76004401740158016003401280150ad212bc09c80091be6004464a401585f237cc0148481002a12ec3af87730ffa3a4c0b481011eb10056788863b001237cc01484810fca115c27580110bae310c5f08f191d92303a006c00d1c222edc64f800d001612040108033008200546298027194d010606b8009192212045f581f501a63072010ce6b009e120401081d31885) (q (ReplayFast.packedGroup 4 0x35640038bb70006003c760800117d6329c01c816f027e30740dc81b701de327c7ee811c800f000c0008d59176e002c0068d710eca332c3b588250006003c7608001194e04fc0ef906b183a3e340038c9e801f00040018d59073d002e636800d00062e0c06a80090016324400780028017002c00081b30005002e00580010006060423c8b83006e0354008805b1d820224653814703be089a008cfa70001003e00d8bea80172e0c0058c9e801b310c00080031ab2003c00680fb08f203640668fa7194e006c5f58e750f46327a007c00d00062e0c0338c42801b0074001400180023202005c125000500060058005000231b2005c00b00750006001803b00b612140008d4b007a00342928863011d003617b83bf063100060018dfb00760004005800d000a31ca006c00b0026000664f800b001e00540068c470006033c0d4805b090a2eec656800109d6408c24a807b08e10036006800f1885003600a8003019e002c0078bb70006033c008805b090a00346298ca7005a00c405b4015800600445c1400f8006016c034801c801b3a7c0068301007a096c152800f00a6383a008c48501aa32ec23a8fac801f121402d8e8305ca0c541ae8165069a3622006c05b090a3892005cec1000700ec599800300160ccc0078011001a005417e8ced018a) (ReplayFast.packedGroup 0 0x1800100120a3c002400198da002c00680030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22748 : (runProg 6 (evenMask 217) (s22748,get4 s22748 0) p22748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h56 h85 h94 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6689 u52 52) u54 54) u116 116) u118 118)
  have u89 := (R (R (R (R Z6690 u52 52) u54 54) u116 116) u118 118)
  have u59 := (R (R (R (R Z6691 u52 52) u54 54) u116 116) u118 118)
  have u123 := (R (R (R (R Z6692 u52 52) u54 54) u116 116) u118 118)
  have u40 := (R (R (R (R (R Z7812 u52 52) u54 54) u104 104) u116 116) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s22748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,(R Z4888 u8 8),Z761,Z761⟩,⟨(R u27 Z1570 27),(R (R Z7339 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2541⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,⟨Z930,Z5331,Z930,Z930⟩,⟨(R u40 Z1831 40),(R (R (R (R Z7763 u52 52) u54 54) u116 116) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u57 Z2948 57)⟩,⟨⟨Z471,Z4320,Z471,Z471⟩,⟨(R u94 Z1132 94),Z5816,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u108 Z2154 108),(R Z3259 u123 123)⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R u91 Z1387 91),(R (R Z7028 u54 54) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2341,Z3417⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨Z784,Z5086,Z784,Z784⟩,⟨(R Z1629 u30 30),(R (R Z7394 u52 52) u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z272 u38 38),(R Z4020 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z973 91),Z5417,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1896 101),(R (R Z7838 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z509,Z4448,Z509,Z509⟩,⟨Z1184,(R (R Z6826 u54 54) u118 118),Z1184,Z1184⟩,(R u108 Z2201 108),(R u56 Z3279 56)⟩,⟨⟨Z678,(R Z4763 u8 8),Z678,Z678⟩,⟨(R u91 Z1422 91),(R (R Z7092 u54 54) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2383,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z821,Z5113,Z821,Z821⟩,⟨Z1652,(R (R Z7480 u54 54) u118 118),Z1652,Z1652⟩,(R u56 Z2810 56)⟩,⟨⟨(R Z349 u69 69),Z4112,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1016,Z5485,Z1016,Z1016⟩,(R u37 Z1971 37),(R u57 Z3118 57)⟩,⟨⟨(R u91 Z557 91),Z4544,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1216 56),Z6901,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 Z2262 108),(R Z3312 u120 120)⟩,⟨⟨Z708,(R Z4797 u8 8),Z708,Z708⟩,⟨(R u94 Z1476 94),Z7176,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2433,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z883,Z5192,Z883,Z883⟩,⟨Z1762,Z7673,Z1762,Z1762⟩,(R u56 (R u40 Z2869 40) 56)⟩,⟨⟨(R Z404 u104 104),Z4188,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1077 85),Z5677,(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u121 Z2096 121),Z3187⟩,⟨⟨Z596,Z4604,Z596,Z596⟩,⟨Z1307,Z6950,Z1307,Z1307⟩,(R u37 Z2281 37),Z3353⟩,⟨⟨Z734,(R Z4861 u8 8),Z734,Z734⟩,⟨(R u94 Z1542 94),(R (R Z7262 u54 54) u118 118),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u108 Z2473 108),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z770,Z4988,Z770,Z770⟩,⟨(R u91 Z1584 91),(R (R Z7358 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2587⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,⟨Z934,Z5360,Z934,Z934⟩,⟨(R u108 Z1859 108),(R (R Z7783 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z480,Z4348,Z480,Z480⟩,⟨Z1148,Z6732,Z1148,Z1148⟩,(R u108 Z2158 108),Z3264⟩,⟨⟨Z647,Z4732,Z647,Z647⟩,⟨Z1394,(R (R Z7035 u54 54) u118 118),Z1394,Z1394⟩,(R Z2351 u38 38),Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z801 u8 8),Z5092,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1634 94),Z7425,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2700⟩,⟨⟨(R Z295 u69 69),(R Z4040 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z982 91),Z5429,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7844 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R u27 Z515 27),Z4468,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1189 85),(R (R Z6853 u54 54) u118 118),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 Z2250 108),(R u56 Z3284 56)⟩,⟨⟨Z686,(R Z4768 u8 8),Z686,Z686⟩,⟨(R u91 Z1426 91),(R (R Z7141 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2401,Z3508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z825,Z5136,Z825,Z825⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7527 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u56 Z2816 56)⟩,⟨⟨Z381,Z4128,Z381,Z381⟩,⟨Z1027,Z5501,Z1027,Z1027⟩,(R u101 Z1995 101),(R u121 Z3137 121)⟩,⟨⟨Z570,Z4560,Z570,Z570⟩,⟨Z1230,(R (R Z6913 u52 52) u116 116),Z1230,Z1230⟩,(R u108 Z2266 108),(R Z3316 u120 120)⟩,⟨⟨Z712,(R Z4806 u8 8),Z712,Z712⟩,⟨(R u94 Z1527 94),Z7192,(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2439,Z3575⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z894,Z5213,Z894,Z894⟩,⟨Z1787,(R (R Z7679 u54 54) u118 118),Z1787,Z1787⟩,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z424 1),Z4244,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5707,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2112,(R u94 Z3197 94)⟩,⟨⟨Z603,Z4640,Z603,Z603⟩,⟨(R u94 Z1344 94),(R (R Z6979 u54 54) u118 118),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u101 Z2304 101),Z3375⟩,⟨⟨Z744,(R Z4869 u8 8),Z744,Z744⟩,⟨(R u94 Z1549 94),(R (R Z7284 u54 54) u118 118),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R Z2485 u104 104),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z5073,Z774,Z774⟩,⟨(R u91 Z1591 91),(R (R Z7384 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2591 u116 116)⟩,⟨⟨Z193,(R Z3988 u8 8),Z193,Z193⟩,⟨(R u27 Z941 27),Z5385,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z7791 u52 52) u54 54) u116 116) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z485,Z4388,Z485,Z485⟩,⟨(R Z1170 u21 21),(R (R Z6761 u54 54) u118 118),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2162,(R u56 Z3269 56)⟩,⟨⟨(R Z668 u69 69),(R Z4753 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z7050 u54 54) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2372,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z809,Z5096,Z809,Z809⟩,⟨Z1642,Z7447,Z1642,Z1642⟩,(R u101 Z2738 101)⟩,⟨⟨Z300,Z4060,Z300,Z300⟩,⟨Z1001,Z5452,Z1001,Z1001⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R (R (R Z7850 u52 52) u54 54) u116 116) u118 118),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u27 Z531 27),Z4508,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1199,(R (R Z6875 u54 54) u118 118),Z1199,Z1199⟩,(R u108 Z2254 108),Z3296⟩,⟨⟨(R u94 Z700 94),(R Z4777 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1430 91),(R (R Z7160 u54 54) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2412,Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z829,Z5159,Z829,Z829⟩,⟨Z1712,(R (R Z7558 u54 54) u118 118),Z1712,Z1712⟩,Z2850⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,⟨(R Z1037 u116 116),Z5530,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u101 Z1999 101),Z3155⟩,⟨⟨(R Z587 u44 44),Z4580,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1241,Z6918,Z1241,Z1241⟩,(R u108 Z2270 108),Z3322⟩,⟨⟨(R u94 Z716 94),(R Z4839 u8 8),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1532 94),(R (R Z7212 u54 54) u118 118),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u40 Z2450 40),Z3593⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3874,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z901,Z5283,Z901,Z901⟩,⟨Z1813,(R (R Z7684 u52 52) u116 116),Z1813,Z1813⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u65 Z441 65),Z4272,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1117 u21 21) u30 30) u54 54),Z5773,(R (R (R Z1117 u21 21) u30 30) u54 54),(R (R (R Z1117 u21 21) u30 30) u54 54)⟩,Z2135,(R Z3233 u59 59)⟩,⟨⟨(R u108 Z607 108),Z4664,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1357 u89 89),Z7003,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u101 Z2313 101),Z3382⟩,⟨⟨Z752,(R Z4876 u8 8),Z752,Z752⟩,⟨Z1553,(R (R Z7291 u54 54) u118 118),Z1553,Z1553⟩,(R u57 Z2497 57),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z5080,Z778,Z778⟩,⟨(R u91 Z1598 91),(R (R Z7389 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z247,(R Z4004 u8 8),Z247,Z247⟩,⟨(R u91 Z964 91),Z5401,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),(R (R Z7833 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z505,Z4428,Z505,Z505⟩,⟨(R u85 Z1178 85),(R (R Z6789 u52 52) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R (R Z2193 u44 44) u59 59),(R u56 Z3275 56)⟩,⟨⟨Z672,(R Z4759 u8 8),Z672,Z672⟩,⟨(R u27 Z1402 27),(R (R Z7064 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2379,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z817,Z5103,Z817,Z817⟩,⟨(R u94 Z1647 94),Z7474,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,⟨(R Z1012 u52 52),Z5474,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u40 (R u37 Z1961 37) 40),Z3105⟩,⟨⟨(R u91 Z548 91),Z4527,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1208 56),(R (R Z6882 u54 54) u118 118),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u108 Z2258 108),Z3303⟩,⟨⟨Z704,(R Z4784 u8 8),Z704,Z704⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R Z7168 u52 52) u116 116),(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,Z2429,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u65 Z859 65),Z5184,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1735 u38 38),(R (R Z7649 u54 54) u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2856 u120 120)⟩,⟨⟨Z396,Z4177,Z396,Z396⟩,⟨(R Z1041 u116 116),Z5584,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R Z3181 u30 30)⟩,⟨⟨(R Z591 u44 44),Z4588,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1250 u120 120),Z6936,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 Z2274 108),Z3339⟩,⟨⟨Z728,(R Z4846 u8 8),Z728,Z728⟩,⟨(R u94 Z1538 94),(R (R Z7253 u52 52) u116 116),(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2465,Z3613⟩⟩,⟨⟨⟨Z178,Z3878,Z178,Z178⟩,⟨Z918,Z5318,Z918,Z918⟩,⟨Z1818,(R (R Z7755 u52 52) u116 116),Z1818,Z1818⟩,(R u121 Z2942 121)⟩,⟨⟨Z459,Z4292,Z459,Z459⟩,⟨(R u85 Z1124 85),Z5808,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2144 108),Z3245⟩,⟨⟨(R u108 Z611 108),Z4684,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7024 u54 54) u118 118),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u101 Z2322 101),Z3390⟩,⟨⟨Z757,(R Z4883 u8 8),Z757,Z757⟩,⟨(R u27 Z1560 27),(R (R Z7317 u54 54) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2519 121),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z764,(R Z4892 u8 8),Z764,Z764⟩,⟨(R u27 Z1571 27),(R (R Z7340 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2561⟩,⟨⟨Z186,Z3883,Z186,Z186⟩,⟨Z931,Z5338,Z931,Z931⟩,⟨(R u108 Z1846 108),(R (R Z7764 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z472,Z4332,Z472,Z472⟩,⟨Z1133,Z5866,Z1133,Z1133⟩,(R u108 Z2155 108),(R Z3260 u123 123)⟩,⟨⟨Z640,Z4708,Z640,Z640⟩,⟨(R u91 Z1388 91),(R (R (R (R Z7031 u52 52) u54 54) u116 116) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2342,Z3420⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z787,Z5087,Z787,Z787⟩,⟨(R Z1630 u30 30),(R (R Z7395 u54 54) u118 118),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z285,(R Z4024 u8 8),Z285,Z285⟩,⟨(R u91 Z977 91),Z5418,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),(R (R Z7840 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z510,Z4452,Z510,Z510⟩,⟨(R u85 Z1186 85),(R (R Z6844 u52 52) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2203 108),Z3280⟩,⟨⟨Z680,(R Z4765 u8 8),Z680,Z680⟩,⟨(R u91 Z1423 91),(R (R Z7115 u54 54) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2388,Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z822,Z5114,Z822,Z822⟩,⟨Z1657,(R (R (R (R Z7483 u52 52) u54 54) u116 116) u118 118),Z1657,Z1657⟩,(R u56 Z2811 56)⟩,⟨⟨(R Z350 u69 69),Z4116,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1018,Z5486,Z1018,Z1018⟩,(R u37 Z1972 37),(R u57 Z3123 57)⟩,⟨⟨(R u91 Z558 91),Z4548,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1219 56),Z6902,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u108 Z2263 108),Z3313⟩,⟨⟨(R u94 Z709 94),(R Z4801 u8 8),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z7182,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,Z2434,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z884,Z5193,Z884,Z884⟩,⟨Z1763,(R (R Z7674 u52 52) u116 116),Z1763,Z1763⟩,(R u56 (R u40 Z2879 40) 56)⟩,⟨⟨(R Z405 u104 104),Z4204,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5678,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u121 Z2100 121),(R u94 Z3188 94)⟩,⟨⟨(R u108 Z598 108),Z4612,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R Z6956 u54 54) u118 118),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,(R u37 Z2284 37),Z3359⟩,⟨⟨Z735,(R Z4865 u8 8),Z735,Z735⟩,⟨(R u94 Z1543 94),(R (R Z7279 u52 52) u116 116),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u108 Z2474 108),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z5020,Z771,Z771⟩,⟨(R u91 Z1585 91),(R (R Z7359 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2588 u116 116) u118 118)⟩,⟨⟨Z190,(R Z3976 u8 8),Z190,Z190⟩,⟨Z935,Z5361,Z935,Z935⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7784 u54 54) u118 118),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z2953 57)⟩,⟨⟨Z481,Z4360,Z481,Z481⟩,⟨Z1154,(R (R Z6744 u52 52) u116 116),Z1154,Z1154⟩,(R u108 Z2159 108),Z3265⟩,⟨⟨Z656,(R Z4741 u8 8),Z656,Z656⟩,⟨(R u27 Z1395 27),Z7037,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2353 u38 38),Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z803 u8 8),Z5093,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1635 94),Z7428,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u37 Z2712 37)⟩,⟨⟨(R Z296 u69 69),(R Z4044 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,Z5445,Z989,Z989⟩,⟨(R u101 Z1936 101),(R (R Z7845 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R u27 Z518 27),Z4476,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1190 85),(R (R Z6870 u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2251 108),Z3291⟩,⟨⟨Z689,(R Z4772 u8 8),Z689,Z689⟩,⟨(R u91 Z1427 91),(R (R Z7142 u54 54) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2403,Z3509⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨Z826,Z5137,Z826,Z826⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7528 u54 54) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2817⟩,⟨⟨Z382,Z4140,Z382,Z382⟩,⟨Z1029,Z5506,Z1029,Z1029⟩,(R u101 Z1996 101),(R u121 Z3142 121)⟩,⟨⟨Z576,Z4564,Z576,Z576⟩,⟨Z1232,(R (R Z6914 u54 54) u118 118),Z1232,Z1232⟩,(R u108 Z2267 108),Z3317⟩,⟨⟨(R u94 Z713 94),(R Z4807 u8 8),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1528 94),Z7196,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u40 Z2443 40),Z3579⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z895,Z5219,Z895,Z895⟩,⟨Z1788,Z7680,Z1788,Z1788⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z429 u25 25),Z4248,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5716,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2117,(R u94 Z3200 94)⟩,⟨⟨(R u108 Z604 108),Z4644,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1345 94),Z6995,(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u101 Z2307 101),Z3376⟩,⟨⟨Z746,(R Z4873 u8 8),Z746,Z746⟩,⟨(R u94 Z1550 94),(R (R (R (R Z7287 u52 52) u54 54) u116 116) u118 118),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2488,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z5074,Z775,Z775⟩,⟨(R u91 Z1592 91),(R (R Z7385 u54 54) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2592 u118 118)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3992 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z945 27),Z5387,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7792 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨Z488,Z4400,Z488,Z488⟩,⟨(R u85 Z1175 85),(R (R Z6775 u52 52) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2168,Z3271⟩,⟨⟨(R Z669 u69 69),(R Z4754 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1399 27),Z7056,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2376,Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z5099,Z811,Z811⟩,⟨(R u94 Z1643 94),(R (R Z7449 u52 52) u116 116),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u101 Z2740 101)⟩,⟨⟨(R Z322 u8 8),Z4072,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1003,Z5453,Z1003,Z1003⟩,Z1958,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z541 91),Z4516,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,(R (R (R (R Z6878 u52 52) u54 54) u116 116) u118 118),Z1201,Z1201⟩,(R u108 Z2255 108),Z3297⟩,⟨⟨Z701,(R Z4781 u8 8),Z701,Z701⟩,⟨Z1446,(R (R Z7163 u52 52) u116 116),Z1446,Z1446⟩,Z2418,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z830,Z5162,Z830,Z830⟩,⟨Z1726,(R (R (R (R Z7561 u52 52) u54 54) u116 116) u118 118),Z1726,Z1726⟩,(R Z2853 u120 120)⟩,⟨⟨Z390,Z4156,Z390,Z390⟩,⟨(R Z1038 u116 116),Z5550,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z2000 101),Z3158⟩,⟨⟨(R Z588 u44 44),Z4584,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1244,Z6926,Z1244,Z1244⟩,(R u108 Z2271 108),Z3327⟩,⟨⟨(R u94 Z717 94),(R Z4840 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1534 94),(R (R Z7234 u52 52) u116 116),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u40 Z2455 40),Z3594⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3875,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z904,Z5305,Z904,Z904⟩,⟨Z1814,(R (R Z7685 u54 54) u118 118),Z1814,Z1814⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z443 65),Z4276,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1119 u21 21) u30 30) u54 54),Z5778,(R (R (R Z1119 u21 21) u30 30) u54 54),(R (R (R Z1119 u21 21) u30 30) u54 54)⟩,(R Z2140 u44 44),(R Z3234 u59 59)⟩,⟨⟨Z608,Z4668,Z608,Z608⟩,⟨(R u27 Z1363 27),(R (R Z7005 u52 52) u116 116),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u101 Z2316 101),Z3384⟩,⟨⟨Z753,(R Z4880 u8 8),Z753,Z753⟩,⟨(R u27 Z1554 27),Z7301,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2499 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,Z5081,Z780,Z780⟩,⟨Z1606,Z7391,Z1606,Z1606⟩,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4008 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z5410,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R (R Z7834 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z506,Z4432,Z506,Z506⟩,⟨Z1180,(R (R Z6790 u54 54) u118 118),Z1180,Z1180⟩,(R (R Z2194 u44 44) u59 59),Z3276⟩,⟨⟨Z673,(R Z4760 u8 8),Z673,Z673⟩,⟨(R u27 Z1403 27),(R (R Z7065 u54 54) u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2380,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z818,Z5106,Z818,Z818⟩,⟨(R u94 Z1648 94),(R (R Z7475 u52 52) u116 116),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2806⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,⟨(R Z1013 u52 52),Z5478,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u40 (R u37 Z1962 37) 40),(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),Z4528,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1210 56),Z6887,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 Z2259 108),Z3306⟩,⟨⟨(R u94 Z705 94),(R Z4789 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z7170 u54 54) u118 118),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,Z2430,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5185,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1759,Z7654,Z1759,Z1759⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z401 u104 104),Z4179,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1069 85),Z5616,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u57 Z2067 57),(R (R Z3182 u30 30) u54 54)⟩,⟨⟨Z592,Z4592,Z592,Z592⟩,⟨(R Z1251 u120 120),Z6940,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2275 108),Z3341⟩,⟨⟨Z729,(R Z4847 u8 8),Z729,Z729⟩,⟨(R u94 Z1539 94),(R (R Z7254 u54 54) u118 118),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u108 Z2467 108),Z3614⟩⟩,⟨⟨⟨Z180,Z3879,Z180,Z180⟩,⟨Z924,Z5324,Z924,Z924⟩,⟨(R u40 Z1819 40),(R (R Z7756 u54 54) u118 118),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z460,Z4304,Z460,Z460⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5809,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,(R u108 Z2145 108),Z3246⟩,⟨⟨Z612,Z4688,Z612,Z612⟩,⟨(R u91 Z1379 91),Z7025,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2329,Z3403⟩,⟨⟨Z758,(R Z4884 u8 8),Z758,Z758⟩,⟨(R u27 Z1564 27),Z7333,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2523 121),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3710,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z765,(R Z4896 u8 8),Z765,Z765⟩,⟨(R u27 Z1572 27),Z7341,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2563 u52 52) u54 54)⟩,⟨⟨Z187,Z3884,Z187,Z187⟩,⟨Z932,Z5341,Z932,Z932⟩,⟨Z1848,(R (R Z7765 u52 52) u116 116),Z1848,Z1848⟩,(R u57 Z2950 57)⟩,⟨⟨Z475,Z4336,Z475,Z475⟩,⟨(R u94 Z1135 94),Z5872,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u108 Z2156 108),(R Z3262 u123 123)⟩,⟨⟨Z642,Z4724,Z642,Z642⟩,⟨(R u91 Z1390 91),(R (R Z7032 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2345,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z790,Z5088,Z790,Z790⟩,⟨Z1631,(R (R Z7396 u54 54) u118 118),Z1631,Z1631⟩,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z287,(R Z4028 u8 8),Z287,Z287⟩,⟨(R u91 Z979 91),Z5422,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),(R (R Z7841 u54 54) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z511,Z4460,Z511,Z511⟩,⟨(R u85 Z1187 85),(R (R Z6845 u54 54) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 Z2205 108),(R u56 Z3281 56)⟩,⟨⟨Z682,(R Z4766 u8 8),Z682,Z682⟩,⟨(R u91 Z1424 91),(R (R Z7133 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2389,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z823,Z5129,Z823,Z823⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7484 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u56 Z2813 56)⟩,⟨⟨(R Z352 u69 69),Z4120,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1021,Z5492,Z1021,Z1021⟩,(R u37 Z1973 37),(R u121 Z3132 121)⟩,⟨⟨Z560,Z4552,Z560,Z560⟩,⟨Z1228,Z6907,Z1228,Z1228⟩,(R u108 Z2264 108),(R Z3314 u120 120)⟩,⟨⟨Z710,(R Z4803 u8 8),Z710,Z710⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z7184 u52 52) u116 116),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,Z2435,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z887,Z5205,Z887,Z887⟩,⟨Z1765,(R (R Z7675 u54 54) u118 118),Z1765,Z1765⟩,(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩,⟨⟨(R u1 Z411 1),Z4216,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5700,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u121 Z2102 121),(R u94 Z3194 94)⟩,⟨⟨(R u108 Z600 108),Z4616,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1330 u25 25) u30 30),Z6976,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,(R u37 Z2285 37),Z3372⟩,⟨⟨Z739,(R Z4866 u8 8),Z739,Z739⟩,⟨(R u94 Z1546 94),(R (R Z7280 u54 54) u118 118),(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2477,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z5058,Z772,Z772⟩,⟨(R u91 Z1586 91),(R (R Z7366 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2589 u116 116) u118 118)⟩,⟨⟨Z191,(R Z3980 u8 8),Z191,Z191⟩,⟨Z936,Z5381,Z936,Z936⟩,⟨(R u37 Z1879 37),(R (R Z7787 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z483,Z4364,Z483,Z483⟩,⟨Z1158,(R (R Z6745 u54 54) u118 118),Z1158,Z1158⟩,Z2160,(R u56 Z3266 56)⟩,⟨⟨(R Z665 u69 69),(R Z4751 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z7043,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2354 u38 38),Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z804,Z5094,Z804,Z804⟩,⟨(R u94 Z1636 94),Z7429,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R u37 Z2714 37)⟩,⟨⟨(R Z297 u69 69),(R Z4048 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z992,Z5446,Z992,Z992⟩,⟨(R u101 Z1938 101),(R (R Z7846 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u27 Z522 27),Z4496,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1193,(R (R Z6871 u54 54) u118 118),Z1193,Z1193⟩,(R u108 Z2252 108),Z3293⟩,⟨⟨Z698,(R Z4774 u8 8),Z698,Z698⟩,⟨(R u91 Z1428 91),Z7143,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2404,Z3510⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z827,Z5156,Z827,Z827⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7536 u54 54) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2819⟩,⟨⟨Z384,Z4144,Z384,Z384⟩,⟨Z1032,Z5507,Z1032,Z1032⟩,(R u101 Z1997 101),(R u121 Z3143 121)⟩,⟨⟨Z579,Z4568,Z579,Z579⟩,⟨Z1233,Z6916,Z1233,Z1233⟩,(R u108 Z2268 108),Z3319⟩,⟨⟨(R u94 Z714 94),(R Z4810 u8 8),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1529 94),(R (R Z7198 u52 52) u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u40 Z2444 40),Z3589⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3868,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z896,Z5233,Z896,Z896⟩,⟨Z1791,(R (R (R (R Z7682 u52 52) u54 54) u116 116) u118 118),Z1791,Z1791⟩,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z434 65),Z4256,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1095,Z5760,Z1095,Z1095⟩,Z2122,(R u94 Z3203 94)⟩,⟨⟨Z605,Z4648,Z605,Z605⟩,⟨(R u94 Z1350 94),(R (R Z6997 u52 52) u116 116),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u101 Z2310 101),Z3378⟩,⟨⟨Z747,(R Z4874 u8 8),Z747,Z747⟩,⟨(R u94 Z1551 94),(R (R Z7288 u52 52) u116 116),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u57 Z2490 57),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,Z5076,Z776,Z776⟩,⟨(R u91 Z1596 91),Z7387,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2593 u116 116) u118 118)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3996 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z951 27),Z5388,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1889 101),(R (R Z7794 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z499,Z4412,Z499,Z499⟩,⟨(R u85 Z1176 85),(R (R Z6776 u54 54) u118 118),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2170,(R u56 Z3272 56)⟩,⟨⟨(R Z670 u69 69),(R Z4756 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),Z7058,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2377,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z812,Z5100,Z812,Z812⟩,⟨(R u94 Z1645 94),(R (R Z7450 u54 54) u118 118),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u8 8),Z4080,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1010,Z5471,Z1010,Z1010⟩,(R u40 (R u37 Z1959 37) 40),(R u108 Z3097 108)⟩,⟨⟨(R u91 Z544 91),Z4520,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1202,(R (R Z6879 u52 52) u116 116),Z1202,Z1202⟩,(R u108 Z2256 108),Z3300⟩,⟨⟨Z702,(R Z4782 u8 8),Z702,Z702⟩,⟨Z1447,(R (R Z7164 u54 54) u118 118),Z1447,Z1447⟩,Z2424,Z3539⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u1 Z833 1),Z5163,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1733 u38 38),(R (R Z7564 u54 54) u118 118),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R Z2854 u120 120)⟩,⟨⟨Z391,Z4164,Z391,Z391⟩,⟨(R Z1039 u116 116),Z5556,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u56 (R u40 Z2017 40) 56),(R Z3179 u54 54)⟩,⟨⟨(R Z589 u44 44),Z4585,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1248,(R (R Z6929 u54 54) u118 118),Z1248,Z1248⟩,(R u108 Z2272 108),Z3331⟩,⟨⟨Z724,(R Z4841 u8 8),Z724,Z724⟩,⟨(R u94 Z1536 94),(R (R Z7235 u54 54) u118 118),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R Z2458 u44 44),Z3596⟩⟩,⟨⟨⟨Z172,Z3876,Z172,Z172⟩,⟨Z911,Z5312,Z911,Z911⟩,⟨Z1815,(R (R Z7686 u54 54) u118 118),Z1815,Z1815⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z450 65),Z4280,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1122 85),Z5782,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2141 u44 44),Z3239⟩,⟨⟨(R u108 Z609 108),Z4672,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1364 27),(R (R Z7006 u54 54) u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u101 Z2317 101),Z3385⟩,⟨⟨Z754,(R Z4881 u8 8),Z754,Z754⟩,⟨(R u27 Z1558 27),(R (R Z7303 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2506 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z781,Z5083,Z781,Z781⟩,⟨(R Z1627 u30 30),(R (R (R (R Z7392 u52 52) u54 54) u116 116) u118 118),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2632⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4012 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z5415,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1894 101),Z7836,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z507,Z4436,Z507,Z507⟩,⟨Z1181,(R (R Z6803 u54 54) u118 118),Z1181,Z1181⟩,(R u108 Z2197 108),Z3277⟩,⟨⟨Z675,(R Z4761 u8 8),Z675,Z675⟩,⟨(R u27 Z1404 27),Z7067,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2381,Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z819,Z5107,Z819,Z819⟩,⟨Z1649,(R (R Z7476 u54 54) u118 118),Z1649,Z1649⟩,(R u56 Z2807 56)⟩,⟨⟨(R Z347 u69 69),Z4100,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1014 u52 52),Z5479,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u37 Z1969 37),(R u57 Z3110 57)⟩,⟨⟨(R u91 Z554 91),Z4532,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1212,Z6895,Z1212,Z1212⟩,(R u108 Z2260 108),Z3309⟩,⟨⟨Z706,(R Z4791 u8 8),Z706,Z706⟩,⟨(R (R (R Z1472 u21 21) u25 25) u30 30),(R (R Z7171 u54 54) u118 118),(R (R (R Z1472 u21 21) u25 25) u30 30),(R (R (R Z1472 u21 21) u25 25) u30 30)⟩,Z2431,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5190,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1760,(R (R Z7656 u52 52) u116 116),Z1760,Z1760⟩,Z2858⟩,⟨⟨(R Z402 u104 104),Z4180,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1070 85),Z5670,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u57 Z2076 57),(R (R Z3183 u30 30) u54 54)⟩,⟨⟨Z593,Z4596,Z593,Z593⟩,⟨(R Z1252 u120 120),(R (R Z6942 u52 52) u116 116),(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2276,Z3351⟩,⟨⟨Z732,(R Z4852 u8 8),Z732,Z732⟩,⟨(R u94 Z1540 94),Z7259,(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u108 Z2468 108),Z3616⟩⟩,⟨⟨⟨Z182,Z3880,Z182,Z182⟩,⟨Z927,Z5325,Z927,Z927⟩,⟨Z1822,(R (R Z7759 u52 52) u116 116),Z1822,Z1822⟩,Z2946⟩,⟨⟨Z463,Z4308,Z463,Z463⟩,⟨(R u85 Z1127 85),Z5814,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 Z2147 108),Z3251⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨(R u91 Z1380 91),Z7026,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2333,Z3412⟩,⟨⟨Z759,(R Z4886 u8 8),Z759,Z759⟩,⟨(R u27 Z1565 27),Z7337,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2525 121),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z768,(R Z4901 u8 8),Z768,Z768⟩,⟨Z1577,Z7357,Z1577,Z1577⟩,Z2577⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,⟨Z933,Z5354,Z933,Z933⟩,⟨(R u108 Z1853 108),(R (R Z7766 u54 54) u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z478,Z4344,Z478,Z478⟩,⟨(R u94 Z1138 94),(R (R Z6727 u52 52) u116 116),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u108 Z2157 108),(R Z3263 u123 123)⟩,⟨⟨Z643,Z4728,Z643,Z643⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7033 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2348,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z799 u8 8),Z5090,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1632 u30 30),Z7424,(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R Z2646 u123 123)⟩,⟨⟨(R Z294 u69 69),(R Z4032 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z980 91),Z5428,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R (R (R (R Z7843 u52 52) u54 54) u116 116) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3052⟩,⟨⟨Z512,Z4464,Z512,Z512⟩,⟨(R u85 Z1188 85),(R (R Z6852 u52 52) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2222 u123 123),(R u56 Z3282 56)⟩,⟨⟨Z684,(R Z4767 u8 8),Z684,Z684⟩,⟨(R u91 Z1425 91),(R (R Z7134 u54 54) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2392,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z824,Z5135,Z824,Z824⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7486 u54 54) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2815 56)⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,⟨Z1026,Z5500,Z1026,Z1026⟩,(R u37 Z1974 37),(R u121 Z3136 121)⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨Z1229,Z6911,Z1229,Z1229⟩,(R u108 Z2265 108),(R Z3315 u120 120)⟩,⟨⟨(R u94 Z711 94),(R Z4804 u8 8),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1483 94),(R (R Z7185 u54 54) u118 118),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u40 Z2437 40),Z3574⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z890,Z5206,Z890,Z890⟩,⟨Z1773,Z7676,Z1773,Z1773⟩,(R u57 Z2915 57)⟩,⟨⟨(R u1 Z417 1),Z4220,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5705,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u121 Z2106 121),Z3196⟩,⟨⟨Z602,Z4620,Z602,Z602⟩,⟨(R Z1331 u25 25),(R (R Z6978 u52 52) u116 116),(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R u37 Z2291 37),Z3373⟩,⟨⟨Z742,(R Z4867 u8 8),Z742,Z742⟩,⟨(R u94 Z1547 94),Z7282,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u108 Z2480 108),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z5071,Z773,Z773⟩,⟨(R u91 Z1590 91),(R (R Z7367 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2590 u116 116) u118 118)⟩,⟨⟨Z192,(R Z3984 u8 8),Z192,Z192⟩,⟨(R u27 Z938 27),Z5383,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1881 37),(R (R Z7788 u54 54) u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z484,Z4384,Z484,Z484⟩,⟨Z1167,(R (R Z6760 u52 52) u116 116),Z1167,Z1167⟩,Z2161,Z3267⟩,⟨⟨(R Z666 u69 69),(R Z4752 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z7049 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2355 u38 38),Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z807,Z5095,Z807,Z807⟩,⟨Z1640,(R (R Z7431 u54 54) u118 118),Z1640,Z1640⟩,(R (R Z2722 u21 21) u54 54)⟩,⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z995,Z5451,Z995,Z995⟩,⟨(R u101 Z1940 101),(R (R (R (R Z7849 u52 52) u54 54) u116 116) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u27 Z528 27),Z4504,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1194,(R (R Z6874 u52 52) u116 116),Z1194,Z1194⟩,(R u108 Z2253 108),Z3294⟩,⟨⟨Z699,(R Z4776 u8 8),Z699,Z699⟩,⟨(R u91 Z1429 91),(R (R Z7159 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2406,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z828,Z5158,Z828,Z828⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7554 u54 54) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2824⟩,⟨⟨Z385,Z4148,Z385,Z385⟩,⟨Z1036,Z5508,Z1036,Z1036⟩,(R u101 Z1998 101),(R u121 Z3144 121)⟩,⟨⟨Z582,Z4572,Z582,Z582⟩,⟨Z1235,Z6917,Z1235,Z1235⟩,(R u108 Z2269 108),Z3321⟩,⟨⟨Z715,(R Z4811 u8 8),Z715,Z715⟩,⟨(R u94 Z1530 94),(R (R Z7199 u54 54) u118 118),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u40 Z2449 40),Z3591⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3873,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z898,Z5276,Z898,Z898⟩,⟨Z1812,(R (R Z7683 u52 52) u116 116),Z1812,Z1812⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4264,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1107,Z5767,Z1107,Z1107⟩,Z2134,Z3211⟩,⟨⟨(R u108 Z606 108),Z4652,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 Z1351 94),(R (R Z6998 u54 54) u118 118),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u101 Z2311 101),Z3380⟩,⟨⟨Z751,(R Z4875 u8 8),Z751,Z751⟩,⟨(R u94 Z1552 94),(R (R Z7290 u54 54) u118 118),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u57 Z2493 57),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,Z5079,Z777,Z777⟩,⟨(R u91 Z1597 91),(R (R Z7388 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2594⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4000 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z954 27),Z5389,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),(R (R Z7795 u54 54) u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z501,Z4416,Z501,Z501⟩,⟨(R u85 Z1177 85),Z6777,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2181,(R u56 Z3273 56)⟩,⟨⟨Z671,(R Z4758 u8 8),Z671,Z671⟩,⟨(R u27 Z1401 27),Z7062,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2378,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z813,Z5101,Z813,Z813⟩,⟨(R u94 Z1646 94),(R (R Z7458 u54 54) u118 118),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z324 u8 8),Z4084,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1011 u52 52),Z5472,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u40 (R u37 Z1960 37) 40),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u91 Z546 91),Z4524,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1205 56),(R (R Z6881 u54 54) u118 118),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u108 Z2257 108),Z3302⟩,⟨⟨(R u94 Z703 94),(R Z4783 u8 8),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R Z1468 u21 21) u25 25) u30 30),(R (R (R (R Z7167 u52 52) u54 54) u116 116) u118 118),(R (R (R Z1468 u21 21) u25 25) u30 30),(R (R (R Z1468 u21 21) u25 25) u30 30)⟩,Z2427,Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u1 Z840 1),Z5170,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1734 u38 38),(R (R Z7648 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2855 u120 120)⟩,⟨⟨Z393,Z4168,Z393,Z393⟩,⟨(R Z1040 u116 116),Z5579,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u56 (R u40 Z2028 40) 56),(R (R Z3180 u30 30) u54 54)⟩,⟨⟨(R Z590 u44 44),Z4587,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1249 u120 120),Z6932,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 Z2273 108),Z3337⟩,⟨⟨Z726,(R Z4842 u8 8),Z726,Z726⟩,⟨(R u94 Z1537 94),Z7251,(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u108 Z2462 108),Z3608⟩⟩,⟨⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z913,Z5315,Z913,Z913⟩,⟨Z1817,(R (R Z7737 u52 52) u116 116),Z1817,Z1817⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z455 u89 89),Z4288,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5788,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,Z2142,Z3240⟩,⟨⟨(R u108 Z610 108),Z4676,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1365 27),(R (R Z7023 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u101 Z2320 101),Z3386⟩,⟨⟨Z755,(R Z4882 u8 8),Z755,Z755⟩,⟨(R u27 Z1559 27),(R (R Z7304 u54 54) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2516 121),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z783,Z5085,Z783,Z783⟩,⟨(R Z1628 u30 30),(R (R Z7393 u52 52) u116 116),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2639⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4016 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z5416,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),(R (R (R (R Z7837 u52 52) u54 54) u116 116) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z508,Z4444,Z508,Z508⟩,⟨Z1182,(R (R Z6825 u52 52) u116 116),Z1182,Z1182⟩,(R u108 Z2198 108),(R u56 Z3278 56)⟩,⟨⟨Z676,(R Z4762 u8 8),Z676,Z676⟩,⟨(R u91 Z1421 91),(R (R Z7078 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2382,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z820,Z5112,Z820,Z820⟩,⟨Z1651,(R (R Z7479 u52 52) u116 116),Z1651,Z1651⟩,(R u56 Z2808 56)⟩,⟨⟨(R Z348 u69 69),Z4104,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1015 u52 52),Z5480,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),Z4536,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 Z1214 56),(R (R Z6897 u52 52) u116 116),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u108 Z2261 108),(R Z3311 u120 120)⟩,⟨⟨(R u94 Z707 94),(R Z4792 u8 8),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z7173,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,Z2432,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5191,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1761,(R (R Z7657 u54 54) u118 118),Z1761,Z1761⟩,(R u56 (R u40 Z2867 40) 56)⟩,⟨⟨(R Z403 u104 104),Z4184,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1073 85),Z5671,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u121 Z2093 121),(R (R Z3184 u30 30) u54 54)⟩,⟨⟨(R u108 Z595 108),Z4600,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1253 u120 120),(R (R Z6943 u54 54) u118 118),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u37 Z2278 37),Z3352⟩,⟨⟨Z733,(R Z4860 u8 8),Z733,Z733⟩,⟨(R u94 Z1541 94),(R (R Z7261 u52 52) u116 116),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2471,Z3619⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z929,Z5326,Z929,Z929⟩,⟨(R u40 Z1825 40),(R (R Z7760 u54 54) u118 118),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u57 Z2947 57)⟩,⟨⟨Z466,Z4312,Z466,Z466⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5815,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,Z2150,Z3257⟩,⟨⟨Z619,Z4700,Z619,Z619⟩,⟨(R u91 Z1381 91),(R (R Z7027 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2335,Z3415⟩,⟨⟨Z760,(R Z4887 u8 8),Z760,Z760⟩,⟨(R u27 Z1566 27),Z7338,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2529 121),Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22748 ok22748)
