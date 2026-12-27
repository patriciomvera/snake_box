import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s23506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144008871808172039) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 8855446079352376918102) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 990910674807488526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057856689)) (node (node (lf 1006739467) (lf 1144031961552699399) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 1022405086275698708) (lf 131403519221927) (lf 131403519221927)) (node (lf 1777753) (lf 1153030366324899862) (lf 1777753) (lf 1777753)) (lf 2056411)) (node (node (lf 12013756563) (lf 8486421102795223040044) (lf 12013756563) (lf 12013756563)) (node (lf 12819161239) (lf 1022413883576811558) (lf 12819161239) (lf 12819161239)) (node (lf 827491) (lf 936838887815708708) (lf 827491) (lf 827491)) (lf 3227943)) (node (node (lf 1812127759) (lf 8486511179185817124916) (lf 1812127759) (lf 1812127759)) (node (lf 1026932878448541828) (lf 1152999579327774732) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 109412288176133264657432618) (lf 3539301))) (node (node (node (lf 1335435) (lf 1008905279020367877) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9371981937213971415130) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 7010501419716539875348) (lf 62127843418129) (lf 62127843418129)) (lf 974947)) (node (node (lf 9887652990688889487364) (lf 1035951068523839584) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 124804636540950) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733373595) (lf 1153025968546758682) (lf 121510733373595) (lf 121510733373595)) (lf 1153061709118554302)) (node (node (lf 2214797335) (lf 8855464070661142249516) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 15234203704) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108474179749) (lf 1044926379994841126) (lf 128108474179749) (lf 128108474179749)) (lf 3211577)) (node (node (lf 15100813457) (lf 8043744288718243676218) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 855760899175579660) (lf 5436416071) (lf 5436416071)) (lf 1941613) (lf 3441009))) (node (node (node (lf 188423) (lf 918836587491065914) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 9372026979807314968678) (lf 33538124898341) (lf 33538124898341)) (node (lf 8855446076609772716176) (lf 7674728321559367811092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389566565)) (node (node (lf 1140973581) (lf 1135033558256893957) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 1022425977399590938) (lf 3959857203) (lf 3959857203)) (node (lf 1135030266232520908) (lf 1153018272367902752) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3162371)) (node (node (lf 50031738707987) (lf 9371783754641110941742) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 138004279394364) (lf 17114325179) (lf 17114325179)) (node (lf 1071984270166999206) (lf 104457765879864) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3293511)) (node (node (lf 55528357437477) (lf 9371981919621785370682) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 7010438366023221690382) (lf 14564335817) (lf 14564335817)) (lf 15906676941) (lf 3441021))) (node (node (node (lf 1187975) (lf 1008918475777507404) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 1022435872064864268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531287650886516756) (lf 6493974572352735019030) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 17248985321)) (node (node (lf 14026940557) (lf 8412499018511429255212) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 1022435873407041568) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709890961617) (lf 7969930276531855818784) (lf 123709890961617) (lf 123709890961617)) (lf 3195157)) (node (node (lf 14832377997) (lf 8264979113515059462196) (lf 14832377997) (lf 14832377997)) (node (lf 4765294659) (lf 1044959921408114758) (lf 4765294659) (lf 4765294659)) (node (lf 15638257865) (lf 120960238354492) (lf 15638257865) (lf 15638257865)) (lf 3227993)) (node (node (lf 8412526037914533249156) (lf 8486511192379956658252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 1153009475066789902) (lf 1679437) (lf 1679437)) (lf 17114718439) (lf 837764097616855084)))) (node (node (node (node (lf 155659) (lf 963865986695086126) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 9371972927815693402198) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898083468) (lf 5903633724897170210836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419314353)) (node (node (lf 9597722763) (lf 1008926172358901850) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 124804502355988) (lf 105015105872015) (lf 105015105872015)) (node (lf 12691792317210438467608) (lf 720660606801412122) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14020088513050675347516)) (node (node (lf 3556941843) (lf 8265105209906579554348) (lf 3556941843) (lf 3556941843)) (node (lf 12752044182) (lf 1022431475763118118) (lf 12752044182) (lf 12752044182)) (node (lf 1876195) (lf 855774093315112996) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 221199) (lf 8855464075059188760628) (lf 221199) (lf 221199)) (node (lf 12027736542807803314182) (lf 7674566187574735667212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1941707) (lf 3178857))) (node (node (node (lf 1597603) (lf 1026919680013271092) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 8486529217773582450784) (lf 11745468587) (lf 11745468587)) (node (lf 14027432137) (lf 1153012774004375572) (lf 14027432137) (lf 14027432137)) (lf 679987)) (node (node (lf 11610988683) (lf 1135030259721961479) (lf 11610988683) (lf 11610988683)) (node (lf 132503030849709) (lf 124809334931478) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224362949183415074970) (lf 1153040262198132762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105599)) (node (node (lf 5972893717) (lf 9372026947921477763116) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 124809065988152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 1153049059096592422) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359035)) (node (node (lf 1335331) (lf 9371909862027747311674) (lf 1335331) (lf 1335331)) (node (lf 5973286981) (lf 1153029266142167052) (lf 5973286981) (lf 5973286981)) (lf 7584194605) (lf 3424627))) (node (node (node (lf 1237127) (lf 1008908580038639674) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1022399588180606988) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 990906277163565076) (lf 6107619411) (lf 6107619411)) (lf 7852564533)) (node (node (lf 2214731789) (lf 1144040757645852679) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 1044959918455324698) (lf 12550840499) (lf 12550840499)) (node (lf 8523620439) (lf 1044923081459957792) (lf 8523620439) (lf 8523620439)) (lf 3383707)) (node (node (lf 12550627467) (lf 9371909855430677545006) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 1022431477373730878) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 140750239547448) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 88255274414891845003001860) (lf 8265105227498765598796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 8559964868217642598414) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 3359103))) (node (node (node (lf 1187973) (lf 1080976069681348684) (lf 1187973) (lf 1187973)) (node (lf 1062944631225090188) (lf 1022399588314824718) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401623) (lf 7231844335302459260950) (lf 5973401623) (lf 5973401623)) (lf 140753864818904)) (node (node (lf 1204243) (lf 8264952087519248678956) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 140754333990944) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709890896033) (lf 1153040262600785952) (lf 123709890896033) (lf 123709890896033)) (lf 3162391)) (node (node (lf 120957017735308) (lf 7896125296833490157620) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161584323) (lf 138003474939984) (lf 14161584323) (lf 14161584323)) (node (lf 16175145161) (lf 17181671484) (lf 16175145161) (lf 16175145161)) (lf 3359067)) (node (node (lf 10846892702916925472774) (lf 8486529206778466173004) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124497688531386436) (lf 792711603769704462) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114718383) (lf 981879285692973100)))) (node (node (node (node (lf 1138821) (lf 1080959577006932014) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 8412724223781565628506) (lf 7046897705) (lf 7046897705)) (node (lf 130855844004038) (lf 1153006176934510612) (lf 130855844004038) (lf 130855844004038)) (lf 9445818464107210014896)) (node (node (lf 10403045515) (lf 1135026961791287386) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 1022435872601735188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101272265) (lf 8560009910810986151962) (lf 15101272265) (lf 15101272265)) (lf 9445872513900345131228)) (node (node (lf 12147957909) (lf 8412697176895033917484) (lf 12147957909) (lf 12147957909)) (node (lf 1405154423310975000) (lf 124806381371440) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1876069) (lf 1044925280483246116) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 516119) (lf 9372026952319524274228) (lf 516119) (lf 516119)) (node (lf 127008023060679) (lf 7010501415318493364236) (lf 127008023060679) (lf 127008023060679)) (lf 1958091) (lf 3359083))) (node (node (node (lf 172037) (lf 1035926879268028468) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 8855473106447699329120) (lf 11745452195) (lf 11745452195)) (node (lf 16175079633) (lf 936830091722686484) (lf 16175079633) (lf 16175079633)) (lf 2007251)) (node (node (lf 13758505101) (lf 1035953265466703877) (lf 13758505101) (lf 13758505101)) (node (lf 11879686313) (lf 1022405086678351898) (lf 11879686313) (lf 11879686313)) (node (lf 15101305051) (lf 738678303845810208) (lf 15101305051) (lf 15101305051)) (lf 17249050849)) (node (node (lf 10268893333) (lf 9297969756748374245422) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 17181925432) (lf 68723570810925) (lf 68723570810925)) (node (lf 65427989127207) (lf 855780690384879664) (lf 65427989127207) (lf 65427989127207)) (lf 3506491)) (node (node (lf 11208532131) (lf 9371927876426256826426) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 5534689832924518449166) (lf 7047159881) (lf 7047159881)) (lf 8389501005) (lf 3252619))) (node (node (node (lf 204805) (lf 1135009369605242938) (lf 204805) (lf 204805)) (node (lf 90673421184014633310388236) (lf 1022408384273760268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698569923) (lf 5903651740395191353366) (lf 14698569923) (lf 14698569923)) (lf 2007221)) (node (node (lf 5436088337) (lf 1144046255204073479) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 1022413883174158368) (lf 1466531) (lf 1466531)) (node (lf 745559) (lf 972865486348320800) (lf 745559) (lf 745559)) (lf 3293449)) (node (node (lf 10805797013) (lf 8855446057362144362542) (lf 10805797013) (lf 10805797013)) (node (lf 17248428193) (lf 1044959920871243838) (lf 17248428193) (lf 17248428193)) (node (lf 62129454227497) (lf 17181671480) (lf 62129454227497) (lf 62129454227497)) (lf 3244369)) (node (node (lf 125905692565667) (lf 9371909871923351961676) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 6493974567954688507918) (lf 13758980291) (lf 13758980291)) (lf 8523751535) (lf 3473791))) (node (node (node (lf 1253521) (lf 1144026463994478599) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1022424877082640398) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 1153009475603660822) (lf 119311441748119) (lf 119311441748119)) (lf 17181769944)) (node (node (lf 1812127763) (lf 8264979109117012951084) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 1022424878559035428) (lf 134152566751396) (lf 134152566751396)) (node (lf 141302345441441) (lf 1153012775078117412) (lf 141302345441441) (lf 141302345441441)) (lf 3244321)) (node (node (lf 2214813711) (lf 8043744285419708792884) (lf 2214813711) (lf 2214813711)) (node (lf 6778560579) (lf 124809335472216) (lf 6778560579) (lf 6778560579)) (node (lf 893027) (lf 990910679236673616) (lf 893027) (lf 893027)) (lf 3539291)) (node (node (lf 11342766243) (lf 9372026965513663807564) (lf 11342766243) (lf 11342766243)) (node (lf 114912724082829) (lf 855761998687207438) (lf 114912724082829) (lf 114912724082829)) (lf 62129454063665) (lf 1026915281966759980)))) (node (node (node (node (lf 1204359) (lf 837768495663366196) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 9371954915616207143002) (lf 11879653541) (lf 11879653541)) (node (lf 130855843971214) (lf 990879888884105236) (lf 130855843971214) (lf 130855843971214)) (lf 9445818463007429755056)) (node (node (lf 13624369291) (lf 1144034161180262490) (lf 13624369291) (lf 13624369291)) (node (lf 26941189365801) (lf 140754333892628) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107521051) (lf 140747823579162) (lf 6107521051) (lf 6107521051)) (lf 1139548161054703836)) (node (node (lf 14429642899) (lf 8855446056262632734764) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1022435874480783408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280612) (lf 1153040262869221412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413)) (node (node (lf 1297089471455625232) (lf 8265060181606887161914) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15503909063) (lf 792710504258076684) (lf 15503909063) (lf 15503909063)) (lf 2056395) (lf 3506539))) (node (node (node (lf 1220741) (lf 1135006070465789959) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 9372026976508780085344) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579145) (lf 936830091722719252) (lf 132505178579145) (lf 132505178579145)) (lf 1859795)) (node (node (lf 3154255887) (lf 1135032459483644004) (lf 3154255887) (lf 3154255887)) (node (lf 16174686377) (lf 124804904976410) (lf 16174686377) (lf 16174686377)) (node (lf 139103322218701) (lf 792721499374354464) (lf 139103322218701) (lf 139103322218701)) (lf 17248952545)) (node (node (lf 14563942553) (lf 8264979110216524578862) (lf 14563942553) (lf 14563942553)) (node (lf 8523341883) (lf 124809065988156) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 7969876242132420296752) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490115)) (node (node (lf 8338730055520019054755) (lf 9298167921729048674362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 5903633721598635327502) (lf 15638012103) (lf 15638012103)) (lf 16980517101) (lf 3219847))) (node (node (node (lf 598041) (lf 981896877879017548) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 1022424876948422668) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650886631492) (lf 7674539171474529533974) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 8523800679)) (node (node (lf 11879456911) (lf 1144052852273938439) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1022421579755667488) (lf 1482805) (lf 1482805)) (node (lf 6510288977) (lf 7674728328156437577760) (lf 6510288977) (lf 6510288977)) (lf 3260685)) (node (node (lf 14832328853) (lf 9371981913024715604014) (lf 14832328853) (lf 14832328853)) (node (lf 140750240481440) (lf 124809335308356) (lf 140750240481440) (lf 140750240481440)) (node (lf 15638257893) (lf 1044942872669356092) (lf 15638257893) (lf 15638257893)) (lf 3473749)) (node (node (lf 125906229469349) (lf 8855419052257054507084) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794251) (lf 7231844330904412749838) (lf 1794251) (lf 1794251)) (lf 16175194343) (lf 131950321729543))) (node (node (node (lf 1646745) (lf 1008923973335646294) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 124809334865934) (lf 105015240155307) (lf 105015240155307)) (node (lf 118761685926038) (lf 855766396733685782) (lf 118761685926038) (lf 118761685926038)) (lf 1007707)) (node (node (lf 14161191059) (lf 7896125292435443646508) (lf 14161191059) (lf 14161191059)) (node (lf 134152566636692) (lf 124809335046180) (lf 134152566636692) (lf 134152566636692)) (node (lf 1153045214430691488) (lf 8560081973902582349860) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3227941)) (node (node (lf 4228128791) (lf 8412697181293080428596) (lf 4228128791) (lf 4228128791)) (node (lf 125907840344261) (lf 5534662810227242549260) (lf 125907840344261) (lf 125907840344261)) (lf 909387) (lf 3391845)) (node (node (lf 15503581351) (lf 8855419057754612645974) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323533) (lf 1153029266276384782) (lf 130306155323533) (lf 130306155323533)) (lf 13577312605488510795824) (lf 1080958477495304236))))) (node (node (node (node (node (lf 548869) (lf 810743599364210734) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 9298167937122211463254) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 1153040261392826382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419347121)) (node (node (lf 1812045835) (lf 1144031962157006934) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 1022407285298987028) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510288983) (lf 1153040261929697302) (lf 6510288983) (lf 6510288983)) (lf 2056379)) (node (node (lf 14161240211) (lf 8855355984270085161004) (lf 14161240211) (lf 14161240211)) (node (lf 12752142502) (lf 124805710315558) (lf 12752142502) (lf 12752142502)) (node (lf 843875) (lf 120957285367844) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 4228079639) (lf 8855446060660679245876) (lf 4228079639) (lf 4228079639)) (node (lf 1026932878649892996) (lf 6493920523659648335884) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1958125) (lf 3359079))) (node (node (node (lf 1597579) (lf 1008905281503756340) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 9298239996915272777818) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 7674584206371291693076) (lf 62128917192777) (lf 62128917192777)) (lf 974931)) (node (node (lf 9887797105876965343236) (lf 1080987063388209157) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91882494582086001678942224) (lf 1022424877619511318) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1126020867820241098) (lf 990899680496353306) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 140204511707326)) (node (node (lf 3825410071) (lf 9298185928430976794668) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078618) (lf 16844816440) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497435301) (lf 140748628885542) (lf 130307497435301) (lf 130307497435301)) (lf 3227961)) (node (node (lf 1843361) (lf 8265105217603160948794) (lf 1843361) (lf 1843361)) (node (lf 5973286983) (lf 120955674787852) (lf 5973286983) (lf 5973286983)) (lf 7584194661) (lf 3457393))) (node (node (node (lf 319495) (lf 963872583764852794) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 9372081023002843512934) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8560172037099036901396) (lf 1728595) (lf 1728595)) (lf 1024117)) (node (node (lf 2214731791) (lf 1135033558861054054) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 1022431474957811738) (lf 3557187619) (lf 3557187619)) (node (lf 6510305367) (lf 87964957212704) (lf 6510305367) (lf 6510305367)) (lf 3227907)) (node (node (lf 50031738707979) (lf 7896125293534955274286) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564847) (lf 17181728828) (lf 1564847) (lf 1564847)) (node (lf 8781695141208057757862) (lf 114354578489400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342663)) (node (node (lf 55528894308389) (lf 9372026955618059157562) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 7231799294908138962958) (lf 15638077641) (lf 15638077641)) (lf 15906676909) (lf 3473789))) (node (node (node (lf 1253511) (lf 1026932874152804428) (lf 1253511) (lf 1253511)) (node (lf 1062946280693907620) (lf 124809334849548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 720658407509721110) (lf 1761367) (lf 1761367)) (lf 17248985305)) (node (node (lf 11879587985) (lf 9371729710346070769708) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 124809335013408) (lf 31339638464533) (lf 31339638464533)) (node (lf 141302345474265) (lf 990906277968871456) (lf 141302345474265) (lf 141302345474265)) (lf 3277077)) (node (node (lf 14832279693) (lf 8412553066105004310580) (lf 14832279693) (lf 14832279693)) (node (lf 97322144410151951708749891) (lf 140754334302278) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175145189) (lf 140751447654460) (lf 16175145189) (lf 16175145189)) (lf 3277145)) (node (node (lf 8412526040113556504708) (lf 8855446073854818779212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 738668408241160206) (lf 44535388921869) (lf 44535388921869)) (lf 1958119) (lf 918828890909671468)))) (node (node (node (node (lf 286731) (lf 1026916381478387758) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 9298239994716249522262) (lf 7046766629) (lf 7046766629)) (node (lf 14027415695) (lf 675621311724306452) (lf 14027415695) (lf 14027415695)) (lf 132506789224625)) (node (node (lf 10403029131) (lf 1026940570734198874) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1022424877485293588) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101272279) (lf 7010483408616565243930) (lf 15101272279) (lf 15101272279)) (lf 1711436586065756220)) (node (node (lf 3556974613) (lf 8412679162496524402732) (lf 3556974613) (lf 3556974613)) (node (lf 1405154423310975000) (lf 124809335062566) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892579) (lf 882795691481989156) (lf 1892579) (lf 1892579)) (lf 3522861)) (node (node (lf 516123) (lf 9298185932829023305780) (lf 516123) (lf 516123)) (node (lf 12027736550504451858438) (lf 1153009474932572172) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1941675) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285319) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 8855464099248444571744) (lf 11611234467) (lf 11611234467)) (node (lf 15101206733) (lf 7231916391796985692180) (lf 15101206733) (lf 15101206733)) (lf 111830139851395718072385586)) (node (node (lf 13758472331) (lf 1144037459580928096) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 138003474464790) (lf 11879702697) (lf 11879702697)) (node (lf 1126020317460381850) (lf 140752253567002) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304358904033)) (node (node (lf 3825475609) (lf 9372080991117006307372) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 15235514424) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003056068993060733092) (lf 96761050234928) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 2617548835) (lf 8265123232001670463546) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 1153035863212032012) (lf 7047028805) (lf 7047028805)) (lf 8389501029) (lf 3473779))) (node (node (node (lf 1368199) (lf 1026922978548154426) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 1022401787203895308) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 1153035863748902932) (lf 14698602707) (lf 14698602707)) (lf 958517)) (node (node (lf 3288473613) (lf 1135039056419192944) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 140752723329050) (lf 12148170915) (lf 12148170915)) (node (lf 794711) (lf 140748226232352) (lf 794711) (lf 794711)) (lf 3211529)) (node (node (lf 14698111115) (lf 8265123225404600696878) (lf 14698111115) (lf 14698111115)) (node (lf 12819243169) (lf 1022435875420307518) (lf 12819243169) (lf 12819243169)) (node (lf 57731273498697) (lf 140750642249784) (lf 57731273498697) (lf 57731273498697)) (lf 3490125)) (node (node (lf 88255274414894044227608580) (lf 8486466156383682871372) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107537483) (lf 1153003977508569102) (lf 6107537483) (lf 6107537483)) (lf 9298240007367613317292) (lf 3383707))) (node (node (node (lf 1253509) (lf 1135019265209892940) (lf 1253509) (lf 1253509)) (node (lf 1062946280693858444) (lf 1022405085873045518) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106488855) (lf 7674566193072293806102) (lf 48934106488855) (lf 48934106488855)) (lf 17181868264)) (node (node (lf 1543675923) (lf 8412526040109193527340) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1022413883442593828) (lf 99517816152213) (lf 99517816152213)) (node (lf 141302345474209) (lf 140752253616160) (lf 141302345474209) (lf 141302345474209)) (lf 3211543)) (node (node (lf 120956615032972) (lf 8043699249423435006004) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161600707) (lf 1044959922079203408) (lf 14161600707) (lf 14161600707)) (node (lf 16175145129) (lf 140753058463804) (lf 16175145129) (lf 16175145129)) (lf 3440987)) (node (node (lf 88859811084653856798556166) (lf 9371972922318135263308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12248998395249496195084) (lf 7674638246268285353998) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1958063) (lf 1008900880973791237)))) (node (node (node (node (lf 1204357) (lf 1135002772535476270) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 8486511200076538052698) (lf 11342766245) (lf 11342766245)) (node (lf 114362766901390) (lf 6051252713483388846100) (lf 114362766901390) (lf 114362766901390)) (lf 8892402629997261095088)) (node (node (lf 11476787339) (lf 1144034160575987717) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 124809334915092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101272217) (lf 1153009475872096282) (lf 15101272217) (lf 15101272217)) (lf 1153060609606975724)) (node (node (lf 810731505810817156) (lf 9371927868729675431980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 124806381404208) (lf 1531963) (lf 1531963)) (node (lf 59930430971941) (lf 140748494700580) (lf 59930430971941) (lf 59930430971941)) (lf 3211569)) (node (node (lf 516111) (lf 9372080995515052818484) (lf 516111) (lf 516111)) (node (lf 14430036163) (lf 7231862344203410636812) (lf 14430036163) (lf 14430036163)) (lf 1958059) (lf 3391851))) (node (node (node (lf 303109) (lf 1035926877187244039) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 9298194964217533874272) (lf 12550791339) (lf 12550791339)) (node (lf 15101206673) (lf 120956211626004) (lf 15101206673) (lf 15101206673)) (lf 2007219)) (node (node (lf 13758734477) (lf 1035953267547095140) (lf 13758734477) (lf 13758734477)) (node (lf 11879686289) (lf 1022407285701640218) (lf 11879686289) (lf 11879686289)) (node (lf 139103053766861) (lf 1153011675298037792) (lf 139103053766861) (lf 139103053766861)) (lf 2105597)) (node (node (lf 10805780631) (lf 9371756733043346669614) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 124807320944700) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 120958090706992) (lf 57731273252903) (lf 57731273252903)) (lf 3522875)) (node (node (lf 11476967587) (lf 8412724206189379584058) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 5903624714399380570126) (lf 13490512069) (lf 13490512069)) (lf 8389500973) (lf 3309943))) (node (node (node (lf 335877) (lf 1144016568860000314) (lf 335877) (lf 335877)) (node (lf 90673421238059478307651596) (lf 1022413881831981068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569875) (lf 6493947550754970746902) (lf 14698569875) (lf 14698569875)) (lf 16980549861)) (node (node (lf 5436219409) (lf 1144046255808168048) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 124805307629600) (lf 1466515) (lf 1466515)) (node (lf 1040475) (lf 120957016965152) (lf 1040475) (lf 1040475)) (lf 3326217)) (node (node (lf 10805797005) (lf 9298167915131978907694) (lf 10805797005) (lf 10805797005)) (node (lf 12752126112) (lf 1022425980218163268) (lf 12752126112) (lf 12752126112)) (node (lf 13282128667113555558440) (lf 140753058463800) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260753)) (node (node (lf 125906229436579) (lf 8265123241897275113548) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698520779) (lf 720654009463209998) (lf 14698520779) (lf 14698520779)) (lf 7584210991) (lf 3539327))) (node (node (node (lf 1384593) (lf 981902375437156438) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1022425976594284558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 1153011674626949142) (lf 119311441649815) (lf 119311441649815)) (lf 2056315)) (node (node (lf 10134659219) (lf 8412553061706957799468) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 1130511269615927332) (lf 134152566751380) (lf 134152566751380)) (node (lf 141302345375905) (lf 792723698129174564) (lf 141302345375905) (lf 141302345375905)) (lf 3359011)) (node (node (lf 4228128795) (lf 8265105214304626065460) (lf 4228128795) (lf 4228128795)) (node (lf 6778593349) (lf 127558584336488) (lf 6778593349) (lf 6778593349)) (node (lf 893003) (lf 140752254009424) (lf 893003) (lf 893003)) (lf 3318163)) (node (node (lf 11745435815) (lf 9372081008709192351820) (lf 11745435815) (lf 11745435815)) (node (lf 121510062301381) (lf 120955809005582) (lf 121510062301381) (lf 121510062301381)) (lf 13577312605488510992464) (lf 1026915282100977708)))) (node (node (node (node (lf 1335431) (lf 918833288956182580) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 8855464095949909688410) (lf 15637749925) (lf 15637749925)) (node (lf 130855441318030) (lf 1153009475469443092) (lf 130855441318030) (lf 130855441318030)) (lf 974965)) (node (node (lf 7453250302387237781643) (lf 1026943869269082208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1022405086409916438) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765696388194831515674) (lf 120956614311962) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2089087)) (node (node (lf 963853893275631750) (lf 9298167914032467279916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 124809335144496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076771388835266596) (lf 792724797640802342) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565)) (node (node (lf 1319065) (lf 8412634134196832010298) (lf 1319065) (lf 1319065)) (node (lf 8486466154191170060422) (lf 7010555458514021908492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056363) (lf 3285391))) (node (node (node (lf 1351813) (lf 1144013269854748677) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 9372081019704308629600) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353741) (lf 120956211658772) (lf 132506252353741) (lf 132506252353741)) (lf 1859763)) (node (node (lf 11745222795) (lf 1144039658604183652) (lf 11745222795) (lf 11745222795)) (node (lf 16174686353) (lf 124804905009178) (lf 16174686353) (lf 16174686353)) (node (lf 15101305037) (lf 7231916398394055458848) (lf 15101305037) (lf 15101305037)) (lf 2105585)) (node (node (lf 972865490711134356) (lf 8412553062806469427246) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8523341871) (lf 15235514428) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 1153029268558086192) (lf 131407277777063) (lf 131407277777063)) (lf 3162439)) (node (node (lf 1351717) (lf 9371954898024021098554) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 6493929531958414721038) (lf 14027399365) (lf 14027399365)) (lf 16175177933) (lf 3375485))) (node (node (node (lf 598057) (lf 1008918473160097797) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 1130511268005314572) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257321074708) (lf 990876590483390486) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 8523800663)) (node (node (lf 14026940559) (lf 6641611587432091074604) (lf 14026940559) (lf 14026940559)) (node (lf 33538661834789) (lf 1022424878290599968) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288929) (lf 7969876233336327274528) (lf 6510288929) (lf 6510288929)) (lf 3293453)) (node (node (lf 14832328845) (lf 9372026949020989390894) (lf 14832328845) (lf 14832328845)) (node (lf 140750240481440) (lf 1044959921273897028) (lf 140750240481440) (lf 140750240481440)) (node (lf 128108608659657) (lf 140750642249788) (lf 128108608659657) (lf 128108608659657)) (lf 3490133)) (node (node (lf 125906229502117) (lf 9298140910026889052236) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663115) (lf 7674566188674247294990) (lf 1663115) (lf 1663115)) (lf 17114734831) (lf 783720902088310828))) (node (node (node (lf 1646761) (lf 1035945568885194757) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 1044959917650018318) (lf 97318524510351) (lf 97318524510351)) (node (lf 972895731106496662) (lf 120956345876502) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007675)) (node (node (lf 10403111059) (lf 8043699245025388494892) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 1044959919126413348) (lf 12819259559) (lf 12819259559)) (node (lf 1153045214430625952) (lf 1153018272636338212) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3260709)) (node (node (lf 270359) (lf 8855419039062914973748) (lf 270359) (lf 270359)) (node (lf 918844288368394372) (lf 5903597691702104670220) (lf 918844288368394372) (lf 918844288368394372)) (lf 909355) (lf 3424613)) (node (node (lf 8486285992611741450374) (lf 9298140915524447191126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960629957) (lf 1153030365788028942) (lf 130306960629957) (lf 130306960629957)) (lf 13577312604388730732592) (lf 1135001673023848492))))) (node (node (node (node (node (lf 155655) (lf 837765197128482862) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 9371954913417183887446) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132620) (lf 140752253468686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057660081)) (node (node (lf 2885787659) (lf 1008926169741606917) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221903) (lf 1022413882368851988) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510288969) (lf 140752253534230) (lf 6510288969) (lf 6510288969)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 9371864818334892130348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12752142486) (lf 1022424878693253158) (lf 12752142486) (lf 12752142486)) (node (lf 811075) (lf 1044925280483213348) (lf 811075) (lf 811075)) (lf 3375405)) (node (node (lf 221207) (lf 9298167918430513791028) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1153002877862707212) (lf 1630279) (lf 1630279)) (lf 1941731) (lf 3424615))) (node (node (node (lf 1335443) (lf 1008905279020367879) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 9372026973210245202010) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632368042000) (lf 990882087907393556) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 974899)) (node (node (lf 9887797121270329483268) (lf 1135030259721961477) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 1022431474689376278) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1126020867820241050) (lf 1153035864151556122) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249067261)) (node (node (lf 2214797333) (lf 9371972904725949218860) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998013082) (lf 124807723647032) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229124) (lf 120957419618342) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277113)) (node (node (lf 15100813465) (lf 8486466146488078221370) (lf 15100813465) (lf 15100813465)) (node (lf 7047028807) (lf 140746884087820) (lf 7047028807) (lf 7047028807)) (lf 8389533805) (lf 3482023))) (node (node (node (lf 581639) (lf 981886982274367546) (lf 581639) (lf 581639)) (node (lf 33538124898317) (lf 9372081028500401651824) (lf 33538124898317) (lf 33538124898317)) (node (lf 712787) (lf 1153029266679037972) (lf 712787) (lf 712787)) (lf 8389566517)) (node (node (lf 3288473615) (lf 1144040757645852677) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 1022435873004388378) (lf 3557187603) (lf 3557187603)) (node (lf 8523620443) (lf 855771894291824672) (lf 8523620443) (lf 8523620443)) (lf 3416479)) (node (node (lf 12550627475) (lf 9371864819434403758126) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 17181925436) (lf 2089151) (lf 2089151)) (node (lf 1071983720075411622) (lf 14764441656) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375437)) (node (node (lf 55528894341157) (lf 9372080998813587701818) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 7674521152677973508110) (lf 15638143177) (lf 15638143177)) (lf 16980484301) (lf 3506557))) (node (node (node (lf 1384583) (lf 1035940071326973957) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 1044959917515800588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973401671) (lf 720658407778156566) (lf 5973401671) (lf 5973401671)) (lf 16443580633)) (node (node (lf 14027071633) (lf 7527082324569524437036) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 1044959918857977888) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890961569) (lf 1153035864554209312) (lf 123709890961569) (lf 123709890961569)) (lf 3293461)) (node (node (lf 87971266199692) (lf 8855274923874838855732) (lf 87971266199692) (lf 87971266199692)) (node (lf 13356277955) (lf 1022435876628267088) (lf 13356277955) (lf 13356277955)) (node (lf 15638241481) (lf 120960775290940) (lf 15638241481) (lf 15638241481)) (lf 3293529)) (node (node (lf 8412526040113757855876) (lf 9298167931624653324364) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 42336231399437) (lf 1153011674090078222) (lf 42336231399437) (lf 42336231399437)) (lf 16040911023) (lf 918828891043889196)))) (node (node (node (node (lf 286739) (lf 1035923578652311557) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 9372026971011221946454) (lf 3825606697) (lf 3825606697)) (node (lf 14027382927) (lf 1153003977911222292) (lf 14027382927) (lf 14027382927)) (lf 141303419117745)) (node (node (lf 11476770955) (lf 1035947767908483077) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1130511268542185492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564384969) (lf 7674566195271317061658) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675347516)) (node (node (lf 10182836929063844724740) (lf 9371909854331165917228) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 171527639564328) (lf 1044959919260631078) (lf 171527639564328) (lf 171527639564328)) (node (lf 1859779) (lf 936838887815741476) (lf 1859779) (lf 1859779)) (lf 3359023)) (node (node (lf 4228046863) (lf 9371972909123995729972) (lf 4228046863) (lf 4228046863)) (node (lf 14430052551) (lf 6493992581253686394892) (lf 14430052551) (lf 14430052551)) (lf 1958115) (lf 3309929))) (node (node (node (lf 1089541) (lf 1026919680147488820) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 9298185957018279116896) (lf 12550774955) (lf 12550774955)) (node (lf 16174948557) (lf 1153018271562596372) (lf 16174948557) (lf 16174948557)) (lf 2056437)) (node (node (lf 112711552835723) (lf 1144037459110920199) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 1044959918186889238) (lf 11879702673) (lf 11879702673)) (node (lf 123709890977997) (lf 1153049058291286042) (lf 123709890977997) (lf 123709890977997)) (lf 17249067233)) (node (node (lf 5972959257) (lf 8043591159733843034158) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 127558583386168) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074083391570215076) (lf 1044931877552980016) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 2885984291) (lf 8486484160886587736122) (lf 2885984291) (lf 2885984291)) (node (lf 5973352521) (lf 1153040261258608652) (lf 5973352521) (lf 5973352521)) (lf 7315693645) (lf 3506547))) (node (node (node (lf 1630343) (lf 1026922978682372154) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 1022405085738827788) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 140752253517844) (lf 14430134467) (lf 14430134467)) (lf 2072821)) (node (node (lf 5435957261) (lf 1144046255204073477) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1022407286104293408) (lf 12148170899) (lf 12148170899)) (node (lf 1040481) (lf 855771894291857440) (lf 1040481) (lf 1040481)) (lf 3227913)) (node (node (lf 14698373275) (lf 9371927869829187059758) (lf 14698373275) (lf 14698373275)) (node (lf 17248542897) (lf 124809335259198) (lf 17248542897) (lf 17248542897)) (node (lf 62129454243881) (lf 120960238354488) (lf 62129454243881) (lf 62129454243881)) (lf 3539277)) (node (node (lf 125905424130211) (lf 8855401037858544992332) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107521035) (lf 5903651735997144842254) (lf 6107521035) (lf 6107521035)) (lf 1957999) (lf 3408255))) (node (node (node (lf 1384581) (lf 1144026463994478597) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 1022408384407977998) (lf 1433647) (lf 1433647)) (node (lf 5839052823) (lf 990879889018322966) (lf 5839052823) (lf 5839052823)) (lf 17181868248)) (node (node (lf 1812111379) (lf 9371756731943835041836) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 124805576065060) (lf 134702322458773) (lf 134702322458773)) (node (lf 141302345441489) (lf 1153049058693939232) (lf 141302345441489) (lf 141302345441489)) (lf 3293463)) (node (node (lf 120957017686156) (lf 8265060178308352278580) (lf 120957017686156) (lf 120957017686156)) (node (lf 8338874188302428700867) (lf 140752723771472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8855486620552901755048) (lf 140752253861950) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473755)) (node (node (lf 10847144904496058220550) (lf 8855473095452583051340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 1153018271159943182) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1974385) (lf 1008900883457245228)))) (node (node (node (node (lf 1335429) (lf 1144009971790233646) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 8855446081551400173658) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074081079438) (lf 720657307998093332) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9445818464107209818288)) (node (node (lf 13624270987) (lf 1144034161046044762) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1044959918052671508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008925627905540248) (lf 1153011674895384602) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153060609606975708)) (node (node (lf 10256777027746147745798) (lf 8412724198492798189612) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 1022424879364341808) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731139018789) (lf 1153025969217847332) (lf 57731139018789) (lf 57731139018789)) (lf 3244337)) (node (node (lf 1318945) (lf 7896125300132025040954) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 1153011673955860492) (lf 15503777987) (lf 15503777987)) (lf 1859787) (lf 3441003))) (node (node (node (lf 565253) (lf 1080962875541815348) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 9371981940512506298464) (lf 11745452171) (lf 11745452171)) (node (lf 16174948497) (lf 140747420925972) (lf 16174948497) (lf 16174948497)) (lf 2056403)) (node (node (lf 7527046280383705464964) (lf 1080989263820882020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 1022408385213284378) (lf 16174686381) (lf 16174686381)) (node (lf 14832853197) (lf 1153012774809681952) (lf 14832853197) (lf 14832853197)) (lf 17249050865)) (node (node (lf 14563877015) (lf 7527109347266800336942) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 124807723647036) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 140749300006960) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 12013838499) (lf 8486511182484352008250) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 1153002877996924942) (lf 14027399367) (lf 14027399367)) (lf 7315497005) (lf 3449251))) (node (node (node (lf 335889) (lf 963882479369502796) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 124803965452300) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981902380672499858) (lf 693636810013884438) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980549813)) (node (node (lf 9731956877) (lf 1144052852273938437) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 137999447162912) (lf 12550824099) (lf 12550824099)) (node (lf 1040471) (lf 140748226265120) (lf 1040471) (lf 1040471)) (lf 3195149)) (node (node (lf 14832378011) (lf 9371954891426951331886) (lf 14832378011) (lf 14832378011)) (node (lf 17181425840) (lf 1022431477776384068) (lf 17181425840) (lf 17181425840)) (node (lf 13282160193960348811304) (lf 140750239547452) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375445)) (node (node (lf 99517413531813) (lf 8412697194487219961932) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 720654009731645454) (lf 13758980235) (lf 13758980235)) (lf 8523735143) (lf 95666437472263))) (node (node (node (lf 1646737) (lf 981902375571374166) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 1022431474152505358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 1153012774138593302) (lf 118211661586583) (lf 118211661586583)) (lf 1024123)) (node (node (lf 10403094675) (lf 8855274919476792344620) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 1022431475628900388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1153045214430691536) (lf 792723698397610020) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3178789)) (node (node (lf 270363) (lf 9371909858729212428340) (lf 270363) (lf 270363)) (node (lf 6778626117) (lf 17181728988) (lf 6778626117) (lf 6778626117)) (node (lf 892971) (lf 140752254074968) (lf 892971) (lf 892971)) (lf 3514795)) (node (node (lf 11745419427) (lf 8265123247394833252438) (lf 11745419427) (lf 11745419427)) (node (lf 114912724033677) (lf 140747018305550) (lf 114912724033677) (lf 114912724033677)) (lf 13577312605488510992432) (lf 1035922479140667397)))) (node (node (node (node (lf 1597575) (lf 981883683739484212) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 9298185953719744233562) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 6493992585651732906004) (lf 1712209) (lf 1712209)) (lf 958547)) (node (node (lf 1155085) (lf 1026943869403299936) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1022408384944848918) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510733439179) (lf 140747823611930) (lf 121510733439179) (lf 121510733439179)) (lf 14093884496544902529086)) (node (node (lf 1253401) (lf 9371954890327439704108) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 1044959919931719728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 130307766132901) (lf 8560081975002093977638) (lf 130307766132901) (lf 130307766132901)) (lf 3473717)) (node (node (lf 15100813465) (lf 8855355991966666555450) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1153018271025725452) (lf 1646665) (lf 1646665)) (lf 1663147) (lf 3375473))) (node (node (node (lf 1613957) (lf 1144013270325116980) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 9372026978707803340900) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 140747420958740) (lf 123709085556881) (lf 123709085556881)) (lf 1728691)) (node (node (lf 783705509597364358) (lf 1144039658738401380) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 1022421579353014298) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16980386013) (lf 7674638256163890004000) (lf 16980386013) (lf 16980386013)) (lf 2105569)) (node (node (lf 1269787) (lf 8855274920576303972398) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 16846127164) (lf 1564859) (lf 1564859)) (node (lf 128108608413863) (lf 140752253747248) (lf 128108608413863) (lf 128108608413863)) (lf 3227975)) (node (node (lf 29140078338083) (lf 8855464078357723643962) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 675618013189423118) (lf 14564270277) (lf 14564270277)) (lf 16175177901) (lf 3391869))) (node (node (node (lf 79791760605869320014184452) (lf 1008918475643289676) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1022425976460066828) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531287650886631444) (lf 8559982887014198624278) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 7986798679)) (node (node (lf 10805715085) (lf 7527055302971760164908) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 1022425977802244128) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510223393) (lf 1153029267484344352) (lf 6510223393) (lf 6510223393)) (lf 3326221)) (node (node (lf 10805747853) (lf 9372080992216517935150) (lf 10805747853) (lf 10805747853)) (node (lf 17181311136) (lf 140752723673156) (lf 17181311136) (lf 17181311136)) (node (lf 16175145191) (lf 140750776483900) (lf 16175145191) (lf 16175145191)) (lf 3178841)) (node (node (lf 6641602578041397330052) (lf 9371927886321861476428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 990879888481452046) (lf 14698504387) (lf 14698504387)) (lf 1974511) (lf 810742499852582956))) (node (node (node (lf 7379454317793767374980) (lf 1035945570965700694) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 140752723230734) (lf 105015240155303) (lf 105015240155303)) (node (lf 118761685827734) (lf 140747555176470) (lf 118761685827734) (lf 118761685827734)) (lf 2072827)) (node (node (lf 12013723795) (lf 8265060173910305767468) (lf 12013723795) (lf 12013723795)) (node (lf 12819259543) (lf 140752723410980) (lf 12819259543) (lf 12819259543)) (node (lf 1153045214162190496) (lf 90163980468260) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3309861)) (node (node (lf 270351) (lf 9371927873127721943092) (lf 270351) (lf 270351)) (node (lf 8412634141899923931268) (lf 639588116927201292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811051) (lf 3457381)) (node (node (lf 1384489) (lf 9371927891819419615318) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 990906276760911886) (lf 121509793800333) (lf 121509793800333)) (lf 132507192074417) (lf 1144008871808172037))))) (node (node (node (node (node (lf 286727) (lf 918829990421299246) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 8486529212276024311894) (lf 3288670245) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 1153049057485979662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419314385)) (node (node (lf 5033271307) (lf 1008926172224684122) (lf 5033271307) (lf 5033271307)) (node (lf 105015105904783) (lf 124804502323220) (lf 105015105904783) (lf 105015105904783)) (node (lf 6510288921) (lf 6493974574551758274586) (lf 6510288921) (lf 6510288921)) (lf 1711436586065756268)) (node (node (lf 1220629) (lf 8043744281021662281772) (lf 1220629) (lf 1220629)) (node (lf 11946737814) (lf 1022425978204897318) (lf 11946737814) (lf 11946737814)) (node (lf 811043) (lf 140748494667812) (lf 811043) (lf 811043)) (lf 3440941)) (node (node (lf 4228079631) (lf 9371954894725486215220) (lf 4228079631) (lf 4228079631)) (node (lf 12027664485213765386246) (lf 5903633720499123699724) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2056429) (lf 3457383))) (node (node (node (lf 1597587) (lf 1008905281637974068) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 9372081016405773746266) (lf 3959808043) (lf 3959808043)) (node (lf 12396716473473078722576) (lf 1153011674492731412) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 811059)) (node (node (lf 95117487743115) (lf 1135030260326170720) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 1022435872735952918) (lf 11879702701) (lf 11879702701)) (node (lf 1126020867820175514) (lf 990910675612794906) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 17249067249)) (node (node (lf 3825410069) (lf 9371981911925203976236) (lf 3825410069) (lf 3825410069)) (node (lf 1126002723126591642) (lf 124808529051704) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074085041039229092) (lf 140748628918310) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309881)) (node (node (lf 15100813457) (lf 8855401027962940342330) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 1153025967607234572) (lf 5436416069) (lf 5436416069)) (lf 7584194637) (lf 3359091))) (node (node (node (lf 1171591) (lf 1008908577555300357) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 1022395190134030348) (lf 33538393350181) (lf 33538393350181)) (node (lf 745555) (lf 1153030366190682132) (lf 745555) (lf 745555)) (lf 958565)) (node (node (lf 5435957263) (lf 1144040758115811430) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 124809334964250) (lf 1482931) (lf 1482931)) (node (lf 794715) (lf 120957016932384) (lf 794715) (lf 794715)) (lf 3514795)) (node (node (lf 14698111123) (lf 8265105211006091182126) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 1022424880303865918) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 17180360760) (lf 1908841) (lf 1908841)) (lf 3440973)) (node (node (lf 88253503491431971867082756) (lf 8043744298613848326220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443769540) (lf 990874390923231246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980484269) (lf 3539325))) (node (node (node (lf 1646727) (lf 1035940073407561804) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907596) (lf 1022398488803180558) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7986683991) (lf 7010483406417541988374) (lf 7986683991) (lf 7986683991)) (lf 17248887001)) (node (node (lf 14027202705) (lf 8043591158634331406380) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 140752723378208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 141302345474257) (lf 990910676015448096) (lf 141302345474257) (lf 141302345474257)) (lf 3326229)) (node (node (lf 120957017735316) (lf 9371783757939645825076) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624713411) (lf 124809335406672) (lf 13624713411) (lf 13624713411)) (node (lf 15638241449) (lf 140751984590908) (lf 15638241449) (lf 15638241449)) (lf 3342681)) (node (node (lf 1368103) (lf 9371954907919625748556) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1153012773601722382) (lf 44535388872717) (lf 44535388872717)) (lf 2089199) (lf 963864887183458348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035923580733145134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 9372081014206750490710) (lf 7046832169) (lf 7046832169)) (node (lf 16040730767) (lf 990876590349172756) (lf 16040730767) (lf 16040730767)) (lf 9445818464107210014928)) (node (node (lf 13624254603) (lf 1035947769988956250) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1022431474555158548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384921) (lf 990879889286758426) (lf 14564384921) (lf 14564384921)) (lf 1711436585663037500)) (node (node (lf 12147925139) (lf 8265123224305089069100) (lf 12147925139) (lf 12147925139)) (node (lf 171527639466008) (lf 140754334040102) (lf 171527639466008) (lf 171527639466008)) (node (lf 1859747) (lf 120957285400612) (lf 1859747) (lf 1859747)) (lf 3408175)) (node (node (lf 188431) (lf 9371981916323250487348) (lf 188431) (lf 188431)) (node (lf 15503794375) (lf 738667308729532428) (lf 15503794375) (lf 15503794375)) (lf 2056431) (lf 3342697))) (node (node (node (lf 106501) (lf 1035926877187244037) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 9371972933313251541088) (lf 11611234443) (lf 11611234443)) (node (lf 14027432081) (lf 855765297222058004) (lf 14027432081) (lf 14027432081)) (lf 2007267)) (node (node (lf 11611021453) (lf 1144037459715145824) (lf 11611021453) (lf 11611021453)) (node (lf 16174686383) (lf 140754333909014) (lf 16174686383) (lf 16174686383)) (node (lf 139103322218715) (lf 738678303577374752) (lf 139103322218715) (lf 139103322218715)) (lf 17249050865)) (node (node (lf 5973155865) (lf 8264952088618760306734) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 17181728824) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 140749299974192) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 87650737709102135901454371) (lf 8855419042361449857082) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047094345) (lf 140752253452300) (lf 7047094345) (lf 7047094345)) (lf 7315693613) (lf 3539315))) (node (node (node (lf 139269) (lf 1080966174076698682) (lf 139269) (lf 139269)) (node (lf 90673421238059478307651620) (lf 1022407284762116108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 1153049057888632852) (lf 14430134419) (lf 14430134419)) (lf 2007269)) (node (node (lf 3288604689) (lf 1144046255673950320) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 1022408385615937568) (lf 1532083) (lf 1532083)) (node (lf 8523571287) (lf 936836688792485920) (lf 8523571287) (lf 8523571287)) (lf 3260681)) (node (node (lf 981886983751221386) (lf 8412724199592309817390) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248542881) (lf 138003474792510) (lf 17248542881) (lf 17248542881)) (node (lf 62129454227529) (lf 140751447654456) (lf 62129454227529) (lf 62129454227529)) (lf 3211601)) (node (node (lf 99517413499043) (lf 9298122895628379537484) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679563) (lf 1153006176531857422) (lf 1679563) (lf 1679563)) (lf 7584211047) (lf 3441023))) (node (node (node (lf 1646725) (lf 1144026464464650316) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1022413881966198798) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441748167) (lf 8560009908611962896406) (lf 119311441748167) (lf 119311441748167)) (lf 16376463576)) (node (node (lf 5570207763) (lf 7527109346167288709164) (lf 5570207763) (lf 5570207763)) (node (lf 99517749035156) (lf 124805576097828) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622460577) (lf 747687702123823140) (lf 123709622460577) (lf 123709622460577)) (lf 3211553)) (node (node (lf 2214813719) (lf 9371864822732938641460) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 140754334384208) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 140752253911108) (lf 909421) (lf 909421)) (lf 3490139)) (node (node (lf 10847144907794660253702) (lf 9371981929517390020684) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12249124497688531337228) (lf 140747018272782) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 62129856913489) (lf 1008900880973791239)))) (node (node (node (node (lf 1138823) (lf 1144009971319816199) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 9298167939321234718810) (lf 15637749927) (lf 15637749927)) (node (lf 130855844003982) (lf 720657308266528788) (lf 130855844003982) (lf 130855844003982)) (lf 9445818464106941382832)) (node (node (lf 11476885643) (lf 1144034160575987719) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 140752723279892) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1153018271965249562) (lf 1794139) (lf 1794139)) (lf 1153060609606910172)) (node (node (lf 14429659287) (lf 8486511174787770613804) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 1022431476434206768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280644) (lf 1153029267752779812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873)) (node (node (lf 6509830161) (lf 8043699252721969889338) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 1153012773467504652) (lf 127008023044291) (lf 127008023044291)) (lf 1859755) (lf 3457387))) (node (node (node (lf 1155205) (lf 1135006071070359604) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 9298240000213807661152) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556937) (lf 855765297222090772) (lf 123709085556937) (lf 123709085556937)) (lf 2056371)) (node (node (lf 1171471) (lf 1135032459349426276) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 1022413882771505178) (lf 132503030833297) (lf 132503030833297)) (node (lf 16980353243) (lf 792721499105919008) (lf 16980353243) (lf 16980353243)) (lf 17249050849)) (node (node (lf 14563877013) (lf 7896044228741662457902) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 124808529051708) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 1153025970023153712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 11476983971) (lf 8855446063959214129210) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 5682272792713718054926) (lf 14564270279) (lf 14564270279)) (lf 16175177957) (lf 3187075))) (node (node (node (lf 598033) (lf 963882479503720524) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 124803965485068) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973254165) (lf 7010456384819777716246) (lf 5973254165) (lf 5973254165)) (lf 16443547829)) (node (node (lf 10805715087) (lf 1144052852743716988) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 124805307662368) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 1153025968949411872) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 10403094669) (lf 9371972905825460846638) (lf 10403094669) (lf 10403094669)) (node (lf 17181425824) (lf 1022435875822960708) (lf 17181425824) (lf 17181425824)) (node (lf 132506789404901) (lf 120959432949820) (lf 132506789404901) (lf 132506789404901)) (lf 3424597)) (node (node (lf 125905692598437) (lf 8486484170782192386124) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 7010483402019495477262) (lf 1663171) (lf 1663171)) (lf 8523735087) (lf 126452897726469))) (node (node (node (lf 1384601) (lf 1008923973201428566) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 1022435872199081998) (lf 97318524510375) (lf 97318524510375)) (node (lf 118761685926086) (lf 1153018271696814102) (lf 118761685926086) (lf 118761685926086)) (lf 1040507)) (node (node (lf 12013707411) (lf 9371783753541599313964) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1022435873675477028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1013430876934635680) (lf 7010555471708161441828) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195173)) (node (node (lf 2214780943) (lf 8265123228703135580212) (lf 2214780943) (lf 2214780943)) (node (lf 125907840311491) (lf 17181925596) (lf 125907840311491) (lf 125907840311491)) (node (lf 909411) (lf 140753059414120) (lf 909411) (lf 909411)) (lf 3375461)) (node (node (lf 15503515811) (lf 8412697199984778100822) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301325) (lf 1153025967741452302) (lf 121510062301325) (lf 121510062301325)) (lf 111225344864161882050265136) (lf 1035922481221517356)))) (node (node (node (node (lf 1204363) (lf 981883683873701940) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957412) (lf 9371972930014716657754) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192781) (lf 738671706776043540) (lf 62128917192781) (lf 62128917192781)) (lf 958515)) (node (node (lf 42334217707533) (lf 1035951066443415557) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672337) (lf 1022413882503069718) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510733439131) (lf 990896381961420826) (lf 121510733439131) (lf 121510733439131)) (lf 140754603163886)) (node (node (lf 1677910037) (lf 8486529189186280128556) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 140749300326448) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 1153018272770555942) (lf 134705812644005) (lf 134705812644005)) (lf 3178809)) (node (node (lf 1319057) (lf 9371864826031473524794) (lf 1319057) (lf 1319057)) (node (lf 4899528773) (lf 140746884055052) (lf 4899528773) (lf 4899528773)) (lf 9224444023323630321834) (lf 3408241))) (node (node (node (lf 122887) (lf 1144013269854748679) (lf 122887) (lf 122887)) (node (lf 26941055131661) (lf 9372081021903331885156) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 1153025968144105492) (lf 132505178579089) (lf 132505178579089)) (lf 1126034062429536434)) (node (node (lf 1187857) (lf 1080990361923141637) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1022424877887946778) (lf 1466419) (lf 1466419)) (node (lf 16980353229) (lf 8560081971703559094304) (lf 16980353229) (lf 16980353229)) (lf 17248952545)) (node (node (lf 6107389979) (lf 9297996778346138517550) (lf 6107389979) (lf 6107389979)) (node (lf 12819325103) (lf 127558583386172) (lf 12819325103) (lf 12819325103)) (node (lf 1071984270166999238) (lf 1153049059767681072) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3260743)) (node (node (lf 29140078370853) (lf 9371972912422530613306) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 675618013457858574) (lf 15638012101) (lf 15638012101)) (lf 16980484325) (lf 3416479))) (node (node (node (lf 1106053) (lf 1008918473160097799) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1022431474018287628) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287650483863572) (lf 1153006177068728342) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 1684415537855905878)) (node (node (lf 11879456909) (lf 8264925065921484406828) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 1022431475360464928) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287299617) (lf 1153030366995988512) (lf 53332287299617) (lf 53332287299617)) (lf 3178773)) (node (node (lf 14832378005) (lf 7527109350565335220276) (lf 14832378005) (lf 14832378005)) (node (lf 1597507) (lf 140754334285892) (lf 1597507) (lf 1597507)) (node (lf 132506789404873) (lf 972891874627551292) (lf 132506789404873) (lf 132506789404873)) (lf 3211609)) (node (node (lf 8412490009117514285188) (lf 8412724216084984234060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 8560009904213916385294) (lf 14698504331) (lf 14698504331)) (lf 16175194287) (lf 810742494416699399))) (node (node (node (lf 1138699) (lf 1144031962022789206) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 140754333843470) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211594469526) (lf 1153025968278323222) (lf 118211594469526) (lf 118211594469526)) (lf 2089211)) (node (node (lf 14161207443) (lf 8412634126500250615852) (lf 14161207443) (lf 14161207443)) (node (lf 12013854871) (lf 140754334023716) (lf 12013854871) (lf 12013854871)) (node (lf 9445746396616225063072) (lf 855774093315080228) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162407)) (node (node (lf 516129) (lf 8412724202890844700724) (lf 516129) (lf 516129)) (node (lf 1026930679425286276) (lf 7674485122781442850828) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 614443) (lf 3506533)) (node (node (lf 2751782949) (lf 8412724221582542372950) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 1153035863346249742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507191877809) (lf 1144008872278605868))))))
set_option maxRecDepth 524288 in
private def p23506 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc45b866b0ca220dc0e282b50ff51e163e58729062d1c3e2ee84310c1d15c62ec85408a4b177c1578610816f142432785630a4902be426803700763954057859b016e182c132842d0d0219fc2b8870f1122235c21884c5114d1c3e2a3870e8ce71e943be457190de2164262843110b902de4268037007a39542ae8547015e1a0433f86730b32163c3418615080602dc15a82af0c8200e401d86810cfe19cc31b86830c5a1c3c437886710821f8c42c88070cb20cbc22383370ae20b0417a881a8e1f19042d58039006e00ec01e85010ce618dc31683750a2e296c5468af30ef61ed43e0868d049a0b9417b87dc816f0a5c280889111ae2144461886b0cb2175415a82af0b5a0f2c3fd8813044a0cdc2c087950f261ed43df87850e1e14d413a8385016d14d62ea85348d9b1ec4366805c8ea3109c3a8805c909b18b44268e550ad6163c72b8615015e258c3dc855d0a2218dc5b78ae901a23994598812b057601f42478135026e2abc54c804100622d7c5b183a105e60ad40f28aff0412375a727c05d1c9e071a733c77b0f6a1f025afca99006203441cd802906ca2d7c1d382af155e0104598812b03f62c3c1018dd69ccb18b43364e6384fa07ea3dcc98b0cd91ba63db86e88e27124c03e46e18f721b8236ac6d50e260a92730c32d11e1397e476832d11ed397602e80a11cb739443654e598de2066272bc4310d0210b42608b769ba3374436a47a98f6a1ea431547618f621d824b1c5990b1e258a728c7b90da9262e09c80e300f9258e023804d082922e6197832d0fb902be31680af0ac619aa426c58f0c5a15a430783c10cd110d6072807c815f258c316866b0ad615a45988b45086a02bc195832d05c2248c4c58a98886b163c341884d1096394421a807c815f18dc2cd858f0c5a02bc17980391cae22e403e8e490869395e197803913161fcc03e8e49033e0d724c5c59b056a0d74416c15d04cd02be416898b10520cbc03e8e4911d602bc13349638c6e1a0c3168e550ac62d143368b31027204dc1798a9905c2262c4b1835d065e0ad44754e558c5a19aa4fbc4c513ed394e1b78458886b10d430a489b9136227403e4e51909a212c7244e4f8dee1b2a3a8c6cd0f621d42726c2b700f91be63d886f8917b22ec45e807c9c97036c03e4e4985760ae403e4e47844a0cbc18d4e458552177c1484e439c5e12a42cf845308a208bc720c22b005538fe39987370ee138f633f85e10d4138ee1ba83e89c73039c03e4e378e6e1cca3c3c7a50f0d1f263e487290d3b19dc34e8625062d38d619c83169c6736bc3dd4e31849617e2717c5950c7212a2716c3d90b3d38ae2f5859e9c531a0c190c233059e0c82713c5b90d6a1a4a6c4c6831b11380e1e783fe9aff0efc03e4d7d8d0635f41938d7f05aa0b5c70146cf8d9e01726bec6830b3a08dc11c8d7c9c4b1bc4391c7b10e451c9e3b987269c4716ec3074e018bbe18523cbc7970b011ef6341863d05aa0b5c70084aa8d8b1b143de46c98d9238863dd8688864b1a0c119833f0649387e119859e9c3b0f442cf4e198b92386270dc22d1c3302cc13347698f961da270bc3991af1385619e8e149b8f17746e34e158d060b3c1914dd580ba37541884e138bba167a708c3db07ae00aa707c6770d0e38366f78e0b8cee19642ea869c8a73140c29c4e098a16178c1cc85449bef0f3c6fb4e078b621a3e321868e9c0b085c10985268f23142c28781fa8edf1b243c885808d8f1b1c3b74e0387be38061ee802a87a30f541e8802a86430cfc1904ded9bda1f3a6ffc50d0a1e00aa6fec7c30e931e943a444b98972171434b4dfb8bea37e63de87bf0f3d37de2e48dc69beb17446f9c6770d3937c628486530b7e149a05bc0b7082937be6ee87c89bcb0b3c6f24ded8f6a1e126f5c223053609ca6f4c5930b1e0c826c3cd870b01379e2c0876d0f4a1e5a6f2c5930b1e0cf41904de3816609a26f0c41d0be5377e3b48ddd8f961eea388c7a50e21376e38887a50fa1376607981129baf0c3c02e8dd58e4a1b3e3cd86ce9ba70b4c31f80ff060914ee025853b050207ea17cc03b042606c40f042ef85de18cc17c4dd18f721bba07bc0f901ee18fa664c05500a6020c0504cbf858e0c1265bccc9196e084465f4cc9841a083c6644dcf8362077a6e6cdc70b3e1a040a74dcb842a084c1314dc98b8216ec2b64dc78d0608b42cf4dc5879e167a6e1c20d0615000600580010412071a6e0c3d30b3d1c4e3dc87129b7f181c2204dbd809a0ee403e46f78f721bda39dc7b70e750d1e33f8346886f10dc03e43478bd20d1c3504dbb8cfa16fc32986929b7319f425e864d0d2936de1e1807c8ae315c434687bb0d921ca43d383170afa18aa2b8c5710aea18ac18b8db58f521ed43964db380e212526d8c5eb083536be3e587289af735ec2554d938a0219242d78d929b5b0b2417b4dab8a1214926d1c64d0cfa12dc6d14da9877a19a26d3c13f063d36962668a409b471acc34a4da18336367e0ea807c9b3b1a0422583d90945366e340844b07b212aa6ccc6450b660cc43444d978f9a1cae3df872a9b2b0b0418b4d93838a146a6c8c3751aad363e1198d8d859e362e34183209b130b3c1934d878f7e1e4a6c2c3650766193c1bf4d838cf204fc18d4d818f961f226bfc4a90c7a0c9a6bec4a91af71144229802a9af3142c2f281f90a89) (q (ReplayFast.packedGroup 6 0x28a052c02f01490456020811483d7010c0f541ed808607b20f4c04303d1072e01981ca83df010c0f74389808a0e221c3c045070d0e2e022838a8ea71efc3bc46d18f961b420d7c7cb035d1bee3cd86fa8db31e6c36c473f8f361d4a39ec79b0e7d003e3d8800e8e031ec438047378f621cf2385c7370e150d8e3ba83628eb71dd43ad474b8eea1d2a3c6c7a50f2d1dee3d287a28e371ed438d47578f6a1d5a3b9c7b50ef51cd639a878e8ecf1cd43b347438e6a1d0a32fc7730cbd1ce63b9878c8e2f1dcc38b47038ee61c0a37ec7730df91b063db86c08dff1edc37f465f8f66197a315c7af0c551bce3d6862a8da71eac31546d18f4e18aa2c0c7990b010d8e39c8362835f1bcc0d7405d8da60172365c6d100b91b0e365805c801f1b0c0074e4586ea16b432383ed013a09a40dd851a862f19ec18b431f8cf60c7a18cc67b06310c7633d831c8d0f19d4343449b8cf2126a28cc5010a31146e280851a8bb719fc2ed4733885a1cca15fc5bb057d386e2e48e1a815f19f40574e3584523912713c67d1c4d14ee10a853a9c0b14247024dd98072376225cc67d0971373e1098dce83f7012c0fd439b809a0e6a350c67f0d411a7e33f869e8d4719fc35141df8076077a253c681094d129634084a486531a0c19444ab8d0212aa251c681094512a634084a88d2b19f434a41b98a1e06e21b6c50d06d9151628585448237012408d40bd808e02f205ac0370169044e01c81128a4f1424293452b8a1214aa2a1c50b0a85150628585408a7f142c29f41dd807607720f2c03b03c9078601d81e083c700ec0f1437d807a0df21bdc03d06f50e0601e838086ff00f41bf4383807a0e0a191c68306450c9e34183269b731ac46dc4d998cea3662294c5090a5114b6284852c8d3319f434c46978cfa1a5a349c67d0d251a4633e8690803700ec00d40b78b6e02da717c6811c5d1e4602587909c1b1aa41a34d85807a36126eec24b048e2e52360c6c1001d025605e8093012a167a6dac39b0a1a0dac31f4b318b2e08e411b863f089f1134227802a9063165c2ca809b1bfd09e60b68167011602d213bc27904ee0c0a3fbc5af038a093a3e9c4cd09a6285a3c9c04d08f90996287859703c20992344c1170d1104ee332813a8e2712443894785826a19b2399c5dd079e105a344c48f08f90c862b5866a8037019400d81e0857f1774216861480bf02bc01d8039057e017c190868905de38d2344c03900760bbc344468d8e661cdc3e945378cea14da344c689015e017c15785df0a4a15741908547068e0afc01e80b706860d6c0d187850d1a212c19c88ba8d1b1e4c19c86410a0216cc33a883d038a14643bd87b50f821a323c9c853099a21223c2c5b30f0a212c41488b31176089432287f68f0b16cc33a86410f2608943c2883d10621fde2ea86c88f0b08940e282c10f0a2cc23c9c03b1cda2062344c0af00be14942ae83211b6a0afc01e80b70fee1fc42d587dd0c8a0d1c3ff87e10cea1a2419c8e0c80bf00e401d82ef015e0afc02f803d016e38d43c985db1bba200c4148819107a16ac3208e21844e39aa6eec0af0f26176c15f805f1c6a00f405b86451c4216cc6ee880b109622ec1118e6b866e39aa6eec0af057e017c71a87931c4207142ed8e6f100a205419c8ddc9cdf02bc2ed8e6f066a0cec4294e6f807639b60e28d149c4300dc01d8e6f00be388419a8e6c8f270afc02f8e350f2539be73287da9cdb00dc01d8e650fc138d601b803b1cca22e440c83310fc11e4e199805f007a02dc71a85b30f26200c4148819044619041a2883d1cd7175c364c6750d9139a60938dd69c6b00dc01d8e351cca1f7271ac3331c43017c01b803b1cca191433a803d016e1f6c3f087f10f0616ac29b4b6f8c6211c4336405f80be01b400a806f00d62dba6eec03b1a29365628087770a32151c3354cef8c8216ac33a8e2097c719d434445718a1615c25b7c2cf067a2134182879103f615742ec860f0ce214fc239843109292cc628087770e0a14641278547052e18423e4c71d0e131e943844793807200ec6898c3d05c6351a345c6750d151e0e1138d948ae315742b84729838a344a364c6891bba1f2229bc6c90e510afe3c9855d1186151c01e80b7116e00e401d82bf0bbe36d43fd82af068e235c5988b5f0baa196433b85af0a02192428c87770f961ca43c183430a6e079c147822104662144160832b1c692cc601c803b038a2d7a15fcb6f057e2bfe72b8836857f204c036805f0f26157400a81fb1662151c01e80b7116e14043248be306060afc16788510cf6089c57f87fb0b5e0cac28c87770f961ca419a831697c7204c03480370022017c01d834b067a214413580bd0ff60cac6778cf504e22f8a732c2b504d51f4e3e98e0a96df2dbc1578e5b86860d6272bc03900760bba72ac039007636b23bec77d0f4a1c726dac03700760aa4114826496df00e401d881316622d7c01e80b7116e1e4c2a3835d0c92140414b82b50ff616bc11185190ef61ed4383824f06560d5c19e885096c7093c3bd87b50e0d2cc601c803b16622d7e1778836966300f405b88b7038a1fec57fc2b5007600dc1354af39b6a18aa386c7cb0e192a360e28aee94b7396c02e496380ba396c052484d867a0c0a3cac10b1bad176e2ed86a08f2700f405b88b700761774308860f085a21ac1ba8d17007a) (ReplayFast.packedGroup 6 0x9c41514fa59ca202827c9c0391f253e8e2a48fa195f62a541718b2c9f3f0eec1bf4f9d85c62be27cdc3bb01c20fd42204f998a12142c03380650ad93ca60708f289f2f0be41474f95842a07ea7c9c0f5011637fa7c8c5090a1601e403b856c9f1f194c34c4f8d8296051c01542ff80820bfc5e54f8b8b06162c1484f1185f23e141b5c5c31b550bfe17f865100862f9c5f782ff008a2fec7c38bb51e22300c6c2864f0cca2fe417c836b180d3c467c38bb508ae2fe417f80451b0a2fea6dac36506fd0dae5f282e30a2a20aa17fc04317ce01145fd8a7f06d611cc1db804905fe19ac29e8db486d7010c5f3804517f629fc53e836b08ea3c421b5c04317ce01145fd8f8900862f9c0228bfb14fe29f41b583011ba6046a1b5c07907360dac7884f898a7a19a27c3c1311bb13e160d881dc9b170b3c18242d583c20be410d8540846f0b5411b8d8a9f0714b410d8daa9f0317041bb852c9eff172413446618cc218fa7bec0df01ce100a7bdc6050bfe167a3dec63d0f793de62ce823704721e927bbc3751ebd3dd615a86109ee70f4c25146199c92185e30c85830c2d3dc63268e269edf04cc08d4f6d8f861dec2f947bd89560f7c3de4f6b873211da72cc6cd1cb13da60fd83028af737cc2bd83169ecf0fa420e860e8da71e343694f65891619b27b1ce7706f60d9423b4f618ce61db27afc51707d23d763a5877e9b530e0c1df8da89eb7086c0f24f59877e0e0a7abc5590cdd3d56163863e9ea7089418b4e038856380a3a9c7530f3d3d46166810f05e53d3e1358267039e08bc0154f4d8a92145a7a5c6451e930cb45f14f4788963a8a7a2c6430d0d3d0e6d28a3081fb03f409a811b08e20bf479e4f418ad6017c03e4f3f8882036c20d40fd81fa03fc79ec6650c7d3cee17181c69e7303fc07e863e9d9b0f3c2f58ecc9e6f17941474f15826a3c5279ac5830b22100a204c5450ad91006204858908013cce16a8237064d3cc60868f2f86163cb639386e483d714cc0f54dc58dfe07a413680bc8e2f162c2ce840488330ee429e8dc91b89104e209841885471b2c38b82a29e57039c2204f2987ee1102754c4b51d513c9e2c1859108093b362e48ecc9bf716946fd4f25874a1b32791c2c706053c862f281f90a813c7e2c4859d04c5195632a86989e3b0fc41fc859e9e370f3c2024f19809601241844f0381aa3c0a37ec52106fd1b6e080863e836b06d40f0451f89c21252176c21b004a03dc176851f03c1016e02c805700b6071c37e86e50db63c5e086800901413c56239811a9e27193c2934f1185fe18fa37cc6f90dae02821f9c3f306f53c3e37e86e49e1b0d943d9855906fd1a766c08daf0d393c2e31d83069e1318843138f079be6365e6cb83169e0b08640f04dfb9bf61a1a779ce111de535fe01e8d7e9e07022405a4d5f879e12ec74b4cd19abe13746684cbd818a030c65e4f0181a2031c5e84ded8cb2382c6f685349dff089c13a47b387661eca77ec1ab038d3bee12d81de93ef28244fb89fe9df319047074ee98d063ba20dec2c3037a0ba277bc44508b93bd62f181f70a891bae08686e10dd53bce2f1859e9de3190c73c4ec78b5a3b1a777c3cb07d93bb607d811a9dd7089c6c14ee9859e18fa773c5c70d25262632589889dcb0b3c19e8d8a9dc7178c1cc853e9dc3071432485189313191c4c44edf858e39f276ec32d0f053b6e1638e728cc3198429f4ed9867a0d5a76bc64d0cd93b5616881fa8f470cd411387a29da70b1c1784ed18d521ec2767c22904cd3b36114859e9d9704fc18e43498d520d22350c1c505cd0d261a482cf0d413b262d585b312413b1e1ba851a9d8b1c5439183109cfb195c73e4e9b8bc63a6a761c6571b553b062d889e29d7f02240154ebd8b661a1a1acc2a706b13aee328866c9d73151c2a04eb78c8a1a2a75ac0b30b9208a415382669c370a5c70d4de98b3a099a350cde90d413ace2f386a29d6301c42204eaf87b2128a756c1db1d57170c2964ea987a63a5a753c22505820c72752c22d1b153a8e1e984b509513a862d586410d0d3a7e2e284bf0d313a760e782629bd70f4c6f54e9b8732104274cc5e30c620e6429f866508ed39de1b4837a867f0cfc73b4e978b9202cc2024e958a8e19a26f7cdef17c535f60a68d7c9d271d6c3e24e9186ea11641f48e8f8e921d6227ac4bd09e93a360d184fc9d17190c7234e898b820de46d54e87812202f2742c64d1af60f143364e83845a0c9a740c1c50f5939fe2c18daa8f6f16b43db4e7d83b60bc273dcddf17c539e62d98be29cef08cc6c54e75896a0ffa739c65105e539c615682ab00f939be160831e9cdb145c732c4591cc71d6c3bf4e478b621a1a6f1c3d91bc512be1ec84af0945390e25f85c50d2d1a462e284bf0d2137ae25684a29bc712c42514da7841a375a6cac21903c935ee326866a92c708742b6484d85660ac403e47cb8d961c5c15247bf8896128a3dbc3750a2d1ed6113831e8827164420947b386ca0e6a3d8c5e70d3d1ebe0958dd68f5b19246ca47ab805e258a3d3c6811c850256023809484cb142413247a58d0235ea3d1c67b1b4d1e0e33d87828a6b140c29a479b8b7a39923ccc04b1cc51e5e167884c8f1f19ec72347798ba637aa3bac5c91bc50c6e33d831a8a2f140428b410d806204320e4c0330391071e01981c6814300bc05040a3805e))) (q (ReplayFast.packedGroup 6 0x17e284ac36906f70efc1bd4f1b88563c6a849c027029d4246081814e9b8316ec6e0508f81be02d26f3cde7211131a6643818518c12f665ec818f18d142365ea818f18c9422e5ee818f18d92efe0bd8bbe97a72ef4631818f17a52ef60bd817d17792ece604818f17652e1e5bd818f170d2eee0be8bba9ef310ac20b47bd9ef21ef41934f618c8e0dd47b09089888e4222722c6730e923912844c3cb0935421e3a985f4a10b1b443bb4f619ec2146a841c5d30be942060b680df04f1149e293852b07660d942e0837aa0ff04dc089507d8a92290a83dc13502353cde0fc8f36a0f3111c24d4e059c0a07ea7c1c52d1f06077273fce7f0a7d41de15a90758b7a185274ec22b1d3941ce2a385f48a3316ac3208518a0e312c4837d0691f1a1294253845320db0f7c015506b83ee06e2834c45107ba128a833c3d301661724203443d85923a0a21bc43d086d415682a863d0945415625384a30c62114417881cf1f19413611187f69b1b08b46c65045845216f42cf4d5f8856357a6e3c5bd07b2371a6f5c44b1bd53c162e48f7f1e0a099a80cc331200b088c14d8d991fff1fdc7fac70b0f8d37be6f78df29fc73d2c7198edc9ea70b041958f529e8315a47a04419842e1062779c50b1de51b2e10286ca8cc3142c3304fc38b0a3f0a001c04500053cc60938f3096631a0c5984f098f2240622bbc5771e113f3e10e9054886b012421a4f3b824e3fd21c4c3ab07113c360ff8fce83d708140f54ed784123cea283c3bf1e1914163598ed6835f141c0d743638a0a0d8a7e5c21b20993e9e09890049e030efc7ff4efd83fe3bf2132c58504c93bee2c28fe29d93086477d4cbd818e32f2756c0d31e011e662d28ec88a6b196429a46b1842a1e6206ac0d51f9512e635884b885ff00fc17f4db5876636d2720c3bd1f4d195e32b8eac815f161c0574dcf8076373a166c2cd20891e9e059850907a61e9c203859f028e052c1bb8e40a0cb38dc3e3868aa0c7195c0ed87751f0208bc115802b059a043c17b506187a612d4253505f9c7e0c722b7c56f0aea3c1a82ec5630d76416e327866aa0b308640ee50578bd63a1a761c1dd1d86077a82ac60104ba0af2829c04b03ee00aa828c589082d11f6245847ca09f17ac20a504d8a420782825c0d91d0d37466e881989b6f086c2908db7047a41260ef80290df936de728821b0a42016402b839d1e2e029416c83e103c200a47ff4099843a36da04bc099012e167a823c0e7043a182c15e4bbf82fa2efa822c2cb0055410e01481dea08316c41e583e8886b04cc21a4655897e195281fc149028a37fa81ec27b01b2025281dcdf90bf12dbe318866c852711f45b78476851b0a4c2c9828ca073140c2e7876ea06f15647904d7992aa35e451a4f8f8b7e3e3a81ac6bb0aba19c2752c2cf067a3a92819c7c30ce6146a818c2cf067a0c127a6c5a31e9940be3198304a05b16947a5502b8bb214fa814c6310cdd409e36787630911409620987b320220f3c2f184168db70fd41bd410382061b6a811c08120452e660608b98a047030405150218b82149a12cc2590b3d07a60d581e8a03f0edc03e4f398cc63ce280ec083201d406e171831084d70f1480d426184c2162c135501b8272037280cc2d30c7d405e1b08386a02b0efc1bf501383ba0dac0f0501186ca0ecc1bd500f819a0f9c051500d8106028a805c3a1070d40262b185b70c21401e79c811a8d4f0bf431f45db8d4e176a802c0f30235400e10d8dbc9e4b011479240138026006403e4fa58022005c03e4f179ca23c5a004c2e1061e3cc439080091f490d9e1b3837c9b7f0f0c2738dbe886710cc38950018bc61502047c08d011e167a7ffc52106f91bf61df86fc9f0b084c7c2438986c214cc1c442b78b7a0ada7fec1351dd9037601b80dd00f93fee205840f0b3d3fe61e084ed08813c9e20983cf08223c9c7e5c5eb1f951c3e1b48380850b16dc387427b84f60a142cf4ff781c20fc404780b49feb03b4171810c8d97010c1d285330d961c0c0f64ff386fe009c0894ff1805200941bf8079022536ce03a8db29fdf07ec01080bc839307fc0d581c880071cf43678003070d36de0738db687e70eec1f94a619b961e641824a5f94be137c5304b4b9696137c5a44fed812237fa7f5c37516b52b1656284df15853f8e2cb8fe29fd301240258f0a9fcf2c9c26f8b2895072a0c5768b2105ca2a1a7f2c0c314e93f8e1348fc504cd3f862f88ade9fbf2a040948ae09fbb171c7edc62f1fb31acc3494fd787ce03340524fd585c2049c0864fd38dee3f46390830a9ed30d347b44fbf8b8e1ad43494b6b9f7e2d6c1d38b6a9f9f0b9477e4a91825a04945484fcd81aa3f2e04480bc9f9300ec01b82689f87165c31d85090a1e18bc13382631f263f0a7e3c08301413f16284850f1e093f0e17981e095073f0c54482df15053f0e17082e315dd3f0659b84df16713efe1d783ab16a9393e0d58e4e9f7b03240688a5e9f771b3436186d71e2f1b8478b4a6d808600fc53642a38be20a8a580cb01163a08045864b01841e08145804fb99522137c5474fb784e229ea7dacb670be22c6a7d9cdaf0e313ec628a8ada9f5f18e423c4fad95c62d9c26f8b709f5715fc24d4fa98a12143c10d81e09cdb16b41ba8e6c856f0adc30a4fa78a1214341bf426580d201cc07080e704c91ce639c86ca8547) (q (ReplayFast.packedGroup 6 0x22c0154ef98b563be27c1c6811f051de61a1828f1ce2045c18442f78ca20bda3b8c5d30b4a1a1c3e1871105361de43b88dfaa3330d1465f5197800e071a727c0431c9d46560dd915ea327107484d8402a1b7172486d50d9a1b23a8273ac3d30b7639d28c6d18d0f6d46463e08e8a9eeb16f47ba518f89621efa71ec3451c7946367338e8aa3170954065824ea3130e4c2085187825638960cc8e2506153bde2418ef6a1cb056c1ff431b866a0c6a121c57f04853bd68a183991d363bd408c8e108e673a843e087570f861d2422383752082136422c40b1885a0f3c2ee8733082202c46da90e49ebb111c1ba845e8dd703ac08f86ea8c4b0dd47ae8ec689331bec392442188420fbc06585f8863f189424c831ea30b04f470a4ddf827e377a8c1c7b71cce2f8a8c0c54922c142ae22390aaa2ff04f46ef517d8b4a3d126efd0891bbe3a2a8bcc6010b3d27062188616936b0e4c23f49ad8d5a0d1a121c24307d91ce639c8554934b26944d684d3098e27048ae89b4934b45e48989179134a457426a89c0a2f70edc1cd5179936a133476889c0a20f0ad48835091812e42428bbc24b175d45d607d8091029d38b61188e2ca2e7111c22e44af889612ba727c1ff1c9d45c666e8ce908ae306a8b7c7b706ea3d72894cd990662071489487c09c4710b42ee8e229c5708cc715516d8a32399c7504df187961e322a0cdf11f0a1502878c63b21e1387e3418e1e86ef17041bb4dc18d02370279bc3431e6d3b1e3238ec6a1cb16ec87247b78c8e1eda835c2d120d53b862d78ee0a2d70d7415a8278a2d3086c1775167865624aa8b2c21906b93a3e74783eca2c716fc86947a7a1321a0425a87a69ed7112c1ec8d9d1ed6138474d51618b9e17ca8afc0b304c1457635687b0a2b71a943d8515986ca0df28abc5dd0829455620f85a70bf1454e2e885f2a2a30f3c203514f87b212aa716c6811c59451e35f81a3228d45362c88406a2971ad47214697897a1a5a8a4c67b044a16a43c65147886213ea8a2c4d513f513ee25884faa2870e6423f51418b121644308513f83460d5a89ec25704ba167a89dc1a306b9176607a907e8a8717642a143918abe17641c8853ea27312ec21d84faa26f0a5c1ae440581560f542025135829a129a899c3731cb144c62588d9ca1b31f0c6fd8673052e436428c456f8ade37ba897c22305360942896cd9b1409449600c91249b430ad470c85931b4141de29b83169b4316f415a861120ee0f0c059843f0f3636841ae5105822601dc0f047a7a20a1e9a895c22b1f9544a638d82e6a24f1694343512580c6044a891c07105793eae1c9836c8f5300f401b840689670f4c25987a90c62128a18fcfab063d38ce112832f21fe38cc18b45818b5e1602890c2b5057d447e19a8782a23b373c183511b838a3b843be82e88f5317143d44fb3858208940e2831d1f660ba288cc3391ea538061578e009e0f0cdc2eb82271e0d3ba62258ee88da719dc28185d50da51a5e2dc86b50d2d445e6d7877697e305f45f850ed865e43b4778511583360d6a6c1c13f1b061cc471b86c70f8e2f8c2b99078a22736740aa8d9aa22312d46ce510f8b26099a7b9c4b51ee507d60fa8302a21b18f485183dd0955442e3e0875708b941b6834906d094544260a583df0955441e2de8266a20b164c70c4e6b865e08942d98e6a8c570cdc3155103829a3852880cf8702c9419e25a9066a1ff0cbc7785065865a419279bc229054e3cda87ec0ed1e6143ee6d78ecaa1f3059c0b6808b029d43de19a8fe2a1eb038c879c215057943c631785091b9e0bc22edc3450bb53bae19a8eeaa1470b4485150ef81b63a1a876ce330f1d42be0a68d9a85ef00ec01c82f693eb04f46cd47cf89aa27d23d4c4b30d3115de33b85768c57175c6f9457d9c5e42bc254457b8ba216946f745778aee18ac3d48e370f9e15ea2bbc57d0aed41968328782a1d72fd40be8cd49c3f177c70f50e99ace356c22b8c3ca08b177c82250e787a612d47518e2f215f114422990af0b3d439621690e3879e100a870c42d079e3a5a86fc09d04c1437609f9088a1b7426c20350d98376098286bc2c702220bca86ac3bd0705434e01e803b0a5943462a38ee2a19f0f4c20250cd8eae1162865c48108b143262ca863e894f12c425350c78bc614fa862c2cd0c7d430e32186751bcf11146f350c18ca219ba729c4811ca542fe4928549124d42ae1ba90aaa17b18cc3374545809601342a2468b8f821a2a85dc1b1060d42e60d881faa16f03b408650b5806200d422f50b38b8214a2858c5470cdd379e2818de6894f0f6425350af846a08c401550ad9b9e3c8a731ce630a35421e32385a7210e1eda855c45f1dde041c04e8164a1530dd432385010796169c33987490f1a1edc2f783e8a14f0f7c1ee82cd0056073c17850a58ca23b4a38bc0b30e2e38627aecf5d1ddd1bce3ad86f29f07112c31f437780520ddc7c150a385a600aa850c13d063938b62f58e2ca13f07e418346558b8a195282fc5eb08213ae682f90889bcf19743d442738e221dec13985f50ee3079c75c4627888e174c113867b0b4e42246f386210c4e1dc284ec0f502251dc633d876b0ee21ea471b857d063d379e1e58de697bf2f7c0c78c6ea13716242ce82689ef30f3c7bc5099807600dc1305097829e03d40b640b1816202ac05e43e387c6) (ReplayFast.packedGroup 6 0x2a61be833d138a0df446b8a7b165a03cc16c8fe90c761424287850d167e0b8416f832b152a2bec49582f91df60c1c05490be94f729ec0794b0d86562bba53dc2d91f52472417bcf87150503ce31d85090a1618bc0798a7b05ee08744b183c50cda0d3418191c321e10bde7f4863b05ee165c28485850a1e18bc1788f51233a37fc054826694f70df42c2862f1fb2264a079c37d0c76142c287862f14f6264c17982f11bc2075407982a703f6471418140f386fa165c77289c511ae2cfc7f4863b0b0a142c2878b1d04ce3f0c564831516a20d0c0fd895d060e2c3407980891bfd3786317863b05e20df42a585090a1e24ac87881df060608641a18b1d1b970a6c4ae4a7b8b0a3f6a22eca3f038a24aa1bec54b0a1e14347f4845d0a32372c6f08ee9165a2a54093837d1f422bec104830b1e621c8407480ed1ca237fc5648f8d0292022c048897d12ce299453d8ddf20450df62cb85090a1e14347e281e103c601ec59f8e1905c20df44b78feb13193ba62a5845d0a32372c6f08fe90b1a16542cb863b0a121614285850f0a1a18bc858866b1e8a3ba47e281e103c60be403d807304ce0c0c1838e1901520d0c7fc802b017a04641cd84149e8b142428591ce9dd311745414de18a12142c01d883d11763e8c4634dcb8a12142c6e5806f00da15b26e5c45d0a323ea48e48f910a12151c2a5850d0c5e3ba433683c5202a37846e58495034646fa6e5cfe90d0a18e424581191bfe44246e584c115263e745954de18a1a142422e8ee9202a152c317866d078a14647d491c91f22151c7f48f45023237846ff4f458b0a125425d8e029dd31af422e85191f5247247f4850f0a1a3ba401581191506261c26589749dd31434284901508ba14647d485470a9637865418dcb8b4a165428485850a1626344c7918d0b9e3d144b787c30156100c3bd8de08a3318ec31782f288bb3fa42cb863b0a121614285850f0c5e00e422e91c901e63e1c6ff82f1233a086c054856d04ce0f141538f690cd9117628c85090c8600e40838fe90a961694287850d0c5e19bc2408f450f821d5c22e8445088e282450f8f8d1b3536fe01982091cb12ab62ca85851b7d146628c854b0b2e18ec28485850a16143c7c383051e1647241a186b105f207ec03980770226007c07a80bd04c62ab42a48fe1131e40644ac4aad955a2b240c08a7a8a3318bc31d82f1037604447a88fe90b1a14248e685190cd619b46e591c704363ba41e284088a3300e46ff81070d0a152c35e851923a242c48b651d18a16199c8b98b7316b215241ba89ee9c5f143c2868e2ea2e718e431d862f02b2432426045198c82152c2ca85850a1602ac20384b51d421f0c3e086730eae14648588549090245cc51051cd9c8247328e7c98d0a92263a8e6cfe90c5e19bc7c891c71afe086c85251c98c760c147858343239142c631790b0950b2a1422b8b14a39705841ff51c9842e1e428e3c5090a16470603a80730ad942fe079802a9c5f3e347174fe18a12142c85f4fb78c760a0c13f83029f6b08640ef4a8d9f6a2dca520cae51fc22b42469c26703bd23360e28928905b2be428a8b588a97165c4168ee513863edc5468509147a2334468850b1482234c5908ad716262cfc108812b019e152c6eb48d391a62644195832d12523f7452248d386ba234c46785970b0a18bc3598a45065e24a41338f51015237fa546cfb70c5e2a348e091c5869a19aa546c5971dca270c2848a3d0c76143c31782ab054e077c49482f113220cac54651c18a1618ec2878f959f2a0c0a7dbc5971dca270c416863b1f6e47041818353042e470e1538790a383142441691bf147a165c77289c31f6e3f7452286410a8e16141a68263037614643b987c11c8e38644f851bf8a161424317835d223719b41e289629fdb03ec7f64dcb8a12142c31782170cda0f142b6482d8a12165c31d85850a1618bc77289c31b963edc88d8edb05e207542b683c50cda0d44416511b9f52264477d815d15053ede2a38509147a143c494919d0b5e42944c8864915060b0419581072235372e2cb8ee51386142451e863b0c5e19ac359834f06a229141818dcb1252373c878832f15de07144c84dcb8b2e14242c2850f04c6099c6e581e102ba3b6a586cfb7161946f617082e31a1d46ee2c585930c21392e1e08e4aa37333ac6ba84df1ae541462c19050a36f151c81051b5a14618fa8d9c5690ad601f28d3ce990c7a012c0248306a26b0134024844b08fd42be1ec91a680c7019c0318494a0070edc1e084109dd300ec80149a78d7619aa3dec9a7215e1ef274cc049009a11fa500ce991dd11ef676889a70f7a44d426a84cd140144d689a89a6a3633e9c76d47bd91a6233c3de51af895a10ac20049a79da2270c4d384cd136d269e25889a68a6b14d44d249a79da2270c6ce84d5134d46b6168863ea03f013480f47a98b3a162c3d447bd829a1ef28d5cd571876115c6b251a9865e089419b8ed38bae187a0e7c651039e3b4a8d3c5e7083546961da839aa3470b043229076a18b1944340859507be4312864c681219212aa2bbc4450cb615da6f9c6a50d2536fe05584069b2f14dc18e431b844e0c6a1f7c0e11b7d0fae1f7857307d51b267458e671d8d187e3648df30c3e365a6f9cdf30c361b228d0c5a517c51606280867b044a16028cfc5a51fc5467610d81dea337)))) (q (q (ReplayFast.packedGroup 6 0x34405f81eb164a011c0448791166e2c2402a832915860a0c0b98b488653143c2848ec915ea03a41b785950b0a3e4c5478f0d047a439405a405581a207ac2878a9f0a123b2457a8b250f222c240d5808900aa02fc6e286f483d707ac194858d0b2a106a194ca9f018607ac31c8271076a29e4194847909c23ca43068a7c8653030c0f583b514f22bec53b80e908ae058c53341eb83d6056c179817b155107ae54f896303d605d456441eb8a1e2a7c2848ec90112103405f81750f2203a42c685970c76142c55a8ab315820e240d582830a661d043518329157a269438180a7066e07aa141c2830179258e1e18962953f033c5a3817b153e0bcc0ba8ab696af036483b4b538a12142c5a94b55841e08345964b538c0e15b25a3c0cf0192294a583c04500862c1a59ac12b16512c960688fe4960b18bc33740e981d21424286901516092c56284850b1f812c163178e410cdd2bc636c80a092c71424285860b12c52b6e1978be2957f111422f4aa38bda15b2545c1331dd90bce02480fb05e529c62ca858d082d29661db8afa8dd3011c75f46df8c1a3caa074c0e916b114660238fa0854706ec58c42718a1614348d240e981d22a2c138815f15b509c61388175157d0a867288fc684e303a40ac8a8a81d303a45928107041a082458a8fd915e103a61388b55164a049c0748aa301d60a8408682a301a629ec58a42a381d601045aa8b25024e00c4285850d0dbe1b8c37486cf073a0e845a9839b08c60452074c27116aa2c94093803100922cd45a386e316ae1464538803f0d861bdc1518af105c63cec0868abf01d200340e382f320fa2962179c50f0a1a00dc8cd42a384e22d545ab8b350a3229c4083863b0c5e0bcc0838fd9162a00fc59281270062142428782f91f52078c5828b5b047a0a8a28ccb470dc60124592812716ba2bc401d8fed157e03b428c810c96bb2d1c3718b5d162a09c45aa8b57166a0124592812700620b8c79d810d157e00140068fed0d8600dc37b8a590492071a5aecb25020e3f645788f3b157e3edc8254b5781a6034458a8feb15b52d1e1388b550df62d1c06980c71f862c545388b050f23085413f8790968f09c45aa8b35164a049c018862f0d9e01145a98b47076e0ee43374b47806209c45aa8b35164a049c367804516a62bec5ab84d900862c140028b25024e14245a382f915e20b8c88b88250332068c56d4b4785b23cc259ac39d075a0e847ed8b5684e309c455f8b3502ea2b6a59acfeb162a09c455f80ed164a049c150810d0dca1c9c59281271b851c5604180cb01410a8628c8b2484e309c456d815516b109c613880c9018629645388037008e3fb40bd8aa284e32c9415082710a330b8459a42a18a12142c0fe8211041a2d6c58a860b078615b2138c17f168e446c36b871504e20a841a68b5c8543041c31d862f05ea2bc45928127162a0a8428c8a5902b62d6228cc0310492028478b87df0016016c36142a18b2e16141314271820e14242878fd9162a14640f182f9047a099458282a104da09c47438a708a33041c28c511b964a1c8c093830aa22f1bc4391901b824e082480d50bf8b5a3d7a858c081014141f61268b34a0ef0a0c7434fc396aa142428780d3018e03340688b1514e2296456d8ec91f862cd4578823d1e1940ce075811f02293fae1a88b5c9fc3002c0504fdb95f62d4a7ecc63b0c5e0bcc7e24fc38b2a16148e58f029f830874304856c9f471af43354a699f4605bc0b88a68969718bc335866d026e46ca586c5cf1bf52b665a58ad8884704ac2118dd68c2b16342c28b0d0c293ec6284850b0c5e446c3354fa3953606045354fa18072143c286809101ea00aa774c22520ed389e72f89c522ce264a567cadd159e14cc5724b198b5619048198ea0952b191c7744a85950a2c62466ca3d119a2642054c5970c762a52053c0a9014e18bc7134f9d9dc2445c7a94f918a12143c7da4f6995ea293c1f38af09e8b2b441238ad69cbf397c198832f12cd3c2e52b8b3507ce2cda774c5ab2305393610b81fa856f2b3456982df15ad029e05480a71c9a18ec15b834b060539360538fe90152066c35d858d0b0a18543088b0d81ca3d0252acb1115da092452a473d8412083457542b78a16143c15b42f78e7a1c9215bc2b9055e07ea053c0a7015218ec31782f1161a29ec15a82b705ee23b215bc63b01522c3415782b90f220c0c1a68333056a165c77280a7056e18bc053863b05e2264c4b3832f16852c36054845d8d760d7215bc509056e271422e8b0c856f14246cc83310f762bbc6d781c51ea626fa053c62f056e19bc7d480a70c5e435a053c0a90c5e0adc336866f0c121424287919d0ad23ea401d8fe90c760bcc08780a6856f3934054862f134e00ec7f4858d0a121614287862f0ad215ac8ce8667056e185403e878514f5393601d8fe9015218bc3038e4d01ca04e48d989a68c0f18bc33786070cd93936054862f134e378635d860b06b9367e0f9821e96a31424287803b043239340ef4afb8a161434239839a814f37fc2c2850d1e9e029c6cf4a95a07e0c9a53dc63b0a16143c18286b11e15152e7d88acc86fb3f0456b40a98a12142c317854b06fa02a42a3866b0d6603ce83e8a3e8153142428780f305b229ec59680a91fba078c54a40a994f62cb407982d90c761424054830305f22a5657d82df167d) (q (ReplayFast.packedGroup 6 0x17429487db0b9216942e88037007600f484c8297232617e2294c0150b4a17440098529100a0cbc11283390c3d14a602e8643002a16942e8803b007a39ac14d8e571032292c80c87c310961dec2e090730a510b1601b803b045a3dfa02ec5550676133400a82c510ba01743e68df51c16196c433885509a63dac42c405d8e561b1402e42c5858a1f343628e8a858b155429780151bea382c30d865b0aee21f42f18771058915de2698577111e3b8c2a38559231a222a2bbc4cd089615dc6f188a08aef14bc2858a008aab14bc01c803b151e004c403852f10063a9455a87db14ea202a297c0130a5e201c4028e5710060ce4160832d002a004c74587bb1b5e190c2d28f531c1e15dc3ed880f101222cc528880a8a5f133400a85a5007200dc2978e570aaa0cdc7f18823034629dc0b2917f1039155629784cd10920cec00a8e8b0f76360432185a51c1e37d44d2865b1086122c35e86710a8e15648c6884a837b0cdc0de452f802a169442083371fc6293a162cea50fcd070645c8e20837b089c7694087865e187a00ac685007600f400a80b70d76017c2dd8e57010e218c542881b06621ca2043ce570d0a1aec02f85bd007a02dc01c80870fba1fc4364837501df31141718d4a810f00f405b86850d76017c2c586430026021c4058e6b1dca212a043ce8b0f821d5c3218039007a1b241ba918d14ea07046228d4b0a8e3cc433880ef2195017672b8013100e206c5598d9910823a943f14015953e1eec6d787c10e361f0c3848673002620442eb87d90c8619dc016801500da395c41a8ab3109e3a943fc85b304460cc44348501038a3b846c987f70f1a09548c5820f06e60dc4043879703f614bc2aa87890e6a017408582e9037a0b1436048699cae20d44348a9f0f7636bc00988111566213c75287f914ea22d455ac013002a00ec01e806d0f2e07ec32785590a552ace19b8edc953f3a2c7508868951f19446d64a858b7616f43f14a818ca2395253ec2af0d76396a53bc039006e068c258816c94eb0dd45334869916a11f44344a6f8ca219aa535c03b007a17042964a698ba217d2459c03b007a22ca533cd991cce364a532c03d116e02dc4654a5d8c82391a528d0d12319004e036806b00d201bc0094a4f9cae206a444c4bd007200dc4444a4b9b322f8c1978818949307148b64a47883e3db2503c5a50d1d272e0c28bb8918f32bc1728cc29167193c7554889834605b243bc5b31dd121ce280876f0e0a1fda422c6471cd91a3625e86b70d2911f62e0847c8b23233c2a488c689e31ffc26487ec88fb193c86943598582192c2d884f0864b19441638f82802711f403e832506b20f648c78325002611f403e8359023612c41ec84a30c7a0d0c1824537806e00f48d744b786ea364a1acc35909aa133443b8e570896366c6ce88230c9612dc29b8f7310b914de453813d0b6205344248339058213c6196853706310d6670688ab099621fc6cd8d9d096e112c70688d70c860d647b9886e86b3383446b813d0b6205344298e57107a0b041968be30f7636bc18e82250ffe0a9c84c432588fa01f47068fa500260d0c2c8868d09a6383426388ab108a0c94429813f09e2383470b88c70e82233c35e85cf1c1a214c28181a3097621bc86e83cb06b21db48a487fe89e300e401e8c9f1946303c0bf8457191e329c2788caa908b363c0a747418d7e10c42458e8c8d1b134c268887e8bab194c8b145919c1a225426a88730baa164471488448b230ce42c88e57103a1fa470b888f0d1a3d4a2eac8911c1a225470b888f0baa196472b881d0c9615bc6c788448adf0ce4160832d0add171e2188e8c8b2308a42e38fc888fb38340248047009a1d046d883d911321344263888308fa22ba14ac04b008e16742c882948e8301340238db107b21d04026804909a6133423e88888e83135426988748e07036487946f5842e0ee429e856c87670ecc8ac46e99dae3c3c79d454b842a0d2c18443898b5a3dda0f5c05503d60e2454d816115510e260f58055071205740b18ae288d70be4183438983d601541c4815302b62b8a1c4c1eb00aa18e431d8105071211ac31c863b020a07ac2a580c514f6060455b454b82c20e2453c446b94d22ac2138cae104e22a021c4c0370a1e1434374427188ae03a20f5c05501d20dbc0f580cb04e229ec5688b1b02be2a12138c1eb019a09c45b680cd00aa2b7c0658351162d0ca62c6858523661aec308427194f607ac06580c114de10341948139078209c431c847f09290ca60f580cb018201545358ad1081a01544b18791159e2b9456e8047153603a41b786390a12142c23f846d140e21f42a582191fb204dc725427183d60154138832909de13845714329819a015456f84f116d909c631c847903d60154138832908d61bd41c48a9b09d22aa237acae109d22dc2235c0e906de16542c2840709d2139c57343898196030402a80e90a12142c1c48a6b15a22b744b1879108d62b3c4e58375140d0e2627984e916e90ca6138858d0b2a1042138c1eb018203340748271154a29d45b281851586146422b8a8e83d7292402a8a4d14c605540c28a4a80ab032402a81eb02f629220f5c0c900aa2a7c7de896314ca030c523879114a2103452e853303d6011c7f6832883d703a4284850b007607ac459432980aa03240ba8a4a83d714545274055953e) (ReplayFast.packedGroup 6 0x1ba62d68f608aef047c2bb46df81da3f52369c39f202d026e1ed809a8507036414146c584fe1c0a0f4c1ff03d111362268faa8d4b194486b46a38ca23d42350c1370ce11a6635f835c8c3f17043d3461b8cb21b4a306c6431b05180e3248fb28bab191483245c58cf242a22c8c011078a08744c5457781d6043229bc58b0d2514be2978cd703262f82297c17f02fa2fda18bc6c50e560b047a58575062d14ae023804d082514a63268698895b06ac37442f58ca20bd223ec6511f0d11860088dd31c39116e1258714886f0e9c01a80d102561b0a215c0c901a22eaa202c3091daa0c121f2c3c10dbd0f562d482230536093a178cd0b1eb63562162c6b31c850a7e32882f084e7004431e8e991f5600aa04dc2350176026a05bc64d1d2901be230861d08b501b600884371d2d01ae008807d043a19aa034c011013219aa01ec3050d620c1a01dc6431cf641e201cc02307aa10147cf84068023395c00840378b06164c134401585364132009c645224d004605b803b002a004476888d7119e00dc429902d0022004c7688815006e214c05b801511ae1eec6d783351db900de008803b1da2233c00a88d70b4a02dc3228013102a174c01c8037115600f43ff82c510de391c20f903a807b005400888d70b4a004c40a85d31b3240643e188bb0ef617e42fa841f0a8e12b443740398022004c40a8297053642643ff4037802a004476888d70026205405b806b00d200dc01e806d00de00e4437842b079e0b1420187ff0b820cc41118d991ffe22f201cced1002a004446b8039006e068c53b816522fe22520a6c5a521ed03be1a286a2816f004441e86a900221ec441e405f9ea607146d787ac8077004407780150d76017c2dd803d016e00dc01d879b002a00442ed88d70ffe22ec53a886e81df176c41e401581de1ec400a40ef8d4a005202ec6490d4100563598011002a368c44a401580220054721886e802b111c00888891156175445d86470b5a0dd41e580150a8e39b426c8f5e802b004444488ab0796175445d864d098621fc1ba85ad088e191c7718669090239b422c85910eb216e42ee87491ecd0046008802d1cae004402e801501de0a7c359814d0c9a00f4349847d1ab5053629480110d66005402e8e57029a0f94139452980220a7c359864d002a017472b80ef007600f468b869308fb17141ba87e2853f005402e8e57029a09cc00880ef038a1acc2974273906a0a6c3ee414d80ba004472b8069002601b415e8037007605343ee86b3038333ec2bb8b9c829b01a402e801300da0af4008803900761acc67d8c2d05ca34d2077c069002601b415e85d5007622d43f8882905361acc67d8d35007200dc12682e51705004672b8011106e03bc01c803b029a11f40e08c26829b0054034805d002601b429482bd0a56004446588b3116e168c0a685d71d4a2144113829f0f06196439788c30bc609ca295c0110a6d11f617081c108f914a60a680ef007200ec60e8cf505c233ca0a6c01100ba232c0a6801481df004402e88cb002a03bc0a6c2970a5103be008803900762d7c0088015029a1fec07782270a5503be008805d119605343fd88b3116e168c0e08039007a180c3ce8a690a2a03ba301c1c1002a175c0088ea510a20cdc34e83e585be11f20a6c1c10022017446580150bae19dc0098069006e00f4036823d044616a40e282bd116e34ec5ce8b1f0c9e0534535879f10d60f946c34577849a34d229bc3370a573a944284529853642643fd41c180221af40e0414d807600f4869852b0b4241ca02ec5290022053472b883700ba17b401d8a650d761ca20a6c0110a52053402e8015048e092c57f8011006e00ec1958851067a0cec5c84529829a017401b86b50a5214dc1248ba48a6f01740a686b50a5f14a401d8d128a5300dc01d8ddc89e30b7c1708c2688fb00e401d8d0705ca30d20a6cf7100222bfc008814d0346070626688a6829b004402e81c10656214401c803702ca05342698890838317b40088f710382299214fc2c11e0d07060088f711cae20dc00a805d0446175c33b85af038a1fdc43987070ee6364c1e48037007600f46898cf5171e183430183e5080621aa02ec011006e00ec7b8879b0ff5005672b80131006004c0088813002a1f6c016c64d0d663b9a00ac0130022204c2ea880b007600f40e286b31a2e0dd472188068023004c034806d002a17b42e885a500ba070416282bd00221f6c54088031b320cc43e186730ef600b423e880a805b004c3ea803900760714770854f0aa213c414f8c1f00261f54016803b0216375c67e44f1807200dc016803b0bf22e3460e8cf3019a1e52008ce57002112b601d803d21650046256805d007a00dc00a85a50ba213c414d8643224e1f0c3bd85f9083a3cd400980690022133405e84d31ef2221a256c4f1002a14bc80c85a50ba20a6c02e8643038214a489387c30ef617e420e806b00d200dc01e806d00de0f4c25684030b82133444d452f80ba070429484d3103a12b426688228a531ea477244f180ba0704162869b09a61fa429487e70a6e13c2294c05d03820b1426987e91bd613343f641c18c8600542d285290a5e395c2bb81c10fc115de00a805d0c8617442e485a5006e00ec01e826121360a5c201841d2076449a2aac32d037914be009852f1cae200a297c013002a201481687c30ef6))) (q (ReplayFast.packedGroup 6 0x21ce26989d290d336ec4f545bf8b7e37ca2a0c5590a811fce01688fd005a1acc32686930b061fcc077890490cf368c47d47f38992382c47c84c51202210c47d479980f601dc24a469786ea1dfc3ad806e895f0cd449941a790d2069c19e88f2834f219c434879911d6069c491832d095e0d0c47044af90d20ccc76889250bae089c34e87bb095d069e34b81a68f33069c35f86510fe6269c75d856909261f6489d41a790d20ccc49081a70f9a36e4491831711d619443cc8ed1124a1f443bd85d10d7a44ec14b85f50a8e3e8a0d3ced1124a21a419984d51216134c0d3891090df34246a082e3186d069e7b581a690d71af41ab486990ce1af489f4867922a3b4426689248c330b2c0ef41a79c16247a0d2c1a7034a219c418849109de1862433c1a7034a20c4338482987ba20a2257c4d3099a13544888915121637ac25788ff1d16248a432c5491dc1218e8b281de90bb25f442cc4c7130d17ee2d3841f0bf51fd635987f506a92156263891c90a7111c1e583751d8e21443bf84d90e960fa2428c3751cca3b1a427c6b30c9a14de29b8ee4909b01e4758484b8b4e107c8b04849877e0da61b4837e908f03ac7ea43e38b4e1dec1f1878c862f0cb418b48438896195a417c04b03621ffa40dc5090c9e18fa40ac5c31e2520360ad8d9c8ff3156482d47f58d6619346bd866d0b220d5a16ec50105ca0b74842851a8faf0ecc38790d508ed1f260978dd48d6b17742dc86b50c1d1e96183829f0f2b084c85c474d811e02d2345c41107863cfa344c3c3088119fe2f185451c120e6477181f7042e195c22783db1d36106c1e180db0d1201f232bcee31c12085c0fb83990bc6151440d84772286046409a87d5107a106a32ac29b2105194e33c8df08c3b02cc84d8e968bcf208419688468ac7067c0cd8830859300bc01a83cb0b4e3a3c164442d81be0af218dc0f720fd0a162b18284858b1d5c8c84233858a22341198da311810b1611988c106360b14432431b863620bc0178035079610b41f687470eae111c32590b48b6b00cc01a86490a3510b611988c10b4e16b42da88bf11621fd43298fbe863708cc460831b11623e3c25e889f098a456c462431b8466230432a8865005e00cc31242c9888e42d2128c2e90f920952119c02f006a094416488650b6208cc424888c84670f6416488650b62094411988bf0bba00bc01980350062190c5f187c30f8219cc3a487090eae1c6c28d83eb07da117c458841d0afe18a412a82e90fea20bc20890110cad0b2611988bf085a0b24446831b0b663aa43fa431b8c8608cc45f85dd006a03a4164888d1b820884128802f006600c45f187c30f821eec38487571b5e095422f8abf0fea18a443d8dc71b3642844d242c984a2190c22390b50eae1a2a128c233117e17743eb803501d2094444682c90fea10f44328df7134a0cb418d882e887b190c22390b50eb21d2401780350b623bba18dc6bb10290b263218251111a111c85a87570f823af2128c2c904a21fd2164c233117e00d407480331b8e2694196882f16323b7c4584251865e440c4d2423384a2219474587c10eae1f0c3a4825110ca08cc446802f006a00c4321845f07d6110c20f8de3113d09462d285ed04a2269433f82c90fea0c6c1968843105d0c6e01a80e90bda09444d2867f111a1a042d283cf05921fd4766880d0b921f5c0de88c50bce167c115822f0f4a190c09e91a10f7636bc18d42c9805e00cc197884a84a309443e1917c84a3190c3bd87090ce60f3c2d2803501d200cc28d88b10b821e5440685d304a21fd470d85a50bf210741648ea911190b2622390b51d2645f2128c02f006644ba119c5ed0cfe26942d2802f006600d41e583ed0e8a1d343a487690e161f0c723861d0c8a126c417813d059210f419387f5044208cc128829b101919fe45f85a50ff219fc71b87c70d1d1fe62d2802f006a1fe443283cb07da1d243e18e8a8cff22fc2d2802f00663bac406867f0fea212e11282550e121f0c778467f917e169401780350cfe2194424c3cb0d1e37f41f6467f806a03a4766867f09a623123fcc7d7006600d4196832f105e1fd43fc8b191161210e3eb87f9116216ac01a80330c82146c3b987c1111a12d4870917d117d1c56065820114b61c52194c2e11e6100460088328908300445a5483d8022392a41bc011207d02a600880a8906b00447174831802246ca414c0112189208e008901e903b00448da477980221de240dc0111de918660088618903300448b5481580223682409c01121452046008906c901f0044886457d802215f2405c0111661202600890e6900f004483848058022429a401c01121011ffe008906e8ff7004482a4435802210d23fcc01120c51fc60089052859b00441664433802210ca3f6c0111af91fa60088f8c8133004404c47e780223d3a3f1c0111de5113e008844e8fc300447384279802209e23eec01110611f6e008884c8e27004438947b980221ee23ecc0111c911f560088e1087a300441e847ad802237fa3d2c0110f491ea60088dbc80570044015407d802201f22f4cba50492344a2f0c5e90bc207ea3d3c011078238e2399c6470e651e7e19691a28f3b00cc72742438aea090a3cdc64522511e563418e2a8f130f0c5a947718b662b6a39ac50f23591ca63238f5c8e0716b48b746258b5a1892301c32b0c05) (q (ReplayFast.packedGroup 6 0x4143d648eb82ea23aa20bc17d176d0e6e20b841307ae0e6a475c17b18b122c606788b0914f229c45848e782ea314a45ac1251169229e06988a691c3083c103820d0402341246bc20111ad237604b802a840307f4788820091af08241088cf8919f091c0d348cb9b8a1c7a45fc041117d231e025821500f9231646382e105c632c2461c03f14b523065f68c97030231da45fc03f1771228610888a0917b03340688b8a91670344459411f824e049408f8c628733011c1cc48bb83aa0bba063c8bb117a03340638b7a917b2e240608bda9177032406880c316fd22e66498be1030231c245bc18f18d522d60958121181522ce0618bfe916332f47568bea83432f440c78c60833b06740d0807c91574544220489586ba04e444a48a7818a2f6a052c24b01491fe612487f88fcb036c3f248a18762375244fcf390235226e0708440886f1b8421b48698b86193c6d545258a4a0abc7c5486390d2218a44ac19f00f922462c285950805223e2c78599082121ee7c3865110f5223632882eb0c7d08ce2998232840b096c8474201911a081410782011a4108164468d1b040a34b2446c2030422083468e488b9a460804697488985c20b9467f48879e3a02d243fc12b1b7d21f609a882290170b3c405487b88e21a9a41ec175103f207c0c489ca903f2f340c78c508feb35cc5d783e71add17a6104820d19f507060e08ddd0bd11f961dd844089fb122c27e476f84521d0e28485c30b3d021e11280868de700b451646dd8b6646a2359c04710791a461d88211204d1a3600f80bc8d1700c47dd467d8a42410c780461b8e861b722d0c1b10a76012c1df85211b9e44f41e883668b0304e424a454580ee448a29bc501058219ec32e908510c9141624085471089133e26784c50992241a267c91309862432237c4df19490e6606c807c85e31f4433e8a0509a22862077c5211eb502de025821700f900b66d1802c80bf196c05b402d80be1acc6dd802d0c9a1a4c2c182f101de287a178c6b31b76017c0168db9099a2842016cdb905e2017c282853708de15143598f71005a0714267884f0731133e0e28f530e5e19cc76343998c9a1a4c2d086951b761a4430d89ab06ea3b1c20f877f0ee61d2c3d083e907d615e46d48e311ab50bc602f802d0d66193434985830d3e244c6dc84cd121d02de22286f3157d017e427805f016e193435986930b061a546dd84bd0d3e131c517405f8b0214142a2864d0d661a4c2d0805f0b0214140e28649016e14dc32686b30d2616842c188530d3e1a344dd40b78b0214dc1e586790a0a11bc32686b30d26168434a8dbb0d223dc40168399099e140432481c50c36174422383751d8e2144312877709021dbc43f80b7048a34447ac82f08c3712f43f244cf8b020e64359864d1b76131434689b2873315142828f530e5e089416085370c9a1acc34985a10b12160c6dd86911ee2131434686730d360f2c32584470c36133c25b89f714523b8c1cc868a8b03134c01686b322b6193434a84bd10a91416237864d0d661a4c2c1802d0a0a239c26980ef11d914162378505103e1fd47b8846f0a0a25ec2c085d10d6636ec4bc85370c9a19ac1a18547125a0a6c843458188de1414359864d0d26160c43e4505909e11bc32686b30d2616842c186951b761a447b8802d0a0a12f44c184c50d3e21ea282c53708de1acc6dd864d0b02221c282868d12fd141611284470c8e0dd42e2875908b21204282488788de1934346896090bb1204866458188de193435986930b061604262869f12cd1606262846f0c9a1acc34985831b761604077898c8b031acc32684d70a6e107c1e5846f0d2616842c18581110e383442e48878d3e24ca2c0c5d30b021d2c71d487f9eb619c229bc46f0a8a1acc326869110fe25ac346853690ff193443f868d08de151432686b30d26160c348853701de25ba43fc46f0a8a1acc32686911b7214dc262896c90fb03bc4be487b8f9e28e44f88a3d119a214a434c869098a13244b8486992ee133c4b94863930e25f426189748f9f191c325898c8cfb134c3e7446fa14a1acc326866b0d6636ec016864d0d2a21a4739815f10c600a41ae82191b9e1a8c6d186930b0a160c7b8867d10f63cf41e2845508de102243dc6b31d7521a6165919d1af51df602e877d1b25219e12687f98a2a069a3f9c07500f60af23f2c9bd135e26244db88f512ca26740e288528fa3133426584c713f916fe20f89c28a8b1acc32683330d26160c6dd8f710b7e19ac74287f5043a15142b647a3806a00cc0178b928b7f0ccc1aa45419f0a0794155828e8a6f00b429b87cd0e5615047a987e505821fd41a188dd0f46219a2a0c02d0a82213c47745418a6e1f4433986b30c9a19ac42785471dc236ec4cd45378d661fcc29b884f0b7e150471e899e8a8300b416c85e30a821acc3268f531b5e21ec71e89ea8b7f14dc2df884f1da2267a2dfc5370fe63dc4359864d1ea636bc3fc89ef13da16a474085bf13d11fe629b8f710ff23b444f847f98fe614dc76887f90d6621a23fcc5491f3916fe32685be8a6f1fcc7b8802d0d6614dc7a98daf0ff2278c2d4887d1c16278243ec2d90c9a178c740854113bd1fe67b886b30c9a368c3fc84c513b121ee2d78e808ff33d4c6d785a91c1613144eb8e810ff2275229bcda30a6e213c26289968a6f1acc32685371331) (ReplayFast.packedGroup 6 0x1d43f682f080eb01d40b38fa713ad022e23283a3091101d6178807507b2128c31e8e731f4e20ba03ac0db03a22adc834814b0ffe022c03a85c11c5a10bc0ab8453235510be06d81d10ffe052c0458ab700ea1704716816d219e3e9c2178e871079114e2768fcd204901d63ff83d9094641a403a91ab08a60f64089815700f201dc20381e52052162c8358dc880eb36d41bf807508523c9a0e8c1d1028e20143fd41d181b604f41ec84a30c621ffc11581d10a5a229c387881513ce3644517481599a613540bf8a03134625cc1ac89c88a5b14b426a8abd147514b650189a3065a25ca0e8c1d10a5a20543ba9094914f02cc8338ff102d91ebe35d8eba861f0cd44aa408b956e3594669812d1a8a022c5d180c903321bc4391830f040608246928f851a1d022e669815701163c0c8478c3b114e35845f98d3300620eb401f820d0f5d14b62e1852c95871aec1ab4ac186860d4a55ec9bb065a261a55bcabd156e0cc47304abd930a258419788e8956f246c19589b8951f193c3374a778c8a0b046cb4a07a1ee26924fbd13d13ed274e1088f248c5b18b460048b18c6e0c12450c605056a29da316cbfd09be2f72148c5eb052100e601c814e896718b433740db81b61f4221fc3370f6910661dd8406881317ac3b740db81b610fa1e9c2d1103509e650389d2837319447aa40db84f2418413c8ab70d020f4c06d840d0ffe3dcc7438429081e18c431e8eb5046219bc7fd85c103721b141448352837306e420443d387a609e420c816d1f4e2a047b9834d076910661e9827901660fe43ff8f73205238b482343d3957a05b47d3827911420f4c3f6868120d212cc54787ff1ee618c431e866f1586101c458858b083610645604ac38dfa0a7c5294ac185a20c1a55fc633060d2af613c88a102ae12cc54787ed1ee618f47398a53899a389a450c1471c32419c059861f04560eec0b68261085e44140888a5284f32adc1ec827902d2226c1e1902909510ed631e830484f32adc1da827881c304bc450408b81c2022a13cc14704f2213408d882f858e4294417830684f3213413c8113113605b21dac3b507b21fea1dacab7109a051c1ec811302da226c1e1902909450db61dd83b506d92ade35d91b91bc219c255ac3a11ba92ace280867b058242146c94689a3821a22555d1b1153d2aa67d38cbe953f0b1c88e90a484f301d403c811304f12a3e6b284db19a510fe21f84db09ba35c221fcce709b2338a21cc43f087201f20d9c1b304323b0a542c22b00552a0667584db1ae911ae85e90c108d529de070874c94d716f47094a078672281a472c2e30492239247fc0e906de02cc30c488781c2221a46ec8f311fe03ec46e4a658bba106a52dc3c50782185a200c3bd0801227607483ab073e2d822eac3350ba9218644e837510c1294e0ea807c94a32aa4563816f15c507de0fb802a940f0cec49e49fd9b5e33ba4e9c9c3066a256a035c04700d506362d2903b140d061e4e9818d0306061c5e5418d979e063462f49d397ee31fc0c08ca0903f036c4b8480d9b36130220bc80d103e05ec20b480fa212203a492c29b11ed23f64e9892491f730fc60881831819239e6b68c85031a3012409c8130609238647388e111fa27f42f888fa82f305e45554039815600e24f5c63d060520f65df908c901b04f441e41a58d76069236dc80d1b3519562d486548cfb086c33e44ed87761b6a142c6b905090f9627683e48bc3159c4f5444d842617821ebc3d70899118678c8460949f16b485544218b4e10822b7c6450add15f6340857c90131a0440448058ca22012516ca2d211505e60bc8b4e949732d463a817717cd28b60bd817d178d07c60f8830694531a3c321910a8373086c0dc48d79cee404423f42018402235a502c91d053625522a9c3af0aa528062c1858b051d27f66438c910be232324fbc21905dd27be61d8c3305be30924f6c125186527ae0eb881493d300c473449df81ca3fe2177c2ef03c9275e4eb817502f6316a4ebcc8f030a31b24eac1bb07a9266e4cd8c93030a31c24cdc1751335274e0be817b179514b60e8852c92cb25945ef492598e2063c5f048fd91fa24924dec209040633c20d0c9bd0341272e1e5803a937b05ec5dd499b82f6317a470c8e118d110061e084009317030c0648b809313172413348b18b064532453c8b1114d0b5613081b305a91a56326869492f330b462785f1189522e66b98d3d0be235da0b8c171117125c61e0844082e305c45e7817718bd05c60b8816f179501ae06c806a92d712d4848496582fa05ec5e4408b811602d2496c3ff02c622421ffc5850b2a0ffa30cc5850b2a101a177ce730c320bba082c63b0c720412492cc6f030a3242475ccbb0be23362473c8fd11d623822f0c1b10bc123860bd88e691af235c4708cf3041634b2491c12b1ba924862c2859704d106d676d81b508d5247e10c81b5122b0be4181490b8b0a165c13345898b1237a245ac583221d047e45a811e882b06cc0f1425f8faa105212cc25f04b123164628c13182a0b7c60b49019216240461c82e31a1924463ed83529217240417082df184524066808c3105ca350a479c02111e5047e08f8c090246305246bc8e111ad23fe011909291fb05d40bd8c5c91f7061463548eb8be223aa47ac0e904c2294c5898b1d10ce2baa479c025029d22de45b8bda820b))))) (q (q (q (ReplayFast.packedGroup 6 0xd41b78b5b16d601fc09082d903c243c4580827102d21464109427181d200d4781821394da2b8c4918b2a83c32d6c11e8ae316362cac5468b55054a04ac762412180fe010c00d80ed9f0e41fc07a8a5080ff010c1ae8667003618ec284850f1ce601fc0f181e1042608f448580e906de18bc31d8e7304022dac5ad803502ce0bcc0908a9d16362a343e5407f8b0a03b400dc35d0d7a006c01680430d7613047fc8a9b1b3636ca00dc02d06ba1af48b9801a80c7130431d862f0c72432200dc63b06ba39cc35e86390a12143c286862f0982018c00d87e92191018e021835d0d7a13042c2859704c6018c36d84c1226a0492031c06300fe04920b9c0e90a122dcc57c886714c50496287850d09821fa40b240ed82da165c131807f9e0629c203bcb27162217c45964055824a04ac543403f807e03a45738b6d15fa2a5c5658b2f041210dc79d404381d20dbc2848b35160a29cc021805501ea146403b878901da0ffc7d6886102ae1eb4063807f15c62d9c5318dd1201d01de31d807704360a7c84e40ed80aa0564021405580aa18bc15b866c80ab010c09e862f160a2cd407485970c7614247398fa91506209c4bf883706ea09c44b0896d0eea3a7c474898502fe43b2021cb050c5e19b459a863b008601543c4806504360a7c38a804302cd01560218b050c5e19b4284850f16ba3eb40768b15077200fc0b48ec915c62cac57c805510fd03b659a80e90a12010c7d6836f07fe2184539862f0cda2d6c5b88ae316ce1aa40cc80750de2118c3b08b0880872c14317866d166a165c31d85090b0a142c19380ed0f12181c4b183ef042e086c344826700860a7c0b982b78d52081e26680a682e72cd43178e9f156d03b62cb863b064e03b4582862f0cda03a41b785950a1216142878207162a0ee4304837d0e7a100c52f8173233a0a7c1a68ad90df62b7c55882b707ce0c544af417394be03a411e817315c22b7c56e8fd706c21b5c39b8483201505ce5628173069a2b6201fc03f0f222c1a304c2070b2e18ec1938b050c5e19b459a85090a1e18248ce829f005a0d3455b8ad7157605cc599460981da081c0b18b050c5e19b43048f991df6043c3ee87910c760d34181420796ba165c31d80ed14e62c1428485850a1e081c1be873d04ce297c8ce829f0df62b7c56982b7159a3d1456887df0da91bee562816f1f0e1bea39ec16301d9081e5ad8b5d01da29cc5828b3501d20dbc2cb863b0a121614287892d02c6099c8ce829f040e2bb43f7885f104a29547b482df1e151bee55284df154d03b6582862f0cda03b41f7816481db1cf431d8e730c5e19b459a80ed005a0d345488ad915ee09c2076c62f0cda2c1430482970c7639cc7d48a830a8e29cc59a823d1fba2b941388b5d01d200d402a8fb9158a2bd4076810d0dc61b8437d8b0304123f9a581d1970d852b96284850b12fe26044c189850c8e2c3239ecb5d160a18ec7398fa915062cd45ad820704e22b94412873c9523165c31d8327156e2a4257bc17315892b960748fb9158a2bd422b8b2915433cec796901a8e2b3e1c3548faf00e9010e074803516722aec5508a5715de2c4c58183a90492010c38a4921924203a42848ae495eb2bdc26f8af48ff303a42848a5715de1fe459f4a9b8a1e14342608a9b0fd1293602a8ad10196293252fca5f14992d6e02a8adf01a62b4259ac62f0d7a19b2576c0e9006a1b0c72c8e5115be2ac480e8a4c95432b5c0968b38952303a459c845715111cf654880e9006a3964138420795421cf41038aec94e72d6c59a8ae0807f011401f8a7296bb03a41d383a916c92a465488fde95cb2b3456b8a4d10ce2b921f7c3f707dd2d6e097812d15a52a8639e8b10953b010c0208a9c9537019c030844082430484569812315350486090812b15412d662fe917896a7048c0958c70911716dc7da482f905e222a5a7cc0d02ee2ed25a5c0e3057911be2378ca8969317f43008096968f36d48714b3784c244ac1334b31854e3f32592c031006a311258fc98b102a2e2a492c925128109d62eb82748f571eac5d6453d8a7a39324f6cb1f025627b258fccc7024e306257fcaff19a126d6015844f136907360e69020963b2c7467083a919b12c761d683a719b52c5e247848d00f922264448c2105be30ba584c3ad09112bfe26d84d9199d063614d818c95f71aec8904aeb878a228256dc7d906a92b3e32785651d112b26327856510d20ef43374abf808e01345324395837646da0fbd0c720020e540fb4561a08e19c2129c5a90536088c129438f8bc60e3c2b0853e93af1afc700455f8abe275a4eac7db06b9113638489d487bf113417a43dd8b5e071471182bf0a8e0a5c5b18ee0852b0f7c1ee829500552af635d900893af0e3c86348a78c9e3d5a154c5df055241d2450c6310cd52246644818518c920d62178c8b03223142409cf19102520be101820d1a3d20564c580c117c11b56017820d04961b52402c0e906de22423fdcc491a9a0b846b0446f88de324a3d5cb8b09be2eaa3b7c76f04523e5a36ac0d30f56107c3e542ef84360bba22dc24b0daa116a3d5c0d3041a1eaa387c41120ae104a0f8c63d03e117fe55f866c8a5b0efc05b44ed9ad245dc69e44538b4a3b02217c1850316319a102c20504b6008482c41d18bfe228206dc0550a323e4c53c90b114c501d61788835005a) (q (ReplayFast.packedGroup 6 0x27c44cf85a50a1a3aec4b7450d827e190c160832d17c600ec3dd857f21f506362e9818c8a1316c41e586431d7619c433685470c9e142c4df898d027e1422285c3cb06ea42fc20e8e8c8a130cb401d44e5867a21aa262c56106b912fe74388fc895b3e9c20b401180222d6224cc0111691118600886a688b700444464457802238b20e8c01103a110de0088a6a837300440dc442f802227da20ac01111b90ffe008888687df00444b54259802209621f3c01110f50f96008889e872f00442d0437d80221d3218dc01106350d860088460864b00441924327802240f218ac01110390bde0088f8285eb004470f40978022025a179c0112089023e008808e84f7004413d41038022040a176c0111ef503f600880fc85bb004479e42b780220bb204ac011012903de00880f6854b00446e9427180223732132c0110b3d098e008863e842f16948a94213844e39ba0efc19118c5049609281de840f203c86442018022401a0f5c499203507961ec905e83c305fc70541df941e13445134173856a0d72092c4d32289048679089a4820b0e5c3f840ed912205d40bd8c54815302a441a817b18ad03a60bf883481cb18cc33640db865a29da063c649156502ae31e880e815305d421740a7813a2052043c647149d01fe32482dc80ef10542a040738c9214da036c64710a501a625d806c80cb16cc04340638c8e2142021c0cb08b500fe00f908e80233fa4008401b865e21da008c01b00ca0d44021806500c6006c01f80e5078213bc2c280e906de00440ae86bb1155004602180650cce018c01f801b027203942cb863b0a12143c739801113be38640f1807280cb018c00d8043027200fc07283c100fa13bc2c2852901d20dbc31780690cd6185410b821b115605740a98b3b16362cac5858af915262b1c12384ac80c7006c01f862f008604e4031835100d1018e00d815f0a1e18ec739850902c23bec0f180a9008600fc27480630cce23d43fc807f1ee212fc4ef40638036057c31d8e7302c23bec054803f09d2161431786930f62029c5a184cd156d010e00d803f0c7618bc3368b050f12085c1a78302807f006c317804300c600fc2c280430036165c31d850916ea199c1a7807300ca05741338dcf0605019631d85091ce6245201fc0a90036010c317803f00c716441a8866a807f006c0b0815f09ca165c31d85090b0a143c1338e7303c600fc031802d00fd018e00d862f0cd60f142c2862f0d26058440284e50982444c2c04043803618bc336804301520d44074836f07fe1614317866d0036165c1a78b4d16e22cec5b38b1b08ae2a4c0ae815114c6099c563824b07ce0c54477404380360584402862f0cda0554016801b09d6018a01fc63b1ce63bec40280e906de2c4c5448aef14ae3c2c4728b2080373fa4021803f0cce006c074803506de18ec284850f00ca04dc0558077053e3b2410c8f910f4e08f45b581690a322b8c5b98b2b14f2036c063812b0422230a055c04300ca006c31d815902c601dc14f86a304321f7406c8b171f4e29ea03bc0651f0e29ec00d4065808600fc00d80e906de01941f280770c32059c1798a7a80ef006c021803f00ca039c1e0863b069a01dc24788c7060501de01f801b008601dc03283e51fb218ec17a8a830d5212d4431406580363f64541863b008600fc33380e906de165c2c2850b0a1e2dac03283ff02ce200c0b682f3047a298457c89ed161607ac3ce406581d20dbc2ca85850156100c021858d00ca296420840ab805a006c03b812514e22cc478140778d7a00fe00d862f0cd6258c01f804714e100fe00d862f0cd6010c1e28fb100ee00fc5ba40778c7639cc14f813716a100fe00d862f0cd6258c7d885850d26010c074836f0b2a00fc7be840310823d0409a80658156056c082403f80363f14032862f0cd6258c2c286930086142c287850d00ee123c09b84c122f61fa401f4077803618bc3358043078a1f647d84065803618bc3358043078a3ec424987d880ab1384406401b8c76006c02a80771ce60a7c074836f0a12143c47f8aad021e077c03287ac80ef015400d85090a1e01dc47f81e280ef010c1ae866700e6015600d804301d20dbc2cb863b0b0a143c03b83c109c20fdc526826706ba199c02a82d91ce643c414f813702b22c04761849500ca118c08787dd081a03b45698add061a0bdc36940ed960e227458080e9006a248c0ba8ab880ab010c1ae86670b2e161400d807707ee099c270863b0a12143c31781e311ea1fe402a8159064e3a7c03fc2b7156d015600d862f1d3e006c03b83f7149a010c1ae866701d20dbc31782010a1e165c2c282670a12078c541892100aa13841a986a90666029c03f820701d200d4284913312fd01de00d80e906de18ec03b892d1ce501de00d88050a12143c03b80b303c501de317801b01da2a0c74f807681db03a41b7892c80ef03a41b7862f00860d7433382010b0a163430984e3003612d41a986a90666029c03f807712f613144c1407781d20dbc5b58b5b006a2904491807680ff1424285883910563be441940738b2e161413180e906de142459d8b1b16e62be441688ce8037006c021835d0d7a18ec03f812101da0a7c35d83c10b2e14242c2850f1ff2226c03988d28243010c333863b1ce61aec1e085091ff2226c039826503ca05cc59d407f8036010c1ae866701d2) (ReplayFast.packedGroup 6 0x185c27f82bb05720182284c32f044a14a2275c56703b23c4a236c6bf08d9139e3288683067a1464352850886470c8c8188ed902661e5c19e8ea5033e38a41aa87f3118d0c8e76c9031067a0b3c1918a8b09fa158c33844e3826a181a1f2c13507c911b627384eb09c6097a00bc01708d9163600b858c8a83005c2a04519802e1462190c017064113f600b84fc897f005c25f44ad802e12b2035c01700d5081e00b82068c3f005c58b4619802e26d203ac01700e910e600b8438882b005c20a40ab802e02aa30ac0171221184e00b8894834b005c0d24563802e158a304c017100d01a600b80688c0f005c3d345f5802e20c22f4c01710510c5600b83148bb3005c3bc45b1802e187a2cfc017102115f600b857c8a57005c40444f3802e1ffa166c0170599037600b80dc8867005c219426b802e09aa234c0170fd9113e00b87e88133005c04c4441802e1f9a1efc0171afd0f4600b87e28683005c227414f802e1f8203ec0170fb5018600b8712809b005c3ea4049802e0f42015c0170055011e00b807c803305ec5eb4017802e134c00b84d50032068c8d38047009221d42588a2c803300648d3887909aa005a00ec5a32301006626680178a56011c024801700c2139c2798a2c802f018400e81a3009a006400b804700923acc8578341029e105a00ec59f00c214ac27783df11060134024801d08ca11a4640401d808e0074030852b009213bc0c78c82873f16b41cf40619da20182033c02d098101864578061098e2262030c3d9115e14ac0308067157e110488884cb1105167e023804911f9128e1ec84a302aa453a2cbc44b0d02206a2adc1690bb205b2297c8fd060214ba27bcbd902fa05ec5e1446d8ca20b3413143e78c96379a1cfc44707963a4212fc4bd09ed07fe1f38fa68393332c0ba8c988307083410885f4811f023c04d41158a56097a078c537153d029e2d889ca80970564602401d97de01245e581ff08da00742ad8bb4803b01245e5801d02ba055c5f0816f179d00765c0802f03fe01345fd801d01e2029c02583a5073e301c5fc86fd202a2f9428881c8809711b4025804917ce080c5e5812305fe3752078c46d03fe01245e5812302a22f3c07881150dda1c9c6e181828ad705741ae446d88da2ed41708bf488db0b648924183830606541a58bf683ff01345fd804908da2f2a0e4c04b17ce07fc0248bcb024615ac5da912505b23f4c0e4456b85c6156e375903285df17747cd428988fa05920cac1951982167c0ca8cc10ad6165c4608c77192e060c69b8d2f01e230b41778b9d1f9a34d414482e1105e3cc2177cc2d032a33042b5859718ee325c69780f11a6a0b840cd8f31185a0654660856b0b2e230463b8c97030634dc6978d35108e1b8c36c80d7008e07f441785e90422332403e82891a7e08f47f7855b05dd165e0ca8597198117de1708f2f108d171e7d38f870b4f11c40dc42938cda3614149456b8b3e30b46978d350b2e325c36f86e50e4e049c17083550ad60c2a2d0c261116a16243b7459f82be34f22cbc1551a7916560148fca832b06541ae459183723e1a2b5c301105d0b5e16b81451d05067635c91390d720afc2c885690ad61ae40ce87b906963c620cec5910ad215ac35c8665033a012402585fe8b231ae4711458d878a45a403e4585865a0cbc46d4561898a13fa2a0c5630cd514de3c282008a5316cc73c8ff5049d1466328880b1dc90f7e024879287930f841b7901107d20f2420d87e508210c8635d86510cd63aec19086a50ad21f6444a42a986860aa20fbd0c7009a07da0dec519037a274429b85290d5a46641a2869f1e460b1c7d383de8a6f15044e685a50a6e26544b481bd13a214a487b89ad128515060de89d10a521aac3d84537837a0d244e841bd8a6e27342d28529034615042b08995037a250c1a1886a8ac314a4272c1a309c9150629481a30a8213944ca45418a6e27342e885290672019419688f912d242940ea86bd0ca214a442b913b05661c4c33645378a6e134c4e34537a28e14a64e48ed1099a274228cc02d139d13f635d848d091e2b6a25fc6510d761ebc335848f106112b61178a84892707e4500449186ae2d5c1ae42f3897e266a035c4fd097a138c245849109261ec425884e50a3201ac4d484d1136101ae27e84bd09c6124424987b10a6e12c4272848b0a3214a42d284b10976138c3d8806b05e612b42868932895b04fc32185a5066a3f8c313896e80d7124c248848b09c61944163913b1ce601ac0ac84ac8a53270c13c8a25027e43b429445198a3213542a084d31341150626a85d10672019426989d5120d14de3f08e5a8a532754494451989a613544fc450f8c660c0a285c6510a13080465f40e99cee206a054c0e9015113f6205849309221f6434c440b8d72171a179c97d21ee2532154c2a905e6102c71a44bd897a1ab43d884bd8d7a12f425885090a16289c25d89db1446169c2e884d513f619c433685470c9e28743db87730f420d7414b85f7083a13f2285c6bd0a1212c428584bb13b213944d78ebb0ce225ec3368547065a193c54a8a1a8a17142c2d28643224e1f0c3bd86710a8e44dc534450b8d7a12c428484e5136212c425d89dd1d7619c44be866d0a8e0cb43278a95143d142635e84d3097a12ec28489f31d76264c338866d0c96151c327850b147d142627284bb0a12))) (q (ReplayFast.packedGroup 6 0x23dc7139004813f021c031800f1d4a25042e980b30a221f3c86c8ea10f861dec0438063001e3a944a085d3016617242d185110a92269404f85f9052e099c45a82d4813f018c0078ea50a9226942a380b30b92144420e8b47218d021e016808500c6003c71489c513863ad447b8a490a8e1524090408580c6259c272885880db00b44c94063801e018c0368991005a23b411285a3062614443e784971c4e264c5f187bb1b5e3bac49985eb027e1834263898702fe064425d81a31ef2323c8ba8c6c80db018c28887cf058201b449488cd11a216bc1958225005a29145f18a4914ce1e6c3e187c106e60844384871b231627a4174406d80c6003c03684b9001e168c18985110f9e389c04382c107c2089487d808480db018c18985110f9e00b471384c714762474456806c810f14344954085844a07142d182c10eee1c1438c8cef0b6a3b848c582e911b2153c2a8810b014d018e031800e80ff131c51d4063805a357c263806280db168c5f187c10e361f0c38482c1038a0894524879b23160ba42a7855113d1018e4c38a391476168c286400f801e018c16b822d005a01b41e5844700fe151c0d68511059e3a0c09e814921121db404f8e450b7a07dc0798a4480c700b40368063138a0b1403681ad088e00b403189c5013e422409e83750c92117c22c80870e8e1d243b987c3010a3b1a043c3750b5a0f2c1f4808709b2068c4dd409f86ea19243b6876b0d8e19cc3ab87c51d8e117c042c2e51c0d01b6031899f1d4a003a031c07f035a1924036851300c61eec042802d1e9227ca042c0630f761d543a2807f00da14540d681c30a2600cc160800f047a19241e5809f088e3bbc394851908b20fa406682e50762028c3618e511f8e02840428eb8814700b446c406d80c606b43bb8ec700d9027e1968e0680db11041968cee80c706b4031876921b9018e01689f30b561432007c07f035a192428086790212111c031887110da24144cf85af038a0b041958225013e031c3fb918b04aa083c053806d0146042c36b82e90c061c0438e8719028219cc6d786d10a363d4c1b8800f035e09bc0a140c78e121f0c6cc8440814f089419582c1038a16bc32486cd0dae029c06382550e0e1c6c4f482e6828714c40f740c780da028a053c22506560b040e285af0c92180c12881430145027e22383b107561afa036c32b01060f3424d40638212111c03f81ad0c920f2c2d6837500da135c05381c514ea12dc31280630efe00bc04f84810e961d6c1f48519018e107412f40c79c4e271446c82c1018e1df42338690814f04241ba85ad079601fc0d686490ffa20040168e27014e24aa036c06d123a08fc1058497099d082e2a38ee3124e15247b8892880db00b40364109835a0424427820b047e01b60e285ad14ea01b451d423f92561ccc48e420b80fe151c10584d1121a3b8c49385490e8224a2105c109034606b40e284b70dd21dfc09e874b0eb6021a084c1ad0a2224140e2884f13e60cc40849185109e27cc6cc81a30f861c2419881c50b5e00ec2bf87f71c520a5c4a2869907aa27c2084c84f092e130468781e31e6604f435c40a797c6029c3e187c10ce61d243ab8ec707da410428c81c301060ebc0668e5c80ff090c26881ad041619e42238703108a19241e58389019a107c1d687b70eee1da4844877f0eb61ca428c83750212020c3c0870b0592140424487650eba1d7c39d8e510142071403f83d5048a1b44161823f07160d8c36088811192385c40b423f8f6e1ddc2d1823e848b1edc24487650eee168c32f823f8b9e40e411f908680ff168c122807f2072197a105c20b0485110601689f2848700b40d689f30b56292428689051d4a267a105c447035a19241e587030f6e21141c4877f075a13643ad851904861d8c105425f8d6e13d2121c0cd0e7e109a0d6c51112de0f2c3e784470882135c0d687030f6e21141c480cd0eee1dfc24083ad083a1da43ad90890e52146485b86e30e7e109c2f681a304bd06b64b7844109ae111c28887cf06ea06b43ac876d0e52116428c9089076242dc37387670417134424441ad8a8e16b41ba83cb0ce61d2476383e91dde082c06683af0a0a021412186f9035914161ba85ad0e923bbc1e583e9019a10743398ec709ae14443e7883b107e140432985c50b9a264421387510a0a1d3c4c98e510a321d543ab87690f8241e45f1824d1f8d146622383750e5204a422c45058d6e16e430741ad835a090c0e344418a0a25bc4c384470a221f3c1cf8845083a11042a3873313221ad44c9450592de261c28887cf06ea0f2c240848312ea136439990bf1326151c3268ee30cd2263c35785491321126e223822505820c7439886c7093511064c3841f12dd0a1626984cd1429040e87c810302cd01ae016893f08821af429a893d0e8206740d2893700d624d42228431050a18ec28c8505127514d635e802d127e3b444a0917d0f861e1c26a8937091619c45b784770cae151c1c2853488833b444a084cd127102b605684408dab19fc17846bf8c8e398c22c46b9898e28bc37489e68d5b098478f815309511aae84b816881ef03dc0818164890f121c366403d8c66427c01e46a7868206e234fc65104011056099841505111a4e0b0835c8d130754852463f81ee044a31dc06b09fd18e632c856e8c5f0ce403246278336037228cc1a50d76) (q (ReplayFast.packedGroup 6 0x11fa005ca5b0c260d742c09141237602dc005815302ba03f417c830708e62992005d10701fe002c0ff815117e631ec0c08c9a801705ac47981e3043e0c046998c3b1a8a2e8c63d8d0f024e092400540ff81fe03145cc40ff97d2032c5be40fd9a1e30ec6a28aa1193500462ed801081d703ac19440f18c6619aa068c6971d8d025e0598140811f025c04740b7816e0d5205ac04d04e50236331831a80c33bdc0de40118d760ae415d801102ea187c31886710bea045c23c4011816a034435d82b9057603c400889a70c660c1c03086a10212208c815406181161aec05a8011134e18cc1838061092214ba030c0b5055e022c0b28fcd0d7605c2008c0f101160aec15a82af05721aec06880b500c2417419180af005a17d43058665026e004440c81031ee6212473a4011815e03f418382d1011a03fc008408d8476023424c816481ff0b4416980490982128405540fd8aba02bc17d8e4d05ba00a401281b708aa127400840f181160aec15782b90d7602d403080750ce219b42ff90350bea04ec7f78159082d0186030840a816b1aec19180af05720abc15a82bb011614dc05a819d00c2158425886710bfa17d4300837d082902d606883010ae21aec05782bb056a0abc04580b50ce213142fe86010ad202541cd40b58d7602bc29b82bb056a03c47c3808b1ffa41ec1448167003e02d407cc4b505e103c682e86bb015e194425f80f081a31aec05bc08b06ad027e7c28ac905f1022e1a887b1011603f404f854b01c6066c023834b06120d4405b815501a209fc47340d186a20d2c001809f0a96362c071819b008e03f404580b702aa050a05bcd8b061222c400180e3030e09fc7f780bd0bc6157c1ed809316961d0c21780d1021602da045c0fd03360d2c04f854b061222c4817835102a2044c07c808b1e1103f61a5809f197d0346096815511f60b841728d06813f04cc071834b013e034435190a51ede0864791804701fa0af41c8879481fb04cc07180d1214a0864023839d06963b6c791815f02ba0b641a8827f05fe03f45d78d5116ee35dc602802f0422171c06087c91ae903f61a580d11e460a0413f90a5036204cc07182190d4602643d4811481a3027c0a48351000600b40688a52813f0a9c1a58351013e1a8c85282c71db6073c12b825d0606057c3ca8b7707a1027e099807d056a0a9c0a480fd06a2000c01680d106960a5c11e81ad035e03fc13c812100d627142e985a500261f0c3bd91550bf2267c20e85c901663aa487189b106f2027c4df414981fa068c1a88003005a03441a58185156e08f415382b5029206be06681ad9a9235b4650815f02c230fc5d386df05c243f437186d91991061607183510ca21a8c8528f6f043205d630f866c81fb0d4400180d1069605440aa8edb01fa0a9c0a1414992aa28ec4c38a39029a26ea0a1cd6d025a042a0a0c5c90092106474b412d989a0b846a84121866a0cb44ae410b819a03fe257896681fb0d44001802d01a2068c0a88edb01af294c55b40d18266038c1a582371c2a38a46c682cf15160c0c10a88c721ea0e440fd40cd86720cec03540b7987e352468a8aa11941022e13f8186810b222443740838166098430e90db077601f202dc3c5016d01167e681648007000c0228c9c8007048466a800302f631f2022c003030a31f2001c0450106335400184dd09b6358c6b48d67026a016a001c0031ace01140418cd502ea3ff464e4003810633540968481008a03348748d69010a35741d1846501161d743b1873b0e7e0e2c1c3835f07e6000c6b140858f6636142838f89200101160228085019a43a2042c0450525000e0688003084e10942a683e106f635aa022c045010633540958d46808b11c404284731aba01140418cd5168a43ac0bf81751aaa327407e8b571ad606546a383a5019e369a042cb45006200cc0858c3c8107020c0af8d688107020c042829321d1033675d8f86810b068c06b40838346050407f8c3d01ae11cc6ae8045174a00bc0908c9d0106358c1e0843503fa351c0938aa11a26086410d81951ad6032c1d28dd68107048464e8ba50106035c2398d5d08c602146ad86d30c36403a042c0d708e635745d280ff187a0e8402280cd005e351c0428e6881ff2d142e340d79ede2a2c64e80ff0286035c346834709460bc20a1c18917e905060b08d68824305546b440859a8e08240428d128217344c22d8f86821309f43588795004a429483f40f3897a13e2042cd47168a080c10682111a4e34d40428d6a818f39443c540b18bda2132053c21b0a424122043c3c109de1602042c6fd004e0e5a03fc0890505018e10e83de80b70f0428f403b84fe412a001c0d10005002e020820905c61a2c2bb805b0dc6002c578400f8a22003c01d85bb00c610ec25d83cf1e36380c6da915713ae3f32031c00f0076144403f914b098e018a03fc3cf0b760bd40584063930e28ec4dd8afb0d76397c48e822507b900ee016803b00c63a944e1809f138900ee0538087005a00ec03f8dcb148901fe05380850662018c043803b00fe07140798d0f018e055470a40f38a220be43cb40c7852e0cf41a9407f924a270a01dc085014e16bc043806300fe0cc46cc87c30e121fdc110857f044600ec035813d1b1101fe016807f005a018c27289c4814f003c42a84b9125624a435e8063010a021c34283231282) (ReplayFast.packedGroup 6 0x67c1a940f18782367424a40e581ca0f14078427380ce156a029c6810d4a014a0b3c16507ee059a137c16d07de0592136cc0309be2ffa12ac23f125e25844c386dd11d1094e16391b1060d02b62e48e9d015a00aa111c44d0e5d06fe5238e4682eb190c0dd8508818f19dc11185d3053616a46cc864520321f0c6f785290e121c443bd86210cb206fc12982750caa17e40ba9023018e154a0b9c227066e175c34e411986ea1b241f581bb21bd04062a4884b1bf22972034c06900162672034ced1133e04040de84c900d22662080c1011da2267c2699131132d0406768899f099a2662037c011157901a68ae806f091601a40de406f8bda1af4080406989aa267a01cc4e7136242940dd8edb03de190c01c8069122616cc87f8509065e08943e187092316095408c8b3d03de3b6c083806f05b2224c44b8d451aae08340dc844314520ea43e4411983de43fc3e08757052e0cbc2d98643020e224c44b815f08da0d4c50c806706660d0c87683e11c662534806862905321b5c514845f0752121a034c6a30d4a42940dd806f058e07bc3448e7d039e287c36489dd009217240598069080610e4512916d0a921b5451040398d4626c485281bb058e07bc0018119065e244c73e8a1f0d92277406b85c9007101be27389b103de190c85281bb1db6041c0058a250b4a0dbc16c8893112e1a1c58c87c30f82287c38487571dbe1484037845f1226110c19782250372462c5a080e1164504660f78003023205cc489832f1c2a26c20b9c11904da385400181ef13620cb44be8173144a190c1ae8297054e25342e98dfb0a8e29ba08cc00302b20462136c15f0006046676d81ef12fa0cb419889b11d4a244a013c027003e04644094267898e28e20e0c1a303823acc7d3815102be07041da825f894a0bc20e0c34502a2057c1a782f1094a2bac2c0418f84c21fd40e089028033063c00c412581161ab2016c02d024909760168ab684b300b47134257805a1f4a128c02d147d092e01688d4849300b44984247805a28da122c02d142d090e01688a8847f00b44c2423b805a28ca11ac02d147508ce01689b8845b00b4501421f805a279210ec02d12a5086e016895c842b00b4507420b805a2712102c02d148508060168a0a83fb00b452241f5805a24aa0f7c02d144d078e0168a2283af00b448d41d5805a172a0e8cdd902c9070e16890ba821304244f741b7805a06cc51d84cb141d06ce01684cd09aa280a0d7c1af03662e6c1238b90836709341258cf6835f34246988249174106b60af815109510696007898c833b16fc4cf4187826a08020c2c98709aa25ca0c0c3d90bd615f20a4c1491f3905d6111870907c6094a0b5c1c50ce61c2477083d50a8e3c840354149838a16bc324822506560b04397872d0ce61c2438d8d930fee462c02e82e9075608344f4401d8a921edc3a9801c828b04b41528361046a00aa07fce291dca38546f282370b3a08e40a280ff00560e4c20d414387ae00aa0a0caf31d9504ce12d842c8203068c07940e38c7a0b44080859e81af1724059816902d6066c045819f01061c5c2c484070776011c0ea81d71fe5029e63c817b1989023e12d82191fee10b40e882ed0c0a0fd40d9408987f20fc4059827b0579018e044828b050e0ffa029c3250d3d014614a84aa809f17ac0474035806200bc01a8b25170a014c0188033006a309c59280630a42148c027802f170a0814028861705de1842031c04f006200cc01a8c27005e2e1459282f91852018c102813300a20ecc62785430466311a031c02f006200d45c28b2500a70ff46264051806200cc01a8c27005e2e145928a9911463e6c4bc83bf0a42086c33e83670ada178c12c404f809e00bc0188035170a1a4c01880351899013e0178031006a2e145928033184e096c0538a6e806b00bc02880530ca20b645cf80351752035c088804f00c6038c5c5405380a62084019802f00a22e5406b8d950fd6000c1988dbb1149014e01688a500063a942f3405180a220840b180030d2a22942f3833108d21fac44280b3087a216a028c65105b2035c06f803502ba04440318d4b19ba013e027805100a63892031c0630cd504ee0bb8be481af15ac01780d706b904ce2ca8f00825b0b440fa40e981d20e0a06ac28d01aa0a3a090c22904ce161c2d04109a37a340c1728d44820728e43de828481ff02448779189005503f65d9817d02f62ec206bc15f175d034e06980cb1755002e35d800a815f138427484bc80ef3e9c77681648017004408180d7066602bc03b832101fe002c49740d78022035c52d835b09fa06942c040af864601dc19080af01fe417401680fd156e002c035895311be253c4fe8f5281fb03f42a380111381040e0d2835c81fb040c057c0af002205cc2b180fc820701dc07f905d064604240d2800b020601aa084c01106b9040e4a78f9d11bd035e00886710ac60d7203bc0d70bbe29f41a1905d00220c8488a856300ee185c33885251b3e1aca07fc00b064601ac19081030bb600b407f832d0005040e2ed84cd126503fe266895c81fb46ec8a0843681af02bc15440558bba0252005c6bb0646417419080af0022176c016835d034a158c8dd8671228203c4450800b086e035a005c35d14b6160430b800b02aa0afc02a400b94b60d742c08617016e09b4889800b081a43bc7e6816b03fe)))) (q (q (ReplayFast.packedGroup 6 0x86427180350042104a01ac0010116096c0b2402f832a022c1a6802f19d204bc0008007060232d4101800305fe00240c48c93006a306c01882e1061645c4675872102b62c7c5c580cb1b6e1f2201ac15919d500be0be8008801b05f457440098686022c1a6800117c229fc0048045032a001c1808be7040604ac17f8219000600340ff84e300422ed45ff8bfb00620b8455a400d81162f8453f8045040604ac17f8219180601e45da8131001a2e04017803501ce411c15e80470082301c2f6839d17f614cc39c403598062f8417f8bff02720eb472c400d81162f8453f804505fe086406f800d02c6011c31684ff073a00d472c4045963e0034459402188e63c548d8802520b100260ca834d01162f8409580070002000c11e825b163e2e041808be7040600845fd8009008329fc7d384750b2100860ca834d0002001c1808be70406096c5c0808b163e08f45f0812b00060084004c009176900861a6800104b62e04017808b163e08f40ca8be1025629fc17f800703fe04c41808c0317ce0e8c10180211cb2301c04c8138804704dc4114021805e274c36586d71fc1001e1a6808b000e0acc15382f2800f000410c834d0686001c5578021069a022c47e402181b20af405e80550042222a003c343000206541a6808b000e010410880230f2a373c0b788fd16ae1b142ab8cac804706540208203069a022c525834d032a01041018343042234a400082190116036415e8fcf00450106003834301160d340ca80010432000c00885450fe60e64075817702e2012c0c74023961e015452540078686008c045834d032a2d4c000821915d2010406c82bd000e01142db8054808b03640458d951b9e3ed416c8cb5004206a4465830a800f080c0038dcf19690106045834d15d200040ca8045008208441018ced196a06c47c2853d0a763b6c15b81148083022c1a68b8b163e01146728be101020104000819500ae33b402c83a1074e337c66e83650df9016601786c31baa394416c900f01de337202bc08b069a33945c58b1f005e06541d78dd6808b000410c80e700220af2011c34300020044099400da08e023a003c211040633b465a85570f2900060ca834d0116001c011800d00ae01640008b8b036a056c67540238116001c1a68195001a015c02c8001171642940ab807f1f0e05c2000ccb30412000c16f80011fa10036852819501160d340038cb30412000c16f8033001a0d0c19e8023049a2e2c03f82ff17c201146ea80b9049216140354045824e2d4c7c38c1a8047000c65982df0fbe008c1a1820900060b7c019830116a6375405f82f2804732cc104800305be32d477e86f70e420c32003c195008a0d34001800d068a022c1a1833d214a096405080bf00ae032406182f30256082416f830b0e3e1bfc19982970602001c1208023035607a40f682751bb60782050c19504120d3400182df099a461a000c6f71ca20b7c1268001014101161a68045069a4294045817d17ca024e5ab807f220101e6095803105c237542429186808b31cc0bb816f17ca2d5c64a4007825600cc16f830b0e421bdc0e38efd000e375406180c900472f9c03f8b96801b08f40ca834d0006022c0118b57008a00346388cb3024600cc16f820906161c8437086f703963bf42888cb500f2211c0c7407996ae0d340458be105fe01e40608157171501e615a8195069a022c6ea839d00fa04dc67480cb07461bd466f400d80462d5c11e8195069a000c045812b001a03d4852815720fe262c0ac8a8103321bbc3788e510e4601e416f8209061501e65f290b117290036022802316ae08f40ca834d0006022c095807905be082418587210dee071c0068f31031d01e609d8c72808b0d340118b5705fe08f40ca8003011642941808f87137a0114095807917ca309c061803105c237548c3839d090a01f409a8d1880f30b7c18587210dc21bdc0e04045996632d460d88c503d63bf2011d0a5056a0acc153823d032a0d34001808b039205c47e680bd0046007c0498f7f04d2170c1c087a3008a044c83f816900f2047425e8f2b03ca31c46598ce5163a010410488bd1bad079621581e505be082418591870e421eac150846e83cb31cc0b78c9483933e1c18081b5025613c44de830b0e421b8437b81c1184e1b7c64a41c1838e3bf40068fd5185106d660d8c93154232ca0cac34d0116332c0e4817d16ae2fba099c2190265063e5a78c1a827309b45f040f18a921bca072c4ad1311038612881f5038a01b2069c8f712ce26fc826806a8197332c67480e119d9029614282671449010e0d1813900861252043c0cb014901ee17883d90e1d016e2cc90028087010c05b81a300b60f04178868107ca0edc03d838f03ca101202dceb300870d1402d834f0346010c0b0879904d6228412f404383460d3c001808b032a016c0e080870b020e741e283bd164a034c6a78d5319322e7c10785f10085034e0ca80d3041a0394170812706221c8439286e10d9e00147ea40e5832a30444bc80431709016e0d1834f00b62a2c072830680b7067c09c805b03460d1417881c1151605540d1813902a60d3c045866b0016193c07887990b0206d41de84011172063a072c0e50b0109fe88182f084fb04e41a7858d14dd050e05d814284f71944008854108b909e60cd819f008d053e0d885590aca14747028047029e) (q (ReplayFast.packedGroup 6 0x52c1028477003a0e4c128864f062900960168ed1027203fc0168ed1004a019c340844b064a0164331808d02ae0b4c033844b0d021cd4192806d091a123c26b8061083e01a4480811308c2040a034c32500da1234247806101ba02fc6cd8843213a0814004801d04a202042cb406789ae1234247848100c2107c0f78067011e094403482c7214a39f40ec81f50172181c06584ed0cce03cc03d40b99ae62da433385a700f73b8c0824069890201840f7808f04a2193c033806d04e6032c5b4863f0ff50096768802d00b2135c3318667042a018420f8db3098603640f784d71b661e6401284950d4a04dc09a806d1202070c80990111cee01ec8a740258d02135c3cc83bd00d201b418d89012026009483d81c280d30edc1de848100c23b6c8528107037603441288e7f01bd0156327866d0cd602dc2b3856500a900b6768807f04690036006802c80c3030c0308ed10881018603f80411da201a400580e70186279c05c890501c601844b740e3844a169481680db0f7636bc0c58f528173039c07180b881cf030c4f384c713b9038e1a18f3701861a0406f809312dd037e02981048173002c06189e700d2251419a919f098e25bc4ee80618c8645f43e087571db60c940838060802302f4008406f817201ba061c04100fe01a419c84cd09aa06f403480fb0cfe278470587cd062e25b419288728023004405c80df01ce030c07140fb80fe03ea07fd113008503ee266821e81030bf4040835281e7014c05740ef87862a8a064c59b045e08ac353409f8682027a020ce1520623a9427387971f0a0c8c272833d059e03241a48683067e08dc7728de504723e1c04280410116054c0d788e9099a23b2064c683066638a407f8ea5059e08dc70a8ee51bca08e419190310f2e010607d80c901e6045c1a080410cc1032606480ee827741641a940ff8336385419980ff206103ce7ca835281933bb40648352815f095c09d400d834605bc057800d0d7a03ca006c16f1bc610cc25383d9034600347fe81f10c1105be0d186bd09f502ae7d3815902be105a040c08102aa02aa078c0f1047505a65c3817b02fa2de20a0ceaf05e103fe07f8eec8033050400c8bc102fa319a0b2c2a72095055e3318262814f029c0bf81de820b32fc1a18104828300640bf8193177104ee11a8139898e07ba099c6590daa284a098c235130e24745338a2e825f07d414d821a803702f400d412b883643bc20841278bd6049c23b841b08fe104409a90030d6607cc2ec41278bd60e141c6853903ce176201ac0351b35048e2f085c315920a9c1a986271d9d0456059826e82270d4c30a9058820b0b1c3d241039b36052c30c40d58452280406a8ece803709ec00d40118022006a07ac5ed033902262f6808881e717b407940ef9586006a005c00b003503ae2f683c880df01bc00d40e79eea006a071cde10035037e83a801a81bb17b440f40d98bda25c2065c5ed113503262f685448187158c00d40c18bda3fe2025c5ed009502fe2f68f2a817b1aec00d40b98bba006a057c431003502962f681d48143019c401409f872611ea04ccc43185617c462040078e82001a006c741001900660c88018811f191c1cf408181c602aa025c0af1e510106082811a803701040258ed10102023c00d809f141a11142418edb0132041c49485b3065e28a204fc08f1da2020404f813f13ea289204fc01b011e3b44025808100820b1c04c8929098e43b4512833300a60c1204cc04100963b4400d90a50376023c26b8edf147a2c64364836f13e2419c052401b811e3b44020804b010226442ea895b00f2289434082c1065a190c00d8333012624a411287710f821eec6d7831d027a02644f88ea31e8e27ac50681f92186369204cc081044a010419682c10096190c3b887bb1b5e0c7409e87c1011e3b442ea895b00f2289453a8a3d206e3694861809881270a9c11483530b42066c0ae816101aa04240f9809f01b9006e0478ed1008202042ea895b00f22894160832d0c86006c4948eb513e2381c1ac87c1027a024c04ccd9b1419024e0478ed10082012c04085d512b60b0426b90c31e6e3d0a047c4cd0095020602584d71da21ef4052404b809601fe0d186bd00b101e609f850d065a0b042ba8573063a38fc83c405986ba015e00080b680973b4451c804b130601644a890a50082015c4db86dd1232175c11383370cea06ec0ed8a2b0a0216ac75086c916321f0c3dd89e306de1e343b48d811b5e419c3158a150c460c7a02cc04b13060b1c1a1830500a6134c50a404b80ae26dc020832d1d6e1eec6d7804b22322462025c04100ae26dc1968eb70f7605cc4a88f371d6a28c4229804a80af0c4c1a4810280ab0004309404b8082190c2698a150082383c19c87bc808b193c2ac8f130a4e160c29f40418082078c26984c703fa45741234041808201148988246808b1334022403586860a9c01a812080830104022ced103f9010626a8200806b054c1a9402f8cf611240a04021804233340c98bd4804305fc5f8401f846a13541164009801220f2006c48b097a1efa004cbd305c203f2003c48b01e50006045834d00020864003800916ae01fc141800d1d76022c00380930011003600f80d909c604d443e907b111e169c0e840098002001c10c834d01160024006802f09c607fc01080fb1e2a104a010c0070002) (ReplayFast.packedGroup 6 0x3d4c88f88de8043003471b80210012090c0a481d680470d0c09684f2802f3674192800d0046014c025801680a70d0c090816106a5005e01184b500c2002c004851107b2210c6cd815b0fae098445a8017037604ac364838501e237b411d4023896a0184192800d054e008c025ced10626033418740239da20a9c14b800b00461ddc3b9870d1b5e1f047458235043a08fc2e8821303123bfa011c2b30562187c00080090a22247c1ba800b0c8e3d343db85470cde40bc23e8117010a01f41c78980802f3b4411a800d0d02366c6ce83d7027a005c1ac898680431f1c7458f7300c1006622585e9016e016475d819f035a09f2006c681001214440208233001a258485286a3064a1a940dd82530372373c22886c90a16018400080ac801b3b440048041046616ac32089bb001600344788019004201848338ea906de107428b8753042d00868c6800880330104004800b0a8e15244d280190296051c0fb40199da2002402082331376002c00688f10032033403585d70046008403084b501ad008676880090466190433a89bb0a021b241ba82e505b6017c010401986860b64020823300121444005800d11e20a9c09080d506a60be40b0815d021100361988d990f8619cc0b588651349002600680410016169402585d100a60b64322800904ba2f8c3e1878700c61a04034864f00de23c403d8343025a40dc1528295134a196427984d51346112c0938d9b222617ac1a9858b064e006203dc00b008201ac06680c680df003400585a500a6191402582d90082002412e8be30f7636bc2aa806f2232237a037c069001a002c029804b0012174481b806f0c72245a037c053001a002c2d2864500960b64020800904ba2f8c3dd8daf223101a6006800b0b4a014c322804b05b20104004825d17c61eec6d789b32232069a031c04b0082018c26989aa80c7012c269804b001a002c2d280530c8a0b64020800904ba2f8c3dd8daf2232243a004c053001a002c02585a500820024034805b00c626ac2aa894a80d3002402584d31421002602982d9001a002c02585a500821a0400489b30aaa253c1a1809280132b243278681001a014c322800b0096174402a80090cde112c17b87350a8e01a42d882d3089644247b180b48013002c020800d0096014c16c84d50d0200241ec8409128d01a614b8dfa80ab2b2402a807d091e001202ac64f00aa199c1b58ac90d0216c40748e7720220014040847e80a70034005804b0ba20104031805312fe25844bb864f00aa18bc4748ac900d20bdc0378667091e0dac03e85b10102235a037c053001a25fc321804b001601044b083390b4a229c707898080d3014c025800d001601044b0833912fe169400288a71302190c707405380c6012c0298edf14220c9426a89fe80a701a401ac32500a600d454f406980c60034005804b0ba20104487862f1355018e269804b9da2003400585a5008228bc4dd864f0096286403189871dbe3b6c85286a5123a041c0dd81d90c86111c1978a290a12120450290c10686053c79140639da2012c50c8041137601e4006404b9da201044dd804b130e00340058063029a2552025ced10016012c0318a05123a01044dd800d02ea4292031ced1145e40dc03180df130d018e768800b145e40dc51a800d008226ec025891d044a169433a82c1205a036c3e0813d07ce44b2025ced1145e012c4aa805b8686048a025ced1008226ec0068a2f1dbe17544c3404383a60b2c14f400d8de63b440068235006a0c9401dc4d3048900d676d810f0d4a001408d88a702090036768803b068604b43278041046608fc11a80af001a0ce422584f3040e128c01a81590276021201dc21d1da208d401d865b0cb208b411d85591dc500ee0188ed1008208cc11a8337047e0b040378df50f9a1cac21f813d1b3601a2018ced1015d008e32085ab1bde196c010c843134500660aa8020801325cc0a689a2800b00140218058800b198c35e8005026a061c24a858f00b5001635e8db3017a1aa4021802301820f0424a811d026e001400480a9003243bc75a8091081e0bc434084b509e608c41ff816c8013012c1e080bd0d521af40218667000232dc047803b01fa068441e8009117e00c42fb831117721c9417880c50d9e12d41d5816d07ea13da01dc03b02cd012e35486bd0086198c56a80a702ce2f4c20790ef01f209fc0128088800b1af401183c1092a04dc6d980bd0182010c00280a70d521af40218167011a2ef2002c6bd00460f0424a8137023a36cc05e80c10d52010c333807b0002059c0478005007743bc75a803b0096018c31a8140800b08441f080fd03422efc0048031019e0c443908e510dc2021c0868169000a0fd449183ab09ed023e0b38965011b43bc75a82f10d0212d4044c06302d901ee02180230d7a0f0424a81371b6602f406087990d5201ec00c803b009605e4044403b81f205b2011c6bd1b661e6405e80430cce00ec00c841317a6259400080230422068441e811f01fa17c42fb88b702fa2f1201dc6bd1b6602f402186670076000447083431d0d00ee02180a900f600ec184407b80860d4a034ced1036d005e24f814b002d019e20085810ab5003634d800d036500b65548eda804b172408a401d9da200b400e84d7036d0076768802d003a135c057401d804a0184016841f1da21a042258d9b1086))) (q (ReplayFast.packedGroup 6 0x4f42658091004602047538078803f046c03b803f1581006e003800900820034041801101220004002801315fd001e020800d0106004404886bd000500060098001000e0022000c013003e006c00886430082003426b801300420a5c00082ab0c3e009c096802d007a385c019403d804e04b402685eb0cde42f4259803d0a1e09dc08b8f87118e099405090f908520e341fd83c68067013455180ef07720efc0a1904e805b187c020800d0106004404891a10f861dec3278a8f0a8e15942fd8dfb008e01842e681170b820ddc45881448043004c560401f855a2b0200dc0830022112c020800d01221a0432191a10f861d2426b85a50bd644446cd8061028e052c20f80eb07ae00ac22b83d30149004e0d180090036444c02080830026131c03a40138082003404180110122190c8d087bb1b5e131c03780130065006e020800d0106004404881a30012190c8d087bb1b5e132c011808100f2004e7a9818b1d4d00460098001005a194400982ad0556187c337854700020a5c03f800922fa1f0c3bd85fb00c23c8c32882ad0556187c337800100224294352814e80270d0c7918edb06a6066c0cf802d0ca205740a880130a5a19bc0f9861e8027026c1eb86a3059a00ac0d8829e801b01fc00480131d6a0a9c1148343158203541488061025a066c0cf81f30176107c023800d0d463b6c0168cbf005601340af83410b220db45b4400d8026016c1a182a701aa2b0479b808302420be40ae816102120032009c07f001201042d28083003e012c00d8547002644444218061010a190c2e781be8027006c2a3801f00fe002402085a5016e191400987c30ef6008403585d3037e37ec2f98061052e107405985c9166e438a010c083029a131c036401b803e01042d2808300aa02dc00d802100d9006e2d28083003e190c34387c10eae0104007844700362a3c729886880ab01fc004801f0b4a020c020804b1dc6021488880610202006c02a8a8e8097007c02080af0106020403d814d00f1007e03f80090106007c19284c70071007e76f80af0106001403d802d003e43042e980010a8e02d2006c04b00fa003205bc07f0012020c263806e816b190403f80090b4a45b40df81bb22be018203ec07f001204042a48061232a45b2024c04900f9001e35e8006815f01fc265800881071334041409781660392010d0f700e9006e00d800d21ee0082042c085140e012a041c07f001101f62e480b3117605b40cd819f0116011c38b8589083101260e786a3012e3b7c2e480b30092101c1b486510222020c03e82eb1c32166c13140ad9da203d2054ced1025d029e76880d281473b4407040399da200e204eced10215003e768800e81333b4449240939da21f42048ced104b1023e76888f6811b3b4405140899da20942043ced104950216768895881033b444d4407b9da2252203cced112e901d676889b080df3b444be406d9da22532034ced10435019e768821480cb3b4410540639da2081202fced103e9014e76881ee80a33b44036404b9da2263a01dced111d900de76888e280673b4448940239da22432010ced1137d007e7688a0880373b444ab400d9da22632004ced1001201044dd84d30019005e7688016801b002400680411355005e00280748013006c7688021003e00240068511027e377c2698061034a00444aa833521da005c48e40219da2007c004800d0a2228644bb90a503761b24030801112961b744878017839e1a2400b86d503f5007e768800b001a01e450c85d1026615ba00dced1001a00ec11a401784a63c8c06480011c31004685283431d6a42b2006c00b002e001400880090a22005c5558ed1002e006c03a8009096a01841ba80110a2204c42e88011001a0c4c12e80090c8e005c00f83390af618bc32d89088037004400d8ebb16de02dc1a1805280373b4400485a30022005c0068313069e00b412e8647003e46843e187c10f7619cc384871b1b5e00dc160801b044a1fdc6c981c5223201748c5829d06e60ba445689e880373b440088017123a135448440118d020024008801b0b46191c01181b9214a3b6c22181bb020e146c3bf875b08bd006e00d8011802200243238ed10012005c2888021096a172483380b300ce035c03a8a8b0336022c0418b3708d500860048023004215fc2888061006636d4768801f0012168c00b800d231a152401b814d0f3e0ce46bc40379da20612019ced1002e007c2bc857f0012008c2d1800d1d161f0c3a4877b084200cc153804b0f3e0612019ced1002e007c74587c30e9200240118b19006606ec8c685510a9e151c002803700ea168c006835304c204641998163083a17c43cf809911d634e441281291cb100de00b801f000a0024011808b231a2c642a381bb205209840b0812480470dbc1ba906700c1008676880170012144401084b520ce3aa4059842900ce0da403a801f05460492010c0610012168c006867b0a0200840a58147003e46347458b190f8606ec3a483e907da10742f785f1013a0f8c84d8261006e08840b2905104e100860308009229e007c221918d1d16151c3e0885d2051007e768801f002f3b44225800d00121444192800b002e014c1a18023004e04b425a806106ea04c419c85d1004208fc03288e880430034189825d0582008418c813d00a1014e768800d0626097412a804b0042) (q (ReplayFast.packedGroup 5 0x14033800d00fe002400e8aab000e0122006c0410002020c032800f00be089404880030a22028c00e800d00a6014400280670b461114039806300221c1c3968015049e3d4c7538069052e0ccc09e85e5092614aa008c08300020144007805f000a019c0018065088a01cc03182250122144405182c10c92168c04687730e363b84174805d0a8e153c2a889e91e42462c03487051b5e447a007c0010106014403282c10cf60034029801d096a000c324800500ce168c28890671d523ad405980d706de36d41dd8069027a0dfc19a87b500521cbc3968f050ce60f9c2c9851700c6151c29f400d8106003c00140058002001403f8030800b000404191110039000e0008083003a000c88880050d7a00040184003800a1af4004800301160004041801d00ce005c003c4b50986014a002c0570007020c0008041003a0224002800700a2192c03282c100063ad4048804500c6140c2e0805f044a19ec00680670cba0f9c017872d00a63a9c2f5813d0a5500360008083003a004400484c72222014a003c0010106022400e85c1000a193c7c080030d46010c14f802b0c6e013a002c0010106007400180890b822b3c002805109d609e456040058002020c00e80031d6a022432782d9000e077400686bd0022001433640118002020c35e80890c9e3d92006c0090002020c00e80890b82131c22b8052800f000c00080830112159c3278fa301060004044801d0ace193c0e68eb505b20ddc2e08009098e014c25a844f0301000e00080830112010400e85c1159e01943278069000609e42f0856709d60cd402f8091204201441118782800700040418089008200742e0864f00063b7c70c80b30b62166c2c9822b045e009407b86ab1f0e41fc31f809700e2027c04a80aa80070004041805f0b5202a402c86bd00120d4c19980690ba60104032808d010e000c02880911ea632e4695872f032e1dec2fc81830845000e0008083006a131c0294001800201fc26380088003003404180030d7a00240208011006a0004003803a8003000400680830c8602448d087bb1b5e0064009809d0f1e04f46cd84cb00f1006600680830122190c8d087c30ef61c24000809900d6029c0c683d50caa193c1ca80ac8027003404180910c8646843dd8daf00023a9c88f813d0996366c03d401180820004041806d007201d40a6806e800f00040068083006e05340474003801a001c00280030106010404880190071001e006808300823aec0488002800301040068083002202440098001000e000c35e8009002e12d404940078002004c020800d0106004404885a5000e002434787bb1b5e006c058801f01da) (ReplayFast.packedGroup 0 0x16020c00080030a22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23506 : (runProg 6 (evenMask 217) (s23506,get4 s23506 0) p23506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h64 h78 h91 h94 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4187,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z5798,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1972,(R Z7027 u46 46),Z1972,Z1972⟩,Z2898⟩,⟨⟨(R u1 Z176 1),Z4619,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,Z6110,Z1162,Z1162⟩,⟨Z2242,(R Z7277 u64 64),Z2242,Z2242⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z430 65),Z5133,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),Z6402,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7516 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3501⟩,⟨⟨(R u15 Z716 15),Z5398,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1763 u106 106),(R Z6730 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2736 53),Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4285,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5831,Z1023,Z1023⟩,⟨Z2046,Z7086,Z2046,Z2046⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z249 u14 14),Z4654,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),(R Z6190 u92 92),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2330,(R Z7369 u64 64),Z2330,Z2330⟩,(R Z3259 u123 123)⟩,⟨⟨(R u4 Z551 4),Z5179,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u94 94),(R (R Z6494 u92 92) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2602,(R Z7586 u92 92),Z2602,Z2602⟩,Z3582⟩,⟨⟨(R u78 Z799 78),Z5551,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1825 4),(R Z6839 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2753,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4374,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1081,Z5865,Z1081,Z1081⟩,⟨Z2082,Z7146,Z2082,Z2082⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z335 4),Z4701,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z6266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2395 u106 106),(R Z7433 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3317⟩,⟨⟨Z618,Z5234,Z618,Z618⟩,⟨(R u96 Z1583 96),(R Z6564 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2661 u123 123),(R (R Z7688 u92 92) u94 94),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3649⟩,⟨⟨Z877,Z5580,Z877,Z877⟩,⟨(R u68 Z1862 68),Z6908,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2785 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4488,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1123 u94 94),Z6010,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u42 Z2162 42) u46 46),Z7190,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u68 Z373 68),Z5067,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,Z6330,Z1300,Z1300⟩,⟨Z2491,Z7474,Z2491,Z2491⟩,Z3413⟩,⟨⟨(R u78 Z693 78),Z5333,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1663 1),Z6646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2700 124),(R (R Z7755 u46 46) u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3727⟩,⟨⟨Z914,Z5688,Z914,Z914⟩,⟨Z1924,(R Z6945 u64 64),Z1924,Z1924⟩,(R u117 Z2843 117),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4218,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z5806,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1976,Z7038,Z1976,Z1976⟩,Z2903⟩,⟨⟨(R u65 Z202 65),Z4624,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R Z6130 u94 94),Z1172,Z1172⟩,⟨(R Z2267 u60 60),(R Z7297 u94 94),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u42 Z450 42),Z5158,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z6426,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7522 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5404,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z1788 u39 39),Z6787,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2740 117),Z3793⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4290,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5838,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2057 103),(R Z7106 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z262 78),Z4667,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1212,(R Z6218 u46 46),Z1212,Z1212⟩,⟨Z2346,(R Z7391 u64 64),Z2346,Z2346⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨(R u4 Z561 4),Z5189,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R Z6514 u92 92),Z1499,Z1499⟩,⟨Z2609,(R Z7632 u64 64),Z2609,Z2609⟩,Z3589⟩,⟨⟨Z811,Z5558,Z811,Z811⟩,⟨(R u4 Z1833 4),(R Z6862 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2757 53),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4394,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z5962,Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z7159 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z345 4),Z4707,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z6286,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2407 47),(R Z7442 u92 92),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3341⟩,⟨⟨(R u78 Z633 78),Z5284,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1592 91),Z6578,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2667,(R (R Z7704 u64 64) u92 92),Z2667,Z2667⟩,Z3675⟩,⟨⟨Z888,Z5673,Z888,Z888⟩,⟨Z1871,Z6915,Z1871,Z1871⟩,(R u117 Z2789 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4498,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1127 u94 94),Z6034,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u47 Z2196 47),Z7194,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨Z387,Z5081,Z387,Z387⟩,⟨Z1313,(R Z6348 u64 64),Z1313,Z1313⟩,⟨Z2495,(R Z7482 u64 64),Z2495,Z2495⟩,Z3422⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5354,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1694 65),(R Z6660 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2709 124),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3733⟩,⟨⟨(R Z938 u27 27),Z5693,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1945 u46 46),(R Z6972 u94 94),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2847 117),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4238,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z5817,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7067 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2907⟩,⟨⟨(R u65 Z212 65),Z4642,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,Z6150,Z1179,Z1179⟩,⟨(R u124 Z2285 124),Z7305,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3205⟩,⟨⟨(R u78 Z478 78),Z5166,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6450 u92 92),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2560,(R Z7529 u94 94),Z2560,Z2560⟩,Z3540⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5414,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1799,Z6797,Z1799,Z1799⟩,(R u117 Z2744 117),Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4294,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z5843,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2064 103),(R Z7122 u92 92),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z269 78),Z4673,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1219 96),Z6234,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u78 Z2378 78),(R Z7401 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u68 Z574 68),Z5206,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1518,(R (R Z6532 u64 64) u92 92),Z1518,Z1518⟩,⟨Z2622,(R Z7643 u94 94),Z2622,Z2622⟩,Z3595⟩,⟨⟨(R u65 Z840 65),Z5565,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z6884,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2761 53),Z3854⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4414,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1099,Z5978,Z1099,Z1099⟩,⟨(R u121 Z2126 121),Z7173,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u4 Z352 4),Z4719,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6302,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z7448 u94 94),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3357⟩,⟨⟨(R u78 Z679 78),Z5294,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1652 96),Z6594,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2679,(R (R (R Z7729 u46 46) u64 64) u92 92),Z2679,Z2679⟩,Z3691⟩,⟨⟨Z897,Z5679,Z897,Z897⟩,⟨(R u117 Z1903 117),Z6934,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2808 53),Z3884⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4511,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z6070,Z1135,Z1135⟩,⟨Z2219,(R Z7201 u64 64),Z2219,Z2219⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u1 Z398 1),Z5108,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6370,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2499,(R Z7500 u64 64),Z2499,Z2499⟩,Z3471⟩,⟨⟨(R u15 Z707 15),Z5382,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u42 Z1720 42),(R Z6674 u46 46),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2722 53),(R Z7833 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3741⟩,⟨⟨(R u91 Z945 91),Z5704,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1954,(R Z6992 u94 94),Z1954,Z1954⟩,Z2878,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z5822,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7078 u46 46),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2911⟩,⟨⟨(R u65 Z219 65),Z4648,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1183,(R Z6168 u64 64),Z1183,Z1183⟩,⟨(R u47 Z2310 47),(R (R Z7352 u64 64) u92 92),(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u91 Z535 91),Z5174,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1470,Z6474,Z1470,Z1470⟩,⟨Z2582,(R Z7560 u64 64),Z2582,Z2582⟩,Z3563⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5525,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z1808 103),(R Z6819 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2749 117),Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4307,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z5849,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2068,(R Z7131 u94 94),Z2068,Z2068⟩,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z289 15),Z4688,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1226 96),(R Z6250 u92 92),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2388,(R Z7424 u94 94),Z2388,Z2388⟩,(R u124 Z3307 124)⟩,⟨⟨(R u68 Z590 68),Z5228,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1569 15),(R Z6550 u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2639,Z7662,Z2639,Z2639⟩,Z3629⟩,⟨⟨Z859,Z5570,Z859,Z859⟩,⟨(R u68 Z1854 68),Z6902,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2781 117),Z3868⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4482,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,Z5998,Z1108,Z1108⟩,⟨(R (R u42 Z2157 42) u46 46),Z7182,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z366 68),Z4731,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z6314,Z1288,Z1288⟩,⟨(R u47 Z2459 47),Z7462,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3376⟩,⟨⟨(R u78 Z685 78),Z5306,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6614 u46 46),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u124 Z2694 124),(R Z7746 u94 94),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3712⟩,⟨⟨Z905,Z5683,Z905,Z905⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6938,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2833 117),Z3959⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4596,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,(R Z6086 u46 46),Z1157,Z1157⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7239 u92 92),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z422 65),Z5129,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6386 u46 46),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2503 u111 111),Z7510,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3491⟩,⟨⟨(R u15 Z711 15),Z5391,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1750,Z6714,Z1750,Z1750⟩,(R u53 Z2728 53),Z3776⟩,⟨⟨(R u91 Z961 91),Z5792,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1966,(R Z7015 u64 64),Z1966,Z1966⟩,(R Z2883 u64 64),Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4190,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z5800,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,(R Z7030 u64 64),Z1973,Z1973⟩,Z2900⟩,⟨⟨(R u1 Z180 1),Z4620,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,Z6114,Z1163,Z1163⟩,⟨(R u42 Z2243 42),(R Z7286 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z431 65),Z5134,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z6410 u94 94),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7518 u46 46) u92 92),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨(R u15 Z717 15),Z5399,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1764 u106 106),Z6736,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2737 117),Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4286,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z5833,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2047,Z7089,Z2047,Z2047⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z250 u14 14),Z4657,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1205,Z6202,Z1205,Z1205⟩,⟨(R Z2342 u111 111),(R Z7373 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u4 Z554 4),Z5181,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u94 94),(R (R Z6496 u92 92) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2605,(R (R Z7587 u64 64) u92 92),Z2605,Z2605⟩,Z3583⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5552,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1827 4),(R (R Z6844 u46 46) u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2754 53),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4386,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,Z5868,Z1082,Z1082⟩,⟨Z2083,Z7150,Z2083,Z2083⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u4 Z339 4),Z4702,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z6270,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 Z2402 47),(R (R Z7434 u92 92) u94 94),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3321⟩,⟨⟨Z619,Z5249,Z619,Z619⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z6566 u64 64) u94 94),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2662,(R (R Z7691 u92 92) u94 94),Z2662,Z2662⟩,Z3651⟩,⟨⟨Z879,Z5583,Z879,Z879⟩,⟨(R u68 Z1863 68),Z6909,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2786 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4490,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1124 u94 94),(R Z6014 u46 46),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,(R Z7191 u92 92),Z2189,Z2189⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z377 68),Z5072,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z6334 u46 46),Z1302,Z1302⟩,⟨Z2492,(R Z7475 u46 46),Z2492,Z2492⟩,Z3417⟩,⟨⟨(R u78 Z696 78),Z5334,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1680,(R Z6652 u64 64),Z1680,Z1680⟩,⟨(R u124 Z2703 124),(R (R Z7758 u64 64) u94 94),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3729⟩,⟨⟨Z915,Z5689,Z915,Z915⟩,⟨Z1928,(R Z6949 u94 94),Z1928,Z1928⟩,(R u117 (R u103 Z2844 103) 117),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4230,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z5812,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2007 103),(R Z7042 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2904⟩,⟨⟨(R u65 Z206 65),Z4626,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,Z6138,Z1175,Z1175⟩,⟨(R u124 Z2274 124),Z7298,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u42 Z456 42),Z5159,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6434 u46 46),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7523 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5406,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R Z1790 u39 39),(R Z6792 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u117 Z2741 117),Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4291,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5839,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2058 103),Z7110,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z263 78),Z4670,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1213 96),(R Z6220 u46 46),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2347 u111 111),(R (R Z7394 u46 46) u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3298⟩,⟨⟨(R u4 Z563 4),Z5192,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,(R (R Z6518 u46 46) u92 92),Z1505,Z1505⟩,⟨Z2610,(R (R Z7633 u92 92) u94 94),Z2610,Z2610⟩,Z3591⟩,⟨⟨(R u1 Z814 1),Z5559,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R Z6873 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2758 53),Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4398,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z5966,Z1090,Z1090⟩,⟨(R u121 Z2121 121),(R Z7162 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u4 Z346 4),Z4714,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z6290 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R (R Z7443 u64 64) u92 92),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3352⟩,⟨⟨(R u78 Z634 78),Z5285,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1640 96),Z6582,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2669,(R (R Z7711 u64 64) u92 92),Z2669,Z2669⟩,Z3677⟩,⟨⟨Z890,Z5675,Z890,Z890⟩,⟨(R u53 Z1879 53),(R Z6916 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2805,Z3881⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4506,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1128 u94 94),Z6042,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2198,Z7196,Z2198,Z2198⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨(R u1 Z389 1),Z5082,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z6354,Z1322,Z1322⟩,⟨Z2496,(R (R Z7485 u46 46) u64 64),Z2496,Z2496⟩,Z3424⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5355,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1700 65),Z6666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2710 124),(R (R Z7768 u64 64) u94 94),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3737⟩,⟨⟨Z940,Z5697,Z940,Z940⟩,⟨(R Z1946 u46 46),Z6976,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u117 (R u103 Z2848 103) 117),Z4161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z5818,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u103 Z2025 103) u111 111),Z7068,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2908⟩,⟨⟨(R u65 Z213 65),Z4645,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R Z6154 u46 46),Z1180,Z1180⟩,⟨(R u124 Z2287 124),(R Z7306 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z490 u106 106),Z5171,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1447,(R Z6454 u94 94),Z1447,Z1447⟩,⟨Z2573,(R (R Z7530 u64 64) u94 94),Z2573,Z2573⟩,Z3546⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5417,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u103 Z1802 103),Z6798,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2745 117),Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4295,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z5845,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2065 103),(R (R Z7124 u46 46) u92 92),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z274 78),Z4674,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1222 96),Z6238,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2382,(R Z7410 u64 64),Z2382,Z2382⟩,(R u124 (R u96 Z3303 96) 124)⟩,⟨⟨(R u68 Z577 68),Z5207,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R Z6534 u94 94),Z1553,Z1553⟩,⟨Z2623,(R (R Z7648 u46 46) u94 94),Z2623,Z2623⟩,Z3596⟩,⟨⟨(R u65 Z843 65),Z5566,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z6886,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2762 53),Z3856⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4418,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1100,Z5982,Z1100,Z1100⟩,⟨(R u121 Z2128 121),Z7176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z353 4),Z4720,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6306 u92 92),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z7449 u46 46) u94 94),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3359⟩,⟨⟨(R u78 Z680 78),Z5296,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6602,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2690 u60 60),(R (R Z7732 u64 64) u92 92),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3692⟩,⟨⟨Z899,Z5680,Z899,Z899⟩,⟨(R u117 Z1905 117),(R Z6935 u92 92),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2810 53),Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4590,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,Z6074,Z1151,Z1151⟩,⟨Z2224,(R Z7214 u64 64),Z2224,Z2224⟩,Z3105⟩,⟨⟨(R u65 Z415 65),Z5109,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6372,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2500,(R Z7501 u92 92),Z2500,Z2500⟩,Z3477⟩,⟨⟨(R u15 Z708 15),Z5383,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u42 Z1726 42),(R Z6694 u46 46),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2724 53),(R (R Z7839 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩,⟨⟨(R u91 Z948 91),Z5707,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1961,(R (R Z6997 u46 46) u94 94),Z1961,Z1961⟩,(R Z2880 u64 64),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z5824,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7081 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z2914 57)⟩,⟨⟨Z225,Z4650,Z225,Z225⟩,⟨Z1186,Z6174,Z1186,Z1186⟩,⟨(R Z2320 u46 46),(R (R Z7358 u46 46) u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3211⟩,⟨⟨(R Z541 u79 79),Z5176,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1471,(R Z6478 u46 46),Z1471,Z1471⟩,⟨Z2585,(R Z7567 u92 92),Z2585,Z2585⟩,Z3566⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5526,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1815,Z6820,Z1815,Z1815⟩,(R u117 Z2750 117),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4309,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z5852,Z1070,Z1070⟩,⟨Z2070,(R (R Z7133 u46 46) u94 94),Z2070,Z2070⟩,(R u121 Z2943 121)⟩,⟨⟨(R u103 Z323 103),Z4690,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1228 96),(R Z6254 u94 94),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u78 Z2389 78),Z7426,(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨(R Z595 u92 92),Z5229,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u15 Z1573 15),(R (R Z6554 u46 46) u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2646,(R Z7666 u64 64),Z2646,Z2646⟩,Z3642⟩,⟨⟨Z864,Z5571,Z864,Z864⟩,⟨(R u68 Z1857 68),Z6905,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2782 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4485,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,Z6000,Z1114,Z1114⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z7184 u46 46),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z367 68),Z5057,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1293,Z6318,Z1293,Z1293⟩,⟨(R u47 Z2461 47),Z7463,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3378⟩,⟨⟨(R u78 Z687 78),Z5309,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z6622,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2695,(R (R Z7747 u64 64) u94 94),Z2695,Z2695⟩,Z3713⟩,⟨⟨Z908,Z5685,Z908,Z908⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6940,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2834 117),Z4122⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4601,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,Z6094,Z1158,Z1158⟩,⟨(R Z2239 u123 123),(R (R Z7253 u46 46) u94 94),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z424 65),Z5130,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),Z6394,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2504 u111 111),(R Z7511 u64 64),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3493⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5393,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R Z1760 u106 106),Z6716,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2729 53),Z3778⟩,⟨⟨Z966,Z5794,Z966,Z966⟩,⟨Z1967,(R Z7021 u64 64),Z1967,Z1967⟩,(R Z2885 u64 64),Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z5801,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1974,(R (R Z7033 u46 46) u64 64),Z1974,Z1974⟩,Z2901⟩,⟨⟨(R u1 Z181 1),Z4621,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1165,Z6122,Z1165,Z1165⟩,⟨(R u42 Z2253 42),(R (R Z7289 u46 46) u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3158⟩,⟨⟨Z436,Z5137,Z436,Z436⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z6418,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7520 u92 92),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5401,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1765,(R Z6747 u64 64),Z1765,Z1765⟩,(R u117 Z2738 117),Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4287,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5834,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2052 u39 39),(R Z7091 u46 46),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z254 u14 14),Z4665,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1208 u32 32),Z6210,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2344 u111 111),(R Z7387 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u4 Z557 4),Z5182,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1497 u94 94),(R Z6502 u92 92),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2607,(R (R Z7593 u46 46) u94 94),Z2607,Z2607⟩,Z3585⟩,⟨⟨(R u96 Z803 96),Z5554,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1828 4),(R (R Z6847 u64 64) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2755 53),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4390,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1084,Z5871,Z1084,Z1084⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7151 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z340 4),Z4705,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),Z6274,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2404 47),(R Z7435 u92 92),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3331⟩,⟨⟨(R u78 Z631 78),Z5257,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z6568 u64 64) u94 94),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R Z2665 u123 123),(R (R (R Z7693 u46 46) u92 92) u94 94),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3671⟩,⟨⟨Z882,Z5586,Z882,Z882⟩,⟨(R u68 Z1864 68),Z6911,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2787 117),Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4493,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,Z6022,Z1125,Z1125⟩,⟨(R u47 Z2194 47),(R Z7192 u94 94),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z378 68),Z5076,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,Z6342,Z1305,Z1305⟩,⟨Z2493,(R Z7478 u64 64),Z2493,Z2493⟩,Z3418⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5336,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1689 65),Z6654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2706 124),(R (R Z7759 u46 46) u94 94),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3730⟩,⟨⟨Z916,Z5691,Z916,Z916⟩,⟨Z1931,(R Z6958 u64 64),Z1931,Z1931⟩,(R u117 Z2845 117),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4233,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5813,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2010 103),(R Z7052 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2905⟩,⟨⟨(R u65 Z207 65),Z4629,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z6140,Z1176,Z1176⟩,⟨(R u124 Z2276 124),Z7301,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z461 u14 14),Z5164,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z6442,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7525 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3536⟩,⟨⟨(R u15 Z722 15),Z5407,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z1796 103),Z6794,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2742 117),Z3799⟩⟩,⟨⟨⟨Z35,Z4292,Z35,Z35⟩,⟨(R u117 Z1058 117),Z5841,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2059 103),(R Z7117 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2931 121)⟩,⟨⟨Z264,Z4671,Z264,Z264⟩,⟨(R u96 Z1216 96),Z6226,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2376,(R Z7397 u64 64),Z2376,Z2376⟩,(R u96 Z3300 96)⟩,⟨⟨(R u4 Z564 4),Z5200,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R Z6526 u92 92),Z1507,Z1507⟩,⟨Z2611,(R Z7641 u92 92),Z2611,Z2611⟩,Z3593⟩,⟨⟨(R u1 Z817 1),Z5561,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1836 4),(R Z6877 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2759 53),Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4400,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,Z5970,Z1093,Z1093⟩,⟨(R u121 Z2123 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u4 Z347 4),Z4717,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z6294,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z7444 u94 94),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3353⟩,⟨⟨(R u78 Z635 78),Z5291,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1641 96),(R Z6586 u46 46),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2673,(R (R Z7719 u46 46) u92 92),Z2673,Z2673⟩,Z3679⟩,⟨⟨Z894,Z5676,Z894,Z894⟩,⟨(R u53 Z1891 53),Z6917,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2806,Z3882⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4509,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,Z6050,Z1129,Z1129⟩,⟨(R u47 Z2207 47),(R Z7198 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨(R u1 Z392 1),Z5087,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1334,(R Z6358 u92 92),Z1334,Z1334⟩,⟨Z2497,(R Z7488 u64 64),Z2497,Z2497⟩,Z3428⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5356,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1706,(R Z6670 u64 64),Z1706,Z1706⟩,⟨Z2715,(R (R Z7793 u46 46) u64 64),Z2715,Z2715⟩,Z3738⟩,⟨⟨(R Z941 u27 27),Z5698,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1949 u46 46),(R Z6981 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2859,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),Z5819,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2026 103),(R Z7071 u92 92),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2909⟩,⟨⟨(R u65 Z214 65),Z4646,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,Z6162,Z1181,Z1181⟩,⟨(R Z2290 u106 106),(R Z7319 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z517 u27 27),Z5172,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1450,Z6462,Z1450,Z1450⟩,⟨Z2576,(R Z7538 u64 64),Z2576,Z2576⟩,Z3547⟩,⟨⟨Z758,Z5523,Z758,Z758⟩,⟨(R u103 Z1803 103),(R Z6805 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2747 117),Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4298,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z5846,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2066 103),(R (R Z7127 u64 64) u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2940 121)⟩,⟨⟨Z277,Z4678,Z277,Z277⟩,⟨(R u96 Z1223 96),Z6242,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u78 Z2383 78),(R Z7422 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u68 Z581 68),Z5223,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1567 15),(R Z6538 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2634,(R (R Z7651 u64 64) u94 94),Z2634,Z2634⟩,Z3613⟩,⟨⟨(R u65 Z845 65),Z5567,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z6900 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2763 53),Z3861⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4478,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R Z5986 u92 92),Z1101,Z1101⟩,⟨(R Z2131 u106 106),(R Z7178 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z361 68),Z4729,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z6308 u92 92),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R (R Z7452 u64 64) u94 94),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3373⟩,⟨⟨(R u78 Z682 78),Z5297,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6606,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2691 u60 60),(R (R Z7740 u64 64) u94 94),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3707⟩,⟨⟨Z901,Z5681,Z901,Z901⟩,⟨(R u117 Z1907 117),(R Z6936 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2817 53),Z3907⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4592,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,Z6078,Z1153,Z1153⟩,⟨Z2230,(R Z7226 u64 64),Z2230,Z2230⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z418 65),Z5111,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1338 u92 92),Z6378,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2501 u111 111),(R Z7502 u94 94),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3488⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5389,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u42 Z1729 42),(R (R Z6698 u46 46) u64 64),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2725 53),(R (R Z7845 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩,⟨⟨(R u91 Z954 91),Z5789,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1963,(R (R Z7000 u64 64) u94 94),Z1963,Z1963⟩,(R Z2881 u64 64),Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4282,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5826,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z7083,Z2030,Z2030⟩,(R u57 Z2917 57)⟩,⟨⟨Z228,Z4652,Z228,Z228⟩,⟨Z1195,Z6182,Z1195,Z1195⟩,⟨Z2326,(R (R Z7361 u64 64) u94 94),Z2326,Z2326⟩,(R Z3233 u64 64)⟩,⟨⟨Z546,Z5177,Z546,Z546⟩,⟨Z1472,Z6486,Z1472,Z1472⟩,⟨Z2599,Z7576,Z2599,Z2599⟩,Z3568⟩,⟨⟨(R u78 Z797 78),Z5528,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1818,(R Z6828 u64 64),Z1818,Z1818⟩,(R u117 Z2751 117),Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4310,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z5859,Z1076,Z1076⟩,⟨Z2071,(R (R Z7136 u64 64) u94 94),Z2071,Z2071⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z328 u79 79),Z4692,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1231,Z6258,Z1231,Z1231⟩,⟨(R u78 Z2390 78),Z7428,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨Z599,Z5231,Z599,Z599⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z6556 u46 46) u94 94),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2649,(R (R Z7684 u46 46) u64 64),Z2649,Z2649⟩,Z3645⟩,⟨⟨Z869,Z5573,Z869,Z869⟩,⟨(R u68 Z1859 68),(R Z6906 u92 92),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2783 117),Z3874⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4486,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,Z6002,Z1115,Z1115⟩,⟨(R (R u42 Z2159 42) u46 46),Z7186,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z371 68),Z5061,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1294,Z6322,Z1294,Z1294⟩,⟨(R u47 Z2463 47),(R Z7467 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3380⟩,⟨⟨(R u78 Z689 78),Z5312,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z6626 u64 64),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u124 Z2697 124),(R (R Z7753 u64 64) u94 94),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3725⟩,⟨⟨Z911,Z5686,Z911,Z911⟩,⟨(R u117 Z1914 117),(R Z6942 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u103 Z2835 103) 117),Z4126⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4602,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R Z6098 u64 64),Z1160,Z1160⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z7256 u64 64) u94 94),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z427 65),Z5131,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1379 91),(R Z6398 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2505 u111 111),(R (R Z7512 u92 92) u94 94),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3495⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5396,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1761,(R Z6721 u94 94),Z1761,Z1761⟩,(R u53 Z2732 53),Z3780⟩,⟨⟨Z970,Z5795,Z970,Z970⟩,⟨Z1968,(R Z7023 u46 46),Z1968,Z1968⟩,Z2892,Z4185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4206,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z5802,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1975,(R Z7036 u64 64),Z1975,Z1975⟩,Z2902⟩,⟨⟨(R u1 Z182 1),Z4622,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1169,(R Z6126 u92 92),Z1169,Z1169⟩,⟨(R u42 Z2255 42),Z7295,(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z440,Z5157,Z440,Z440⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z6422,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7521 u64 64) u92 92),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩,⟨⟨(R u15 Z719 15),Z5402,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1787 u39 39),Z6749,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u117 Z2739 117),Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z5837,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2055 u39 39),(R Z7094 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2927 57)⟩,⟨⟨Z257,Z4666,Z257,Z257⟩,⟨(R u96 Z1210 96),Z6214,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2345 u111 111),(R Z7388 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u4 Z560 4),Z5186,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1498 u94 94),(R Z6510 u92 92),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2608,(R (R Z7596 u64 64) u94 94),Z2608,Z2608⟩,Z3586⟩,⟨⟨(R u96 Z804 96),Z5555,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1831 4),(R Z6855 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2756 53),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4393,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z5954,Z1087,Z1087⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7157 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u4 Z341 4),Z4706,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6278 u46 46),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z7440 u46 46) u92 92),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3337⟩,⟨⟨(R u78 Z632 78),Z5278,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1588 96),Z6570,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2666,(R (R (R Z7696 u64 64) u92 92) u94 94),Z2666,Z2666⟩,Z3674⟩,⟨⟨Z885,Z5672,Z885,Z885⟩,⟨Z1865,(R Z6913 u46 46),Z1865,Z1865⟩,(R u117 Z2788 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4494,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1126 u94 94),Z6030,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u47 Z2195 47),Z7193,(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z379 68),Z5080,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R Z6346 u64 64),Z1310,Z1310⟩,⟨Z2494,(R Z7479 u46 46),Z2494,Z2494⟩,Z3420⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5339,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1692 65),(R Z6658 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2707 124),(R (R Z7762 u64 64) u94 94),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3732⟩,⟨⟨Z917,Z5692,Z917,Z917⟩,⟨Z1937,(R Z6970 u64 64),Z1937,Z1937⟩,(R u117 (R u103 Z2846 103) 117),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4234,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z5816,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2013 103),(R Z7064 u46 46),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2906⟩,⟨⟨(R u65 Z208 65),Z4630,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,Z6146,Z1177,Z1177⟩,⟨(R u124 Z2278 124),(R Z7303 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u78 Z472 78),Z5165,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z6448 u64 64),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7527 u46 46) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3538⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5411,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u103 Z1797 103),(R Z6796 u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u117 Z2743 117),Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4293,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z5842,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2060 103),(R Z7119 u92 92),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z268 78),Z4672,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1217 96),(R Z6232 u64 64),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2377,(R Z7400 u92 92),Z2377,Z2377⟩,(R u124 Z3301 124)⟩,⟨⟨(R u4 Z566 4),Z5201,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,(R (R Z6530 u64 64) u92 92),Z1509,Z1509⟩,⟨Z2613,(R (R Z7642 u64 64) u92 92),Z2613,Z2613⟩,Z3594⟩,⟨⟨Z833,Z5562,Z833,Z833⟩,⟨(R u4 Z1837 4),(R (R Z6880 u46 46) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2760 53),Z3841⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4406,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1098,Z5974,Z1098,Z1098⟩,⟨(R u121 Z2125 121),(R Z7172 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u4 Z351 4),Z4718,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6298,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2413 47),(R Z7447 u94 94),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3355⟩,⟨⟨(R Z651 u79 79),Z5292,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1642 96),(R Z6588 u46 46),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2678,(R (R Z7722 u64 64) u92 92),Z2678,Z2678⟩,Z3690⟩,⟨⟨Z895,Z5678,Z895,Z895⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6931 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2807 53),Z3883⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4510,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,Z6054,Z1134,Z1134⟩,⟨Z2217,Z7200,Z2217,Z2217⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨(R u1 Z396 1),Z5103,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6362 u94 94),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2498,(R Z7491 u94 94),Z2498,Z2498⟩,Z3470⟩,⟨⟨(R u15 Z706 15),Z5362,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,(R Z6672 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R (R Z7814 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3739⟩,⟨⟨(R Z942 u27 27),Z5701,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1950 u46 46),(R (R Z6991 u64 64) u92 92),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2865,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4251,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z5821,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7072 u94 94),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2910⟩,⟨⟨(R u65 Z218 65),Z4647,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z6166 u64 64),Z1182,Z1182⟩,⟨Z2295,(R Z7342 u64 64),Z2295,Z2295⟩,(R Z3208 u94 94)⟩,⟨⟨(R u91 Z529 91),Z5173,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1469,Z6470,Z1469,Z1469⟩,⟨Z2581,(R Z7545 u64 64),Z2581,Z2581⟩,Z3550⟩,⟨⟨(R u15 Z767 15),Z5524,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1805,(R Z6817 u64 64),Z1805,Z1805⟩,(R u117 Z2748 117),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4306,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5848,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2067,(R Z7128 u94 94),Z2067,Z2067⟩,(R u121 Z2941 121)⟩,⟨⟨Z281,Z4686,Z281,Z281⟩,⟨Z1224,Z6246,Z1224,Z1224⟩,⟨(R u78 Z2384 78),(R Z7423 u92 92),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u96 Z3306 96)⟩,⟨⟨(R u68 Z587 68),Z5226,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1568,(R Z6546 u94 94),Z1568,Z1568⟩,⟨Z2635,(R Z7659 u64 64),Z2635,Z2635⟩,Z3620⟩,⟨⟨(R u65 Z849 65),Z5568,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z6901,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2780 117),Z3866⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4480,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z5990 u94 94),Z1103,Z1103⟩,⟨(R u42 Z2151 42),Z7179,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z365 68),Z4730,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z6310 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R Z7460 u64 64),Z2454,Z2454⟩,Z3375⟩,⟨⟨(R u78 Z683 78),Z5302,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6610,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2693,(R (R Z7744 u46 46) u94 94),Z2693,Z2693⟩,Z3710⟩,⟨⟨Z903,Z5682,Z903,Z903⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6937,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2821 53),Z3954⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4594,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,Z6082,Z1156,Z1156⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7237 u64 64),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z421 65),Z5114,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),Z6382,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2502 u111 111),Z7503,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3489⟩,⟨⟨(R u15 Z710 15),Z5390,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1744,(R (R Z6700 u46 46) u64 64),Z1744,Z1744⟩,⟨(R u53 Z2726 53),(R (R Z7851 u46 46) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩,⟨⟨(R u91 Z958 91),Z5790,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1965,(R Z7008 u64 64),Z1965,Z1965⟩,Z2882,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4284,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1018 u92 92),Z5827,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2044,(R Z7085 u94 94),Z2044,Z2044⟩,(R u57 Z2918 57)⟩,⟨⟨Z244,Z4653,Z244,Z244⟩,⟨Z1198,Z6186,Z1198,Z1198⟩,⟨Z2328,(R Z7366 u46 46),Z2328,Z2328⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R u4 Z548 4),Z5178,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,(R Z6489 u64 64),Z1473,Z1473⟩,⟨Z2601,(R Z7577 u64 64),Z2601,Z2601⟩,Z3581⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5531,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1822 4),(R (R Z6838 u64 64) u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2752 117),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4311,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,Z5862,Z1079,Z1079⟩,⟨Z2072,(R Z7144 u64 64),Z2072,Z2072⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z334,Z4693,Z334,Z334⟩,⟨Z1235,Z6262,Z1235,Z1235⟩,⟨(R u78 Z2394 78),Z7432,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u15 Z615 15),Z5233,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1581 96),(R Z6562 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2660 u123 123),(R Z7687 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3647⟩,⟨⟨Z875,Z5576,Z875,Z875⟩,⟨(R u68 Z1860 68),(R Z6907 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2784 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4487,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1121,Z6006,Z1121,Z1121⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z7187 u64 64),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R (R Z3024 u27 27) u60 60)⟩,⟨⟨(R u68 Z372 68),Z5066,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,Z6326,Z1299,Z1299⟩,⟨Z2472,(R Z7473 u64 64),Z2472,Z2472⟩,Z3412⟩,⟨⟨(R u78 Z691 78),Z5328,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1659,(R Z6628 u64 64),Z1659,Z1659⟩,⟨Z2698,(R Z7754 u94 94),Z2698,Z2698⟩,Z3726⟩,⟨⟨Z913,Z5687,Z913,Z913⟩,⟨(R u117 Z1917 117),Z6944,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2836 117),Z4127⟩⟩,⟨⟨⟨Z175,Z4618,Z175,Z175⟩,⟨Z1161,(R Z6100 u64 64),Z1161,Z1161⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7264 u64 64),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z428 65),Z5132,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1381 91),(R Z6400 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2506,(R Z7513 u92 92),Z2506,Z2506⟩,Z3498⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5397,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R Z1762 u106 106),Z6725,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2735 53),Z3782⟩,⟨⟨(R u4 Z973 4),Z5796,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1971,(R Z7026 u64 64),Z1971,Z1971⟩,Z2895,Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23506 ok23506)
