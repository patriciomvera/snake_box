import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s39505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 999876089399181324) (lf 90117)) (node (lf 127005875364007) (lf 1080958476085460999) (lf 1153024870511509552) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 139652607492186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 1022408384273760268) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1384581) (lf 3260721) (lf 6936768486617095995412) (lf 1384581)) (node (lf 130304007577765) (lf 1144014369970962486) (lf 8560226106682844512324) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 8855473077860397006892) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315693645) (lf 1130525562327777302) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3473761) (lf 1153035863883120662) (lf 11879587985)) (node (lf 64325255864357) (lf 1144031962157006934) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775721031) (lf 1080990361923141684) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 1022420481317765168) (lf 679987) (lf 679987))) (node (node (lf 1270046982567772170) (lf 11543814188) (lf 999887084515459104) (lf 1270046982567772170)) (node (lf 1423205656064114740) (lf 131953073193006) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8389369947) (lf 1117004865827799116) (lf 8389369947) (lf 8389369947)) (node (lf 141303956185273) (lf 124809066020952) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1204359) (lf 3211535) (lf 8191075022739054264334) (lf 1204359)) (node (lf 7046897705) (lf 981880385204600878) (lf 8560289146082511536176) (lf 7046897705)) (node (lf 7047028805) (lf 783720896652492844) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1022399588314824718) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403029131) (lf 3359035) (lf 1153030366190682132) (lf 10403029131)) (node (lf 97318524510375) (lf 963882479369502796) (lf 8560289158177139441734) (lf 97318524510375)) (node (lf 62127843434573) (lf 9371765740242601426990) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 1022418281220735008) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 3342697) (lf 8191201130125690634266) (lf 12013756563)) (node (lf 12416639127) (lf 136348368306276) (lf 12416639127) (lf 12416639127)) (node (lf 122609976631495) (lf 8486466144289054965814) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 999900278990553144) (lf 1728691) (lf 1728691))) (node (node (lf 12684845205) (lf 13690830855) (lf 1153022670682914852) (lf 12684845205)) (node (lf 1499311) (lf 102266795671606) (lf 1499311) (lf 1499311)) (node (lf 14967062742) (lf 1135026961187029070) (lf 14967062742) (lf 14967062742)) (node (lf 2056411) (lf 140753059471464) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1220741) (lf 3326231) (lf 8191237152325639897102) (lf 1220741)) (node (lf 3959808043) (lf 8926117940) (lf 1153035866164822072) (lf 3959808043)) (node (lf 6107537483) (lf 9297978762848117375020) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 140752723230734) (lf 909421) (lf 909421))) (node (node (lf 11611021453) (lf 3293509) (lf 720658409925640214) (lf 11611021453)) (node (lf 62125695688749) (lf 1135019265209892940) (lf 1153043564893814872) (lf 62125695688749)) (node (lf 131955422724240) (lf 8855473078959908634670) (lf 131955422724240) (lf 131955422724240)) (node (lf 62129454063665) (lf 1022413883442593828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777044238889312262) (lf 3473779) (lf 7674593220167616217120) (lf 10256777044238889312262)) (node (lf 66524279136297) (lf 1144046255673950320) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973401625) (lf 918836585276473402) (lf 5973401625) (lf 5973401625)) (node (lf 8523800679) (lf 103360737542204) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 16107233392) (lf 6789194543922755797030) (lf 1335331)) (node (lf 12685090977) (lf 126456320278586) (lf 12685090977) (lf 12685090977)) (node (lf 1585318752055656480) (lf 1035947767908565082) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 1139548161054703804) (lf 6125057699778824273932) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 204805) (lf 3211559) (lf 7674521155976508391444) (lf 204805)) (node (lf 24741897609229) (lf 837769595174993974) (lf 1153035866433257532) (lf 24741897609229)) (node (lf 59929625468941) (lf 94564711514156) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958115) (lf 1022439171136667668) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3424599) (lf 7305739397988488773654) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 138547391594574) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569875) (lf 981896874993221684) (lf 14698569875) (lf 14698569875)) (node (lf 141303419117745) (lf 1022413883576811558) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825475609) (lf 3506557) (lf 7305793446681575456800) (lf 3825475609)) (node (lf 1531963) (lf 119858310889516) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 1144016568390025274) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372063017957162926262) (lf 1022435875957178438) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 95119098552483) (lf 94567060111404) (lf 8191291208715307974694) (lf 95119098552483)) (node (lf 14161600707) (lf 819278) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1144052852273938532) (lf 1892455) (lf 1892455)) (node (lf 17249067257) (lf 7231952416195958210572) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 1153049057351761932) (lf 548871)) (node (lf 8486322024707362447494) (lf 1135001673023848492) (lf 1153029268558086192) (lf 8486322024707362447494)) (node (lf 963880284776317062) (lf 16912449636) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642343) (lf 1022420478901846028) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646737) (lf 3473717) (lf 6936804515414115024916) (lf 1646737)) (node (lf 6936768500368374268044) (lf 102263507681338) (lf 999906875724759108) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 9372026947921477763116) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315497005) (lf 1022405086678351898) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3391845) (lf 8560289131788860375062) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 1035947770123173978) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 47834326425623) (lf 1144046255204073524) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007267) (lf 1022435874480783408) (lf 2007267) (lf 2007267))) (node (node (lf 12550627475) (lf 425989) (lf 1153049058693939232) (lf 12550627475)) (node (lf 1548475) (lf 12214255668) (lf 1548475) (lf 1548475)) (node (lf 6376087639) (lf 9150621000632472748108) (lf 6376087639) (lf 6376087639)) (node (lf 9445854497302812360888) (lf 1044959922616074328) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335435) (lf 3326223) (lf 1153012773601722382) (lf 1335435)) (node (lf 15637749927) (lf 1080959577006932014) (lf 7305757431078695960632) (lf 15637749927)) (node (lf 13490512069) (lf 9371729710346070769708) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 1022413881966198798) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3506491) (lf 1153035863748902932) (lf 11476787339)) (node (lf 97318524477583) (lf 112156897542151) (lf 8191327260602071187536) (lf 97318524477583)) (node (lf 7583965261) (lf 918829986730311726) (lf 7583965261) (lf 7583965261)) (node (lf 8523735087) (lf 1022425977802244128) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243006692703223812) (lf 3457387) (lf 1153035864151556122) (lf 1243006692703223812)) (node (lf 12282388647) (lf 139646903238756) (lf 12282388647) (lf 12282388647)) (node (lf 122609976533143) (lf 9298140897932261146678) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 140749837197368) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894349) (lf 1105998) (lf 8191201135623248773156) (lf 12684894349)) (node (lf 139650460467374) (lf 119858981978166) (lf 139650460467374) (lf 139650460467374)) (node (lf 139652943790294) (lf 1135033558256894030) (lf 139652943790294) (lf 139652943790294)) (node (lf 68727329366077) (lf 1152999579327774732) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 122887) (lf 3178785) (lf 936826793993306126) (lf 122887)) (node (lf 11611234467) (lf 8926298164) (lf 999900278654992440) (lf 11611234467)) (node (lf 13758980235) (lf 837764095402262572) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 1022401787740766228) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 3260743) (lf 6789140491931134230550) (lf 1171471)) (node (lf 11216124826914795094032) (lf 1144026464598868044) (lf 140753058463836) (lf 11216124826914795094032)) (node (lf 5839151123) (lf 9372026949020989390894) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074449) (lf 1130506871569350692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 3375481) (lf 8191147090228696973344) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 1144050653720461432) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900403601495359512) (lf 9371864826031473524794) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798647) (lf 1044938474623098940) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476967587) (lf 16644104312) (lf 1153018272770555942) (lf 11476967587)) (node (lf 17248526497) (lf 139650460008506) (lf 17248526497) (lf 17248526497)) (node (lf 1859683) (lf 9150621008329054142554) (lf 1859683) (lf 1859683)) (node (lf 1720444884832141406) (lf 7674584201973245181964) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 598033) (lf 3326247) (lf 6789122476433113088020) (lf 598033)) (node (lf 33538393350157) (lf 963870384741597238) (lf 999902477678247996) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 8043744281021662281772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 140754333892628) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3293529) (lf 8191183113528157863958) (lf 3288473613)) (node (lf 3959873587) (lf 981902375437156438) (lf 3959873587) (lf 3959873587)) (node (lf 16443449541) (lf 1144026463994478644) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107209818288) (lf 1022424878693253158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780631) (lf 3408255) (lf 1153029267484344352) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 136350985551916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961242) (lf 9372080998813587701818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 1044959921408114758) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 94569275629700) (lf 918828887084204039) (lf 140748629180454) (lf 94569275629700)) (node (lf 55530505183301) (lf 17046683726) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 9372063008604333998182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249050865) (lf 7674692288364302270476) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 7305586271203111387150) (lf 286739)) (node (lf 3288670247) (lf 95666437521454) (lf 8191291214212866113584) (lf 3288670247)) (node (lf 1035945575395639430) (lf 138553901154406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 1022435872064864268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793767374980) (lf 3424567) (lf 1153022669609173012) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 1080966174076698682) (lf 936857580318883910) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 918829986595897390) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 1022424877887946778) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 3359079) (lf 1153009475872096282) (lf 1812127763)) (node (lf 31339772698647) (lf 1135026961925505114) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 918834386253217846) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 1044959919931719728) (lf 2023651) (lf 2023651))) (node (node (lf 14698373275) (lf 12214255621) (lf 6789194542823244169252) (lf 14698373275)) (node (lf 16980091067) (lf 14362001460) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 9372062994310682837068) (lf 8523604055) (lf 8523604055)) (node (lf 9445854496202495295672) (lf 124809468690524) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1597603) (lf 3277077) (lf 6936804512115580141582) (lf 1597603)) (node (lf 12416589993) (lf 1144009971790233646) (lf 1153024871048380472) (lf 12416589993)) (node (lf 14027399365) (lf 94563234906156) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803273) (lf 1022424877082640398) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 8560289130689348747284) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 1080976069681348684) (lf 1044949469739319376) (lf 11745452175)) (node (lf 7583965201) (lf 9298122879135705120814) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 1022439171941974048) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876947) (lf 3408241) (lf 1153049058291286042) (lf 10268876947)) (node (lf 16577388711) (lf 1135033558256893959) (lf 16577388711) (lf 16577388711)) (node (lf 8191327264458147414166) (lf 9150620988537844842550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 882808887701962812) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364831690900) (lf 819205) (lf 8191291207615796346916) (lf 103364831690900)) (node (lf 2105533) (lf 136351656640566) (lf 2105533) (lf 2105533)) (node (lf 6376071249) (lf 1144050653250650190) (lf 6376071249) (lf 6376071249)) (node (lf 14020088513050675347516) (lf 8191029985643268849676) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1171591) (lf 3522851) (lf 1153040261392826382) (lf 1171591)) (node (lf 12550791339) (lf 126452897726516) (lf 1153049060304551992) (lf 12550791339)) (node (lf 44535388921869) (lf 9371783753541599313964) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 1022413882368851988) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 7305658333195195957270) (lf 81605370723237347941498886)) (node (lf 11879702697) (lf 119855827861582) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 1144014369366392884) (lf 1761491) (lf 1761491)) (node (lf 132507057856721) (lf 1022435873675477028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 3473785) (lf 7969822190140798730272) (lf 1253401)) (node (lf 12416639145) (lf 1144052852877934716) (lf 12416639145) (lf 12416639145)) (node (lf 136903762043081) (lf 1144016568389845050) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 140754334220348) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013887651) (lf 16912539772) (lf 1153022670817132582) (lf 12013887651)) (node (lf 17248428193) (lf 13691027532) (lf 17248428193) (lf 17248428193)) (node (lf 811043) (lf 9372081016405773746266) (lf 811043) (lf 811043)) (node (lf 17249067247) (lf 1153012773467504652) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 79791760605869320014184452) (lf 3522861) (lf 6125057704176870785044) (lf 79791760605869320014184452)) (node (lf 59927477723149) (lf 1035927978779656246) (lf 1153049060572987452) (lf 59927477723149)) (node (lf 112713566560397) (lf 981879283478380588) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 846759199962005526) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 3440987) (lf 1153024868766679062) (lf 5436219409)) (node (lf 12550824099) (lf 1035945570965700694) (lf 12550824099) (lf 12550824099)) (node (lf 134154915823812) (lf 139646433083444) (lf 134154915823812) (lf 134154915823812)) (node (lf 1007733) (lf 124805710577702) (lf 1007733) (lf 1007733))) (node (node (lf 12416393365) (lf 3539327) (lf 7969930276531855818784) (lf 12416393365)) (node (lf 12550758555) (lf 100067235512366) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066907) (lf 1117004865827618892) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456473) (lf 124808529150032) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 56628003266595) (lf 963864887183458348) (lf 7674674293757002055728) (lf 56628003266595)) (node (lf 11953940561512800755716) (lf 136353804124246) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143297191) (lf 9372081032898448162936) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195139) (lf 8191237151226128269324) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1153006176531857422) (lf 1204357)) (node (lf 3825541157) (lf 95666437734446) (lf 8191327243009885143088) (lf 3825541157)) (node (lf 5973286983) (lf 139654083887216) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 1044959917515800588) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885787659) (lf 3211577) (lf 1153024868632461332) (lf 2885787659)) (node (lf 26941189316623) (lf 1144016568860000314) (lf 8191327255104513048646) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 1080959575597154350) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 140752723329050) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3539303) (lf 792718202986954778) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 126452897726564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 9371864823832450269238) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 1022420481854636088) (lf 2056403) (lf 2056403))) (node (node (lf 10805797013) (lf 12482723845) (lf 1153018272636338212) (lf 10805797013)) (node (lf 16980091053) (lf 16107044916) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451407) (lf 1135024762163740750) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 17181925468) (lf 1007707) (lf 1007707)))) (node (node (node (lf 172037) (lf 3211543) (lf 1153024868229808142) (lf 172037)) (node (lf 1400875) (lf 102263507337268) (lf 8191246182614638837816) (lf 1400875)) (node (lf 15638077641) (lf 1035922479140732972) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110232232) (lf 1022435872199081998) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797121270128132100) (lf 3178821) (lf 1153006177068728342) (lf 9887797121270128132100)) (node (lf 8781442908838841073806) (lf 1117004866700378188) (lf 1153049061915164752) (lf 8781442908838841073806)) (node (lf 131955422757064) (lf 1035923578652753966) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788341934) (lf 140752723378208) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47832447000599) (lf 3539313) (lf 6936714450018637217824) (lf 47832447000599)) (node (lf 1515577) (lf 1144040757645852679) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9372062982216054931510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 936852083230507068) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 15436128358) (lf 999889283538714660) (lf 1318945)) (node (lf 1450145) (lf 12482887738) (lf 1450145) (lf 1450145)) (node (lf 6241853473) (lf 9298140915524447191126) (lf 6241853473) (lf 6241853473)) (node (lf 1153060609606975724) (lf 7674566187574735667212) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 139271) (lf 3260709) (lf 1153043559927758862) (lf 139271)) (node (lf 6862972516324592599178) (lf 138547391594548) (lf 1153030368875036732) (lf 6862972516324592599178)) (node (lf 51132727140421) (lf 9150503889449974857772) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1022424877485293588) (lf 1941731) (lf 1941731))) (node (node (lf 95667176464518) (lf 3457359) (lf 7674638250666331865110) (lf 95667176464518)) (node (lf 11879686289) (lf 126452897726542) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1080966172666970164) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 140748495020068) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893719) (lf 3391869) (lf 7969840204539308245024) (lf 5972893719)) (node (lf 136901614297241) (lf 102266124582956) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117012018962432152) (lf 9298140900131284402234) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783927) (lf 1022439174357893188) (lf 17114783927) (lf 17114783927))) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 1153024869840420902) (lf 88253503491431971867082756)) (node (lf 5570601027) (lf 138552156323916) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 1135039055815114852) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106334) (lf 8191147079233580695564) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1384583) (lf 3522863) (lf 8560027921910960783380) (lf 1384583)) (node (lf 97318390292645) (lf 1135007170716205110) (lf 8560181070686570725444) (lf 97318390292645)) (node (lf 130305886822541) (lf 9371927868729675431980) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389533805) (lf 1022431474689376278) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 3318163) (lf 8191246163922941165590) (lf 14026940559)) (node (lf 33538661834773) (lf 1117010364392734806) (lf 33538661834773) (lf 33538661834773)) (node (lf 134154513055892) (lf 126450683117620) (lf 134154513055892) (lf 134154513055892)) (node (lf 974931) (lf 140752723427366) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 100064618266629) (lf 1153035864554209312) (lf 14564139161)) (node (lf 68723570860085) (lf 117659421818926) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126021967331803290) (lf 9298140910026889052236) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905641238745) (lf 1044959922079203408) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120682653817520134) (lf 94566926286892) (lf 1153022671488221232) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 126458467762266) (lf 47834058006599) (lf 47834058006599)) (node (lf 8781695141208057757862) (lf 1022399588180606988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326211) (lf 1153035863212032012) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 140746884349964) (lf 155653)) (node (lf 6715398561535624495238) (lf 1116987274514333740) (lf 7674728336952530599984) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 15435874404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022413881831981068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646725) (lf 3309873) (lf 7674638249566820237332) (lf 1646725)) (node (lf 130304812916909) (lf 918836587491065914) (lf 1153035866970128452) (lf 130304812916909)) (node (lf 1062962225558880396) (lf 9298194935630231552044) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 1044959918186889238) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3490145) (lf 1153040261929697302) (lf 14027071633)) (node (lf 33538661720085) (lf 119855693725786) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1135033558256894004) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 1130506872374657072) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270064574753816586) (lf 11543830572) (lf 140748226527264) (lf 1270064574753816586)) (node (lf 1423205656064114732) (lf 136351119769646) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 68725718605901) (lf 1135019264605716556) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956054201) (lf 999917871176597592) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335431) (lf 3244303) (lf 1153009475066789902) (lf 1335431)) (node (lf 11342766245) (lf 95666437914670) (lf 1153043562209460272) (lf 11342766245)) (node (lf 5973352521) (lf 6862972516317008347180) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205487591464) (lf 1022405085873045518) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476770955) (lf 3391803) (lf 936830092528189460) (lf 11476770955)) (node (lf 11879702699) (lf 981896877879017548) (lf 1153043563685855302) (lf 11879702699)) (node (lf 62127843434569) (lf 837765194913890350) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 846764697520144416) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 3359083) (lf 1153024869035114522) (lf 14161240211)) (node (lf 16577405111) (lf 136347495727111) (lf 16577405111) (lf 16577405111)) (node (lf 122609976631447) (lf 9150548930943806783542) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 1022439173552586808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684845197) (lf 13691314252) (lf 7231970443788607258660) (lf 12684845197)) (node (lf 2089143) (lf 112162400469046) (lf 2089143) (lf 2089143)) (node (lf 139652943790294) (lf 1144034160575987790) (lf 139652943790294) (lf 139652943790294)) (node (lf 2056379) (lf 5903597691702104670220) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1351813) (lf 3162395) (lf 1153029266276384782) (lf 1351813)) (node (lf 3959775267) (lf 9060335668) (lf 972878680756518968) (lf 3959775267)) (node (lf 6107553867) (lf 9371765739143089799212) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 140747018821646) (lf 893027) (lf 893027))) (node (node (lf 13758505101) (lf 3342661) (lf 8191075027137100775446) (lf 13758505101)) (node (lf 62125695688745) (lf 1135019264605519879) (lf 1153049062452035672) (lf 62125695688745)) (node (lf 1080978823225868432) (lf 9150620984139798331438) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992464) (lf 1022418281489170468) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 3506547) (lf 1153012774809681952) (lf 118207768879251)) (node (lf 66524279136281) (lf 1135043454465704056) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882121) (lf 8855355991966666555450) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 124807186972732) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 16643981317) (lf 7674638259462424887334) (lf 2617548835)) (node (lf 17248526521) (lf 131953878499386) (lf 17248526521) (lf 17248526521)) (node (lf 1585318752055590944) (lf 1080983764853358682) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 2089087) (lf 6493992581253686394892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335877) (lf 3227943) (lf 1153003977911222292) (lf 335877)) (node (lf 33538124898317) (lf 918834388467810358) (lf 972880879779774524) (lf 33538124898317)) (node (lf 100344827939109294114947140) (lf 1035922479140945964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 1130525562193559572) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3211609) (lf 7674674279463350894614) (lf 3288473615)) (node (lf 1466419) (lf 138547525812302) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 112156897542196) (lf 14564352197) (lf 14564352197)) (node (lf 9445818464107210014928) (lf 1022418281623388198) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972959257) (lf 3539325) (lf 7674728328156437577760) (lf 5972959257)) (node (lf 11585104750433446281258) (lf 11543543852) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 51133398278171) (lf 9372026955618059157562) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039929) (lf 124807858061382) (lf 2039929) (lf 2039929))) (node (node (lf 774711505958748292) (lf 819749699107340332) (lf 1153035864956862502) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 16107044942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 9298240003512342544486) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249067249) (lf 7674674273965792755724) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 7674512145478718750734) (lf 155659)) (node (lf 8486322024707295297670) (lf 1135001673158066220) (lf 7674737344151785357360) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 17046683748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243913) (lf 1022424876948422668) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1384601) (lf 3522869) (lf 7674674278363839266836) (lf 1384601)) (node (lf 8707709976289488486564) (lf 102263641899066) (lf 140750642446404) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 9298276000423524368428) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 1022407285701640218) (lf 16980517101) (lf 16980517101))) (node (node (lf 1543675923) (lf 3424613) (lf 1153043560464629782) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1117012563281772634) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1144050653250650164) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 124806381666352) (lf 2007251) (lf 2007251))) (node (node (lf 14698111123) (lf 1089588) (lf 6936723459416915230756) (lf 14698111123)) (node (lf 16980091067) (lf 12482723892) (lf 16980091067) (lf 16980091067)) (node (lf 6376087631) (lf 9371981929517390020684) (lf 6376087631) (lf 6376087631)) (node (lf 9445854497302812229816) (lf 140751984681048) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597579) (lf 3178773) (lf 7674638246268285353998) (lf 1597579)) (node (lf 11879653541) (lf 1116988374025961518) (lf 7674692312553558081592) (lf 11879653541)) (node (lf 14027399367) (lf 819749693805723692) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 1022418280012775438) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3522875) (lf 1153040261795479572) (lf 13624270987)) (node (lf 11879702671) (lf 112159246549068) (lf 8560262142076933308496) (lf 11879702671)) (node (lf 5436448785) (lf 1035923578652573742) (lf 5436448785) (lf 5436448785)) (node (lf 7449731119) (lf 1022431475360464928) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 3539307) (lf 1153040262198132762) (lf 10182836929063844724740)) (node (lf 12282388631) (lf 139647037456484) (lf 12282388631) (lf 12282388631)) (node (lf 135804653068439) (lf 9371927874227233570870) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 140752723574840) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684796045) (lf 14362402902) (lf 1153024869706203172) (lf 12684796045)) (node (lf 1548473) (lf 12214632502) (lf 1548473) (lf 1548473)) (node (lf 6376104025) (lf 1144040757645852750) (lf 6376104025) (lf 6376104025)) (node (lf 68727329235005) (lf 6051198665889813790732) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 188423) (lf 3211553) (lf 8191291195521168441358) (lf 188423)) (node (lf 12550774955) (lf 6711312391) (lf 140749837140024) (lf 12550774955)) (node (lf 14698504387) (lf 8855274919476792344620) (lf 14698504387) (lf 14698504387)) (node (lf 1007727) (lf 1022405086275698708) (lf 1007727) (lf 1007727))) (node (node (lf 43433863553039) (lf 3293511) (lf 6936714444521079078934) (lf 43433863553039)) (node (lf 11216124826914660876304) (lf 117656670355534) (lf 1153049062854688862) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 9372080992216517935150) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074417) (lf 1022424878559035428) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7896026202252887867526) (lf 3408249) (lf 1153018272367902752) (lf 7896026202252887867526)) (node (lf 94300641405253634983526424) (lf 1144050653250650119) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384969) (lf 102261292908602) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 1044959920737026108) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013838499) (lf 16912449541) (lf 6936804525309719674918) (lf 12013838499)) (node (lf 12416589985) (lf 13690847308) (lf 12416589985) (lf 12416589985)) (node (lf 827491) (lf 9371981937213971415130) (lf 827491) (lf 827491)) (node (lf 1720444884832075870) (lf 8191093036038052151308) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 335897) (lf 3375405) (lf 6936696429023057936404) (lf 335897)) (node (lf 59927477755949) (lf 981884783251111990) (lf 140750105575484) (lf 59927477755949)) (node (lf 100344827939109294114897932) (lf 8855401020266358947884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 1022405086409916438) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3342681) (lf 8560117995003019984918) (lf 5435957261)) (node (lf 12550856883) (lf 981902375571374166) (lf 12550856883) (lf 12550856883)) (node (lf 14564237461) (lf 119852807864372) (lf 14564237461) (lf 14564237461)) (node (lf 9445818464106941382832) (lf 1022425978204897318) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393367) (lf 3441023) (lf 7674737335355692335136) (lf 12416393367)) (node (lf 11585104749883086422042) (lf 138550008840236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357895706) (lf 981896874993238092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466033208) (lf 140752723689542) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368103) (lf 918828891043889196) (lf 1153043561538371622) (lf 1368103)) (node (lf 11953832472922519257092) (lf 119861129461846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 9372081023002843512934) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249018097) (lf 8191201122429109239820) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 8191029986742780477454) (lf 548883)) (node (lf 3825541159) (lf 819750798618968110) (lf 8560226095687728234544) (lf 3825541159)) (node (lf 1646665) (lf 139653412798566) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 124803965747212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3473719) (lf 7674692292762348781588) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1116994971095728186) (lf 8191291226307494019142) (lf 8707709976289488437388)) (node (lf 61028197523471) (lf 981880382318608430) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484269) (lf 1022425977399590938) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570224147) (lf 3408231) (lf 1153011674895384602) (lf 5570224147)) (node (lf 65424767508503) (lf 1144034161046044762) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 8855355989767643299894) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 140752723509296) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 12214902838) (lf 6936768495413189017636) (lf 120409073868947)) (node (lf 1548461) (lf 14630469684) (lf 1548461) (lf 1548461)) (node (lf 8523604047) (lf 9372081008709192351820) (lf 8523604047) (lf 8523604047)) (node (lf 2056315) (lf 138003608223836) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 828740402936217614) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1144009971924451374) (lf 7674728341350577111096) (lf 15637815465)) (node (lf 14564270277) (lf 963864884029063212) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803241) (lf 1022425976594284558) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3309885) (lf 1153043560330412052) (lf 1155085)) (node (lf 11745419407) (lf 1080976068271767559) (lf 140751447752784) (lf 11745419407)) (node (lf 101553901283135817486237712) (lf 8855419035764380090414) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 1130525562998865952) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220755) (lf 3441009) (lf 6125057710773940551712) (lf 1220755)) (node (lf 16577388695) (lf 1135033558995271782) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061571222) (lf 9298194941127789690934) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 1022424880169648188) (lf 16980582645) (lf 16980582645))) (node (node (lf 103364831690892) (lf 1089636) (lf 1153035864822644772) (lf 103364831690892)) (node (lf 1515697) (lf 138550679928886) (lf 1515697) (lf 1515697)) (node (lf 6376071201) (lf 1144052852273938510) (lf 6376071201) (lf 6376071201)) (node (lf 14020088513050675216444) (lf 1153003977374351372) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1237127) (lf 3178789) (lf 999877188910809102) (lf 1237127)) (node (lf 11745452171) (lf 131950321729588) (lf 8191237177614407335996) (lf 11745452171)) (node (lf 51132458688581) (lf 8043699245025388494892) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 1022418280415428628) (lf 614443) (lf 614443))) (node (node (lf 783705509597364358) (lf 3490125) (lf 8191102048734865047574) (lf 783705509597364358)) (node (lf 11879702673) (lf 8926298190) (lf 11879702673) (lf 11879702673)) (node (lf 1794259) (lf 918836583665713204) (lf 1794259) (lf 1794259)) (node (lf 132507057856689) (lf 124805576359972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910037) (lf 3187075) (lf 8191183119025716002848) (lf 1677910037)) (node (lf 12416639129) (lf 95669054717996) (lf 12416639129) (lf 12416639129)) (node (lf 136903762043033) (lf 981886980059775034) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 1022425980218163268) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351717) (lf 17046683653) (lf 7231970444888118886438) (lf 1351717)) (node (lf 1153024871049330848) (lf 126457528238156) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1892579) (lf 1117019159478976612) (lf 1892579) (lf 1892579)) (node (lf 17249067231) (lf 7231916387398939181068) (lf 17249067231) (lf 17249067231)))) (node (node (node (lf 1106053) (lf 3408175) (lf 6493992585651732906004) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1080963975053443126) (lf 7674737355146901635140) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 8855419034664868462636) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 1022420479572934678) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 3473755) (lf 7674728322658879438870) (lf 9731956877)) (node (lf 12550824083) (lf 1035945571099918422) (lf 12550824083) (lf 12550824083)) (node (lf 118761350267028) (lf 119853479051316) (lf 118761350267028) (lf 118761350267028)) (node (lf 958563) (lf 1022439172344627238) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 1105925) (lf 936836689597956128) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 102266258800686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1135019264605536332) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456441) (lf 999913473130086480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 56628540203047) (lf 963864887317676076) (lf 828759094633889840) (lf 56628540203047)) (node (lf 13758931139) (lf 138552827412566) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 138001326563388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227907) (lf 1153029266142167052) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 6493974567954688507918) (lf 1335429)) (node (lf 7046766629) (lf 95666571952174) (lf 1153040263674527792) (lf 7046766629)) (node (lf 7047028807) (lf 138555109113976) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 140752723214348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3227961) (lf 7674728321559367811092) (lf 5033271307)) (node (lf 11142328842871013457958) (lf 1144016568994218042) (lf 1153040265150922822) (lf 11142328842871013457958)) (node (lf 1712209) (lf 1135002771930906670) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 1022407286104293408) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 3178857) (lf 1153018271965249562) (lf 10403111059)) (node (lf 12416639155) (lf 131948912345093) (lf 12416639155) (lf 12416639155)) (node (lf 135804250415303) (lf 963870381587415094) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 1022431476971077688) (lf 2056371) (lf 2056371))) (node (node (lf 10805797005) (lf 12483338298) (lf 6936804524210208047140) (lf 10805797005)) (node (lf 1532087) (lf 16643981364) (lf 1532087) (lf 1532087)) (node (lf 69825364418639) (lf 1144031961552699470) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007675) (lf 1044959923018727518) (lf 1007675) (lf 1007675)))) (node (node (node (lf 303109) (lf 3227927) (lf 7305793436785970806798) (lf 303109)) (node (lf 3154485291) (lf 102258474123271) (lf 1153030368606601272) (lf 3154485291)) (node (lf 15638143177) (lf 1080958476085526572) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129196200) (lf 124804099964942) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9887797121270329483268) (lf 3195205) (lf 6789122477532624715798) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1117004865827602439) (lf 999917870841036888) (lf 1450033)) (node (lf 114912656949392) (lf 1080959575597547566) (lf 114912656949392) (lf 114912656949392)) (node (lf 1974385) (lf 140748226781216) (lf 1974385) (lf 1974385))) (node (node (lf 10256632912558071889926) (lf 3359091) (lf 7674584212968361459744) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 1144040758250029158) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 9372080996614564446262) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1022431477239513148) (lf 8121147495) (lf 8121147495))) (node (node (lf 158331889188880) (lf 15436144742) (lf 140748494962724) (lf 158331889188880)) (node (lf 2105521) (lf 117660227125306) (lf 2105521) (lf 2105521)) (node (lf 6241787937) (lf 9371927891819419615318) (lf 6241787937) (lf 6241787937)) (node (lf 9445872513900345131196) (lf 720652912367501324) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 204807) (lf 3309861) (lf 1153049057485979662) (lf 204807)) (node (lf 1417261) (lf 138547525812276) (lf 7969930291925018607676) (lf 1417261)) (node (lf 44535388872717) (lf 9298077842039919706156) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 1022425976996937748) (lf 2056429) (lf 2056429))) (node (node (lf 95667109314694) (lf 3490127) (lf 8191147084731138834454) (lf 95667109314694)) (node (lf 16174686381) (lf 131950321729614) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 1135009369000722484) (lf 14430134467) (lf 14430134467)) (node (lf 141303419314385) (lf 140752723410980) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214797333) (lf 3416479) (lf 846764697050382368) (lf 2214797333)) (node (lf 16711622825) (lf 112161729380396) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1080966172667314234) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 1044959921273897028) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 783720902088310828) (lf 1153029267886997542) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 139651667968076) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1144046255204073572) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304359002353) (lf 8560081960708442816524) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1646727) (lf 3178801) (lf 1153011674492731412) (lf 1646727)) (node (lf 97318390292621) (lf 1144014369366392837) (lf 7969930296323065118788) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 1080958476085919788) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194637) (lf 1022435872735952918) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 3375457) (lf 1153030366324899862) (lf 10805715085)) (node (lf 33538930286629) (lf 1135024762768031830) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154915709076) (lf 131948912345140) (lf 134154915709076) (lf 134154915709076)) (node (lf 974899) (lf 140754334040102) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 100064484048903) (lf 972865486616985632) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 119858445107246) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020317460381850) (lf 9371927886321861476428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905641238713) (lf 140751447810128) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 96218610196643) (lf 94564711235591) (lf 7674692308155511570480) (lf 96218610196643)) (node (lf 56630687899719) (lf 131956025983066) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 1022401787203895308) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3416479) (lf 972854491500707852) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 8560289126291302236172) (lf 90119)) (node (lf 8486285992611741450374) (lf 1116987273641295879) (lf 882802290162434096) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 16107044964) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 1022418279878557708) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1253521) (lf 3375413) (lf 8191147083631627206676) (lf 1253521)) (node (lf 130304007577741) (lf 918836587625283642) (lf 8191327254005001420868) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 9371981911925203976236) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389501005) (lf 140752723296278) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3514795) (lf 999881586957320214) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 119855827943514) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1144040757645852724) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 1022424879364341808) (lf 2023669) (lf 2023669))) (node (node (lf 1270064576834265106) (lf 11678031918) (lf 8560289137286418513952) (lf 1270064576834265106)) (node (lf 1423205656064065580) (lf 138550143057966) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8389369933) (lf 1144026463994675276) (lf 8389369933) (lf 8389369933)) (node (lf 136904835801273) (lf 1022439175700070488) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597575) (lf 3260687) (lf 6125057700878335901710) (lf 1597575)) (node (lf 11879653543) (lf 1035923580733145134) (lf 1153049059767681072) (lf 11879653543)) (node (lf 7047094345) (lf 8855220876281263800364) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 1022407284896333838) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624254603) (lf 3440955) (lf 8191291198819703324692) (lf 13624254603)) (node (lf 97318524510351) (lf 981896878013235276) (lf 1153049061244076102) (lf 97318524510351)) (node (lf 7583965263) (lf 9297996778346138517550) (lf 7583965263) (lf 7583965263)) (node (lf 7449927727) (lf 1022420480244023328) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 936833391063072794) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 138547391594596) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 9371909859828724056118) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1130525564609478712) (lf 2007157) (lf 2007157))) (node (node (lf 10805747853) (lf 638981) (lf 7674692301558441803812) (lf 10805747853)) (node (lf 2089135) (lf 12214452278) (lf 2089135) (lf 2089135)) (node (lf 17047478490) (lf 138546787418190) (lf 17047478490) (lf 17047478490)) (node (lf 2072701) (lf 6493893502061884063756) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3244315) (lf 891790797719519246) (lf 1613957)) (node (lf 3959775243) (lf 117656804573236) (lf 8191327247407931654200) (lf 3959775243)) (node (lf 13758980291) (lf 7527109346167288709164) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 140754333843470) (lf 893003) (lf 893003))) (node (node (lf 13758734477) (lf 3162439) (lf 1153009475603660822) (lf 13758734477)) (node (lf 62125695688721) (lf 1135019265344110668) (lf 1044957166320730204) (lf 62125695688721)) (node (lf 1728595) (lf 9298194936729743179822) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 846766896543399972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782161559) (lf 3539315) (lf 7674638256163890004000) (lf 118209782161559)) (node (lf 66524279119913) (lf 1135043454599921784) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 9150503897146556252218) (lf 8120901705) (lf 8120901705)) (node (lf 8523800631) (lf 999902478013808700) (lf 8523800631) (lf 8523800631))) (node (node (lf 87650737709102135901454371) (lf 16644087928) (lf 8191147093527231856678) (lf 87650737709102135901454371)) (node (lf 12685025441) (lf 136351925076026) (lf 12685025441) (lf 12685025441)) (node (lf 1585318751787155488) (lf 1135026961187111002) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 14093884496544902529118) (lf 6936714439023520940044) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204817) (lf 3260711) (lf 1153006176934510612) (lf 204817)) (node (lf 33538393350181) (lf 100064484245558) (lf 8191327249606954909756) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 1135001672419491884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 1044959918052671508) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3227993) (lf 7969822184643240591382) (lf 5435957263)) (node (lf 3691421747) (lf 139646903238734) (lf 3691421747) (lf 3691421747)) (node (lf 14564352149) (lf 1080976068271767604) (lf 14564352149) (lf 14564352149)) (node (lf 9445818464107210014896) (lf 846767996055027750) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5973155865) (lf 3359103) (lf 7969876233336327274528) (lf 5973155865)) (node (lf 11585104750433446281242) (lf 126455380754476) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 50033349713947) (lf 9298276008120105762874) (lf 50033349713947) (lf 50033349713947)) (node (lf 66527500640313) (lf 1022439174492110918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 92370051022980) (lf 837764097616855084) (lf 1153040263003439142) (lf 92370051022980)) (node (lf 1613893) (lf 16643981390) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 9372026979807314968678) (lf 65427854647335) (lf 65427854647335)) (node (lf 141304224751857) (lf 828739303424589836) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 1153002877996924942) (lf 286731)) (node (lf 1384489) (lf 1144008872278605868) (lf 1153030368069730352) (lf 1384489)) (node (lf 8486466154191170060422) (lf 131956831289446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1022425976460066828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646745) (lf 3359031) (lf 828743701471100948) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1035930177802911802) (lf 1153043563551637572) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 9372062976718496792620) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177933) (lf 846761398985261082) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 3457381) (lf 1153049058022850582) (lf 1812111379)) (node (lf 1499191) (lf 1117012563415990362) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1144052852273938484) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007219) (lf 1022439173015715888) (lf 2007219) (lf 2007219))) (node (node (lf 12550627467) (lf 425991) (lf 7305658340891777351716) (lf 12550627467)) (node (lf 12685107373) (lf 13690830900) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 9298239989218691383372) (lf 8523604059) (lf 8523604059)) (node (lf 9187586568371679461560) (lf 140752723837016) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335443) (lf 3195157) (lf 8191147080333092323342) (lf 1335443)) (node (lf 12416524453) (lf 1135002772535476270) (lf 8191201146618365050936) (lf 12416524453)) (node (lf 14564270279) (lf 837764092583641132) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 846754801915494414) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3195197) (lf 999880487445692436) (lf 11476885643)) (node (lf 131403519221903) (lf 1035940073407561804) (lf 1153040265822011472) (lf 131403519221903)) (node (lf 62127843418129) (lf 1080959575597367342) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 1022435873407041568) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243022085866012676) (lf 3285391) (lf 140747823874074) (lf 1243022085866012676)) (node (lf 100617327796375) (lf 1080990361923141639) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1035927976699265078) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 140749837393976) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701211852940) (lf 14630469639) (lf 7674728330355460833316) (lf 846764701211852940)) (node (lf 1548465) (lf 126456051843126) (lf 1548465) (lf 1548465)) (node (lf 6376104017) (lf 1135039055815114830) (lf 6376104017) (lf 6376104017)) (node (lf 68726792364093) (lf 6493920523659648335884) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 319495) (lf 3244321) (lf 1153035863346249742) (lf 319495)) (node (lf 11611234443) (lf 9060515892) (lf 8560289150480558047288) (lf 11611234443)) (node (lf 14698504331) (lf 9150422824656682041388) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 1022407285298987028) (lf 909387) (lf 909387))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 8191093041535610290198) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 117656804573262) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 918834384642424884) (lf 6107586579) (lf 6107586579)) (node (lf 141303419363537) (lf 1022425978070679588) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 963870386017198214) (lf 3424633) (lf 6936804522011184791584) (lf 963870386017198214)) (node (lf 11511308765289750265880) (lf 1144050653854679160) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885015) (lf 1116994970222968890) (lf 16711885015) (lf 16711885015)) (node (lf 17114800375) (lf 140750105632828) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476983971) (lf 16912523388) (lf 828753597075750950) (lf 11476983971)) (node (lf 17248493745) (lf 117661435084876) (lf 17248493745) (lf 17248493745)) (node (lf 843875) (lf 9298239996915272777818) (lf 843875) (lf 843875)) (node (lf 14093884496544902529118) (lf 1153011673955860492) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598041) (lf 3440941) (lf 7674566191972782178324) (lf 598041)) (node (lf 33538124849165) (lf 981884783385329718) (lf 8560289152679581302844) (lf 33538124849165)) (node (lf 114912724082885) (lf 9298122878036193493036) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056395) (lf 1022407285433204758) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 3359067) (lf 1153022669743390742) (lf 3288604689)) (node (lf 12282388643) (lf 117656670470230) (lf 12282388643) (lf 12282388643)) (node (lf 16443449493) (lf 131948912164916) (lf 16443449493) (lf 16443449493)) (node (lf 9445818463007429755056) (lf 1022431475763118118) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877015) (lf 3473791) (lf 8191246169420499304480) (lf 14563877015)) (node (lf 12685107355) (lf 139649520484396) (lf 12685107355) (lf 12685107355)) (node (lf 104576584816600607743361050) (lf 112156897558604) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 113643491687329514818043960) (lf 140754334302278) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 30239724216359) (lf 94566926106668) (lf 1153049059096592422) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 126458199326806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 9298276037806919712880) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124410608) (lf 1153024868095590412) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 1153003977508569102) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 837765197128482862) (lf 1153035865627951152) (lf 7046766631)) (node (lf 4899528773) (lf 136355548954736) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 1022439170599796748) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3522871) (lf 7969840197942238478356) (lf 1006739467)) (node (lf 1433647) (lf 1135009369605242938) (lf 8560226107782356140102) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 95664222928942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 1022431474957811738) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570256915) (lf 3424615) (lf 747682206713167898) (lf 5570256915)) (node (lf 11437512781245968695334) (lf 1144034161180262490) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881991) (lf 9150503894947532996662) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 140754334122032) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868939) (lf 12214255623) (lf 8191147092427720228900) (lf 120409073868939)) (node (lf 16980091053) (lf 819252) (lf 16980091053) (lf 16980091053)) (node (lf 52232909938767) (lf 981902372551442510) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024123) (lf 127558583386204) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3326229) (lf 1153022669206519822) (lf 1089541)) (node (lf 15637881001) (lf 100064484048948) (lf 882806688208945208) (lf 15637881001)) (node (lf 15638012101) (lf 981879282806980652) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621465800) (lf 936826794463068174) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9887652990688889487364) (lf 3350935) (lf 1153049057888632852) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 1080976069815566412) (lf 8560289163674697580624) (lf 131403384938639)) (node (lf 132505178579145) (lf 9150566940944269787182) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911023) (lf 1044959918857977888) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253525) (lf 3457393) (lf 6493992592248802672672) (lf 1253525)) (node (lf 135801968320663) (lf 1144040757645852677) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 9371981917422762115126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 891816086956720188) (lf 2040053) (lf 2040053))) (node (node (lf 103364428988556) (lf 1106020) (lf 8191327236412815376420) (lf 103364428988556)) (node (lf 1515681) (lf 139650191573046) (lf 1515681) (lf 1515681)) (node (lf 6376005665) (lf 981902373222563926) (lf 6376005665) (lf 6376005665)) (node (lf 14020088513050138345532) (lf 1153006176397639692) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1368199) (lf 3195173) (lf 140747018567694) (lf 1368199)) (node (lf 12550758563) (lf 136348368306228) (lf 1153029269363392572) (lf 12550758563)) (node (lf 42336231399437) (lf 918828888695078956) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 846758100450377748) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 79174434898054) (lf 3408207) (lf 1153012774138593302) (lf 79174434898054)) (node (lf 16174686383) (lf 9060515918) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 102259816349748) (lf 1728707) (lf 1728707)) (node (lf 141303419347153) (lf 1022439172210409508) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214797335) (lf 3219847) (lf 1153022670414479392) (lf 2214797335)) (node (lf 16711622839) (lf 11543150636) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 8855419042361449857082) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 1022431477776384068) (lf 17114783975) (lf 17114783975))) (node (node (lf 29140078338083) (lf 17046741118) (lf 8191201136722760400934) (lf 29140078338083)) (node (lf 1597507) (lf 131955086458956) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1135033558256894052) (lf 1859779) (lf 1859779)) (node (lf 17114783967) (lf 7674638245168773726220) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1187975) (lf 3440943) (lf 7231862348601457147924) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1116992772072472630) (lf 891820484533469252) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 9150566939844758159404) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1022424877619511318) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 3490139) (lf 8191237156723686408214) (lf 10805715087)) (node (lf 837769598262853778) (lf 1080981567239487574) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134154915823764) (lf 1080983764853276724) (lf 134154915823764) (lf 134154915823764)) (node (lf 958547) (lf 1130525563401519142) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 95666437472263) (lf 8191291205416773091360) (lf 12416458905)) (node (lf 1548349) (lf 112161863598126) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868874) (lf 981896875664425036) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905775325369) (lf 1022439175163199568) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88858040197222780681601030) (lf 981879285692973100) (lf 8191183127821809025072) (lf 88858040197222780681601030)) (node (lf 918844288368394372) (lf 139652339056726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 1022395190134030348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260675) (lf 1153030365653811212) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 6789122473134578204686) (lf 1597573)) (node (lf 3825606697) (lf 963865986695086126) (lf 999895880608481328) (lf 3825606697)) (node (lf 5436416069) (lf 139654620758136) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 140754333827084) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812062219) (lf 3277113) (lf 8560172037099036901396) (lf 1812062219)) (node (lf 11142328842871013457934) (lf 112159112151116) (lf 999907975236386886) (lf 11142328842871013457934)) (node (lf 44535523156041) (lf 1144009971319865390) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211023) (lf 1022408385615937568) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3211625) (lf 828747000005984282) (lf 12013723795)) (node (lf 101717107957911) (lf 131950321729636) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1135007169977630774) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 1022435875017654328) (lf 1859795) (lf 1859795))) (node (node (lf 12684894363) (lf 12482723847) (lf 7674674287159932289060) (lf 12684894363)) (node (lf 1532079) (lf 16912449588) (lf 1532079) (lf 1532079)) (node (lf 140202699612375) (lf 119853479051342) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072827) (lf 140752723886174) (lf 2072827) (lf 2072827)))) (node (node (node (lf 565253) (lf 3277079) (lf 7674728318260832927758) (lf 565253)) (node (lf 3020251171) (lf 112159112134708) (lf 936849883737489464) (lf 3020251171)) (node (lf 1663051) (lf 1135001672419278892) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 1044959917650018318) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11610988683) (lf 3227973) (lf 7674566193072293806102) (lf 11610988683)) (node (lf 26941189365801) (lf 1117004866834595916) (lf 140751984623704) (lf 26941189365801)) (node (lf 1080978823225868432) (lf 1116988373153382446) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856913457) (lf 140754333990944) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777027746147745798) (lf 3391859) (lf 8191093047033168429088) (lf 10256777027746147745798)) (node (lf 31339772813337) (lf 1135039056419192944) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 918836583800078394) (lf 5973401673) (lf 5973401673)) (node (lf 8121147479) (lf 972880880249536572) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319065) (lf 16107217008) (lf 1153043561404153892) (lf 1319065)) (node (lf 2105505) (lf 119859250413626) (lf 2105505) (lf 2105505)) (node (lf 5973352481) (lf 9371981935014948159574) (lf 5973352481) (lf 5973352481)) (node (lf 1153060609606975676) (lf 8191075021639542636556) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 335879) (lf 3326245) (lf 5903633724897170210836) (lf 335879)) (node (lf 26941055131661) (lf 139646903238708) (lf 936852082760745020) (lf 26941055131661)) (node (lf 51132727140365) (lf 9371864818334892130348) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 1022431474555158548) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3178833) (lf 1153018271696814102) (lf 1187857)) (node (lf 16174686377) (lf 136348368306254) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 1144016568389681204) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 140748495216676) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410069) (lf 3441021) (lf 8191201133424225517600) (lf 3825410069)) (node (lf 16711622809) (lf 11543363628) (lf 16711622809) (lf 16711622809)) (node (lf 52233044189259) (lf 1116994970223149114) (lf 52233044189259) (lf 52233044189259)) (node (lf 16577781943) (lf 140752723673156) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274414891845003001860) (lf 94566925893676) (lf 1153030367398641702) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 14362001486) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1135043453861691492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067261) (lf 1153018271025725452) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1187973) (lf 3211569) (lf 1153012774004375572) (lf 1187973)) (node (lf 103915728511141) (lf 1144014369836744758) (lf 936856480807256132) (lf 103915728511141)) (node (lf 936861435992506508) (lf 1135001672419672108) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194605) (lf 124804636835862) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3408225) (lf 936831192039817238) (lf 11879456909)) (node (lf 33538930286613) (lf 1135024762902249558) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 138546787418164) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1022418282294476848) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 136348368306183) (lf 8191327234213792120864) (lf 1269787)) (node (lf 68723570810925) (lf 11677761582) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956382669815962) (lf 1035940071327170636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641107641) (lf 140752723771472) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 127005338427555) (lf 1035922481221517356) (lf 8191201142220318539824) (lf 127005338427555)) (node (lf 56630151012419) (lf 136354072559706) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 1022405085738827788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 8191327223218675843084) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 1153043559793541132) (lf 286727)) (node (lf 8486322021408760414342) (lf 1135001672419213317) (lf 8560172052492199690288) (lf 8486322021408760414342)) (node (lf 127008023044291) (lf 16643981412) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 846753702403866636) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1384593) (lf 3424565) (lf 1153018271562596372) (lf 1384593)) (node (lf 103915460010125) (lf 102263641718842) (lf 8560262135479863541828) (lf 103915460010125)) (node (lf 44535523139599) (lf 9298239971626505338924) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389500973) (lf 140754333909014) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 3375461) (lf 140747555438614) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 1035947769988956250) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641470487) (lf 1135039055815114804) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056437) (lf 1022431476434206768) (lf 2056437) (lf 2056437))) (node (node (lf 1270064576834265098) (lf 11678048302) (lf 1153043561135718432) (lf 1270064576834265098)) (node (lf 12685107373) (lf 139649654702126) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 8855473095452583051340) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360920) (lf 1130525566756962392) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1204363) (lf 3293455) (lf 1153011674090078222) (lf 1204363)) (node (lf 12416524455) (lf 1035923580867362862) (lf 7231970454783723536440) (lf 12416524455)) (node (lf 7047159881) (lf 9297942734051098345516) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 1022408384407977998) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403045515) (lf 3473723) (lf 8560226080294565445652) (lf 10403045515)) (node (lf 11879702695) (lf 112159112331340) (lf 972891874896052304) (lf 11879702695)) (node (lf 5436465169) (lf 9371783754641110941742) (lf 5436465169) (lf 5436465169)) (node (lf 8523735119) (lf 1022424878290599968) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 3441003) (lf 8191291202118238208026) (lf 1220629)) (node (lf 135802102669463) (lf 138547525812324) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 9150566945342316298294) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389599349) (lf 1044959920468590648) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684894357) (lf 1089614) (lf 846766896073637924) (lf 12684894357)) (node (lf 17114259631) (lf 117659958689846) (lf 17114259631) (lf 17114259631)) (node (lf 17047478486) (lf 139646433263694) (lf 17047478486) (lf 17047478486)) (node (lf 68727329366109) (lf 7674485122781442850828) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3277083) (lf 1153030365788028942) (lf 1105927)) (node (lf 11745468587) (lf 119855693643828) (lf 1153040264211398712) (lf 11745468587)) (node (lf 14698520779) (lf 8043618180232095678508) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 1022399588717477908) (lf 892971) (lf 892971))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 6125057705276382412822) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 1144026464464650316) (lf 140752387293276) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 9371981913024715604014) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 1022420480512458788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 819738705199775878) (lf 3252619) (lf 792721501521838112) (lf 819738705199775878)) (node (lf 66524279119897) (lf 1144050653250650117) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 9298077849736501100602) (lf 8120901657) (lf 8120901657)) (node (lf 7986798679) (lf 1022439173821022268) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 16643981319) (lf 8560081975002093977638) (lf 11208532131)) (node (lf 17248526513) (lf 138550948364346) (lf 17248526513) (lf 17248526513)) (node (lf 1585317652275527712) (lf 1144034160576069722) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 1720444884832141422) (lf 7231862344203410636812) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 335889) (lf 3309863) (lf 6051252713483388846100) (lf 335889)) (node (lf 26941055082509) (lf 100064618463286) (lf 1153040264479834172) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 1144008871808450604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 140752723279892) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3277145) (lf 828744800982728726) (lf 2214731789)) (node (lf 3959857203) (lf 139647037456462) (lf 3959857203) (lf 3959857203)) (node (lf 14161584277) (lf 1135019264605519924) (lf 14161584277) (lf 14161584277)) (node (lf 8892402629997261095088) (lf 1022420480646676518) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893333) (lf 3383707) (lf 8191237162221244547104) (lf 10268893333)) (node (lf 11585104750433446215706) (lf 131952938975276) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 104576584825608357357961290) (lf 9372062984415078187066) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466164312) (lf 1130525565549002822) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 94569074278532) (lf 918828890909671468) (lf 999890383050342438) (lf 94569074278532)) (node (lf 55530505150531) (lf 16912449614) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 9298276032309361573990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249050873) (lf 1153022669072302092) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 6124994650483552600078) (lf 548875)) (node (lf 2751782949) (lf 1144008872412823596) (lf 936845485690978352) (lf 2751782949)) (node (lf 1035945575462789254) (lf 136354877866086) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500754985) (lf 1022431474018287628) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1646761) (lf 3408183) (lf 8560117993903508357140) (lf 1646761)) (node (lf 8707709976289488486540) (lf 1035930177937129530) (lf 1153049061109858372) (lf 8707709976289488486540)) (node (lf 43435743043599) (lf 9372080991117006307372) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177901) (lf 1022420479841370138) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 3539301) (lf 7674566195271317061658) (lf 3422724115)) (node (lf 31339772796967) (lf 1135026961791287386) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 9371783759039157452854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1105972) (lf 1153012775078117412) (lf 14698111115)) (node (lf 139100906021037) (lf 639028) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376054863) (lf 9298276018015710412876) (lf 6376054863) (lf 6376054863)) (node (lf 9445854497302006923448) (lf 140754334449752) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597587) (lf 3227925) (lf 1153018271159943182) (lf 1597587)) (node (lf 15637749925) (lf 1135002772669693998) (lf 8560136028093227171896) (lf 15637749925)) (node (lf 15638012103) (lf 918828887084269612) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1022420479036063758) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624369291) (lf 3244349) (lf 140747421220884) (lf 13624369291)) (node (lf 96218744414351) (lf 1035940073541779532) (lf 999913472794525776) (lf 96218744414351)) (node (lf 7583965257) (lf 1135002771931119662) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 124805307924512) (lf 17114734831) (lf 17114734831))) (node (node (lf 1243022086067363844) (lf 3375473) (lf 1153043560733065242) (lf 1243022086067363844)) (node (lf 12282290327) (lf 1135033558861054054) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061571270) (lf 1144014369366769718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 140754334187576) (lf 8389566517) (lf 8389566517))) (node (node (lf 87971266199692) (lf 14630838362) (lf 1153030367264423972) (lf 87971266199692)) (node (lf 1548449) (lf 131953610063926) (lf 1548449) (lf 1548449)) (node (lf 6376103969) (lf 1135043453861691470) (lf 6376103969) (lf 6376103969)) (node (lf 14020088513050675347548) (lf 1153002877862707212) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 581639) (lf 3277089) (lf 8191327224318187470862) (lf 581639)) (node (lf 11745452195) (lf 126452763508788) (lf 1153043562746331192) (lf 11745452195)) (node (lf 1679437) (lf 9297996777246626889772) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 1022408384810631188) (lf 909355) (lf 909355))) (node (node (lf 9961593089371192508422) (lf 3375437) (lf 1153011674626949142) (lf 9961593089371192508422)) (node (lf 132503030849709) (lf 119855693643854) (lf 132503030849709) (lf 132503030849709)) (node (lf 12470404365078690807826) (lf 1135007169977434164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132507191877809) (lf 1022431475628900388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870385950048390) (lf 3449251) (lf 7674674284960909033504) (lf 963870385950048390)) (node (lf 11511308765289616048152) (lf 1144052852743716988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384921) (lf 1135009369000886330) (lf 14564384921) (lf 14564384921)) (node (lf 16712130791) (lf 140752723607612) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013854883) (lf 16912449543) (lf 8560118003799113007142) (lf 12013854883)) (node (lf 17248493729) (lf 119860458373196) (lf 17248493729) (lf 17248493729)) (node (lf 811075) (lf 9372063002007264231514) (lf 811075) (lf 811075)) (node (lf 17249067255) (lf 6936723446222775697420) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 598057) (lf 3457325) (lf 1153009475469443092) (lf 598057)) (node (lf 59927477723173) (lf 100064484425782) (lf 1153043563014766652) (lf 59927477723173)) (node (lf 114912724082829) (lf 9371909854331165917228) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 1022418280549646358) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 3391835) (lf 8191201127926667378710) (lf 5436088337)) (node (lf 12282388627) (lf 117656804687958) (lf 12282388627) (lf 12282388627)) (node (lf 16443285653) (lf 138546787237940) (lf 16443285653) (lf 16443285653)) (node (lf 974965) (lf 1022435873809694758) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 3506559) (lf 1153030366995988512) (lf 10805780629)) (node (lf 12550824091) (lf 11677368366) (lf 12550824091) (lf 12550824091)) (node (lf 104576584825607806998102042) (lf 1035940071326990412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956299993) (lf 1022435876628267088) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 56628003282983) (lf 94567060324396) (lf 6936804530807277813808) (lf 56628003282983)) (node (lf 11953940561512599404548) (lf 131955757547606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608413863) (lf 9372081028500401651824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 693632414114856974) (lf 1138821)) (node (lf 3288670245) (lf 918829990421299246) (lf 972874282710007856) (lf 3288670245)) (node (lf 5436416071) (lf 138554572243056) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 1130525561656688652) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812045835) (lf 3178809) (lf 8560136008302017871892) (lf 1812045835)) (node (lf 26941189349391) (lf 1135009369739460666) (lf 1153035867104346182) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 1035923578652360750) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399170220) (lf 124804905271322) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10134659219) (lf 3457383) (lf 1153012774407028762) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 126452763508836) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804653084887) (lf 9298077847537477845046) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 846777891659677752) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 12214919222) (lf 8560081973902582349860) (lf 981886983751221386)) (node (lf 2072765) (lf 15435874356) (lf 2072765) (lf 2072765)) (node (lf 69825364451415) (lf 1080981565829988430) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 17181728860) (lf 1040507) (lf 1040507)))) (node (node (node (lf 106501) (lf 3162391) (lf 8191201123528620867598) (lf 106501)) (node (lf 8560118009301034123428) (lf 100064618266676) (lf 7969885253729721565240) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 94564711301164) (lf 14564335817) (lf 14564335817)) (node (lf 1117024664621465768) (lf 1022431474152505358) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9887797105876965343236) (lf 3547567) (lf 693636812161368086) (lf 9887797105876965343236)) (node (lf 16040452239) (lf 1117004865827602437) (lf 1153043564356943952) (lf 16040452239)) (node (lf 132505178579089) (lf 9298140893534214635566) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 140748226584608) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 3482023) (lf 6789140497428692369440) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1144040758115811430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 9372026953419035902006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072821) (lf 1022425979681292348) (lf 2072821) (lf 2072821))) (node (node (lf 103364831641740) (lf 15435874309) (lf 1153040262869221412) (lf 103364831641740)) (node (lf 2105529) (lf 112162668904506) (lf 2105529) (lf 2105529)) (node (lf 6241853521) (lf 8855419057754612645974) (lf 6241853521) (lf 6241853521)) (node (lf 114852565098911132447113276) (lf 6493974566855176880140) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1630343) (lf 3227941) (lf 8560289127390813863950) (lf 1630343)) (node (lf 12550758539) (lf 136347495333895) (lf 8191246184813662093372) (lf 12550758539)) (node (lf 51132458688525) (lf 8855355984270085161004) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 1022420479438716948) (lf 1958125) (lf 1958125))) (node (node (lf 783705509597364358) (lf 3440975) (lf 6789194535126662774806) (lf 783705509597364358)) (node (lf 11879686313) (lf 126452763508814) (lf 11879686313) (lf 11879686313)) (node (lf 1728659) (lf 102261292744756) (lf 1728659) (lf 1728659)) (node (lf 141303419347121) (lf 1044959919126413348) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825410071) (lf 3375485) (lf 7674692299359418548256) (lf 3825410071)) (node (lf 136901614297257) (lf 100067101294636) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711884953) (lf 9150566947541339553850) (lf 16711884953) (lf 16711884953)) (node (lf 17114783959) (lf 124807723843652) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894341157) (lf 17046683655) (lf 8560136018197622521894) (lf 55528894341157)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1144040757645852772) (lf 1859747) (lf 1859747)) (node (lf 17114718431) (lf 792710506405560332) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1253511) (lf 3457327) (lf 7674584206371291693076) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 1135007170581987382) (lf 8191246189211708604484) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 9298140892434703007788) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 1022425977131155478) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 3539291) (lf 7674737329858134196246) (lf 11879456911)) (node (lf 31339638579237) (lf 1080981567373705302) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098997070428668052) (lf 1135026961187029044) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 958515) (lf 1044959919260631078) (lf 958515) (lf 958515))) (node (node (lf 14563942553) (lf 9060122629) (lf 8560226086891635212320) (lf 14563942553)) (node (lf 33539064504365) (lf 11677581358) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967331868826) (lf 9150566957436944203852) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141303956283609) (lf 999913474740699216) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88859811084653856798556166) (lf 94564711235589) (lf 8560118009296671146032) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 14630551642) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1022398488668962828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293443) (lf 8191291194421656813580) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 7674566188674247294990) (lf 1138823)) (node (lf 7046832169) (lf 963865986829303854) (lf 140749300269104) (lf 7046832169)) (node (lf 5973286981) (lf 139654889193596) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 1022398488803180558) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3309881) (lf 1153029266679037972) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 112159246368844) (lf 140750776664134) (lf 11142328842320922066958)) (node (lf 5436465229) (lf 6863008546213539004462) (lf 5436465229) (lf 5436465229)) (node (lf 7584210991) (lf 1022413883174158368) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3309929) (lf 1153022670011826202) (lf 14161207443)) (node (lf 12416639143) (lf 131948912345095) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415255) (lf 1144014369366589494) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 124806918537272) (lf 1859763) (lf 1859763))) (node (node (lf 10403094669) (lf 12483354682) (lf 8560118002699601379364) (lf 10403094669)) (node (lf 2089147) (lf 17046683700) (lf 2089147) (lf 2089147)) (node (lf 139652943790294) (lf 1080983764853276750) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089211) (lf 140754334498910) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1155205) (lf 3293463) (lf 882783598464761870) (lf 1155205)) (node (lf 3959791659) (lf 112159246352436) (lf 8191291218610912624696) (lf 3959791659)) (node (lf 5302231115) (lf 1144008871808237612) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621220008) (lf 140747018625038) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 13758472331) (lf 3260741) (lf 7969714098252183502870) (lf 13758472331)) (node (lf 26941189365777) (lf 1135019264605519877) (lf 8560289168072744091736) (lf 26941189365777)) (node (lf 131955422757008) (lf 1144009971320258606) (lf 131955422757008) (lf 131955422757008)) (node (lf 62129722499121) (lf 1022408385884373028) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546404981246148614) (lf 3424627) (lf 1153011675298037792) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 1135039056553410672) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 8043699252721969889338) (lf 8120901719) (lf 8120901719)) (node (lf 8121147447) (lf 1022435875286089788) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319057) (lf 16107044871) (lf 1153049058962374692) (lf 1319057)) (node (lf 12685090993) (lf 12483067962) (lf 12685090993) (lf 12685090993)) (node (lf 1585318752055656528) (lf 9372081014206750490710) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 1153060609606910140) (lf 1153009474932572172) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598023) (lf 3162407) (lf 6789077440436839301140) (lf 598023)) (node (lf 33538124898341) (lf 139647037456436) (lf 8191291220809935880252) (lf 33538124898341)) (node (lf 51132458639373) (lf 981879282807193644) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 124804502618132) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3342675) (lf 6936804516513626652694) (lf 1140973581)) (node (lf 16174686353) (lf 136348502523982) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 112155421147188) (lf 14698569923) (lf 14698569923)) (node (lf 132506789224625) (lf 140754334023716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893717) (lf 3473789) (lf 1153024869437767712) (lf 5972893717)) (node (lf 1116994424628641944) (lf 117659287601196) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 52233044189211) (lf 1135009369001066554) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577650871) (lf 1022431477910601798) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274414894044227608580) (lf 94561490010119) (lf 936839988132839462) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 14630469710) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1144050653250650212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358969585) (lf 6936804511016068513804) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1253509) (lf 3244337) (lf 6789194534027151147028) (lf 1253509)) (node (lf 97318390243469) (lf 1144014369366392839) (lf 8191291225207982391364) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1144008871808630828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 1022439171270885398) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3440993) (lf 8191291199919214952470) (lf 14026940557)) (node (lf 31339638464533) (lf 1144031962022789206) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 139646433263668) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 846773493613166640) (lf 811059) (lf 811059))) (node (node (lf 50031738707979) (lf 138547391594503) (lf 1153040262600785952) (lf 50031738707979)) (node (lf 1423171021246464044) (lf 126455514972206) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6241869901) (lf 1080976068271964236) (lf 6241869901) (lf 6241869901)) (node (lf 141303956185305) (lf 140754334384208) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 127005875298467) (lf 1080958477495304236) (lf 8560136023695180660784) (lf 127005875298467)) (node (lf 56630687948871) (lf 138553095848026) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1022407284762116108) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 1153040261258608652) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p39505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc7a8940328260ddc1bc82fd18fa503c73454038cc61e8c5458a892806504404854138cde501aa08c6e902060f4aa07c66f05b60f4c0d2828ea80f293467e8a4906f602449fa8c3701820a3aa00cdb50e1e1e8c3838f5106ba1e2c797817702e639a417e8cfd19ae0f4c1bd82db186d31261be8c489b6b1c1c38794010f1636d4a03540d87fe2b52a05c81512aa20e2a04c04b107204f26dac7a10a9a50242c8858d1b6950263d0879f2809501e3cf87070e1e50043d08dc70f16369c2c5854d280b167c7cf4b05960a2c0c048540395162a249fa5401a8021e147c783c11d7a16e47cc480d901a04a44968830a803198c1df86e490af251c42b53ff96522cac04853fd877e1e229fdc0f901214fe60bc8090a7ef16646cc53f585be0b7404852d78f3a4b5a27dc21703b113ce279870b09f54fce3cd8902a6df1e849b753918f3a4dba470c94f11c123be2698574897f12fc47749238caa1b0c9c88922a7e3041404853ef916e22aa9f6c89326f324dc48b49658caa4de445347c792ca22843cb87c70df60d8a9f5d30f12ad4fa617493e78f360d8a9f2c4c70b12159a9e2c7dd27894f8e4ad88fca6fb17349be53e18e821a843e253df8cd21c742bd53a387fe179a9b6c68b0fd21eea492c435012123be477892526d94bf622392fca5a31e8c968837325a60bc417993a2a7bb2124421c95310854f6e4279361a6c201c2968c7a30ce2095412b92d0a7b3213444dc947113523a6474889f91f2227a9ebc69b0f894f5635886e8925324a432a53d38d5e1f629e8c7570fb14e863d1872105e20bcc9d0857c8ff71fec4ac53cf89421b1a9c6c79908821a149c64805900a255c3d853cd8e1a1c8427a53c98d2a4f229e5c24b071a4f26062828e91db259c47653c791fa170a9e2c3910f464f0e39b87bc92071d143e448019002240a9e0c11b029d4ede34d87450f8914de34393b70f89135626a84d7006514c629b87130a614efe35493bd8f2e1d143e353bb8f2e1ebc9dcc8790f2e1d0435087c68bd717342f553b790f21ed29dac5d30bae08129d9d2df0f894db62b386fd0ca9233e234936d119e1bf49d8c80512461952439c655053624944ad8872a75f19544ab8967124523d640088f4a75b16049d453ab8d0a160c9d4c5990f2e4e9c3d78957100a23b44b292f6a74f166422186a70f2e1bbc37a87c5273e159a9d2c95b11dd4e8e22693a1889600ca222c449088a00ca9cfc4bf11dd4e7625286c6a7371a6c3e5c7970f954e669c1896aa72f17542eb8032a72b1d0c2cd87c491a324dc4685393a5b224ba9c8c967125d4e3e34a933aa71b25a43fd88ef12ca20144ab85830f5e1bd42b3538b8d364e263cb87c6a70f073c175820aa70b0b043634879a6d2259214fc5cd0caa24943fd8873122625a414f85eb09221f323ffc5cd1146229c3fd87ff10e6244c494829f0bd6123c32a4803900621e29c1c94f12294e06120829aa6ff08ec160829aa5bb4b7432a537d87fe17aa9bdc7cd26cf4d9c14d5379926e24a29bbc2db05154dd60628290a6e7191c32986c7052e125a9b8c24105d20daa3e2c7970f894dbe39b87b8a6db159c23488ed12ce233a3fec9150ffa25ac3e2536b91da4da64b3895690ef24dc43b536790ee24dc4b653658ea60d543c65363869a01c444e9361925a20329afc3db08154d760218223038e07929adc055044a0a9c1015359905a4d5e4aa884a830f13642bb4185830e002c0c2535581ce06ea031c06700c6025c05a5353828e1d7c0a452cd8eba4b329a8c42b09794d3e38a87210a5d4d36020817101214d2e2f7842f26594d262e985f10ce54cf602b933ca68f17541fa5345a67619cc3d08196a6870894111828aa2c3458420b841522c545868b5841d22c14d063468638a67f3aa420b8eaaa67b0f7c204533b8f46092c339532d80aa4cb299cc055044e024299bc21d06914cd60cf81a320d50006006800104320762999c5730ce54cc62238672a63b085c006800104ca076498e82c6a65f255443e532d840e00c4206532b88561302994c057085e0242993d1890d8245e2992d1850fa64622991c3b70766452a990c5d30f3e1d54391531f88721e0436d863ca63b21f442ac95510a94c6e1118055038e081a98cc2a7262f01541128208918b254c462531586b60d74048531388720242988c93f129e2292987c96711414c363cb82e90e8a0dac97887c6a6174bd42df44bf8ff625a225cc4b9011212fa984c49f087e11a2967d2cf0af94c1e24f85c2a60b1a4c1ca828ea5d3172c398868325d14c0e34987c18f3a1f02980c83b128e208a97fc75f0e454bf6269857aa5f71e84223857aa5f31a9c3e552f78f2e1a9c22187c50df2159a97ad2d911f54bce397868706fa1ec2976c79725e50d9e3cb92ed100a255c1b388a30ff625a4979c7c90f961bbc32087b086cf0d9437b8366a5e325a4977c95b11454bb63cb88a112ca0d9437d87c8a5d70b9c1b152e983ae177a973c49f0b7d0d9e1b386470f614b963cb88ed11de20143fd895712d21ebc32087c4a5c71e7439b8691072e1f02970c7970d5208ec3e392df8caa25a496ec95b12494b6e39386850f614b664b38964a5af1cdc3e052d5900225ba969c57b0e420dca968c57b259f137c2708032a59b174c35a82010bf910461ef84108c6f163c21f83ff092918d631a808f0c6d) (ReplayFast.packedGroup 6 0x462a444c88910df24dc437541d8082010ca0dd1ab21320bfc918541983ae46823d9c7950f654bae12092eaa80b189c3a78cb0a8074d5c0f5940185760a6a9b4c1d723554d5e313932f8d5a1b92988c22126c51f1e3d893690f8d236649b88d8a04b165c3e24805900a22827c7c2f50e453dfe3cd824106c53a1e16d8e86949b00fc0218a4c9edb0c14486c90d126e22227b3c03f00860b3c123828c9e4b1c0c262873509f13c3e0f9918e9deb242c4a7886c9d9317a4a0083629d0f0e4c1494e6990ee229a731c94f098a501270bc42319b536ee98887029b73075c7634db58bb23e826d9c20f1ded336e66d80709b4701c466d80ba949b092c5264d9b92ce22841b14d95807e010c372866705190a7e11d868303ae0a7a694c1d7231532c635685f69893134c27c4acd8d620b54372429f8e821a9c3cb81f3204a4634247829e95170d543a98788922b24544a788d6949b0e3414847198a9a14ba383c937121914de2c08536897f12fc02080450e321c1c27c45378b1a14da40fc04912a6207c067480b8d42179a38dc947101601c2387c90b129e2572337c16b012112fe5268c49097e19bc38d86630dd22a2c3d0879f0e1e1c1c16f93f5262a32c43c54a8f854e081241bc953106d29b60ba8e688e3719fc02880570e361e145368acd151d24f64ad893d0e052b367bf8f6d09163912547c71900a6015c3878535159a3e3c2828f6c94db014c743471b80aa014c3d0879f0e361c3c19b8a6d1d0e2a3c1888f2e951f015477d4a6d94da299c9d68a808f27122c2828acc8cdf312454587930cdd245e547837914a119be3878707122e1e2c36f866f262920364068070943f36e441d466f9f1e3c5438c870f0cde198c029805100aa015c7438e451df60ae47b685350532141450f482d92aa20b23c9ca4d189212fc48b86df0bfe037407f810301f21e4a40ac815265e0b2a681cc3f199f0de462847938e5a19fc2e587931e2a3e3c75e8e1d1c8a058c01b80950092333c3d7895f126e24342ee85db042e099c20f8071016a336e9fb8808999f16e47c749178a9a1e843cf8916998b042c09e4cb18aa6245e2cf8f9f0f3e245c52dc5890b1616346cd49178f421e7c451c7fd1b76163c6d147fd8b22164c6ca44bf9892189c31985ff149a2a2c3318db50dd212fc38787070f16198c337871b0f261e7c3d087fd0e32245c1d08a5b0572081c018802d081616944518c4f82da051a52dc2950e1e1c1c3c587a10f3e1aec3b180f9056602440a8855302ee05b42d18db31e4a3c3c7408eb31dea0874076831105920d3444d887e922f1c3c383878b0cc619bc38d87930f3e1e843fe891714b603e404881510aa605dc0b98db301f21e843cf80d70976167c049809f089e3c3c7598e631c2e03b401c80b7152f06ec53cd3571029245e2e58ccb196e33142c686a10e821f344b68937122e153465893a3195d296e38786630cde1c6c3c9879f0f421ff452d8efb1c8a0a6478a4a5b8f421e7c38c870f04120cbc10280310b4a102c451c8a30a7236ca451c7a10f3e1c6438785a5081614e47b38bf318220ffc5f347fd8b96014c028805516222d4459982b9066e1a843a08a2f14f207cc2c687fd0bd112fe62487850cc636d437486270c6617fc5268a8b0cde0d741aa84bf11464c5401181e507560a2a451c6630dd219bc07f83ab051d12fe0f484bf0f462a5c5058ccf14b512fe0f485cb0f3e1e4c38c870f012212dc627840f19b612fc09b8d2911463434a038d029a53320ca038c8e99b71e843cf8cdb114631dc647859918c9228e66788a299b71e843cf8d0d19ee16646774c4f8e321c3ca018137097e161c2978db2897f0ce43cf87930f46313c34188a3199e34346818741097d333e1bb81d707563b22451c7a319b6075c76f44bf999e08fc3cf8793097e0c5c447889512b622dc451897106c60ddc68686a10f9912fe3d0879f0f2634a469d8d170d421f342bf8441097d333e17382e9199d313e6278c831882323c3a282e90d421f3418b941792d650564a78890a8071e843cf87190e1e500aa09c7312823253ca02c93f0e05500e29a8db3280923964a388e49b7f254c40f4db9928e21326d9c7a10f3e36e46e88db30b2a36fa6dacdb52805501e3a086a10a6a14cc2c383f70f9a4e642f354038e1e1c1c1d9878aa8034de44534db5989218cc6da8a8b0f3e2d44a0087a105be02442a9859ea8031e7c3d08dd11f3e162c6d953f792aa20526dccdb90b2e4fda6dccdb90b3636826dac7a11b6a2c44a0085931b4136d662486270b1a1e4c52685cb0bfe36d4a00ca8b1f3e1e843cf859f0aa64fd2781c1771cd304040484db58b1a2ccc350874115c61f344b68937122e4e8c2a68afc9893198c62486e49abf0dec1bc89dc98931c1c3878b2787661e22526ca8b0cc639a452682310c661b92545c70f0cc61c1c31886e3086e1e1a526ce69280236d454594030f463d4416f8a4c951739a4a008db50cde198c3d186e90dca189c5938f51149a03fc1478a8b1892335a545c379280d2936526931515120de45244a4d95160de45264b2789361e843cf87930cde1e8c6f08dc51abe2c945938dd501221a8407f84b719fa0a3c6d28d8318fa07a42c684430afe1a2411f83771d92233c1338f02a81f040c0484e69a80236d438787070f1218cc3188e68a8072c9459393f49cd3)) (q (ReplayFast.packedGroup 6 0x2196496886490b324b442c4819925a2062440c92d110120964968824917b24b446447f3928e1fca45bc9471179218e4a388629077251c41d482f928e20ba0e2c8b70389225645b8894911722dc4454871916e21c2469c90511a5248649b8928923f24dc49a490b929e2532443c94f110d22d64a7890a899f22d426748c3916a230a47cc8b5124123ae45a88ea919b22d446648df91f2247a459c8f91165220e47c888290cf23e4433485b91f2216a3f8c9550fe122ee4aa88ba915b255445647ef92a61fba42fc95310bd1c0e4a1870290a32504381481192761c0a32ac92b0ca9203e4938654899f237c26741c590a20712038c81100e120264078070900f202403847f9900e01c200ac7f900291fd63fa80148fef1fdc00a47f38fe600523f8c7f1002922ae45588b712e21f1297cc79725f10dae3cd836a86cb1e6c1b243698f360da23d7c7950f5d1ede3ca87b68f6b1e543da52db8f2a4b6a2b5c7990ad515be3cc856e8acf1e642b345698f3215a22b6c7990ad917762e585dc8bbf172c2ef542780ae509a4a2c0511289313e0298c4e9963174c65853cb8d2a4f2a25fc79d097d4db63ce936ca7a71e7c9e953d18f3e4f429a9c05326a54e1e02a9386a7871e749e1535f80ae4d7a9e0c05327814e563539394830f1e840c3534b84524d2a98fc235263d080e02a8202840b0154102420780aa081a105c0550415103602b840c8817015c205440980ae1022207c057081d104602b84108fb31e7c3ec420980aa08222bcc7a10af115de3d085768afb1e842be45758f4215d22bdc7a10af523be3d088ee8f7b1e743de43e38baa0f8a06dc05101b517f62e985fc8293014c0a4414b80a6052a0a7c053029d0536029814c81b3014406c40d380a2034a06ac05101a9031e01f80c6828f014c0a345fb8ba617ea2fcc5d30bf117de2e985f68beb174c2fa41e38086078a0f4c04303d1079602181e483cf010c0f343f5808a0fd21b9c7a306e54bce3ca92f28f7f1e743df47bb8f3a1eea3dcc79d0f7150b6028942c9ab31e546ac4dd18f2a374297ec7a125f9256602189589ecf1a3c7b353df8f424f7a9dac05527694d1e0229346a883227c1a6543f84d209947e6543d87120ea23f7c7ef002950ee0558672a873489490d876523f150de20685d507c21c8aa1ac723024a02c2a19d15f24c216f493340b18cd619a40589396a86306dc0d880a1018d4b5635085e891b74b5446d542d81f22512a13c3df0815501638487110f0d251605580d4911b014402a82b88f9b174c10094048a0f0b943cb873103ae0c144458885116e259c4b88945111a1f343818507062d35663cc879b1ab1508634181d704e537463cc87971ba13b2676480570a614f8e2eb866b03ca0a329dcc5cb0b9a37528dcc43f093e125a1acc7350aae1e2a1abc35906ad36662c985911b313c9696291b90bb24a22787c7510e6a15343c54ec98ea214c429983e10815366e26884f68f23164c2c68da08f1f1e3c3828790951b1dec3bc817a949f1cd4269872286af0d5c048497b8ea618cc1ab878892b301e401181e4927f1cd42aa878680e72734039839d286224fa402c795100924fe0398acd0c4e0e741d289cd127e1a1c4ac8a8914922c5c594823f0e5e25ea4acc39d0e5a1a1c56686270d620e943ca8959133526e696c890692b308fc4ac8a5d149e25ee35087c692b308fc0eb82e71b36508249fc073159a189c1d28f67139a27744fe8a0d0e5e4ee4a1389f891431734352874928650d8e4fe89e313b627942e686a50e9207cc1208ec8853f0904a0e40d7a7c62562039c9cd137250c43ca8073003602044bd830d0406509406b8a11149228e4527867f04820ba41b181f30e921a943ff8a4081af01cc040801b139a26e4a18897b061a080ca128795285a1a1c06b8a2315122c5c11d92eb03e61d2435287ff15a5035e4e689b9286225eca1682e50e5e01cc040801b061a080ca128795008201142e580d7142a289411f83630e9222944a7893f1e49035e4e689b9286225eca1681d70b96006c00b86870e5e01cc040830d040650943ca807d007e00740218045010608ec54692eb1142259c483886b12ae50842ef82770f6e1994357845f01ae102c2418aad153a0a7c5634a8d83ae50940218f0f151950ce0f985e8a86300fc02183751d0e357c51c837d13c93a1e16d829292f726e4743868712f628445248a35147208ec39683a314ba507635487c78f2a1f1a4bdc6870f2a00d43b1872f283a2984537897b1426090417392eb0b96075c4508967120e21ac44285dd0bbe09cc182830b043e108415f942f82ba4d8aa0ec795283a288c54492eb1142259c4ab92f2a83b1d4c39786870f2a075ca0e8a1505ce08fc1b188a112ce1cd4a15541d83ae005c03e807301a60d5400d8043010250748d58205075a4d5aa0ec043204e50741d6918f05324662743c03f008650b474389dca85b26e401f80431d0e1cbc3ca89db13ca27e4975867f100926e61cd8043007e508c4c989b913020df44c549b99366020400d80730736010c01f9423040650944c0898b03ae26e2a15c5cb120e22142ee83050bfe0ce43c449b9808626144dc81f30712462aa14c72d284f19fc3d8c7950f6150962e99404a8470b6c125828c9123253c4488316a843172c483886b0bba09cc2ff82bb0dc9507e8cd90cb0622) (q (ReplayFast.packedGroup 6 0x10bc207559d888e23baacdc7050e2613d2accc6570cca1202acbc8c3106956560bb8558ab271b049655591811e021c260558f8f0a18f240fc09d103d563620d871a84031d7435a82010bed562e32e86710515562623784770ce5561e10c803b0096055c9b05585846a10ec3c2863eab07070c032806710ce227c42d81f90696180c0ee55818ab21cd43a78722aaff138c2748722aafb157c5d4557b90be07daaa2c0f32a8955e612d81e2aaef04843915575821604a2ab9c1cb03c955c6036806900de076442d8833103655be095800b016955b6193831d0e4555ae1968722aad3216c40d556790ae205c05a5565aa2204a2ab1c10d025155862948408aabf20e4aaec82d0251556e0858129105620dc4a1555990b620caaa9c0952aa5555e9fb8820aa3704aca8d813caaab0c445c45553819e554c41048458222060c09e883b1089554e9fb80b6aaa3027c07980d4aa9f1c7c3888336aa9b4e24aa5d2f127cd552611581e4aa8f08b40f14925808a2492aa2c09f018d550e26c8532aa83242c3b4553f8e7a14fc2c4850eaa7b19049c4553b8e1e176aa9cc6fb27cd54de088813aaa6b038c0709144aa670274067553181de039480d552f807200f401d9074aa5b3d8477785e31f11189640488df0c494b3e21492ceaa57242c4b5552983860762a93c27f03c5549673283031dad548e022803f08fd4bfe3e592f50b850bae3d182eb25fd54860b4814caa3f03d406c551d8256546e4168838aa331aa43e25517910e0c1aa8ac65f06e5535617294d4aa27086c9b05511903220c2473d36111cd543e39c87c891cf239c2a4550d82360522a85c6f90c9a159aa84c2e5062d541e4b789612a0b1f2c3e486410dde1ebaa81c6930f7554061758722949f1aa452754ff887618faa7ec1d70e621772a7dc379128d53e635487caa9ef0d5478754f58c8e1edaa79c247051d53c607380baa9df075c18254dd8d0a5372a76c73506aa1e2aa75cce5093e33b2a74c1f323a1539e43f889b069d535e3d788790f9119463288566a8fb1cbc34394d6a8ef3c3c2a6947d28ed539604f8032a9c71d3c2fe54e18d523302a63c2e9298d537e0b38146a9bb1a1c62b54db8eb617daa6cc74903e622849f6d3ed0629535e1be87b6a9ab17343a49410a8fb020ca3e52d38d564b4aa69c5ff0bed534639787b2a99f031434a8247059a0a3aa66c8af105e04aaa65c81112ad4f6e9ed81baa9931c9ca2954c785ca3362a62c671051d530e0b6814ca8e30e34a3854c182d2051aa5fc447295d52f611f837706d152ee0c892faa9730b9c1b454b792d21fec3d754b58cfe1cb43d754b38152036aa58c7550d661f62a57c695018a1202972d2e50ace191432687af10f21f12a56c8fd11f61fec96c87af0c821f12a55c7070bb552a62ff83f70be9529e26984f0a94b21e43d854a38d6a17d2a50c1cb03c5527e0c8838925a1527634b8672a9370f6c204544b8b0a514c24f944b12c10d963d893eb06c952663598755085a10ec2fa54978d661d542fe85f5045218faa4ac4d109e1524e29a802d028d52468bc916f0916408aa47c229040552360e78202a9174e942b3548987d6230c03854878ece52164648948a90745fc8b78505218951f63a88551011e0234044873509a224fc994843528f91c0e47a8702a903029c069547f8e6a15543c5547d89ee14d408b8146a8f71fec4a5547982d6051aa3bc7511d9205ac0a3937b005e102aa3ac2350c7151ce39486030ed151c61258372a8df156c2d0546d83ae368aa35c0a701b551a68c4917f0eca4552a33c80911060b22a32c8bb07d5518e1cb93c2a8c31fc4410545f906e1fe2a2ec08b0aa618e43c7545b814e035235bc6b728b31d343ec492d8afe110449654578afe5112a2ac2e706d5514e2c294518d0a1eba31bc49f0c6d511e3428583288e4dac3d7544f81f20362a26c5150ab1512e40085bea8931a443dc5447898e160ca22c4410acd510e11581e8a857110c2b3542385b20b5c0485407805e051a9f2c11b028d4eee220856aa747202444182caa6ff1a142c293baa6f714c429784dd028d4dd61198638a6e719fc3db53358a7e1d9a991c24106d54bde119863c91af235c975c8e10a1d4b5607b80d8a5a708ec49052cf87b61032743c7ef0ff1141e3a185069b471cc4a154cc58f2e501a3ffc6ab0ffd233e3cc88ce951f00dc6d14a6d8d564dca527c79726f514de3ca853692cf1e84967495b8e8e4e8a4aac7a325a5254e2cc92f68c6f1a8c31b494f8b9a4b524a6c7a1149d251e3cd92ea9287012c662480b8b9a202a4a0c68f1d0d24ee3479422926f01545474935846229b2496c79927c913ee01d84fa92571a7c9bf49298d2a4dd2481c7971205249e21b84ba9223066c99a4909876a4c8a2edc5cb0bb5179e2e685e683b700ec0ed41dd807607720ecc03b03b10fbe01e83ee87d700f41f543ed807a0fb205cc037017102d601b80b4816f00dc05b40bb806e02ea09fc04b027d04f6025813c8283012c0a0413b809604ea095c0390255033602480cc81a3012406840cf8092033a0fbc04d03ed07e602681f883eb01340fa412f807204ba1f8c03d07e1077e01d81de825b00e40964129807204a2201c04f0805100602784008f931e5c3e445e98b9a17a2482c95b121120464b388109193259c48847f5925a1fd245fc92d117d) (ReplayFast.packedGroup 6 0x18d2b57c83102515ab60799692ad57010c01f8290ad534d843b2889d069d5a9e07396a5812e02d2b51c5d72a91395eb518e5705f63932b51c2fd05fe3b1ab50cee705fa393ab4fcf3b0b7a3cfab4ec21b042a3afab4dc42508423d52b4bd697100d5a6607380ef1c1d55be416956ead2f20b40975695809a01247135693813e034ab48d6911e22084477b5691843e0854770566d885a59b2b47c83d02795a36b35884aad173dc43608f0a923319dc48c4d0199f6180c680568981be4d82b43cdbf01995706ae08848ad0b175cab556839e3e1d947c04885a61e2212b40c5d91d4d59fe0aa813c917f22fc41e567d809e012c73b567b81da4e8ab3ccea10b723c7ab3bc7110e3a174c2ea840b0a6959d67d08f8d0eca3caa7b7cf6f0b7a16ec7c04f6f9ee216e47b756738bae59c611781e4a68f51249a353e380fa021c07f810527c559be46f8808acdb174c2ea8515081959ae9fb80b4acd33e347be85bd1d71599e21883f494af010452b56658c02598e76b8e6505fe3c9ab30c4372b5a1302b2fc07111860fc2b2ec43101fe11d42615653911a4e5aae1c0ff097555ae11681e4a86f056c10a95bca65b1cc42ec83049f0b3a8474d82ff1c952c8e7b28f850a0a39fa52bc11901424e5a525c4390dbe23a608284c08eeb063c0c580328be71a6c39c93888a4b012c29290148a5b0d3447485488a4b3914720804f009a411c81485250bde17c42f98a4b0a5a1e1c3c4851d0ee914b602690292b8640d47208e45009e411c29285f3149657642f7905b26ba409c29690512ad61d9452b8b2305fe0bec0eb900d20722814273838d0e460cb40e782f48a5b0134814935d204e3904722804f208e14942f98a4b2bb217bc82d9659065a1c8cabf84e50a59292e0279047009a40a429285ef20b617cc7228e410e1a1cd4ae1935d206a409cb2e90512afe13b4296d0430a5a4032292c04d2052013c82380531c8a39049968335065a0c9481a8a4b0a3a1494787905126ba594c813965d20b5292e81a804d2052013c82392cf208650dc39a935d204e594c82d965d0bb2414452584ed2cb5594e114965ea86f013c82392cf206a01348148e45286e10b4217947f20a24d74ab5d05b208655ac813532d809a40a402790471c8a3904b298207005a073cb308525265a052ab30c04f208e01348149653040e00b4b2c90512636409c39a95c3206a597482d965f885e18eab2ec7352ad61d948218a5709de596e17f900cacb305b428e814aaca70134814931b204e013c823808f0116594c828851d081a00bc0a55653809a40a411390350452416c045853b0eca1e3c52b82ff05f6403481c8117034e594c8115657820612eaab5c7650bb22c8a296c2ff0bb2292a292c5250a5a1c8a996c08d0116103499683e1066a55aab2ac227040d594e0279047029614a428e90590b664142b28c1c703c5512639b9448aa7f131ca9f548f8bfa523c2fa4ca989521294654564f8d2a0a42afec7292bf946a67f591a904ce47f2b26c19125a1592e07a9480ac931b643678672a743188c46f883292cf1c849d042558ce2095412b8966ac8f4c5404886330f1d591616d86e4abe357c44a45643888e15d2b20c825108d58fe3a184c725c958f6a5287c4a6d7131c9b552e58b024b92b1dc38b26d91bb69fa86eb8dda195c375495b8b9a256ab1cc73326d958de0b48148a6d716043d7936b285558d63d7947b0ecd2046172874b102158ce2f3876707ee58c629d852eac5f23244ab562d92be247c36153a18afa11349d050258e864092a80c7532a0158ae21f8494ac5318443b356278fd6189c54555018f465402b12c96b12161d9ab11d3ef12e24e22b10c7db0f7521f607482c7016a4fdc43e54858ece52142f3561fa712193c9f3561d8ed2586e4858932ac331d6c2fa56178d5e4f42428c1d710a21c1c2ee5615aa564e22b09c22f03d158461728810ac1f10d41fa560d87fe4e542cd896d11b21252b05c69b0cf612a43615609847e4f9ab03c1c70405246634d87390c2224649c456058e9e1ae2afbd5f712d9580e4828930aa8355044b556018c221774afd8768abff13442ac55fd8c22176aafdc905129552aea558950abf34b649c455f7923e1b12afac4f12be71c4c3c655f1a5b21f12af7c72f06f21ec2af6d3930f8957ae0c892fcabd312a42c285beabcf136497d4919a7261b0a44ac8a103e6246444a8318a91b18bca4685fcabbf577c0b68149189e144c1958770abcb0cac62755e38c6601cc04855e18982189c20755df823a047c3b8c7790ee21c8aaeec06d00de0d2cae5812aabb703840dd477d85fe07623bac16b0f0a1df43ba85f7064a052caecc11f023a1c8a414c8cd1051575eae087f8abab05b428e8148aba7042c09554e38cae199423f44858c72538c31f447d890a197423e55d185e209541b955cf825657361a495cb913e20caae4c41507ae04a4acb83eaab8f178c0fb55c5800a02daae1c16b044e0c941af55c1906e04eaadfc03701d61fe2adec0e7006e012c085880cab77197c3388480ab7305d407a8924ab6f1b443648672ab6b233442055b3809e012c87c557b8b7a4b02429d57b10a520761f588c3103918f631e95b181161562ad7c105098556b60428558ab5703fc26055a9ab12130aad3c13b002207d2ad2c7350e9a1e22ad1d5970251568639a8788ab3f)))) (q (q (ReplayFast.packedGroup 6 0x1cc430897eaaa931a54b279549051d5876b0e86c4abf71a0c39886112fd657eca7e49058cee180448297ecafe754ac2f957f186fa08ec16092f3284221c44b154a5a94a4e22bf7d5ef27d653eabf6c6011141582617383772c115fae19f873f0ed1141e2e585068a5b059429656478fd6591aad4c0ff2b51578e31895e2ab03174cac04cc58b9a3312467c441119d52de33c94b6afd30864b6e48e382be238ab84c4152e1155a61079568ab9f0574ae7548d8e2a5232b11c7452c455f260b297c8af73109cbdc57af81be5ebabb9c7392ee556f60aa95bcabb70584aed560d8d4e583231ec43b0c7922563a48894afcf10c425d545d811a5172bf2c2e92c115f7635997dca77b1a6c9de57bf84665efabd8c15d2f615ea621897a8a81f014ca0756e382ba5b8abadc0e52eb55bf607296fcae030394b8056e782b25b9ab59c20f2d655b2e07b96caafc7056c094555381be554aadcc2352b71571e10a95c68efb08643be558f846a563aa39c73b28e553b63a994ec838b17440e257cd82da5f32bf0c22f09dd5d4e0bb97188647059c191574f846a5d4ab5ec2292e9d54a61079528a7c719649f155fd8cee57f2b43c6592d79256e351895aabcb0474af2556188565582a93c22b2a4d54d60729534aa6303c4a9854dd8cf25372a67c393299d253e3a0894e9287054c4a1480b8e82202a49bc225126d4dc63cd937090f7038c164968710f5581e1119606ad9b03dcb66452580921492befc69125ad12fe32d84bea6bf10a49af5623ac464fa2beec755291d52dea5b93bca9e70b3ca7957dba7de258c3d957918e9a5e42becd30f27cd5f5e1cb936cafab1904323954ca7f308c49fc57d387ea00ac06357d18456078abe7c2330c7d5f3628f814aaf9710ac20744ef886a18ea273c4e709de1c8abe4c76506995f1e3ad85faaf8b012c0ac871aaf8708542ec81c303b55f0607b80d32d9a50eabdfc6d305020b82bdec0f928b55eee086815f02515ee611097b782ca1c6a004c03d116e1c6c00483eaaf6b29e49aa57b38d760b2abd8c2ff025d5ebe22f9552abc31454af08558af5b0a644895497a92e18d2bd5c6570cce0a2abd4c04501fe11d4048802507e95e9e440884eaf4b05dc0818924aecf03fcbb3531384664c4abd1c0af015a19cabd0c10504661b7c170579f8206130abcec47507e95e6e0e481e4af3300c40f1579787b60fd2bcac0f909755e4e3468672a81f05a4a0757918fbe4f4a99dd47126765e3e0c68189272d5e3621f8462af171c2c389878aaf1310ac205578797ea2fa42ca8c00adeb54cc08896f4ab5b0224ad657858cbe1f02bc1c9710f955e062bc857b09b2169abbfc7eb0c4e1e3abbed3d725ea1712bbdc0f528b55de626c859d0ae95dde1e886e6aeeb19e4af757738e4e58f2986c24126195dc682792a909164a62bb7c6ad0be9557e085955eaedb054caba576b8a520522bb4c16b0642051abb3c475018d55de12d81e68247048cabb576588ba5d8e04a80df016d5cf6244973caec3070c0fa575f807a10749b0575d885a0242badc09d2df95c360aa970caeb3233403857578d7612e23bbc0f901a91dbe3bb876f2bb15d5625b83f4852720cc44f834e85130a2432f8292adeb4c0409d555d82ee5bd2471c5492aba238aba9c1790f0a0d7aba8c4032dd60fb2ba7c5ef040d5d362f7842f08155d2e2158408ae9310bc20455c1ab8206eaba3d72b02555d1607a80d4ae8711d425d574181d6116c05b573f812e02dab9ec41708015cee11a8090ae73134c2bd573781ea03641d285a6ae6b055c110969d82760d3444f883eaabf054caaf969cae67025406f80ceae6357640a4572f82165cb29ecc1bb27b20d32b96c1292e5720b442581baae5310dcae1572782f24ce2b92c42d08115c8e22c83ea8647045c0a4431b86460c6c3915721845e4ca2b8fc4d30aed5c764ec89d501215c6e28596d2ae3310dc2ac558d809e5632b8bc01900420242b8ac1cb05e95c4e00b801f012155be9fb956eae23057417e93372b97572c09740138026002c22f881d016d5c3e22f80b6ae1b012c9ed5657886e595a1eec3dd07e95c2e21b851508115c2602783d729115c1e11a863aae0b056cab140a38146029433957038a325be2b80c48d019d407607780e5203959461119650adff21340dd56fd8916033ab7dc08b011e05240a685590ea65762406c03910195be60b6950cadef134429c56f5807e03ec04856f3886e130ab78c845030601944238819016d5bbe20a83d708025bb61f596eb9176231a156c7270f610a9615282ad0ce55ba608695c8adcf141409e56e581fe11bc05280c6aad302e4ab49528adc7043417f812aa84f10bc2f79426adc30134b6fc8092dbb227c1a455138076056402584272a25148e291811f02915b6e08d8c4eadb30e8c2d356d7841e070c0ee56d589a2153439a84f6ada7054caad56d1898212ecb67c68d09055b3605482a501a5526e214949aa627041498956cb85520814b64c02901a55b1e01e841f26c1244e04e80cc920b17744828912ad8b029c9cb56bd8cd65af2b61c05300aa553ab60ce571d863c641818e52ad7f038471b56bd85225a8c14756bb8d823aaab5cc6930e120e643e056b785fa057409556b582a65a76085813a9b1318046c4569bad363d6c20e8f789b675a746d98ed6ad670c0ca9456b18dba) (q (ReplayFast.packedGroup 6 0x23bcc508587047e4fcc4b6896b0e0e50544858c6b320e2d8a635c73f09a6628411f824105d230966128c3b18f61ca439f833f2fd61dac18a85ff190214fc0f598e118d5641eafe962907ca14ec27856298e5258a2c82c4a5095235b266fc4a919bd640e2c992f8b20303b49ed58a3886613e2c2cc6a731c66164c51896cb1ff10c42785859b1c61664c2c58fd826a0d7ac7dcc652c1233bac51c6fd314563e6174836b26e208fc61358f78c2e0faac79c3e509f1615e9d2856aac47091c14541dbac460dd4174873f30ae242ca0a888731da55341cb98f3067e1cacbf58307060a0c5c18a821503b620ccbb641db8386076ab11c37531da0e5c11f962331eb1a9c5f358f3872630f2c78c53331df1d6c9af58ed8e7e1c9cc6458eb8b1a515a429c1c310a607720edc86710b607dca3981dab1d312a448c456d8dfa15b2973c59325cd639e3538ceeb1cb1a2c3f48accb1c71a9c2cc87c4995f1aa465758c985d25f543d898c9319563863ad86b50bed637e043808506bd637613c82810ce532be3538caeb1b74d6c1e958d98d5a17e2c6bc6290eb61ab420285f4b1ab0b541d458d3a7121a9c6cf58d182fa4c36354930c889302fc2248480b19f059c0a558cd8d221efaa84c33f2a11619ec3384e0b1975f54a5258c992ae193c98793e8b18f09043db56198d6a5862afcc68f0dc954f6346839305b6631c37247b7a7ce4fac3db4643aa7a190c32495f90f5d609e3598755304d60163089804b18f0b6c06293c9128263161249670b187221c18258c18d1a548ac34c7e330d162f632b98bcb17f19e43d758bdab32120c21884c0b17706442d058b98d221f02c5bc08505c162d616d93cab167545c4ae4cb18eb632c2c45d88b0be5628617485750af6161c0be98a10f9162c60f988a5282a0c52c57c397312152a621f86c329521252328c95d12ae50444768650a9eb4bbc3fd94f527cd62b61be94a4b15710e425d54b78d3652dac54c2413111629e188876cb14b4fccc30896b0c925042c51c79b047e4f3e21f93ceb1434bc41b5589f8c9e0daac4ec1f3307954f63ca893d282225a44ae953cb13718242f358998e724f5a9cfd39f204961863cc87c512d661844b458978ba618d47d04ef58cee0b04a7e8ef5284162561608f10921b075ca7e890d06152216173823f03ae0da4442830aa7ab0b549ea589385ce1ce4aa6c6a9048255322b4d39f0ad123c6a0888f10acd214639c87970b96184442858918d161fa43df588f86d262369878906b11725a49779608b1131aac21f93b0849f1ac43d0868d049d61062219840943f287c0a052eba5d625aac43c667051d62163908fe3089615f2c41c6872ee554f6a9e87aeaffb5fecbfe8574b103063c226857cb0ff180c4a7587d8d1e0a3a2f5c6a10bd550761bd823f0d0e5072c3dc4472ef161e60f2828889b70de426d54cb85ce532caf758778cee2482c3ac6872fdd61ce0d881b70142065ab65c2252d9561c611282e09fc70bb47f1586faaa20ae2c36d7790cca1382c35d26724e21d9491858678cca619ac34c59d2c2d619e26c859d0af9619635494a4b0c71a14bf75861a8224e94328585f8d524e22c2ed2d90be5616e34d8679294957e6afc8956b0b34e7ca155857914a25acb0f57db896e4ce226dd7db128d0656299853109b6102a0c9c19503264e5a270c59d27a1093e22392fb27be137c270824f0ce5548e0418045007e01f4b689522b0ab091c9e458398216054cc1c5853a8be04f2640cc7b0c063202c28c1b9035d584639f9610b09f1acc2fa5833b06604f2a04c7f102a65022b63c4470901118e4688462996307ac658488b9116258a427d6c7109d57ce38595f2b09b109438d584b8e1615eac24cc7f0c023212c23c74f0be9611638687150f19610e43181f8b0831aac490583f8bfe0802432c05500ae17f20fac1f510ca20f24b3c69912cd37260478204925731d46e481f3125560f634c86090e7617a2c1dc64d08d160e6a8e813ab06f182439d87689f1f00bc0188f8e849f094c1278032b06b1284bc6580db01a1b1aaddc0c52b764f22c19c7f510793f8e17780329fc33f8c22c8fe08df719f40eb86112c02177437d8f6cb06319dc30886c2b05f12843615603ac061b0aa69c877123e0a6c36281eb29a5203e45a880e8fef216c3fb582d8d661d542fb582b8cba19c41485829808600fc144582783d617da228c4510d8d609633d86771b05608e0178196b043048c0cb581fa47a116c7f253318d1a4cc2c0ec75b1961606e07e80c6a79f1a244904ded82365da26f1c69d279d259e30486c484ab09544b383729bb337b46ec86031bc5379e3088de688f330445d981f3170911c623884790ce5580633b9600b033195c332847aaf0b5e141b958178d3e1b12c0ac74f0bed604e02b8407006549163008dea919323244975237a48a43942859236b02318246eb534fa69e313c29c580f88fa12040228444a91740942638597291625a2c06d3b1125d602e16d98098d1e1ba2c03c24105d207cc449c315053621dc44958058e0e247c2ee82650d89600ea3580db01520dcac00c67f0e5a1772bffd7fb0eea15dc2bc84e12ffb113401957fb89be112c2ba57f9888e031434a8482afef1844aa0d5410be557de34d86770be61844afb53ed83e64fb4bfac60311415f664ab864f2fb1500ea019424ac9f) (ReplayFast.packedGroup 6 0xe440c883730e1a37344aa55d7809a575ab70c03b2dc15fae1bb8f6cac470b34b115653888215fc2344f6d8d0653f40eb8f6cac5f1a34372562b87321a4c96b561b8c06376ab0bc2e931622b0a4b2c24112ca2b0aa9ec755309d4c3616d930caa370e4c64754d786ee323a9f9c6af301533ee304860319f54e163f19616a61b4f24333953ca60f021425d4de3893e5e326e6c65d0f81371648f8cb09b5b19dc6c6c6112c52586c6584cfd91fa16fa67bd3eb158532c634e84a50d8531f604e884498d752d4b1797f495870ba47bf4abf8216546a4fbc67b1bc5246634e84a5306115f647783418cba4b5a00ac9f70afa0d0448c82e912d24bbc00a823f2c1225ac1a0857d13ee1cfc3cd8cfd0b961ca4341941112d24bbc1b5896d0f3633dc2b298e71241281e37e9456802b25ac4859415002a15f44fb82e9322631f455f8c86868315f44fb873f0682642450383410e522b0a503c96925de27dc2be8015140e0d0467698f898ab12949c24c37895219ec3634a078afa27dc4b492ef140e00546c689f70afa00541a0896925de63ec11f896d0f3630dc3798ac2940f15f44fb801518f90d062be89f70e7e31ac3cd82e912d633f42e5873f0e5250442629415322a25b43d083410d620b54503844725f66284c60818f031608e4b299330940f25b4174873f12d65054c8a8cfd0f36172c39494110682242c00a857d13ee281c11f8abf987a1ca439f833f2fd60c543b594730bfe07ac29f8c83303a31b2503c79b05d225ac67e85cb0e7e1ca4a08896925de25b455f8683140d2afe3cd82e90b961cfc3949411002a15f44fb8c5b0d02281e00a857d13ee1cfc62a86a731f50d0626280150afa27dc39f8abf089e111cc50823f140e0d046434abf802a15f44fb879b157e321c11f8cb099fb00542be89f712d24bbc63e960919f9363662d960919cd360e34d86c29af3039c9ed4c558f36131437e8c55124132de33d8c5a99631bf46438d8d1b5a30de35393ce957f15f44fb98e9157e0d020edc593260d00562be89f718a600540ed8ac395861cfc4fb857d09a630dc22398a10482326a61bc73f09a6315456189f70afa642461b896c98ab194c62a4ac393ee15f439f8ac3321132662c989e083b715f44fb873f03b631aec7a938883b7076c561c96b12160cfc39f876b0a7e2b0a0edd4cf059a091c2be89f703b633f467398e91a0e1a3c64c40158afa27dc00a8c538e562e724f0c49f2c5500562be89f7002a2ffc2be89f70e7e0ba43cd858d27e662944b584c7282a242c4f04c3799fa326cc858ce6958725ac48594150afa27dc17489e198122fcc5ce873f067e593cbf59473062a305c2ff8cb1182124663c893f2802b27dc61b857d0e7e00546e28d791232278465b896d321610fc6d049198afa27dc39f8dc51232373434782db03b64c3200ac9f7186e15f40ed873f05d21e6c2c6857f27e6360c5618abf12da25ac4b485cb12321c1c48592ef282236342b184cb099a0b6c347836b0472191c12282430516005467381d311865facc7b85de986f533c3e18361184b0c341d449e1a7e6617c2c68cb68afb31acc768379184a1c9c39f857d185e1a142c294d70b2630c2321c5810b0a314a2becc6b0c86111c3d098ed06f23094393873f05d227744f08c370cfe15f448c8c3b09a64bf4c50818f031608e4120939726621ac4610464398d663b41bc8c250e4e1cfc61b9911186915f632184c529ae1ebc2c389570afa4b64987989eb22319fcc8c57a7af4e06eac4fd38902fa627a649c17d036531aec8b98ed06f21c9c0ed873f05d22e542e5867f323231ac2c2945329ae255c2c3859325b24c3c9c4864f06d605f4b8f8cea98d7324c6728ce109a66444648985f18d625b2c88c68f05b64c361238c99851e64441454c9399264c340be92fd1725324ea678c9919260b6c2698447279208e4c5059198b1a1604a6b59178e7e1c9ca5b89190b0a1604c768379322e05f467192fd19e5645e9869916923317cc4b5890b123216dcb14591799c6533c64a47f780761fdcb6b5915809a012c18c5913921631f4b278c3cb223091c358955126ba0ae2c87c1c72ce1642e2e58681321564266579388899f133c00a58598e46048c17a4e6387ea13e2676c17d25f931ae120990b18ab10f4c504c2586f663b24fbc1db0e7e0ba43cd8c6b184a1a6c2f9896d12d625bc383891f10025f7c39b92d70cea1a4c731858d30b227dc62a89fb095215fc36186c70b7e33b42e158598b1a17cc4b492ef274a25b434d823f31160dac640945719c5398e4858e6299db187430d80ed321130960ed93c32fbe4b5c3f48693184a35fc62b98d319c93096635858d27e625a497793a512d6242ca0a896d03b64b5c349867527861fa439f82e9088215fca2b86fd32163094b04985919d964363328482b2171e6c35482411241634e39482e9067e075cb04837718e3630c4524c6b98d6076c39f82e90f36634c2f9896d12d61c1c485873725ae1a4c6388e638b961ca4731990698e331c4c458cf2b1a731ac0ed873f27864b5c3f4869318e6634c4b492ef2c1233d2c84c54727b560ce39597eaafef0564c194c818dfa159463dc79b047e19f449043418be625b4383896b0e7e0ba43cd85cb0e5257dcbfb89192bfa50440788343068212bc1ec948898d762bc0ed873f0e6e4b5c269865d0d26))) (q (ReplayFast.packedGroup 6 0x1d8c9b2877f326e0c8c27e972107420ec41de9a030d86126c29688b512ba52d4cf284491af514b62ff86790d8a1b0c078872d3002176c10b841d0a5a3c7479f8ead1dde0bec0b096e0ae4367b409a871d0e1208a449284f0a6cb67f42e9863529ee0c8a6c5c7a51b1667ec02096c302664e5c384936509d667947ca94471af716042c28d7aa88f19a432c99769b7b16046e54d8b80825b0c09993970e5a306433486590ba66044cfc860109d61534cf28dbd1b961624a2399771b151216117972108761212cf2c5d70baa6792d01c69f0d32331ad00ccff0c023412296c6c30d8a085c29685bd1d4167fe65f97ef1ac167f6aa783a133dd67ee3f69896b3f3306438485ff26ca6042c9bc933116a1c74384872d326e176acfbc2e706f20c12cfac6590e1206a43e059f39db63c4c1338e1ab3e33b6c79582ff1ccd5e1ebc38f9cb3df08a49da59ed8ba667ae04480870c7167a608b8032b3cf625cc08c5d3302167963ba93deb093174cc2459e3834204cc0d580b0b023604430886011bd160462e998111bbd67863608f12b3bf175c13e97d0ad175a2c7ca56bb9d6a5aec74f59dd83ae3222cedc1d71db522261738731047e075ca1088890609676676985d91ead675e38e870933ab10cc27a59d380165f8ace8c603312d673e3c596c588764dd2a43c11b2d8917a639d87290c06521c2f459cd8e22174c384863504521e2cce5c43b0c71672621b84c09deb08ec77a59c788726562ce2cd0b19fe180c68259c38cbe199c37259c18c12304acdfc0e7337b056c0dd53fb886e4feacddc679275166e689f8fbf04ce452acdbc687055966d68c192b30b6a4b1acd9d183257a16f495959b1a42a46cc1338ff8b35f00c40ff840ab31f1344cc742eb89a21cdc17559ad8b7616e495659ab8a9a1e1acd4c637122a256acd3c6310c66024294ed2af20a6122c94e59a5a09a124494b59418e4e6502cd1d2b72546122c82c59a189b2590accfc75709b2664acbec07700f65e442ac875709a2664a67ec58119fa4e943fd94570dea65f2ccec43f2c19645635399149b8b19fc9f086011b8a25b2ccdc6b30eaa2192cccc627308d222e445830aae43010cb905997825600440ee59958fd62a2acc9c05300ae14e29a7c715269d5186a3080ceb3231d7c1768722b31f1cd4175446188c2115c490598d8ea62532cc5c1591089662618881f8a9bf045ca6f575d80ae5d72a91c6710cbe548acc3cbfd0b1a3072cc2c96925de25ac443896d10de1c1c341823f05ce0ddc39881d729fa4fa4cc1c273060a655c18585df0842087ca17429b8d4a0a6acc0c37b047e1f1e35487c6b2ff1a1cc56597d8b065142cbdc1f304821ffab75d6eb0805612e173872f0f6d4df63a3937cac2f1d24b0b536fa6de0e5c32e984b0f7965e60aa93dab0ef172cc3b5977817e120a9d7c5cb0cfe4ebca14480592ae1ed2235c80506d11196235864508c965662e9863aaa9765644ab47c78f8e65dc37b954ab2ef4e2437787c6b2eb1f74a3159738cf21ec2b0fc7452c3d65c62fe85f707be5d2214dcac303e639a414d596f8cf25fba638c2e729f60de43978c70b2db08d41af596b845e078a9bec6a326f965a62c3963cb197028401948ab8e021be44559322afb35f54c6597d90f61659e2fe99450bed65963f184e0a6874d0c104582f8b9662a4497982ea90b1cf41ff86a32909658e8c187d323014cd639e9334b05f1a74c1759618d5a523acaac5cb32a953ce34794f2b1531e6cc5456338e7658cab22c68f2c89657e08284bab2bb48242ec9198b2b70c34b0357f38e725fccb1454858c065212cacd2d9277d60be308982eb2af09dc0748272adbb5b7441f59558d064b4ac85c43f3215220644082c6aa571ce4c4c952b2c51654e2c98be4b2a32e0c9df8bb0aa730decc64464f8f961f243279538b29f0904c20551d8216054ca8e594d90b222726ddc79705d236ec9f4594b8c02303a256c2c5095a1b1aba3c10d02b65d1aca4c7453191651e3589330b28b10bc117863eb2871b4c33945eb809e01342f556ff8692226cb7f59418e7619e43049634b23f110cc8f593f970a0b045b54ddd8c1218046ee566f8e6a1e2a311d66f0c4564f6216840cb2771d443c6593987e65fe2c9bc3e509e164d61c982db279164ce16d987cb263519c10e821f0ed164be3f39462aa0f1f94c88538d8afe4e34a8387c911ea1be4c75592d91fa23ec9d292d931d61be43e4592b8a9a1682c10d7a3304164a6a88976cb24f122c88059258ab613f42d4592388ea13cac90d55120715cee21c973ab23f1a9ca45591d8b22646e3a193d6b22f1f74a2440d7894a19e42df80d70f5d645639c87c4b2271604a5a59118d164e42c84c1d105e963ee0b1821f27b563e6268854d0a6563de37a87aeb1eb08940e682a10405569e41d88632b4d63b604a80ccb1cf05340a387512bb1630e39987b8a95710cc022805101ee4fe2a39d4730c0652aac58c831025562961c897de925b47442f1923a8e071e6449684c70e056286a3e837d03ae630c4ae583bb0761b0ac4fc4c70b2a50aa387d8010e1e52d2c27d359025d33de1bd8cf70f6160c6085880cb04b11044904853841e214a998c7a126615f2611097c8af5b038cbd6563f8b1a58fa2f5c7410bd556e633c9824a9fb1a0ca7e558f80a256e2ab5c43b2b1d37360e5956a92ab) (q (ReplayFast.packedGroup 6 0x172427b852d199e6014bd495251e9560162e484f70a5a6014bd48f4b0736340ac02c5c90a5a19ac32c82db2f525a141454ccf8b9214b466797a98cc219641df83c30dc9333e2e484f70a5a19ac38f8f4b2d0a3b5c667819f06e64ddc59ccd0316723432681d7a91a054dde335865926ed5ea61be837b19b9333e27b85c92d0a3b5c7a5866b0cb23864148826d191e30fc1cd8cceaa4b5a14a928d0c89df174c11a84eea6771984334871f0cb2337452f933b187d5e3e7048f3308b63ceabc3ca3114665e3abaacdfd1d3e099c74d569f941e2834bc75663845208126f4c43b32b12d2e32c866b05162d2c7884de18112021ccac4dbdacc635a25a3cec71e02099c70445c9968e13dc6de8de9173e3784b61838907620e842e499db1ac1172634387950b925824453870729fa2ca465f99e51b8e653c6d34de1973e36f46f484f71bc253f4483930f071258246b456839e163b4c1338e12aceb3bf476182671c09599610c821d1d81546e2e985d72cc937a66de8de9072630fa6f4cdbd071237a4a8d566585ba0b541024de99b7a0e4c6f44ef58cc219646f8c3b10dc937a63ca96c30b92174c63f8a0d190a314433f83a118521a94a7d8241114e2484cf28c790886319a6decb472d8613dc296871d0e120e6c6de936505ba0b6c16f8de9191e283461f8c512d820de40b38f4b27ea249421d84f09bd314b46de83bb05b60e6c5a38dcb1a1a33741bd8f4e9b7b19ac1cd8b470cb20a2c1d08dbd173e372e6e58d6916723bd26e5d2f306fa255c763930f03ae58246b04dbd98fe323c61f8c2918a236ae33f97ee96973c9c76b8f4b05f6099461f4b47ad8613dc29686bb061a1c44330871f0cb2175c2ea80432d4607940f3935d2ce6083412d83371e4e1b9478883b1077a5a1c7a58eb50596058443f889b06920bf405e99e91cc90b2e10e80ed059513de29687090bfe665427b46079ec616ec7af45c78ba6175428e840c89ef302c27b85ff0a5a174c30385c7169637a45a383bb2ce92d2e2e38df10c0614b42e985d705ba0b6c0f1969f07360eb46b3837b1b7267125a3d36502da5b0c330865927ea10dc1dd86e28b8f13dc6f885c72cc9181e59b86031691171e38e87090b8e1816022804109f1171e29d85ff0cb214b433086e709365b0c1868dab0c06181c3028b4716965d54a5a8f1f1e16258440097870b8d36ae24d86690e3a174c6de94b512c220042df85870aea372c2c58daaaccb14b42ff86590cc21b9cb61830d0baa2224022843107ea11d4b3286032d0636f62e999e51b7959962e98de9168e2d2c30386052cca5d562c099e51b9d599678f8e131f023c2c0b280e926c5222638e870909e113de6f8888909ee59942ff86590a5a1984372866b0ba6175c1a883c303ca6714145969f2e430df46dc569f991a180c6425681808a5a0227bc5ff0a5a1c24cca84f6ad031754218975506ad13de4448df10ba6375c6ef873b0e4e17fc32c852d0cc21b9437383390e3a19ac2eb870906a20d4c1e181e5338a0e6c1458d6118fe0de417392f31d8e3c044ae8267110e242c70483070ed65ea4093853b09ed222619c8df10a5a174c15d9665079a0efc16d99c50736222463f837d1e9d2226b408603178222246425681991a359c444c37d111159962ff852d0e126652aa7d78f06e537c629687090bfe37842e98deb0c0666546f853658ba6175c49b954ea48b5a0474d4d7b834a06640584615ad3e3a92296c5d30e12306429686150bfe604454587e71a1749146f046158c2a175c6858d7b1e4e4d94b5c81e71dae0bec1cb8f4aa6cb14b46bd839b1ad24d941d88fa0a6cb14b45a786151af63c9c68596c30e221c7c2eb85d51e960bf417d83771cca3b5c647935d2d0e0cdc05e99e89af7342c30a852d183219ac32c967307360e846bd96c126ca4b5c1dd8d690516598e59c8c8f1deb0ddc7634d7b86ea0e4c1cb8c8f1bc23bd46654d0b9a160e5c2968d0c9a1714b4686865925ad18562968c190cb2174c38483552d0a18d4c088ed70c2a3434b5c8c3f1a163d2c3dd8265079a3c4230acc1906aa60442e986350c2a342e1e18fa08c2b174c1aa863518326044b428ed70a5a1964384861516720edc3dd4b399bc2075c64746158cd619641d9828a8a5b306433586590ba619e4296833906aa5a1431a98110c2a1cbc59c839b1e960de41be8bc11ace314434c873b05160aecb0e4b398a5a0d542e98635078635ea30ad8110ba618d4b4283390cf219ac32c8cff1a0a342c3968699312e60dc1e183cd12a23d2c1459805187d14b6186852d2e4218547938e651672598c5cf4b398bae5a8c0f38f1107265c447a54615983214b4b9096652d861c44335871f0cb2175c2ea870930222a2c59a86152d46079c9ae8393051e0cdc05e83bd0066046c0d84b358ba6680230acc1930221c24b908a8b0a5a0c34b6083c707920e4c7c29849181660443b185d30c02184c30a81d7166a2ce47618ec12f0f05840769362accb174c0218a5d1652599459b57218a5a5c84bc3597781d25b82c9bc2ff2b9d5e1e38885d30c6a1c243c5843b33fa1c74a7b96f9326e4bec2d19786b26f1c742ea87091cc55c862e986350a5a1c743848d8b8efe13d26bdcc190e122a2ccf3452d8a5a33fc60c867907360e84cff452d80825b0c60c8679061a19642e98133272e362c2ff863533fa) (ReplayFast.packedGroup 6 0x3c3c69299a91a3d29ee27b852d194e17a46b183750e221c241ad87890f1610ec3b185d314f629fc69b8639041a35a46dc8f131e563ae47be80ed02c212bc9b14db989ee174c69a86991a5e19fc2ff849b2c5a50a26b4c52d194e17a41d78d638e221c241ad87890f1610ec27b8a811a5e19ac32c85d30f760f4c69d81771a16358c31c4d0b8cc2196437481032bc517a665384f70a5a34bc330866b0cb21c2468587bb1a7617a437286e9338e358e1178d0d8516310cb908cd09a1713dc2e9852d1a6a34bc69c8603312e0ebc27b852d1a72329c33086590d763bd43748a33338e08341178d0d06ea13dc69787290ba634d43018a7b14fe0d6c7898f2b1db63be475c8f8d01da05846858d3b0cfe50a44af87070bb6107cb7081d72745342e27b8d0b1a5d34361ba84f70ba614b469a873b1a5e1ca4301853b1db61d9c4a587fb285234ec685d6b91886075c6684ca78a5a0eb427b8a7d15020d6c38885d70e12329c3c4878b190a08cc31882db05be02440f181732d823342653c4f70e1219643dd8d3b1e9e17a416d8c4306fa33422f4c4f70ba634d469799d11a7114b62f483ad0a59321638885d30e12673c3c4487b8ba6175c11282068a5b2e7c2968c850bd20d6c27b87110bae1c241c483931ac2079c62881d71d860cfc1d88ca71ace21ec3c58a331d7e0c44736816d1e1e0532682c0410bae175405381190065321629685e9190a329e1d88ca69a07025c43e4c858bd20e4c681487b86b6321443d4d0396da54946054ca786b61c4432c87090bfe2b343c4961a8a5b17a41c9852d185232fc2f486610cb20e246538c9d2a4a17fc6f898369467174c2eb8229040d21ee1ad87110cb21c243c48acd1ace377c646961b2a4917a629685e9146621ea665c0e11697331c066487b973e0d6c78c8b4b09ee174c2eb833b19963b9c103820b05664c6498d82291c5e3c0476396c11e9621ec7478a571c12099c04a887c90f7027443d86011815332e1ad8f1909ee175c1888e731996051c045816703ca395a665c35b1e32174c2eb85d5022e395cb3981e51e96023c2f1840b1e6d331e6df8c6b909206ea5a5c05300aa4f8a519c52d09ee198433586590ba62cd4635968716960b34519828a990b0cfc7934b4b8cd61c7c6658c9d06f22d2c6534c6b8cd61c7c59c839d16975e1c1b94b399a0635a4a6b8d0c920b0d6c4824b3586b619642e985d70e125ae43dd87e903ce1f9c31a961b120b0eec5a545e98ba617a46f5852d198e241459a85d3190a375c2eb81e71b72341259ac5d309ee19843358659059a0a2c1478a33a63661ba482c5d3073a372c5e045e98a5a174c66386590e125ae43dd839d0fd21f9c5e0961b167114b62e985d709ee0a5410585e91df214b40f983890ba62cdc27b829514662232296c5e91a16174c2eb84f7052a082c2968ef88bd3342c2e985d709ee0a541058de51dee1a940f983bb077a0ec474e933b1ac235a459a872d03a624146b187eb1ace31ac2dc85e8a6773b9c770866b0e3e0dcc99d96a11c0209a4b4f56a19dce0d6c77185d72d42079c61f82651d7d4cee38f866b06e60d6c771865904b65aac147933b2d43067cb504ef79a16174c59d8b371dee2f029f1ce7306223b9a77bc3b1111937962e985d709ee0a5410596b90fd21f9cb0d86351dee07cc1dd8c85312a37926f7c29507512ce62e98b391bad372e1bc8d049a1713dc14a836107512ce664295251a092cd675f866b0cb23b9c1458b3886b70edc1ad452d978207cc653435b8a5a3e841d584f72caa14b4330866b0cb2174c59a835b07661b946f28d3703e65a1475f828b27c533263a486a5300d0d6e1d98b350e1219641d587bb0a5a198433585d70dca586c6f78cc906b60e740f28d091ac60a2c1bc93e31d8d2cd6384865907561eec33585d70d7660441ad81e5166a653cc1b839d1a160a2c6e598489a171c2432c87bb1a160b34cca594fb0222cd42eb835b03ca1c2432c83ab0f76342c1d9994eb32b340c7a7594f8cd619641459849329e0df47804def9a1637baca7c2c1309160de2e98cc71992180465f57d7afae3aa2b0dd8110ba63054b0d8de49f13106c20c8f88afaf3a742f18eb4acd359a47d056558ba6175cb2a56699df2178c7b54a3395022cec0f98a329a17174c68556479f423d742ec8edaaa9f491475a53e39bb66774684488d8cd61c7caa7452da7c614b43c087850ba613dc2eb8235040e198433586590e120d741d983ab076a223415c87bb2cd203e421c95e328e94f8e29687810cd619641d983ab2ce60a2cb23852d2ce60ed41ae87810f0a174c27b85d7046a081cbeb96691df23b6c21c81f328ea32fc51893e2afaf13dc697852d0f0219ac32c83b3075659cc668828b1db6075c62156478ba6375c68299db19094f8e64e8a3303ae591c9f18c288a5b174c27b82350c7602341af44f78a5a13dc38497d6b00b21c413b5525a9fa6234b0453779f2a196496b8f790e3a1c242dd85b71d6a3e240d399f509f2185621986149e7f10ec11999589b7b175cbe84ccf9c1611747aa46158cd219642ea848107e9172674f82651d4913de2e484f7046a14b433086590ba60d5431d99c72d0a10ec6de93770736333c6818f3b1e7e185437483cb0b7a3a9230acdbd079e18526dec6610cb20efc1e186e8999f172468696850a5a4ddc1cd8dbc89ef))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc21a85d30c7251d4106822f1c0a37fc01d97b11be237dc745c4eb1c2138c62ea843507ea383c334866b0e3e175ca57819b33ea06a40d2996b1c61395e2ea843507ea19a4335871f0bae35bc46e94af033667d40d481a52a4e38c61b98f3b1cba33547674da1852a67bc6d08eed05320ee47834da1852a67bc21a8f191ade368401b8e010532380a6b7c5d31add36866d0829533de20bc0248ee1076a3b8c10e8df11dde13ac72797b12ce63afa6d0c82f00920a646d086df1c620ed477e4e31905e175421a83f50cd6175c1098df11e1213ac72897b1326a65ac7604df188325eda6d0c4350e22174c38486390c6a51d49ba822f1dfa3b04bd88e5109d60ef43c54d738baa3aac2188f1907ea37f422795529adf1b7c9ba4d6d864a59526b5c41b00921c74384853b2f7213d475096851d36086cbe28e6b0f27045cbb446158c2a3abc30a8793199d353e7c085051cf91e4e064849b0f262372677c0c911b91e4e334866b0e3e066ccfa81a9034a0dcc7a18e5f194e52bc2eb81e719aa3b4a30ac66907ee032424d8ccf0cd61c7c2eb86150f2623740cd99f5035206941b98e8f1c92329ca5781e71d1633561818cd519de0dec6184ca78e3a175438499d507e9237633486590baa12041fa807b33ae1ee60998ca68f273a243c9849b0cd219642ea848107ea10cc2db8eac8f27011432c870903461f045f3849b0bae175475c87930eea16045ef47938ba601ec03c80550f262b64beb877f0c751856334849b008a1c7432c85d70baa05f404e857b0c2a16142c08d6b15a2112401981091c625bf230ac5b70e3a19a40be857b093619642eb87090f7236746d096b90f82317c67581e703ae3a6c76881a90c291ee62db85ad0e3a19a40be849b082e039402286590ba6175c2ea87090afe237425986bb1ada120422494af0f7236946d48ae318ca1804019813309ea35bc0d48d4f19de079c72b82e70e625faa6b7c5d31d723a9c75a47b9813a19642eb87090f721f04cfa81e703563ab47588e9b1c9610ccb7e810d104620bcbd8976d02523a8473581510f0637c26b6c5d30baa0fd46b78d6d1ae610d430093769a9f19ac38f81a933ea0dcc6a74f578a32168246ec8dd1eab36fcbad4f538ba64d7a7a7cfa133c23df240fc81f11b93cce3dc83c90f813c662ea84312f391ff61ad87110e3a174c9af853914b61ff2774cf7509163d9273bcf7d1f3a16c47c64b2396463ba428085031ced3ba67b0850b1cf53b2e0b4950c9cdb014c08d8e6c9d4f1dfc31a4e918e3a1c2427a47939d563ab402980571b7a39ac3c98ea89ce712342488f5e9cb3555c05a4e31ac82060a705c42d0b8d333e66788889b7b1c4438e8d7b80a6015c29a4ccf9d96174cb368f53199e01547748d7b1eb6178c4dd4d7b999e01e403d85d30c761dfc7ae4ccf9ce63d5c6bd8e59008219643848f190266152c9cb94471c623a9c0d281a7194e382cb438f330f825e546de8ccf1ceb190c62d4e319af639640208133272e024c7398ecb0a3239d478c8f5709fa05547a78e910222211409e883927ee38c470580e70afe02da718ce731d96146473a815509fa3c646bd8e59008204cc9cb8f4f1d22044409e883d104a511c2a5966d1ea6027c718975b2b863d527a7cf571af6396432c87090342067c79987c11c165a1c6de8b6b0b022d82739cd7b1cb201047a799e527be06840cf8f331c1639ccb4389829e9f16847654f199af6396402099e49e270144a724f0582aa0444ae04c6b906e31aa77bc6e12b5d3bd60b997189dcf045c9cb4ecb9eb23d5c6bd8e590cb21c247658ee70f813b2e33486591dee120c7058f591eae3bd4748855f0e3a15d46bd8e590bae3c140f38ecb0b5e3a9c0d38f3304da190c63b4f059af639647ab8ef71eb25a1c773c1a71dcd3bde7ac8f571af639640d28ee69deb35ec72c8f571eb20664773c5af1d4d34160288d049ce7096c6dec26d04d23b2c6de8f049cdb175c2ea803f319538be11282a9276937c628c85589bd7099c6f2c09701d202d24efc03904ce02d4ab789df001a55c44034dd7909620b4bd84dcb812a02d26e2c2ab290136e622e80ba9af7049c38e8d698e1213e2695c10d1a55358e18696b49a7708d43c299c69a73037cc764d37809a08544034d258332045c6924d359b7e63b236ec2330dba18e2695c15b0255349602980b09a3f058468cc0ed2f4e0b1a519c32f1465343607080ed1c51329e0208d7a94fb198432c951b14fa67bc3724b358082678a53eca7d0cb22b349ea8a7f8452671a53ec7110e121fac53e8789074228ca53ec3552ca929ee3888709339a1e22482c6030c0230522f4d417063114b619f8c4c89ef164c6e2435b89ee174c2968d3514fa2a04697835b0bd234ec53d87eb1a6e180453f83b1120a074c387858133ca34aa53fc4f70a5a0d6c2f48d3b07620eecb398a7e94f713dc29685e91a760d6c2e98d3914f65ac4b3983b114ff13dc697866b0cb2343253dc4f70ba614b469a873b1a5e180c2f48d3b0e5a0d6c1d883bd120a3ad40e998010e1e1c1c4a885b90ecd17a61ad83b116690d6e27b852d1a5e0d6c3888709194e17a43c485ff1ac629ecb5c838b18863344a928d0e94f714b465385e906b61c44384878909ee2a0433086591a7629ec3748a7f1a3212dc1ac95e294ff13dc388870906b61e242ff85d31a6a) (ReplayFast.packedGroup 6 0x17542eb8045013e00cc084880d1c951ff638e8709009e012c7548e6b0852171c27a46239d6a014402286610cd219642e985d70baa1ff475584252d0a3a8411089f31c965a8c653803902ba3a7cb5d86e7090203c4079809f006604245228ead0c461d8c4068b2d120a2c7a311c4331d563a7c07896bb1d6a109402285d311ca15342ab92cf01223aa4111804f2fae188a522cea11d6a1c44384853b0eca1e3447249f3ad0a3a8475a87fd0e22175c38484eb1a0a3ab43c6876511ca549ccef81b291cb198432c96bb0dce30523fed6850bae55dc75082210ba64d7c754841b009e175421883f5089e3c646fe871709d6392cb51815d1d3e1ee60748a8e8e2f175421883f5089e3c646fe8eaf0e3a1c2475684f5084e05943b28d051d124bf404b80b9102e23942a485ab09fa1684758412d81a204b475c44b389d6392c2ea83f5089e37f402284b31062206442c80bb017203a40068e9f0efa52ac75044b39c960144bb68e6b290e06ba224c23526990d6e78c84311ade0b246fe8e9f01d217541fa844f09d634ec7258ea102ba02ec40b882f025e59cc7c242c98bae096ccb59754825b333c096835b02060b2421984b309810b261ad8d3b09d610cc6b78f1902060114388871d0cd619642e982c92ea618ecbf08079041a0a3438b935f33ca112429c85a5074a0362224d48711b90b2669d84eb086635bc78c8103268e05dc164866b0cb2174c3b1854d259e112431c8a7b041a08bc14687172e6e1ee4b7c88dc8f733a1477c8f2b0cd6196414687b91ed667cccf8850b18651ee618881571cc238547868ed505fe042caee997688931964af1805300a20154b618e211c56389c1888a66825b333c1648449025a1ee4ac78e408f73175421a83f50e3a1c2427a819925fa040c38885d30f1618ec53f80790f72174c9af816f0e2203641d283a10b4a537c9bd8b230ffa39fc68d8f2306223bca096c435025911262248e4113e639da096c6690e3a19642ea8709025a0fd24f9c0f501b2516c9ef89df874a1692096c12d09e91126667843102061304218871d0e1213d40b780450cc2196437284491c811c5e70f8df51c5638a4712815d2f620bfc074951113bd12ce330865907721b92224c05127e90d6e32c84eb194e19a424095511c810b2672080f528b603641d2835b27be16942c98f9c825b069424040d1999e03442598ccf01920b24096871d0e1213d42e9935f1ce63ba402286690cb2175421983f50902066c22446159ef2122c7b444498e3a1c7c334857b1eae049432c84810bae175422481a90066175c03c81e5076a1c5a164cccf0c2a1c7438484f513e610c408184c10baa0fd478c849b0592040c26086610cd619642eb83bd075e0ed41dc962f051e65ac38bd6c1131d0b2635d871d0e1213d40bb85d507ea113c2e9935f0192011438886610cd61c7c38b85d7012250d410693f5033a64d40f383bd076a58bc53e96c1059237e46fb8e051c0228ce08583112b9d0b2606f9763102e206c41788831466396c7288da1059128cebb6812f02ba39ba4f9c431020613040bb8f19008a014ca0788dd2e064f940ce830d07460d449fa835b0b263c347308f232e223d1a46ec3af036918566678f19019201146928ccf09d6174c9af8f190c2a2c8c334871d0aea1c4429a80c90bae1ee40d3807915d62bbcb4381e5148a162c4f981d71da9185627585d326be1c7438885350cd206642bd85a08967174c9af8ea9091612447558eb10baa10c41fa844f1e3237f4bb18817105e1c7438484b31c9613d40d7976d2e0639aa259c8e51e3237f406f8037086201142eb84eb1d5a10642598e6b0a0a5f140ac820d0a9207943b18e9b32b2086c75a44b3826604d44318dfd01be00dc06485d700a6678c058968727ca079c6b5830d1d363ad46b78a331d3e3a7410b82992ec1034666785d301a212cc9af8ea88967333c2ea84b308623c641fa844f1ea6554c70644b3999e174c9af8ccf0966032433485d5086a0fd4335871f0bae04b4a5788dd1cb665ac0cd81a933ea3b3479b837319a912ce064812d0c2a19ac38f85d31ea63da46778ca7089e066c06281a933ea3a4c79b8373103e12cc6d48bc106f6318a40fcda518c20dec6a544b3884a0394300881f096518562e9935f1ebd0346667861501a235ca096c1a511b9034609680d1077a3df2068c5d508620fd4227955308623c6402480451c32106c7458e0301c6087c0688e8f281e3b840cc8df69dc305a408d8147061a06741a88e092e223812747cf191bf206646fb8e5782a660c2068c0e308623c640228dfb01a237e4a998823105e20ec72b40d19bf6027410f80e30836040c02480c900a6503c0b480b10212045c6fb880d02ba381499c822d1c0237fc14c81c301a2571c413c867104d3a2e78c8e3187a2386a096c435025a037c0718e311e3235bc701412d8baa10d41fa844f0e3a19ac32c85d70e1204b440b88232ec638c478c8d6f1c063a2c068809d1bf606640ce84f5051e382469d996b2d824c746ff4e8b852a0a64cf78e009caf5db40888df72dce3a2a096c82f01921c7433586590bae1c2472b8e8f0016025404e8e311e3237ec0cc819d09ea37dc1478d3b025a65acb604e8f8192395c6d085d5086a0fd4227804901a2209c410888327ee02dc7188f191c063a3c36d86bb059229f41088e009d1f)) (q (ReplayFast.packedGroup 6 0x113c06880e114a25d8c40b882f09825db43708e8494a359f470c8e0d1bf2106caaf8e57061a085443d8e008967196466780b109d6329c3348125090204142198e6702e31b842604125999e02c427580d11e322c8c0b881a3199e3c6405880d1024a12cc2dd85b51c763a5c7c897052cda20ac7aa8606896703446678f19024a0b240ad81710346175ca9380b108663dc47678e371d2a16bc0248f751efa59b425986071ef2086c2e3c41b13e50496068815b02e2068c07e8ccf1e3202c421984eb008a1c7438f8051013e38bc9cb8109024a05b42e380910ffa181c106823318c6203420b841b1ef105c607e85d72a4e333c78c80b108660114596817129564fe402b8055008e014c06882c902b6174c3038cef1d9e3cec73c8303157e29441ff8a4299df03442dd84171da639f4778820f1cad05c60688b2d02b6333c05884eb0bae549c0b896c1025e20c46318cef0b7616d47698f1f1f220864b368f63009e346e20b936099df0344596815b0bae549c66780b109d65b040978833113e318c41881711e3210cc7b88f1b1d9e16bc10c83491eea3df4186966d096621ec3fe8f5f1ef2335620d936098c7333c78c80d111ca0b22596cccf016213ac78c80d11647397c2dd8e5c95d7175cb4895271b6529feb428ec094fb5ab4166954493e70434406490d896e67b2441c21f042e087476b96851e4d1b7611a8924863f174c2eb8227063e081a311c22104363c6cb428ece89df014c77342cb8e622432058c0d1199e02c478c8f6e816302c42ea8ccf086a0fd406886690cb212046b782cb1e1216e478542cb8c4603440588ccf086a19642ea83f50cd212046b78c610e3a59cc38484f50266113c09a80450bae29f44f98053028e00cc04980b7102e206c44d888309de1b741869673059629fc57586db04ce3b6a277c4350ba651d4b4084ee95d75ecc53fc30d0ba618d43b181b9069a59e2165c5d31da2099c5758f1d05960d3435d87630c6927ce6678045016210d42ea83f50e3a1c2427a81352ce61964334848114fa188c0688d6f18c2113c2e9967714fe4b3c4f98ed104ce5ed405d4aeb8ba64c7c7c64a7d9ade174c1069665042e084431c8ec32fb63afa4f9c9f304ce16e476949f3acfa2a3c20c8a7c8c472c8c06840b181a2333c4f98f190c4602c407680e71bea380c1adc2ab289d02c6667804513e63c6438e8709086213d409a813306b6051c18685d50bae014c019809307ea113c06885d3016201ac0b186dd1c225a14192935f016e3b44777952d102e070cc2140b193e61c7438484f506b6188c0584a7d8b723d8a058c133026a051c0298ccf02663c64022830d06420cbc53e80b10742513a53ecd051c7a38e46fa8e2b2d2a109c01b87652621188e66789f308621c7438484f5026617542eb804506b6014c1fa844f026a3c6406885d301922cd4058968727ca079c53e862326be2baa311c62301c201245919763102e1c6c6f686dc94fb0cbc6d9435b999e27cc218871d0e1213d42ea83f51e32011433585d714fa03241ad81e712b2678caa4435b81a2174c66784312cee4b3c5758a7f2cfa3c645918ccf1e32188c06880e10baa10c41fa844f012a5d8c40b88130e3636fc1ad8295019929f64f9871d0e1213d4099813501a2333c78c84310ba659dc9678aeb164629f406880e7006e174c66784312cee4b3cb3e85d507ea113c78c80450bae014407c80330122024c1068b2c98c303b40738e02965b29fc40393f7016e2c8e70885b91c252bae7c48f61084e3da253fc16302aa39ea53ece390b7238ea4f9cf6f01a11ff6027804d1dd51ee66a78f628f031ca4a3947178bae079236ec16302c23c72311c03b006e37fa1adc20d276a36ca164c0ef2d7d05c601c803b1c99029e04f80a7036904b62c08c3481a304b41de80d082631b6c26040d1825a0344667871d0e12388c0b88435026212cc31182c906b613d2311c78109dd12ce2e986dc8593333c09680d11c4604c40b884350e3a1c241648d8b32b10b267508e9f043a3aac0788e4b02ba00e42ea843507ea014402286690cb2175c114822f1d3a3a6c7c2804d05923ab4240809f00660424095883110664d84bf4933f0622171c73542c98a763a42098c5d502e210d41fa8051008a19a432c85d709d63ab41648eab0902108c079809f0066042408b81311cd62494b398159041a08d411482331d363a8474e8e9f00760c4407895d6859317540b884eb1d5a10d41fa844f0ba63c6436d935f263e35bc6fe86391d523a8474f82c9041a013c20c81650f7105c63fe81710dc210c407c84c082e310c478c86231d361c74384975502e212cc27a41719e3237f474f80e90c465d5475a85d326be175421883f5089e03e474d821b008a13ac68287171d123a8404b8171016e4ce440b8e9d2fae218c0e181f7052a513a3fec7fd09d63ab475585b71d5d1ff675a8eab084a392c3fe8dfd01d627cc53e815d02be3a84a558eac94fb188c74d8e2f1d3a013475a821b0076201c4168a452ac63a22522c0f71b8927ce75587fd1bfa03ac7258eb5084a188c74d821b00a20114330866b0cb25aec3739755051a28040d794871cae39aa3fece4b1d561ff40a8815d02a6057c7508e6b1d5a10cc3c18eaf0b5a156428c8eb08ffb3aac3fe80f11d3e239615596ac8ffb3ad43118e9b04363aac21287fd00a2) (q (ReplayFast.packedGroup 6 0x3ec422d89e91552099c2ec90db0da64422368c04d21a6294407982b52ca243344df8fb12b6610ac36c86d12f2e436c88490f504ce17644fd42b58092404cad982b521fe03e49a842b594a226fc7d8804d21a656ccb2885f1219a442402e8b1f1566176415a979721e929464df8fb101e6013486995b30d2a1a3c2f8910914a210ac15a90ff00ba2aca528c0f30d1e1a5402490132b665e5c87a8a5121fe03e425e4a51ab66013486980f30d1e17c48848695137e3ec402e845b156526fe14180492d5a404a2f8c229085e17bc31c42b5885610a487f845b21e90abe87a81cd88525e5a079c0492026013486995b31d0239fc52880f701f243fc07982af056a19cca1391090dce01744df40f38092404c52880f921fe03cc7d880f721b6021c02690d32b6629fc10182092c0e07342f885ef219a0a3488486e704ce01745004a7f8092404c52880870112013486995b31d0229fccd78205269202ac06d4a7f809252cc8094a518092404c02690d32b663a041418a5080bb017436090da94a3034c0158029015202ac9a48dc908150a0e0249013009a0acc869405d809a434c02490131cfe3a04ad98a510d760134869804920260aa411280f705c2017487483cd221501761428fb10092404c12d800500b20174ab3804d21a656cc0038e811cfe294412d8283050243bc86682fb03b1294615496cb0be25f02513c03700925a223bec77d126f5564b71490d8d821094a33488989ca13b4391487b85fe425a38fc71f24fe122c93b471f89221234939417181a202c41f2871d0e1205c438f8e6b034a13e23fbc6590e123cca38fc17101a20d6c0d2871f1d560394444471f81a205c41ad81a50bae2434a938e9b033e3a24088871f0cd606ac1b98ea50cb21c243e0805901620f942e987fd2a9e289c711809d10c63aa41eb89371d7221ec74e97d703862f041bc87f6926f174c2eb8dd5126e5f5a43dc87b079a4d92513c5d72a4e02c41f281a50ffa553c38f819f0cd606ac1b98ea50cb21c243e085d31c5e218cbeb8bc119f20de46ea490d82e20d6c06881a51d3e038c444ce23026607d21adc71d01620f946b441f5807e175c2ea8f1282e302c41f2871d0e1213c40fa80eb02e23df407580d11d5603a41e88f0682e3037405883e50cd205c2164c0b107ca22220fac1f51c1e03c470180d11c6237f20fac0d11bfa02c41f286690e3a196438484832cae13c20b8c4372da103460b880e701a203846fa835b2d3105c606880dd03ea0b2404f817083eb175c06885d3126e03840fa890d10c638cc05880d10ffa38f42eb95271c4a176471385e3144e0f347204a279c7238f438885d30e121e3471587651ba5243607081f510c638cc05880d10ffa38f42eb95271c4a176401f80dd0ba610dc5138e21121a389c2f18b1927f24d9471583111a59289e21b80b101c207d44318e3307ae03443fe8e3d0bae549c71285d9007e01a406e805302da4fe40488e2b044a389c2f1885b11820fb242dc1c300d2019c433885b11be07e4b6b833f0c41243602a887b27f24d92431c5d30baa5e223fec4391add171e1eb840083eb027c06880dd02e30aac069412583ea04ea068cc611a1a014401f809f272e032605883e50e3a1c2409984f88163333c06881250162318478c817081630344064815b016206ea259c21f0442086c53f8efc863f174c25940b19096333c05880c901a220b4b8284eb194e113c18f976d0b8e3c643fe8e6d1cf216ec73e47fd81a23a542dd8e968b8f02c40688e131bf637e42d797031c2912ce36d8ea6863f4fdc41699d3016d05c609280d101de03b478340c9999e174c9af8ccf016213ac0688e5b1646333c05884eb0192399466780b109d6329c48684330262399a064cccf016213ac78c8df701a2049472880ed194e113c0b88e53063e032472780f91c3e5d8c14c8d35102505c60928ccf016213ac728821f1e3237dc01b80d101da329c22781612b1a205cbb1973f1c3e5ef472440c98836049466780b109d6394410f8f191bee034402780ed194e113c0dc804502f2032470f805127f608b47268267151e06bc0aa94871c8d032666780b109d610cc0bc80452672393c2f18df7024a3944653844f0cc219ac2e980c92ec60a6415c8817144e218c04895c7045a070c7264125824a333c05884eb194e113c06884b302e2384c07387fd1ec6171c6778e968ffb3d4c66745c781a2333c058812502e2384c07384330cb213ac6538669090235bc7ca84b302b600e4227841b0b8e38ecbb1881727ee20bcac68d372eda08847788e7d1ada3c7a2e3cccf016210cc32c84eb194e19a409284811ade05c47ca8e130966034402280511c5e521c77894371cf905c666780b10cb213ac6538669024a120452897bd199e02c4219865909d6329c3348125090235bc5288e2f2d4636cc2e9935f0ffa12cc082817101a2056c66780b1086619642758ca70cd204942408d6f1f42386c74c8f6b01ce171a528cabf14a22cb2692c0e719df5c14631d5112e7d2cb666780b109d60494c2880d0957f03442d78659199e02c42758ca70cd204942408105086605c47ce4a518966333c05884330cb213ac6538669024a12046b7810501a20114b36970314a237d471e8e331c42106cade8221042a38acb938e2694a312cc66780b1086619642758ca70cd204942408d6f020a) (ReplayFast.packedGroup 6 0x1aa44ab8af525b21d0c2c887c494ff1e9403187eb00e61a345318a17283a0e6c5414a7380c6617c9c486a7143129ae3f5807294d31a3434789e694cb509458b49fb85ca34da43cc879317d26fe2ff8d828fcb25b448f8d828e1f1d14a9c45f18d361b12031c3a100c5143e3978a4880c7018c03f807d0082011404080830a1e5b5453785f11ad22bb458287e5154e11040318d4f0afe522c34d86a1163a2aa458b45f18a1e2c946a787450a1e1c3c4fc8cef0be22a241ba8a490e5e6322387c50f137e25a46a7870f0d4e2b4a387cd4f0e8a011403180412daa1f0c03f807d0102020c38787c4937f1fec9798a48927b012c72b470f937e2bb2368c74f0c4e1e1a287c6d100c6353c02080452daa1cd43878a690e86164427984f90a7613142698a6b0a1e29ccc8e8969274a515c53187e514ee1cb4972450f9a9e29a42c8874300c61ac449e999914e24f844b588e10a1e0ffc532493d803a020c204470f9a9e1d1403187350f2e1c3c4b4893d325e273249ec5cb0082011439694b50b0213e426284d3127a0b94523470f9a9e011403180412daa27ec53f86b51a9e1d14031804500825b5400e80830f8a4f5c3538d6d15961c3c59e8acfa5e6294a565d92f00c52aa631398e493d31cb4a2946d19a9e1b443a280630e6a011402096d512ae4b6453f89e915521a6c3e28c4903b52aa66a7895725b22bd49ca8ada94ff353c4fd8d4f0e8a1f149f086a715ad27a60228083003a018c02096d50d621c3e20499988da3018c02280412daa255c96c8d4f14d24e5453244cd93fe50944fe43a7807e011422396ce85ab1d146dd4283a5e61ec41bd8a3883b71f0c1d386d080c7353c16a89e915ba1ce403182830bfe076c1f3c60515390a0e16a806313d22b746a7873900fe01f4040808307ce0a0c1008aad0c06076c9f043e785aa018c56e8d4f14c600541ce8a8280c733f403142af867e0b94182406393d22b74031861105aa353c03e808309760abc26683e71ece35ca266c6030bfe353c03f804301020abc1f38a09165e2b840eb8201093e0d7c53f919c87cf184430185ff1a9e53244af895d12ae1c1c44392d90c0a35b456b837d25d208045328aa905ca4cb2157ca4114b2181443c94c880c7018c6a78add0e7227a416a82af03b6181456789ed1ad22b842c28d6f0e1d0abe6a787c300fa02040418f670c7e130c1f382af0fd90f9e01f804520124a3c22d92b8847b075c38741db8e520104022896b121634ea031c44113d21a0456e85cb1a9e1e5c14a80350b1a15fc6a58da10a7614fc2a2854715961a9c24f991512da25a44b788d111b224849d2880126125e3424a8497013263ac2b581db01ce0f9c0278913099a208c41087f30e364fdc11e8062959701040228ae115961cdc6cd4da19a9e2b742c68d4b0afe362c67e8ae09b174b9c97a99149ae70abc59e4d6d95b63d9c4f64d4b93d2353c3408add0e721ca4c8c4add85aa2ae46a5849f15b9352e6a782d513d233f45a18ab91a96164c56e4d4b8b0a52d44b088011a9535ae37c93d6963f12a4b164acd8b1a62624f4cb2105aa2a9c4f48cfd164927a6a64895725b2353c56986058b26645216acd4f0f8601f401f8045010633f456687ed05aa1ac47b3868d161618142ff86e713d22c9458f8b03088e5b424f4c5ff1ece353c3018d6d156627a456b89fd0b261a9cbb9837b073a2f024f4cf670bfe180c6b68ab30d1a0b5435886e70936174c6b58d4f13d235cc56789f50d4e5dcc1be8a469ae7353c4f487291a9e1ce42c092e5275a52b42df870113da1d94c508a409adb353c597820114ee00541ce8a94959b35b42ff8acd157d34b62c986a72c792b363468acc963f353c56993ad0cf234b2585ccfd16862c8433f807d007e01140418add275a2c7c5854d6d9a9e33f40408083157e1ac47b3860516422d0c56e867f275a2c2c6b599591f41181667e80451ada2acc39387390082181469dcd3b0ecd1816393894b12921fec96c87af0b021814a918709266227a4c8a8ace9adf075c5204d6d964a28245708593322a25b438394fd14b12afe041807d007e011455f4cfd80fe010402280830e6e33f2589c581162533f627995ff09f1181603f8041008a020c30284d119f935aea9193309ad3134c02080450e6e13e26a7c3a500fe01f404080832e39352e02080450b7e34ee29d84f28fcb01f401f80450106512423e87e5098134de2e594129a6b09a48ca4d2d95663d9c58e4d0d808201146244cfd8ab213ca677c3870be1333e33c87b4994f12a467e4c61a26e0c0c8a64b2d8e4213e2591c7050e2613e258fc4472da211f257fc7572a852b9613689dc957f130423e4ab38cfe1a1c4fc4aa994ca2b7419f8a4094ff29dc52c833f168529469ba87889403025406f8e5931d921ae2e593b110d650824fdc5930b222b2a4f4c58d0b262b3a4dfd3ff0b362b4a368cae90b362b3a1d3c6d10b2e0e9a368caff0b322b2a1d3c59515c90a0e1418091074e5c742c989a68be30b34c1442af8732091c34996aa85070e9cb8e82831356166c4d4428380ae014c2c3875f0a721364079c9a90b3226ba02ec04d009256cc869901301e60a0c4df8fb114a20abc34696510be2433488482b521b6099c50089fb00ba176487f847321e90ad607b9870855f56cc15786d121fe01348698a5101e60ad4b2890cd137e)))) (q (q (ReplayFast.packedGroup 6 0x25408591ef07b21fbc1dc882b2fc6453214fd975053d19569008fdd04da4662287c677305d0a6e120829a8a0f1cc4a7744578e7a1c0a1cacb2115265494501429f872e007459494630fce2d2439487e91682184433b806314621a7c04080830c7e010452e8457141a0e5415d83cd0d8a24cc45a85dd053e48bc181908e88af018c03e80430102096c16081d705c2465a1e4c1f326f90f0e38f903d2082122481d43bf8d0621aa17cc5cb1649007600e962b003a0f0c17c8a030fce143c9e142f985f20efc22b8655003a0f0c28382c103ae30543f383c88cab294c16089dc88af0efc00e83c300fa018c04082e1007e010c32a8a5513ba1f9c8cc8fdd04da115a32ac07d077e018c04082e10786007402080430caa280c3f39199210e0bfc18191f90756480232ac2f9077e00741e1850700fa018c04082e10086075c8cc87e71389143e1cb801c8a0f01f4031808105c2010c58e89f91642292416087e723321b5c22bc39724010f0e00e83c30716115c349850688af115c00e83c3071602041df80830ec618fc39c82f90d52018c03e82e10a1e19544d946d7808200fc13683031f59195601f80430e5219dc30891972c3a3f6c8ff82fb15c9143e1df89bc88af0efc4de801d05760e5417c82c113010f0e04083bf010600743b1863f0e720be402080430a1e115c15d82c1072a27e44f289dd0e5218441e1954105f60bf483c4395872a60a2287c739003a0efc17c8a9114a60f0c1bb962b13fd115e00e962b08ae57dc4fc4457abee2a24c458a48881b117490143c58fd64da21dfc01d077e103401f87e9078a115c13383971fd9115e20683bf0fd20f261e28043072e46aa1e2c03f008650fa1dfc3bf06ea624400ec01d13990efe00e98af077e2c921e1c2e72a990efe00e98af14b225fc17c840d04761aa43cb8041007e00d4021868303ae5084435886d116a4ba4a7e842108ae0f0c8cc907b1f9a0efc1e291a1227e05741108d78878700744bf803f006a010c3f583c307920f1c5a19191226a3f0c30c83471af1115e21e803f008601148d591931f8a1b8436b845508fe2b02229c3912c711036206801d315e00fc02189411411103600e840d14121a3c2298a6b1685114e00e803f0086114c49d8a9488a71ce41ba82f9003a55341738a58881b0e64345837505f21aa44ee87e90716279412082e7128e553445387390e8221dc501940313f90be603182f914520074516989100c600741cb8a2c85f3018c508801d145a288c17c81d708a50be63e386bb003a018c516807d008200fc0218045010610341ba97df142e0be47d5907508b6130c83b42f980c60dd4bef8a171ad2288451187310b96010402282fd05f2580451596d50e062872206c063003a10345164453ac56276a206c063007e010c02283972fbe3f148d18a1708be469a14fc2fb10f5076e1bc83e6803b007435d87a50f8601f4041829f089e130c0ed87ed07d3161425492b283b70a7c020804509e614ec00e87352daa13e426981db07d2646c6538ae887d325bc40095e8853f0104022829f07d21cd4b6a84f91542134c551963f0e5e28f21f4c29f00820114279853b003a2ae439c8aa71b5a2a7214fc01d0d762afa00ec01d13790a0e1be86850b96075c14192e9053e51f44af886f0e1e248214fc45308be601432a428386fa1a14483890f116a4ec4438895d04ee115ca3e401d8a1e103400e806305060a7c1f48a21275628621f4c041007e06441c481b4853f10344c0840d0a1e0a0c4d9823b0d52007434287970b960fa41be897525ba25a49df829e92eb10fc52043e984761aa400e879728524ebc4af843f0e0e0fa422a92e914810fa6a14895725b24efc4af886f003a08ec342827703ae0a7e1cd8a348507007434283e9053e27941418a88853f357c14f42838b961aa4342879704760a0ca0e895f14721c1c437892106fa075c974870f88aa09da1f4c01d0d0a018c01a89751422276c5118a150f8e0df497981d7047e1c3c173895f12ba1c1c437888712164ba4a7e827332ae67dc18583e904420574c9893628f8f018c02080450e721d0c51596d51439103601f804307262502182c7430b2258f200ec3050f8e007451e89e7154e19fc0318a17007e010cbf7893b1505007600e89ed074e2acc206401d94d20074320867f1492018c5118ad30b261f2c4b492ef29f62934544401d803a29049d683a7148d007601f80430e5e007453989690ff61ec41ba982b3181007602280410e721d0c3a089a72daa0074041840915e229fe35699988f8f0c1402080451562294c4ff8695163a19fc3e387390e863054b6a8af48f8f1cbc0318a290d525fbca528a9106ea141e12596aa881b4eb44fa43e784821f1a182c68700c60f9c3a283051452294c354872f31590c16040806300360c3410187a500fe010401f8019003a010c0228083060a50943f580730d1a285c51e8aa7155a5b54354837d03ae07cc0a58aa1081a3f0486390712316141c8c683af06760fecade9132860b018c55489a715964bcc172833f06fa25744ab888725b20c149df81d71445269e5858ab887cf29fc56592f312ae4b644d383e71571269e979895725b22c2c30289a695972aa43438063142228f4a0e8a3914824eb4af58a4695531c9c3978a5494ff29fc287c72d0a1d29fe0318041008a29fc5148acf2daa) (q (ReplayFast.packedGroup 6 0x26ce21c95e0934f00f4b8449838b1a4b924c0c67b3069010600b843b04663c0a002c45b0012205c05b8005001e01024bfc32528f121960778d1a8803054c085850b08025a3a323c7fb25de0b9caf7864727cd1a46aa594508327005c0c993de89ef1ccc3e044618eb621921e1d899137257f2130c9d91302009403d89a90b2613dc4d183f5093e134c13083c312fe169c4d989c50a76362c4e443c3936a268c03a801f004601e42c2845f13a258ac0f180c713063f240eb898e84c326044da84f7134601ec01283f51352127c26985cb0b261a9c3cb807500ae007c011805100f2269c1e185850b4e27444e2962b1392078c0638983322a46b47f7826108c225b227bc9b51352260434889d113b6270427b89bb13ba278e2d3959c93bb015c02a807900f61364be389c50c7d276e4da869113a219fc3968981088e26a42c9805700aa1a3423d83e509a656742d389c5139264544b687070bb617fc30198d91375275608581532b912736382870b0a691a464c084470d225e04b6381a32fbd271602b80530a9a1d4429a49bd82c605843b549b389b2015c02994a70e0a14d24d3c05700a249f481f848b24e9262e2829770930316944c58980933743e424590fe9317262c07989a912fe264e4d7858113a1262e07989a912fe26bc2bf92e3134526162db91749303169458a8ae70b1625fc2bf858115924b8c5a8497f80ae014494e497d96ca2d741ff8b5e92eb0cac391477d83861df249dc519298514ae5db8585178d148e0b585232ada051c0a6852b2bb118ae315932e920f09a46f248bd802e4c52054d42d01b2035426084bb01521ac4bc9487b8b26162c600486d802e5cea435c15d1bae4d52200c825117a033c00784008fcf057417f83488f8f0f5c20a83ec8e7b0e74101471f806e03ac4044719883a00f40778161100d1c3e1eb97228e0700dc06f87f88daf039c0778ff88cdf13443a887188b070ffca9f44cd8e6a13d21e2c4371ded0e9e073973e872b1074212927886c719dc39e853f1b190be639e853f2c510a7e34e891f11b21284a5442839216505439f833f30660c542ff982684e71d4439a99aa83ab0ddc11f82e703ae1cc4341895f12ba255c383886f110e4c3c974827332ae67dc1858369084208740ae89f281070b9419f85068103107c1f5407f82b2055c921407d82b204f2039c2892f360a3a031c01701224fe41198788808b005c082931327f21e22021c01700a619ba020c03d08b61074a44403f95864fac96d4017853e27340ea839f1336005c33c803f2fde262a00ec72f003900fe0318984802f005c4de401d86f2631a00dc72f317d0066b0481d7261e368a00bc29f003a01fc03e80810106262c00c87eb00e61a343478017061a0e8c01f8b4f141a4ffc563879504760a0c35287352c4e2cda00bc0191316005c02280412daa1cd404080630036080ca1287eb053e01cc3468375071234341b182f914ee2c945978ac115f62c3c172873100850d8e04080630036080ca12868d0cea1cbc1b18395144628545098a25142e287451085cb05ce010a1cac23b072a2a0c551858130950e5611d829f1ab20e9c14186a517820e5458343a795122c0c1cac58330950d8e04080630036080c34786bb13c6133453489f113ea0b942e680438e921c0a00cc017071226cc00c81d50746264a01fc01d00c628c41d18a128033262c398801706ea0074031807f00fa010400d80450102020c18682e5040600645188a2b0d5e1f8c19f803f1eda276c347980b05b6365431d97dd29625784279403f803a018c51885ff0c0660b45124019810201fc186835f13160b94398801706ea0a7c00e803f169225f45a18a930cfe00641208ac33096280c45388a5072a075c383886f110e177c1858c7104ee655c210815d0676004c406403f853e007401f8b4f1b562a6201fc29f139a1f8c19f80430032506433f97ef13c900663f186af00fa00fc021804501061a3cc0582db051a19c4b684017802e262c14f803f0086250400e836300320e9c5a78a09073e0ddc54a43a7803a357c1be89e5073e28321b1c03f0086250414f801d07460e6c5a78a0d15321cbc1d34019853e1fac039868d007e010c4a08063003602041019425003229dc50989e314de298c538879504761a9414140198102018c00d8203284a00fc0218941053e00645168a09164a2cbc0f98d2880330b9404080630036080ca128045007e010c4a086bb003a1e5400c8a0d13b613344fc839f03e60d8c8c585d923a5006604080630036080c00e807f00fa00fc021808300324ffc5328a23073e07cc5448fcf2316099c14d401980860f1200bc03f0086250414f801d00c601fc00c801b0102005c5a48a5514062d0c1d1837d04060d7c53a8b2103ae051ca0f4017931600fc0218941053e018c03f80190036020439581d50746080c1af839f002e051c5448a9513ca29841be83d983ae507a1d3c2e7003a018c518823b053e2d3c1be8687007e010c0228b2903ae468c7e283a7158e117c3db43a7853e00745a78043074e2c4c8d341d5803a275201ac33f2461005e031801b007e010c4a083a300fe00640a3808104060a7c00b8a77142661d44f14017802e018c03e80d3067e1cfc4c082e70f36010401f8035008601141bb9609283e3f7c91390891e2e472c81890df114a07541339411009a) (ReplayFast.packedGroup 6 0x35ce6b98d77043e08448e74d779ae6470410a91f69ae7084c110821d238d35c68e8821123f135be0e3935a9adb025440e4d6985fa0dfa6afc6730ae660826acd5970f8d353e110984c9a9b08941014d27a3ea48fc360924c996b29646bb492b9a4e30544958cb49a97305425484a51ae134f69c9960a9a770cfc0f98314801b0a6400649758a2625d269ad739325534cec9480b49a5f0574406440189221002694cd291a5e400c22c8ff29a5f116c22e928a9a534a0c7fc845f256528a6cd1848d0912411a002c41d0009195632a943f1451312680690a121661244848900d20ca418c83e8157189134861f980329a3b11149c74d1ba61e4b64174961e83ab257c38381d529f9343e2bf9762940f1a1ccc049318f3212a422086c712624e9450392dc94ef014453b440181be1002686c1d10e4533f60ae82ff332d33bebcc960e99b703fc2189742826310e40984cd18f2a532a662cbaf067e305265fc08b316d2d0e0148b42995f407c8a08299228931be17382e919a131a6637858d0b2231a2637cc790b1231ba655c2670ef9329e3a287410e863482650c5bd225132262de90a898ff03dc0484c4986225bd25a7c3e52c1e02c47c74b4983a209645a1c02705e92d0602a822901212cf60e581e680330b9c1bb8018960f17fc1394a2d945a2c1a59bc69f0d3a1a646554b2fa3522ca6594826504da3f62594cd351f952c96abd92b6964309b458ec5d916c52c5e044808f05c12c4e3a898f8961f12a42528d3c9617446c89486c122612c1e8d282671fd12c0e2da85b325592bfe01e803b006e3f1a18ac74506292bee300952495eb1a0ca364af194b62fa42c78bf494b7164c2c88bdc9147296c4514aed805600c412c4ae98b2616345ef46258bb210843124ae59a1e0b9466e42b1856250b433947a7888215fc2b546458c8a1bd43d3856695c31cdcb1d4add8e5e0de4ca4444b889611340194adb83a219ca56bd65b204d2b4e0be9738959f1c8c27883e5016115b62b693c5173d2b2e19f873f0ed515b6c97856c955b080c11382290f1115b62b6869307164b5a2b6d3c5071662442b68c8918fe32341cd8c432c9e254448f891918cd15b69e28aad1bbe62949e28d85159605f44aa8dc708820e2cc488ddb0afe12a42b6839d197d15b633e879904761a7c16086c712624e942b692dc95970e2cc4893c51bb625546e3839d073632fc69782c1067e2b241db83bb0afe47ca564c7bd0f7e1c34a8a4aada78a30741c59891278a30641cd839d0d064f1430894fd116a1c1c499895130662ab4650495587164b5c32f8954958f107c1f6487990f26472560c155037513d6c5184f4957f1a8434d94e09573039c7824ab3846208b414447db8d161abc3ed86e2921b0434c9b490382165ada228c67b123e114449048f181d65cfa326c5931b15191e1bc86468c93193432488f0903b5d0422d881c915304440c147cd8b1a0e443e487cb11ea542a092c03902b603b43fc40cd843e2432006c2112b4e208c066800b001a0492320c7450ea2153478784d104e60ce42ff8317026e33121c8c58d12de1f2c353858d12de4e6c320839117c519064b789610b1a1604a82439192de16343e587cd0c820e444b7858d0d4e240c55c47cd8f9a0e442c6896f27c2240c69947cd8b1a25bc97c8641072216344b793e11b521f345594641872216344b7950f0c821f2c3538dae8c8316344b7950f12c2160432043918fd216344b788a92a1e1a2c3df83750c9e4be4a8383911a99190697c87c90f961bbc32087af1b5d2ae665787cd1a392ace65787ca95630594b6f40a38146031a556c2c1302d2aa63cc9824954f0c447824aa3837e06f45394a91807600f433f8a90954303fc25e4a9d886212f254cc037007a10fc33d84a108cd2a5607e82e095271e141e94a918e5a177a0c0c11103012a261889838950703a41088cdb1bc9235eb59830310b220c44f8474784220c44351c2fd2b9d13be3a383ff0d46165422184c711ae125200bc01709dd29de00b93fa911b005c4464a75802e6792539c017334d29c600b975c8ddb005c3764255802e0952537c0171fc529ae00b97fc94d3005cc42424f802e093a532c0173025298e00b97fe94c3005ca074a5d802e4fe252cc017293d295600b964c8eeb005c3ba4a53802e4c4a526c0172861292600b942286af005c1ab4a47802e3c0a49ac0171269290600b93f4947b005c9684445802e111226ac01709a928e600b9396946b005c99c4a31802e4ca2019c0170065024600b8090881b28c4206920f08b64812206c45f081928c67eb8fd508b23f4a510c1f3144128b613482651f9128ae0ab89a694533fb413391aa944b1c74c7980b094471cb49b949d993b22522510d37d27324e5250ed5ad2de5286600b843727e1285e0ab813a942b16249b548518d062142432c04f10c90076173801c9427013c6f84a118f2a4eba506c721269d2826394948494071634c9649ff8b1a4e324fec72f31410b2e34182ca93f31cbccfb49f58cca65c24f9c5d7332122ae35488aa910b0ddc44249f182a6574a2e3c10d2d6d0ad620a85c685530aa415a49ed8b3a2bfa4e2c4d113890176025805c93cf1674ccf48518e5621424f2c665317919463cc86508df71cac37d49dd8e924fb2442c7311109136e39784da93b71e64c2049d98e5658424dcc7392a81))) (q (ReplayFast.packedGroup 6 0xca417a4caf8b6a16ec9624aff86261f8435d83bb07620e7c1d281b709d606cc57f843b0c7e021c1148131290211f465795b90512396c7278a2d1ba72dac5a98b592fde2d52657ce5b228a407c6578fb9145a280257fc4e509da2bfc2e9982d2642073c7734aff89d61e7c1d1839f0f9e13942768ef302e62bfc21b8eef1de936ceaa7975516c536b605882891c063c047888b211d812bfe57f83bb074a0e8c3e7847d1b5a0224047842d290208247248d730826394c6d98e5b1dee4f6a6d9ce5b0d7e45da6d6ceef0ab136ae1d881b686271f4c18946bf8d7e301c3048c028c2710b4a264395882e0e52305c6130c36182c6e94b2d9ae64f6a4d2c4af094a26949ed4b259812301c5fb8c030b0265023e8c54b14911afe308994a86270edc18945398e1a2cb2189c5390d7e067c1d280a103461e7c35d87d1073e343427c8709062610dc07f96f32b520314ace8259122300b40cb43138d7e14e40cf81a3073e343427c870d0d7665d43f083bb164a0e8c1d280a10f3e14ec6d6959d032e042448883131c9e2d2452681bb1b562124425843b0c7e18d441b882d0116560409484fd027a4182488c6bf073e36b406280a12b3a065c01681e732ea068c7458911094a2e3a6d6c6bf0a72067c0d186bb32ea1f841dd8b2507460e9472d853b0d760c4c5a48a4d1c9e06ec425882d1b5610eca4b99451ca236ca6d5ca4d1b5a383410f8dab2c0e3a249ed842121e6381484d4dad807200f484d4dab949a06ec425882d1ca2397c024900a862741b48a290bd229e455cb8882fd062636b2686c4d709a661ca35fc3b732ea1f843cf86bb07623a3c27684e502660eec6d58b250fa21f3c1d1839f1de61afc07f96f31dea02fccc98a3900663434ac446bfae3e1e7c35f8ef916923c2439182f5039e3bf42d78f129dfb43fc91f9127154e478277ccefd1df11afe35f8e8b8b6a12942dd926917ce2ee41bc8b8e8d7f3a2c35f84a517ce2ee45c797ef16ed3c4e91e912521fa2a9c8ef4f0d8afe16145ff4f099ee216bc7ba4f03895216ec5ba8bb7171a136c5ec4efdae2a1c8cb3996ba88173bcc2054ef9a2e6453c8ba910f2276455c2af82fb17253bde0aa816121c53ab604e8cc69d1f0ec40d84e5f949a54bc0dd93db1096397c4168e511d5a10747474ef38baa3e3a777c40b2ded3bae21b95aa9223068c0cf89109ca35db47284e8980963a22745d1470b5a4522724c04b1d152d260768e488a7314e406284e909c60f94058879f0fa21f3c1d1839f074a11c45a487229dc72d242384e8180f229ba70fce1f1c91244663089109b5b2e545cd8dad171d14e6274843309c613ac29c839303620f9405887d107ba3b8a728ce81025d29360ad8e50943f055450f81ba8a73138c3f08a4d2b5a1d5c3e981cd0a71293627583b114993ba617f8da89dc71e7c3e9839f0f9e3b8c2ba98209dcf1e7c1cf87cf07466162771c79f0cba15d41cf83b10362048cc394ec3ae2a1c8a70fc0f11c3d0fc654b976284cf10842ec83f104cd00260048ec3001d3b8610f8217043a3ac48cf4ed780621022768c09526aa2d2c42582c12cd53816702976c9d5b426c360909c801f00f438d881708be5c3c00794889cbf3ab472f4ec3902e5712754ceb11d513afebd18032967b2cf40f385d70e453ac69ae8d729d5b107421292069d53086411091969d4f09945b14e99807a4f6a711c21905fe388a74ac21d1d270bf47114b439686065a748c03b0bb21084b2f4e8f8842429a151c79f054619ca745c04f009a4342744c04d0092403a742c055044a0242740ce8121920c0c86f4c6198c20bf417f91389223244483482fb20cd3a0617e82ff219539fe27e949a964b36acb5643f187e2205a581cb0316490fc645b83f09cf703ac06f904c9cf300e4b4b4dc58442371273bc0eb01de3efa723c6bb1c8d39ce04a97009c9703bc7254e6d883a2072733c15d02b6054c85d4e65883a0fb263fc05118fd3986b8980c69cbf484c210920286970c441a54e5d9cba4ae420d92969cbb109420b92a49cb306fcce44e579cae039c0778fd49caf3edc07591449c83390480d80df1f6d394e7298e591cad396e25484a51795396607580e51f45395e7dc80df203d394e07380ef01c23e9a728c16102aa417a727ce4f243a16d49074e4f8b7616bc9084e4d874a5ab2725c0e120993926a9a95312055391e6a58611320937c62188df09c83039c0708fa49c7310ec2ac4e318b764852717d20d210e4374b8d92229c57329c3e24df181fe37c2714c65b0cda1202713d4290e5a54ea712c15720c5388e0ae95cb069d094e129943b05713886a7382c69c3f038c80f4e1180ae10a40484e0da56216bc95a4e0582b65caa133c267017538060249010963b099c58e4dfb81c603a47d14df9821604fa1f0d49b08120f8427c4df784d2372a663ccc7019d37d685a8da5221937c6b8997669bb7056cc2799be99ab013c66a4dd78a065b4a6e4c11b02950ace15996069b8b109cb544dbb8d7613026d9d0a30b5e42926d7c529029d36ae1e983a50fd936a60ae95cd025d36962ac84fd2da5368e216851d02da1562574c03d291121ee574887b17d1368622c96e89b37400c945912d012e0f5c40e4d95822e366c6ca94de88ff1964334847e9b370cccbe64d95865622226c6c29904d228026c5c5192db224ea6bbc27f3035) (q (ReplayFast.packedGroup 6 0x30cc1b78675074a0e8c1d783e1291a4d041178dd299f743648e191f106223b0a5a7ca8b07ba16843a687790f3e0d6c2b8894d09f20dbc1d18b4e95170f747e180a1074a3ee43a683130f3e1cd43c48a8b19f61f5c1cf83b307563d3c09181971a1a2534a5f8ee309f13b865268ee1187238045964fc5875a06da7e1cfb90e9a0c4c39a8789075606da67dc74d0e6a0f743cf85a10ae213e41898a8b127e62ec67d4285850a4d127e0c393036d34ce8268ff9012a34ca7dcc3130e9a1cd47dbc3b50f113ec6694865516b52fe68aa90c50622450a596c3131dc23d947c08c39041200e472e8b2c95f72d845c98bbd17ee2bec5fc4fad8d824a0a7d5c4470b413e9e0a9815d21d93e965ce8b5506f62e2a654cca924490f761ee92fd0b413cde79b907f05f641ca7c7cef509d611f2096cf8f06f204b27c7c581188d374e32a8dd29edb23740d74dfb81da37ea77ec695051d3b9e0aa816121d9391e88690dd1c3f1b048804ca9a392178c9064b498cae643259bcb491c3d003690a91e32482440482680e302ae0032587d18f20fa388c8e847598426475a226d179225244048268e4b02aa044404e8f6d03750f761ee8759036205cc35d844d143a0c4c2ac8e39293225f672d8f8e901f2f3c7ba475987720c4c1cf844d2b2a10cca4c8f272b5a05dc3098e390d7628741ee93c30f3e3d3c2d084d32e723b9c32e843d0cca56e41d183a51b160ed41048d730eb2069405184f52b161c940e9880f1dfa41340718f6a901f2cdc5878ca9320a391c3cd82410b96203c2ee47599eea3c047d3444d87ba0c4c35d874d0e6a15542ab85a127be12e44a6844d0eb206cc0d88133073e0e8c7d24759889a16849ef87350eb2155435d84b90626155c1dc8f750f0a0e940df951f1682396c7b0444d8e6a16849ef874d129a1554b9c933d0626155c1ee844d036606c4099839f0746380c17a971513ea008c03186bb0972562c72d9261242a4a5c8d9826512f911363a685a127be253439a85552e724cf422686bb09720c4c3eb83dd27861e7c1dc839f074a0e8c0df83b50f12523431c822f19f6562c0638fa7ab723bbc2c2993f08193e9617a802300c62a4c7ba4f61a092483c0718f6096232b142bf8b1098ef15fc63b4fa3874a0b827cec7330f79018e07e80629b372f3c9598d9b253d3e3e35f92b89f1b1afc9644f89996e34a47774d359fba40243608ff887bb34d418986bb07ba28740b98e390ab2526427581ab1a52396c5eb8bd30c124ae27c2c07b00ee15627c0cf81210d34d669a831326de168269ac3dd0d76287469a4f81a16a1b048544d3586b60f742c383130f3e56b43eb83af035e0e941cf839301461974b9c8bcf1a6a4aca1eec3ad0d7612e41ee4f0382aa400c76890549ddf2f645c68bb72fde2dd21eec3dd06460c4c2aa84eb1cb63e04b9c844d267a069c0d5860b1dde48541d283ab01b63bdc7814f819cb60c4c959992f179d3dd6959921f0d824b22777c60b1eca45147dc8785006e3bba7b7d95d24493db69ee81829e073fe4768904c9a6b3c0ccb14bcf9e1a2f642c08bce87bb0e4c18985a126de134c35d85550e6a1e7c69a84f90ce219941ee4f6ba20242a472e893c9a6744048548d331ff12eb65d18ba5175a66a45d34f678c5e02427b2d327229530d61ad8c348e8f042c3a34f61a1fa48f48ef90491ebb055c7994f5b8142031a7acc0f102ba269a770c3a31dc13d5e2fe97dd039e4c827aac6590cd211ea618c6590cd2120a516ca2d186128062228d21140128965128c349ea7045cc674f3799ce0c0c17e91909e670c440064e01809638026e4c16d1b913b86a4c953d305a102401882029d1f3a3c7709191043647da795c17906bd1d660b687589e4f023cad84f2382c2269a78ec23318fd0a4632c866b0521398e26997fb2b3a398a78cc27b050a19ca789c6590cd60a3a009c01308be57223acc79f0292530c3ac95d89e031974a624e678cae621a6bec6110c1235f2526ca4d1ccd30e6216840e986b55fc23e4c338d2a1202129c5d3010e08a406a80d90d6a094a618cc33187230d42778c309dfb1afc9094ef9ae2e5c4c0cb4ce7a32647bc17f908099c3339c2c08ce099f7138c77983f499f31aec67d861119f10c4e1de831299172d641bc8b6a989b322c1bc8c4c9d87420c8fd91f11cbf0bf46d44e57a406483c905902b24223f5424897ae940300cc26a83e286270c4c72b83a329bd0a5e12e82971401395e18983a30762379eb6d81b098c33184833906905f641aa6eed9bd26b25c12488cddd1222424c17f91a49bbb244417e82fb20ed32de33c867d196d37566ee8de71ba936ae241847b0186130257fc16127b124468ce908b060648aa3e7c02912210c4e57f83131b5613b427281330f9e1e7c59e83a307620e7cb438ec29b570c4c6d54aff8fa62bfa305ce571cbd0e563058395252a10549404e01809e3802733ce6720ba055c8344eef9dde45848b5916322e63ee48a790bd07ae117c10e815729113bbe027804b21ed3b9e2d089452e71337e2528cde9d8310ec31f94970116184a57fc3b715fd3aa627684e506350f761f280b107ba5272745ce8b1ded3a3e7708ea89d1705540b090d70d8243aa744c45f0011395e0768e569cbf395c07880e91f71393e01598229c1b1afc657ccaf1c192bfecba8afe9c930dbc3914e03839e) (ReplayFast.packedGroup 6 0x13b4b628b2687bb0c4c03194590cae02841ee81ab0ae6069433294b10d760f4c275956b0aaa23bcad58dab101d0f760508063062615e4a2c86670cae1e7c330874d03420a3c35b98c309d613b42728b490e460dbc1ee4911927a0b044f2457980c60c4ca2c86650af2195cc6180a109d62d2435d84b9179e18e672d92b288f7055476840a195160282200c4371541048621d92f68143028420081210c721aec07e8f27018a3e8a200c31300c618e405094b10d76293420040a18d76028421b88e90c710286031831328b20284c0c843329621d3431c86bb07661cd452840a18626018c090863908f6516432b98c31cb60ecc1d681b1014235dc4888b9d07d22e3231cc63908f656b435d99c90fb127964f28b76927b2d7c5b28b5d09de2d823ecc6bb0626018ca5886351c1a3d9231cc1210c7210dc3bcc0ff1b7518e6189806302423934a588c390d6e0e7cc97861316ee2f9c5dc996f171d15ce39987ba88f70ee41da847b2ea6018c18985732b2a10ccc0c8b230fb115ce031831329620e9423d975302425ab479383a30412003672d800c88f704841898063074a5ab407d817729621aec3a69459076a30e477586570cca1de40cd847b08661cd43c48639168208340068e2f01e212bc2b94779824203ec0bb831300c61d341da85550e6a1e245a085ff29620e8c3bc45739c0231242b9893d021a42e2309ca29334a668a0e8c0e501e240ba006c6130019048651281d102420e94ad68a7a83a328947e281d093cb2dec5bf84ef16f107461898525144a0f8c03181d1074a1aec09094b10c6a56b479389e507461f64382871309ea15640a8817933922cb2512c1d102425d4c51241d183a22a2e1d194c294f752040d741d18242074435d8a4d0626018ca5884018c7a25f20e8c1210626018ca5886bb0c7a07441898063074a52c461c81210d7606bca358a1d080107461898063024205dcba985591e4e10cc59187d9075e399c0e84a4d886e56ba516d28f2592117c80444019cb61002317c0e901d648522b9c93d1a5e43b2200ce5d22023fe48549297256e100482643f38432084c8c743e39bf639021eec6bb09723e221b6cf03220d07460f48fb08327056c0b0909082471244824412180c60c4ca2c86bb0242064c09181b683271aec189806329621d34a2c81210e6a27941d599eb0f11048eacc810313c9048609181b700c60c4c1d1839f28b2195c7b693910d6e1d34330879f0d7612e4332839311de0484abf8f888247018c18994590cae3db4b7c874d0e6a19843cf81230d7612e42aa85570cca199ca58853b033a23bc1da839f037e0ee43c481972e262d04147820d045e396c4888a2d19f5018e1ee8063033e064c03181d11f1d0a8e21b847c83a31aec1ee8063032613ac23e855511d25ef43a6831316923eac241865f0f3e13b461884e50e4604641b78e0305721a54ac894a10cea06845268dd28327018c0c981730ab2526471c86bb143a0c4c4be419387ba018c0cf83dd03260e94a3541938d760db43cf831307ba018c3a68a4d0d2e1f5c1f9855509ca13b40b984b90b420f8c2b985d3333618bc99097a30ce602440c9819903a2041c1518258949b06847ce43e380c613ac1ee85a10ae6139461c83e307e6155435d863900f21f5c1b684ed0e9a1e7c34b8a750eea2b6c3914193832639223bcc6bb0972396c5d68613a202478c188924087e70c4c3a6806309da1e241d9806307ba0db418981a11f3a1aec34b806307ba1f5c189874d09da1e2408c879f0d7612e42d098bb1e9e25346af8ea932110db6031817307ba0c4c35d836d0f0a1f5c1f986590cd667b46428a7b090a0a321f9c31307ba018c1b686bb0aaa1394276874d02e61e7c39183f303420a249ba999b14910fce117957286db13b43a6879f0f1206841b6968505210db627284ed0e4637341d9828884f73cdc673406380c609ec35d8ec0850b387c886427b86da1aec775827b00c60c4c79395ad06da0f74b8186bb018a066c7d181a31eea3d947c085bb22021de41e9427b80c60d6cad683dd06da1aec50e81a31eb6066c3eb85a10ae6062c13d831312fa52642ac817907a509ee050827b05090db603183dd06da56b4a2d436d80c61aec76080630d765984309847d07ca02c41ee843300c628940db8e532e060c4c3cf86bb2b5a3c9c7d5855909d20fcc61981790faa0db47d18c3502463d947ba8e03081235cc2dd8f6a944b5654219847c934b10eca4b46138c261aec0318a1d2b5a0f741d294811ca60e8cb8181b7075a3b047938f2b1dc1184e35d8063062628741ee970302ee565430984331a52396c94b90a9220227549414779aabe0c3479545719f7e460c22e917880c71aec03184372b5615c23b8c0e101ce3ea22b8c063086e0f743cf86bb0e6a3f0c1d287d7074616842b8959107c20d6c3b8948d0c71120617d956880c70f74240855703362a2c3bc878508761d3418986bb03460f4c1198063333618e2240ca8b0ef21e1421d85ff0e9a1d8c1ee970306261e7c35d87d709020e94c97839f07462d3c7d58c3518660484b6383e128d611f433a948d07ca18e49ba820d045208bc1e98375144a394c7008b0f149a2694cdc4b0f96c62c3c7138c41184e07cc641412182422d0a512d9b10c1634ca240c7d715161de421d874d07ba0c4c3cf992f07722d3c7d58a250902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e524d2c43b086e1baa151c433054525d60588421082a3da24a2d3ef2f0521ae7bf93e7047e2d4a3dacbfb0b162f8a322c7b50c8a1eca331c5810cc5203e3a08bc08ef31a3425b80c329c61ba2331d3a70f66255c47692d912a5196ecbd8ac28c7b19fc5b140198d06006231cc58d17f515ee5ea849f17c51446b348b18801b0eb4006447b81c23c12226d3011a710e9e1eb841508050db64628402850b086c1108d7326ba4642133d3f7074d094e088967e835f6204534400d801a31042a685d30d761afcc4b400d835e067435d854d04ce06bc6bb8c4108760e5c0bb81a9078200340c38393034e06fc5a082532c262f3c90f9003215e44b48dd924b195647a2129c43b030e18d43ad880f0a3a0db2006c6bb18821534133843b035e05dc26881a90782146428b8515037e2d046bb880f04a616942bd89450019094e1d2951f001906be0d781a304a60a140d782670a9a310435d8187072606ac1cb844d08f6551459b8bcf169d11ee6d1851f0a9e10ec0618b410c6a17f4331847b303111360c386bb06db153c21d836d296218d2142c1af04ce153462086bb0a2214640d181ab072e094c1428639089a2f3a142cec11909094e0d7826708761de20d7c3970d7631042a6826704a635dc0d781a10c7a396c14292b28c7b153c21d99a12b3218f49e8836d90f60db20d7c4d1035e15dc275847d179e66d2129c3970726099c21d854d18821aec28c85170a2a196c407886b0f4218fc31a95850d2e08a4129800c90d71aec2a682670b4a14544d2480fab3218fc31a82290bf9196e133854d0d7635da31ec51f0a9e11f4714847b89d225d2142cc3522f1099e13381a904ce152c62082850a321de432d428584ce153c268854b0a9a31040d181ab050a15dc31e428584ce06ac2a7854b0a9a310414282670a961de2133c3af04ce1464620847b1b2a3e7c7cc85af1d7911ee13385191882196c133854f035e4f941c483930a9a368c28c851f18821aec5d687cf07560cbc2fd81e70d7e40248c49251216a21ac8df42678a9e152c2a68c4104ce0f0423d8f75034e0674593447b84ce1aec72c42679882099c23d865b95f63d942d78f7488f7310413384fd0a2a0e5c7ba8d351eca3974723865b034211ea32dcd351eca2c2c5a1880e88f73e04ade85bb2572087c71842678a9a31041c9839708f6099c0d086bb175a153c2a5863d86da35f4a58887a86db42cc6d2910a84cf1aec51686bb175a099cb798bcf01f20db2133c6bb089e2d249e88c630d762eb4133959103d1099e1f1887b237a4b2c911900704ce4a3223dc47b0342153462086bb0972145428b854f0a9635f42fd953d0bea16943318b49031e062c31e957e88f71aec63185150a2e1534620853b145a06bc27684d10d7612e41cb839325f6196c5a48b3d0bea0f8c59286bf1ede4434804847b2311203e407855b1eca05545858097108911ee23d905a9afb1afc6fa4d77ab2253fa226c55b25f606bc72d9551089925d6aec8975028d0016075800498df03ac6dc47d98e6e1f62572cc6f15c9357e33c8cb08e07012438147e784321f9a387c4150e1d34960a98df899df08bc6774d0d8d3e534a022c437008933ee33d983a819b03c40664ce787264c3265bd50131cd321628892fb0b490a167c08da50b0e146414290dc975b668425c436d87c60db2142cf8115f6369428c828496bf226c1a6466db36a2d7c2d78bac8cb7196c3368482964f3e045938da522012cb68598b2d249d0db68c1836d243d318e07c99c89883153435d8313188131267588e8e98830e5c3f64c358b5e4ada613d28f1f5a4822454c09d11512eb68c385ad22f12d7e8c385bb256d2d3e85791831bba44b25a1c44f1a6a11f469284eb1f012cb617f91bc964f3e045858d351f4e558c22e8b0f81d6318a57dd2b72b26488a56dd6030bb9135602b803309aa0f6c27c4a8b944a4abc800845b251129ee3bf94fe94a33a04a5040a19afa02822f8d38b272617c2526c16102aa43a2515d15322ce430c515916c945b13acb2e81ae94533f8422e845f246528965128ff108b23fda512c45d08be49fa503d18522921b048ba49e593ca03bc076921093cb4524078917492fb03b4070902c927b421485886c1214924468fe926d0d82497a477c16102aa439a3ecd7df2606551235bc37d06ee351a225c44b2e7118f602a81cf140115e601c942e8ae7040cb7944bdabda1b1a200c6770cfa2d8a1eecb9f16aa2e745c58a0716dd048607c9480814336246c040638d760c4c03194b107ba100409080a1097a15ccace819f018a0e7c7c686bf15f644c42af92ca8ae70c4c03184010d7652c41ee8121149a25f225ec0a10d760c4c03194b107ba10040908ef51f1e25f2200c3dd0626018ca5880a10a761aec25e819f2e3e100431a80c50af2126c1d28572880302842768313097a06ac3de8063033e5c7c1ee94b10d7618f4200880e8af30f743ec84bd034a028225ec0a107ba3e3c25e45738d7e244491244bdb2ea0c4c03183a5014213ac1ee94b10d7615cc21b9753097a18f404383a3073e3cac1e98393196e3bbc35f8a2c8ae70c4c03183a5014213ac1ee94b1187205cc35d863d1eea34d4ad6855901b2104c2b98bcf1cb6395c0d088ef24c234a4780826916b515ceb8f8d9a87bb018c18986bb01420f74a5885728247048c94845738e9a) (ReplayFast.packedGroup 6 0x2340cb457b9cb615ea367c6cf116528ae6509110930b3efc2de8ff88ee703c43b984a9274525f610e887c8d9f2c0c36748b3960645fa427c7090e221e3240dc0e9043a1eb240ac097013a3ea23d6c269102a241a142ca69050a48823bbc4b51f491dce078821d151d02ee05d921c8ec310d45a046e185560ea2015c77700565d2a36fd1fd206e0a648ea46d58ef61dcc39146cfa30e16c48bc40af8d9e02ba366c0fd1e32028a25acc8b06ee0df45e3407f859201fa235c24b326511163f594ec87c710e455043838e5e0b9c23541ff818a12e20cbc085098101fe36f89851c1a01fa0c6c27f288504b60ac8165217502b60b0815521c901fe03f80ad064606c208cc0e105fa5d1a03fc0ad036206cc36f8cab130a01fc37083cd2cba1fb409a87351b8901fe05681b32aa202b436f81ff114601740d9898501fe32ac1db8cdb0262046409691812576414c714807f24924a24aed897d14d2213a096c1b3018a2614237844f195603fc0988cdb15e22d2c05d80e314d204b40f381c91ba607a2096c05d025a430c8a9918522ce44f40ab8e90825b017452685b9250a4afc74891b48233261465580ff0262336c02e8bcf2b864604714807f2512104c4be8a691d3102be36c82db1b3502b60ff86cd015e1b7c05681190646063208ccd77089e04640cf8e1f19560edc1dd807f1c5209a46348d21230104664c281b7018635dc65583b70776228c0988cc71a2d02b63b081b7064602b205dd2190b724522056c6df0ec207fc36680af1aee06dc4518c7715e232ac1dd83b7130a126c22780ad06c20dc41ce836f30060f8c09a81190fda564439a812d09e257cc2ff80bb03d22ca205dc0bb103622cc1c185810f5a31e43328c72825b11cc23684e72c0a19ca08ccaf1089e12d436a8e0108da4cf41068a2b0b7229346fa8d8e815b228c08c87cf032e111405686d52b22078c594812d16d52d2e81085b9209d1d8636f8761015d2bc67c385b91d651d864c2819f324506369e0811b073661ca057c6cd03fe1b7c6bb898515e237ec70f80af031a228c3bb91812576058c07389851956414c713809504d22d2c71482950dc21d82714d21d242e16cc8a340af8dbe1b344c28af11bf606dc08c81ff015d389e63491812576414c0738163012a5a340dd4e1fa0023fec2d98fba815f261465588a3032e3e4c05780ad0daa12e26fdc1ff179d31de7de85b91ff9190e3218c771ce9363e2dc8ffd1a435ed4a784d17a43a492474a90ac8dbf07fc2cf46cd83fe345c36681ff0dbe06dc08c8d211bf609241e68d8e9a431b3436f81b7026a04640ff8d8f0fda1cd46fd824914a62924af998fe84931a5478093c9090609341248d209bf71b3425c4dc594a657d2366c1ff0d9a345e2cf89848d9b345c3664d8f8b3e32aa68bcd171a8f0b6c3478941051e2acc12481e48d9b1b3416d868f018a64d40db8f01049a092408c8d2109051b360ff82db0d1e1b34125828f1a2f067c68b4cc7a4924b143b292ba8d9b0b6c1e986cd198d345e71381b6998f1a3c7278e1f09e6067c08c828f049a065a653d35514f25a9a3f2c4d3099919963f2939a86830d04b9c41ff83fe1992642cc851831026e625837d19b1026604d8099124132166428c1483ff278c0ff84b898db03846634c6582ca3712578c0ff1eb529be0ab90be8ec32c5cad746dfacba067c27941ff94b207fa31ec6870c790d4e36d86df07a50306060810686a30d4c1a880908573351c6c780151a2d07fe4f181ff057219962d3898485731b8415c41ff9b7607fc15cc5a7195507fe0c7818b1c52134cc4887a10fd6169c57885751aee261453186710cca50b459c96e50db637ec0db814903fe0ae41d081eb2ca2380c0fe8b2f0ec2329c27387c912da2d8c9bc8f251c8e306cc3f8c1083ff0edc6bb8b39130a134c2ba96e518ca391cbfd83a914de07fa632d21d20020f741348c8a83ff134c2ba96e5093610f4bfd9667294e1c1419b965103fe2cbc6088c6d2c1a3192723c585185e334c1be8c44985f0de41bd8c2e9c831ce4af887689c5f1ca43b44c6398c6306a714c2db0b4e134c2ba8577130a3c040cf8e2799b613ca70fd60f2cce1b9a6c4c69b273e15ba4c2c9851b1137d66fa8ffc9c1b4b5c34597df097137d6134826d2432510c8da4dd38daa5642312c6251be935de6bb8e0c9b2b3654cd94cab9956374a477c735294d01fe477807f21813836931915b0b6649a26fad26322b616f492e4db98e161c4c3c34d899b1237d42d985b5254d36268bd91810b6245ca4c2cdb9130935de6c48d769c0312dc25a80909bf702349834d7d83925f42312cd7d0b7216ec92d421b843618926fcc249006537d695785bd2575374e8c192bd0b664b1a6ddc4d31b57169c2bb4d95b35a45fc2db9178930b36ac4c2917c995732ac6ca4db98b5616bc2d691709b5716e42dd92a89b4703847564d9b81fe028a6cad1870b724b026c4c5ab0b5e45626bed1590b6e455a6bbd15d0b724992655c5ab0b5e45fa36ac6cd0da932165e18015175d318e5e38015176531060588e91134e3b3261ad04b242248fc8f08f3321fd2eb65c08bc31732136c60b4b4f8162117c22c8e0e969302c41f280c518612d0eb0492f12a1d02a607c80a8964f1abcc0446d58daa19ca592c7cf1c9e046c75f4b0b8d0e08fc2354a69843e08749264a2d886e)) (q (ReplayFast.packedGroup 6 0x86c3dd8177051e040c21b865909ee1c4438480450f12342c26047bb8efe086c14781030e221c243c58131109d1dfe10d828f02061dfc21b88bc8eff086c0ba828f020621b41e79404851f086c388870905920a3c0208b210592086c147855512690a3e53a8a930cb20b2410d866b0bae2cd43dd877f0fc22c741ad81a5051e079a58ec21b0cb219ac145854d06b6168445181a5163a3d1a3ddc0b107ca3d5432c84f7043619ac3dd828b06b606947cb8b4f0caa39d259ac2c90f0a1e0c10d835b2d0a06947044b2187a21e2258ec0b11f3638545908ed49527086c0d3835a8ffb19ac32c828d2d062d8a372cf0b1de20a6471d460781623b1c2ec8f4a8437086c1dd821b0e221c2430387890ffa3ae2288c0b107ca174cb2385108c0f0ecc10dc21b0bae2a4c05883e504360d6c16486e50c0e1dfc624844f288e005c73581710162174c2ea854d134e64f47b4967d18812a4e5a481e68c0f181c1e986e585921e1432c87830cc21b9410d80b107ca3d547758c308f771c4433086590ba61c243748f250f11086e10d8a930f751c763358659051602c41f28f431e163e5476999d91d4d086e1ad86070bae086c0f389591e2604cc05e8a3884370b243dd877f0f0631242e985d50a9a64f4303865909ee1d8c335828b043636cc1488dad169e2c7438e8b351ce91c7674f82c90f761dfc2e985d50a9a64f44ba835b0f0619a438e93df0aea3414b818e6b1c6536ce1ad86070cb213dc0cf93df179d086e74f80b1007a3abc7ca8f1f2d163d8c7698161009e086a549c7eb09711eee16487110cc219643848a930dca1e24b4287bb086e2a8470447bb8cd61964303835b0e221c2454987892d0a0a2c3dd8db327be3e5c76886430b923a6a6d9d685033e382259ac26504d237fa549c60715260b22303c0b107ca0d6c6d98607078e181c16487110e122cd421b87fd020a36d42604b358c0e1c4438493fd05921964c61860706b606ac0b9843b1e3a3e5c5a781a1166a4f7c588858115493b6e0588415083a3d7a6dad7a90f11181e05883e506b636cc1ad81ab0592181c516c43701620f9433496d1145a01d459a4db3835630c2303d92f1e0602c41f28f5505923b6c6da835b03562d3c3c18e9f0ba617542a6993d0bae3d3c1c98c4903ce39d46d996751e46181a7a7c1a127bd3c0e76d80b107ca5a6c74f85d30baa0b242a6993d0ec600f42eb8eaf1ec63c2cb458f95009e087c7cb87831e3e058410d967b2aee3b4a6dac6590cc23b6c37380b107ca3d5438887090f123d3c7cb968506b606ac5a78db51afd3b6e164877f1d733e5c75c8ed18b763df2719c5d30baa64f4058803d1c664f6a704c66b0cb20a3405883e51da136d60588db51db50a461488f0301612c760588e091d8e2c747a54f5b80f601d425d4f378a52053274fc0d11d5603c474f4e33809e01247194f33900e22ec3e34f2b9f223dc42da8eae9e4b08bcce54f039d363a946fe8b211d693c0603d807509853afe5f28ebf17493bbe4d285589dc71a2cb104af38bc62bca770c4272f893b46b2399f316c539be03d807932b139ae7378ea102ae39aa737c15502c239ba766c6cb32853b0e0ab816121893b066318c1e9d7f2ee400a8be89d67305429f8bee9ae31e849994b03960635c2758c5a52bce169a756cbb10a7e2e9a754cea90e7e1d1460e4ea997621ce45da4e9982064caa515ca2b2255364e93592670b6e49821afc08d011e0d7a537ccc5173118ee31d86ea85730ae46c9412d8a9e05ea056c12d015a29bc8a84217843a085c8cd4e9189520282747cf271e553a065c08c0d2c2e2f0a72dcb5916da2d5c00a8b689caf0a24c62828e9ca72f6c5eb8bb7002a2e8a299c4d12dee29c4299476b8e7258543b54e4f842a3352712cfa71c49393601c803d213d2bc63b88af11f7d261621586ce8a4f26147ff45218d161efa205c5270a42102a3acc2210eb1392629a81cd09e1391e2f79662959f134456784f131de14c2713c3d7082a5bb4201448d891a4472244c7390e8a1222698c4d10a691c2e0b2815d21291c16382870b0a65123685b9017223231dc88a44898e8234c2091c1230912123482245539c4e154c955842124f538a6211841d22c9389e2118e26825b058c0964e27883a10949434e219c4260522a9c41f084e4a022a8c5530aa20242710c62d1ecd1a4eb5c86929c3f17b435c4cb98c12184465c440b885e102a349c24b0d26399c780867299bf337ca754d019a023052039c69500e509de0eb868304ed2b2e29f8aca928b25147bf4e0d91ea25bc9db4c558d3a3152328c4c70b121942701c72b159537ee3cb86a904764eca22bc2e508ad2b6e33b8ada9b13131c6c44d238e86348a6fac74b13f537662ff86b5308d348e3a28d228bef080c2fb42758cfa0b0411d82749bab37546ec4dd38e4e1d9a691c7391a45371639c985e9b370244520862a919323244b3428385ca0a0a6c7c7e129d935de38a878a9a2f1844a7e429f8cf60a7a668c72f19a10b3e35882cf3011331e10e8e20871f0e3c9814ca1aa324bc49914c8b839e2ab263bc0e31eb931a639b950296971c543c447138e161c4c3c44b29a8fe2d04ad040bb9c5216ac05d4b03842608748e44af18ee2037c8114773806e0874134877294d34e1c7014a4d97fe2ef41bc8b92916708740718d2e88ff02c41f2847e832f) (q (ReplayFast.packedGroup 6 0x28a291c0090a4511c600484708dcb0024c6e40a9801202a2371c0092ad91ade00488888d330024cc642eb80120baa339c009331d19ae00498e68cd30024c10466180124cc2273c00909cd196600497c0854b0024152464b80125bea324c0090edd0c6e004831a8c870024b2446238012576230ac0092bbd175e004957e8bab0024ac445d3801225322e4c0090ce515ce00487228a2319e46c144f7801213443d187351e1e2c4c0b58cb689670f5c20144838dde62fa235c1cd0a690f46ca687e686b70d6c60f434b85b60d2a1e3c73b0d32626a100c20117810f16ce08c1c87072e7c60e833f17690db63868d7686b72f9c5f98b8517662884608434b87a60d541d443478b2e362218fc37907050b263548944817714ec05d429186b22ca20d7c721035d0a361728d3a84370ce471240b182ae02c210ac38708d507d633d893082e300dc54140d1b0c2192c32440c9843a347a058c2130695011610c8cfc8067086448640098e12196433480b107ca0024022835b0066069c0cc81a50f824f7c241877e808b002416480b107ca19a40228103086e0d6c0d296d0808b032402280090cc21964bbb86e28193002406887f7019103460048e590591032653a80450066002405883e50bae3d541ad81a7034a5a1c4468b4f1cea079c67086b70435011600482c9006602c41ad81a5008a117c5a7831f1c35011605883e50cd2196402282c900120d6c0d28483034e223438487c12d0e29d4427822f1e7e00cc6708e750d6e2d1a019c009059203247ca80d10d763e5c1ad81a7033206940198e9681a303247ca800901620f94334865906b606942418e130ae61c4422d8f708193002402285d30c6a3cfc21d86bb1e165c1c1ad8f1f034e06640d28f431d2e206c709403387a2384c7a18f0b096603a43d64009808a02c41f285d30bae002403c805500ae39bc0198eaf2fae3ad458c924503c65ae4599858516922aba019c00900a605c40228e6f00ae0154023807901620f942eb80c90066113c6188b4915d6078c2888c41076e39aa019c0330012032403a807b01620f9433487bb01a25b445a740d1801200cc1ad807700ea01e403d8e61033e5ae49ef877e8067002402287b9006613f47c240c9808a0024737805700a605c403a805500f602c41f286691f2a3a0c7b4861502aa12ecb68844f15d6269a019c0451cde015c4ba805302e2015402380b1007a39f47788f631f2a055410a83d70bc6005e1b687f8801302c41f28009288e032451c4009802e00cc0048a750592196438480d10f822f3a068ca2d06b500ce16497290013005c14685ff0cc219640198b4f0e221b8c37383cd2d4600241e3829080132d3c058842101a216ec3118e0f1e36058400440338bae175400b828d06b604cc0198a750162196438481ab03ea02f43e0888d0c860d1c7558ea508b21adc67043478bae079c0588421007a034476885bb0c463cec71b8ecf0092099478393db079a058478d428d802e0b2402280b10bae17541ad828d086e3bd41a38eb501a204cc01980932b86386422f80b7102e22dc27b85af1f423e6c1e2966d0a323c444ba967d1106003a27bc0b100da05541f58e8307ae382c7b44347851a13dcc55428d85920d6c0b98017008a02c433586590ba6175c2ea86e51d6a3aac79f84f70876213c5a0841d08b23a7cb83820d045e3a747508e9b009a29d40998033012617246fe9755051a003cab4834718b1172632c8709035602f43e085c91ce91b9637285bb1ef11b96068835b02e6011405885d31e7e13dc21d884f16825c1c106822f02661c5c2dd8f091dda3c6c707966d009a058437247178bae17540198a750cb21c240d580bd0f8216ec3218f071d9e099479d46e59db6003a00bc2c9008a02c401e83e51d5e03441ad81730dca3e542108717089e3d5461884371dea03fc52b84fd01223a5c10680171cfa012c0aa945f04a5005e27e80b10a32382c00b8f911ec6027cb7784911c751c5e164835b02e61b942eb85d5103a1ff438b8133035600cc38e80bd03cd1ff61e28f968e2f207405882c906b605cc3728f9508423abc068803d0bae3c2c25987fd2d0a3c7c0b08717010e088cb798ef10d760134abb93a28ffb02c41f299d90ff9207605882c906b605cc3728f9508420f9432c85d70baa1c247b881330066024c795966d1ec60f5c40e8e13035607d405e87c11e86223471d81e70916676440f46e59d5e034402280b1007a174c79f863509ee10ec4278f0b0d765c1c5a0820d045e3c7c7788161009a218c9d194672d060a54b5686e490c702c420a841d1ec6218c7b8484f808a37a23dccdbd008a39bc02b805500a6174c7ca8ef11ec61ee457947bb808a174c55e8aaf0c062aaa30ac05100ae02c41f28f55008a39bc7bc8e3d08b2185454f4711808a174c0508d7f120a361a303c07500f6130227bc0451bc111fe082843714b90a3e3e987ec843711fc02280b107ca174cbc786071e9602846bf4045808a01ec03a828f0e22196454984f704351dfe58885810b0a2a92147c669008a02c41f2877f0cb201d4164828f0906249a3bfc6593186086e022821b01620f947aa828f06b606649ef877f162216045a78aa48eff011402b8edb00a202c47b18e3b1ee2384c1eb8d6c851f086c0d2835a808b1eec022821b051e040c21b87118fd61302022ca930efe) (ReplayFast.packedGroup 6 0xeec1d685210eee1f5435283b30fbe0d8c01a83a507460ee415d86d902f6065c46498d7148204d40964197927650ca0bdc03506c60e941cf87d507660eb41d183bb077221d415d82db0eee10bc14d86d3032e05ec98b98db1dae5dba217cb8316a62dbcc698b7c832f1b643bb82bb053605ec98b9499286505ee30e817b05d21e6c5f68c0f16ca2e5c3a5833f0e5658241bb90df1e2e48a44528509282105ee30e82bb2f96567c61c87db0eee0a6cc358c0e82871f543eb803506c60ba435283b3075a0e941d183bb073e0ee415d814302f6065c5c08bef17c60904355874b09c229bc6648893181a07acc1685fd085e5f3a270cb9917c61aac3cf992f0e6a1e2c60b85a106f228e4269829b03d63bcc3fb8c0c832f018c0cb8b170b421c446ca4447807200ec4e5888913110f6681483112029065e0318a4911d24f0c3bb943282f7050c3ea87d7006a0d8c17486a507660eb41d283a307760e7c1dc84e102f665d40cb83d9088e29243bb886b22be4fbc93089630b76333a223c3a3074a1f5c3ea814309a2152c38e83bb07663c3c1cf858709c205ec1ec84468e3b1014a49948e888f0eec1dc86bf0c6a4b0c99285bd25710f66268810533924cac47484310a6a537c27941979e1e1344174879b170a2f9c5ff82410886065c16c8a490a9636549958a4b0a6a17d409b86bf112a30420cbcbe7094a2e1435582bb162e2dac474867d1ef660320bdcbfb02f665d460b417b8f4a16045d641438fae0ecc1d683bb073e0ee40cb84e10a9e04d40bd814330e5065e1dd83ad074a32fc3ea83b306b21f5c1d183b9032e018c2d0813507b205ea0cbcc690f3e305c60a872717c6161c0cb85a11d66512c5ea84470e3a30ca464c2e910d64fbc4b188c90536303c60899b716c923265c18b85336e2d4a0cac7570fae1acc35781950d9d21d6a6f88748e2310c4bfc84b887b3537cc36887486c700d41d283a307b20d8c5b88ba90b02136c5c446c58c46313a314c37b16ad0d8e1d983a307760ee41b186292f222ebc3628f0f00c506560cb81948c530eec1b183b9195661b4ad6959d124e19b21b1c3b307460eec1dc859d0c522ebc03186c517622e9c5d2836317551b163c78a4b1b2918a61d183a5006a0f6416d8b7116ae1a1cbf78b8887b30eb41ec86290e6e3b8a314c3a317650f661d183d9325e2eca1ecc3a3006a0eb41d283bb07b219d43df8bb287b32eac5d98bb1175e2dc430885cb0f360aec120869f0d8a24bc5d29889319a2e8a01ac3a3073e2e841ec803507660eec1cf8f0f0e9a2f0c031966e87b30b6c352803528860e7c1dc83bb07460eb41d9862926320b7416f992f11921c44a6f83d88e230b7c01a86a507760ecc3c78a730e9a1e2c1dc8a8d006a0eec1d9878f0bfe0e7c1dc83a3074a0eb4352862917824c6416d992f026e2e2c17288950e223292464d92f0aa2530c1eccb59177e2e2c3bb83d88c530b7416f86af0c4e605453f977f31b610b42a88ed68c3b1d54357879f305a17f44fa862908122bb43b74035873e2f141dd861d05b626d43d283b3075a2e2c3bb80348c3b26d41d983ad074a0e8c1dd839f07720aec5e28b73178619e44648bc10c3a24cc1418b8a8c3b0aec5b9867911922f04a5892d50d3e26744cc86c50d8e17fc30e861b2a7a60b4c6d802d171636bc19f90ed22aa4074cbc48c9919262724dad9751369288630486011ab926d61cf8bc690eb4f040d846a5873e267c1d983ad074a0e8c1dd83b914ae265cccd8a8314ba01d403c89b50d4a21d451749b580ea01e459988758e6e4db4a8182e08d4b09040f986a5144221d49c189c92fea26d2541d92f13a229761bc898e94af0e9415d8a5d14ae261a53ad0f10622476252ec3a3132d295eccd829b13751f7e1ac947f14811c463a687df0f3e327c611837d1946510c0eb941f1e1e1cd41ac871094734e0473494fa945b2a8c7db4a21a8020f4a50ac6ab12c90e661cc963892cb1e6c4b2497587260b6cc0583d31a8e0314ae1494da6062d8a4a2c397179a64bc4a2894d0b2225d439b962b26da315c672839b1686350a4bac94d0a7e1644a95962b16c6338c1cd8b431a8125363a18abb156e1cdcb15839726da31645cd8c151b0216441cd93d7330a35124a2d92f179a1d0c3cb8397128a253455d8ab7157a1cdcb15936d18b236042c88c1527ae2e6c4b599851bea35142638cb4929b2534c578bd4929b14fc3a1894d0b224f5c4b5890b1c06338a4a6c5912a5525161cb8d150e6e4db468885910a7e54ac68949318e8a6192402d7d51a362012491c7510e6a13442b9490d8b96184449149058c22582a446c6791429222e39792f306fa62ca444c72f06f25dd4173888a904f209c69c48838d0e1ec22cbc743204a165c26392ea90c71a749d8484f909e241466086111985213e65e8cb91975093697e818b327209346fc481f88e611b42e4481d82b2556a40dc5050a0648e23fec7272c691fe601380d48fef5c942fe434b87260d2a04cc09910f906569bd842b2f12501c0ca47c18e7e54223ddc3550f1d1ee6c978b68856f670c1b942b1a89e0adc15847ad82364f94a3c945c8b3316645f34009801235c23bfc0092b6d1dbe0048ecc8d9b002436646d580121b52057c009015d1c8e00499468e3b002478c471780122c92388c0092e611c260048d1c8563002415840a38012)))) (q (q (ReplayFast.packedGroup 6 0x421c0d280051fb9148613d83af22950d460d48090856b09ec8a581770122083400990dd02a636943b188bd23f20a4e17e8293120509ee15a870f243610dc1a88fdd01ce171c88d861d1e2a487c2d792232e0602a486e902f04f60d447ee809501ce18742908a97016d148690f83511fba1c3c90d845f0a41188e19586b686a3554490f83510b8e446c0cf90870e1e486cb8190dd205e038430e972e8b8f171c387921b243e38c421b870f2436188c0be84eb2412139490f864b205e02742d78e3124461b1c19190dd28de22a442385a110324becb8795c31fb91b1e90f85af24461c3c90d862309d64824325902f013a187427e85190a2a43749068111027a21141eb8415107215fca32464b856a1c3c90d8f15086e02a2311cddd210d17f62f6959e8b8f039c070879f1fb914862759208890331ac4a143c186220554a9b43518b5e488a15ad2150b76487a13dd72f210d06a613d8fdd06720834045808f002643740d290870352480417e8e931b521d8c18891c904523694a1c427b841a004c86e80b328c609ec88d819d0332487c900908712060bf44188da91032216418891c90446466432a8289000230f42c280b884f7040c15a946304f60364059801302fa237404b922521ba055c19c820d011e3c54275921b28721e3c90f8427015240bc5138c1b108e16040c1427b81660834045808f002643741178b4123324724188827b2236025c0199087034e148490f920105120becab4858518790ad690482b524124894210801321ba055c90f820d011e3c5474480df0d8d0ad6059820d0116023c081801321ba08bc5a0919923920c4413d911b012e00cc84381a7243e480432a845f090109ee06c8339033a066413d95cf210d036600990dd0222042c38b911a80270f0490a810301b2421c0b482b503364f94bbd819d1fba40bc90f80df06a2104c21b84310856486c904920d02be004a1a8d201061a014c0488351041a397c8fc42b581b2421c15a815d0b8d0ad615a85c7876a47e215ac0d9210e446c08683c1242a0ce42e38833113e0ad420984370872486c91294392f92238c18684fd2a410ad688d85c7105623141e09215020605a40298f15012217f490486230c9613f428e8519241a488c15a84910d8f02a481746238bfa036427945fd82d2014c1e092150206024488d85c71066227c06c90870bfa486c311814d061a00ccbe49199045e4892311c5fd0c46488c90d85ab243d188e88d85fd09fa486c0b4805307824854081809106720364843810d0d8e238ca1c822f168246648e480330efa0c3412d8147004e0ebcbb381b48bfb05a402983c1242a040c048911b0b8e20ac4218f150d9e192c28f85130a3a0364843911b021a014c78a946309d2487c2bb86c513e6188c2fe809314022f3a325d5950e6a192a367c51909d2192a2fed11b2446157c0c145c781b2558c84343c181b2421c367911b021a171c1e091f902ba06a47ee921f08ba559447845c781b2421c0dc890923f24804367911b0b8e20cc44f85fd2a421f6c28c921b0b6e487a3edc7db24451f7eba2902e8fb716b490f46cf82d2066c7ee93e501b2421cbbd819d205e487c9009765102e226c1da91f90bfb0574186833905fa0d241978b0281b3036419594de81b317f48fc8f15022e05a4a6f9353034a1adc1978fdd24364724581804d074206fc36780d9205d1b3e0b2921f01be1f6c90a86cf0d8e16ac91146cf82ca3c5400786ce8fb7037c01b8e172ec917f608b81691e2a066488d85fd2436487ca6f831d0b56488cbb5920d034a3f7404b832309fa25fc9a98053037e139c904845f07ae389c7368ca910da48523e8c43916811efe1108cd48f3f5544817471d811e083420483d515d11c5e0cc90868e235594bb2470f8b72487a36ccdd721b91b4e416976c8d9f139c90446c7883e1064904920d07b6558230ecf1502c605840aa815b243647e486e90870bfb537c276c323064e0c7427685130ae514ce085958705fe62c2290c4350166069c0cc86550a4204041198f1d1c22249402984eb0a66409c8dd9113236e433c8d7809502221414cc5807d2816343a299c03704da083c81c925924ce43c49359123012a037c20c81592f8a141442288171a1d14868c7826d23b1138682a90430e1e4132217c2fd042639e2206c81b246d0e364cd901285372f3c96341cb84960e343d180c514aa4f2c494822b0536072c1cd82d9073e0ee42d281b7026a537c04882a300fe1c145674363991242aa0c4c2f3031251c214dc24b071a0314aa4419784760b0468641958322112a0a1c54d327504b635a935e81474e2c4b6891f0d3617c436380a10936103201ac363006a0ecc1d683a507460eec1cf83b90576028ca5893190286065c0968f0f27a2195c3df8194832f52c415d97910a4206563bb88c8825b32fc0a68b17197e52c4474812d0e9a64bc39a878b0eee018c53a8e8082870eec05183a525aa0ee416d82d9032a050c65541958776028c35283a307724f440ca854f0fa105ee0a38532828752c403199c91872184c5f1412d8ab21b3a051c3bb075a050c29087d50d4a0ecc3ef82db0fae0d8c01a83a507460e7c1dc82bb0eee05ec46482bb05b60b7c3ef812d0c3a63d43cf85c90b423eac00480a3036504b629087770f3e61a446498d71b3604d40968717036105ee1cf814305b6) (q (ReplayFast.packedGroup 6 0x65b2367c59d2b3a153433781cd11dd1b1e34e939c8d8b162ca15452fab3613cc0e6852e801b15345cd83f7001a19445ce8b8f0b1a1814353844312da236424a84a5315e2e62328c581171e4ea4326c67f1729003628a854d173614ec5c9959d171a00345ce85850c9a2e3a006c515315e15f40068b988247048c94e45f38e7258942f9464bb27e305a317c53f0b12131c7018f2113b1188e3aa8f568c3b1d2c2e3c5810ca11716af7947b1c05148603f850383321f9227dc59328a6255c96c92f889ef537c0da44e1ae8e0d8a253c393082f52fcbfc8431018a5644474807286a31634479896d1ad6159a181c5310e0a1344c78949486030ccc31142f78cee1cc42ed417bafbe0fd2044c089011a023c0bd42b389a23922143c397068109f6362851f2985083e2a6806283a3602cb228439315606fc4ba41c38b0e13dc45141718236530209fc3031a5502c6058813f207102c6107902302e2069480680552052014c80a80b111ae0d42058c20f204602c481a802304b6551c8138265050d05c6107902300ae411c02a902900a6405401180790a4a3ea401b827d0332406482a8815022205c4821841507ae117c1f588b9116e1fbc40b81c3017255e4813417180a64054107902304fa066480c8fa9016240d402b904700aa40a429281d109d641440ac83cb002609a40b8427da01a09f47d442878796004a13ec053202a0154814835104da235a133cd590251083e1a88053202a055402b904700aa40a403b80790076083c1339043050e09f480688d70352096c4188df110ca4132143c267208601548148053202a3ea413688d7201a09f627590550b724142133c057208e105402980552052083c01d80b1206a4054b8680ed0766004a0d5c9f12ab213ea09fc0b1075640d2058c05500a640541ec80b1035604fc159900c827f06ac058805500a60f648148213202a055c09f81a5033e408c80c96dd04a5074620a8419208613ac82841ab8672008c03c81ab204e078c0e8828704fe40e417e900d034a0f4a0e8c079004606ac81381e30162015402983d92052084c80a815700ae411c7d48037027e403469282fd107a40e413e801301d23354b38905a827f3ea4058805500a60f6480a815703a2408c0d3819920724064088813f10724fdc48383b900250746058805500a60f6480a8771143d06ae0588053202a055c17f82fb201a40e40d381ab0342408c7d4901920aa20541298845107215fc13340b180aa014c8148213202a055c02b90471c7e390c29285050a16143428490510162074424d8417201a13ac8219055082a256481382f706020beca08903911fe06ac7d4800f0ee2171220bc503016109ee3b1834c83a3074420b883100a6405413d976d201909ee8268053202a015c823850520a20154814821302ae1494275904309c222ec00287191f52069481141d183a202c4029901500ae411c282905109fa0ce40118f850ec61d4cad08521208613acb388ad683a3014c80a8057208e141482884fd00ee0742058c053202a015c823850520a213f403b80b104f5105e02b9047209a105c02a805307b225e480a90290426055c2929361094e299a13dc05500a60f6451b40b18162074613d97188163014c80a8057208e141482884fd00ee01ec826855900ae411c20b805300aa4054814821302ae14943b180b1113a25dc0e893608a4341340298055202a015c82390290426055c292803d0a4202c444e975f03a321940e883b92045148601e8057208e413420b8053202a0ce402a833707b240a41098157003e0094292852105f6409c9b18a511cf6074413f8fa88a4301e42909573204d148681c82ff201a069c82a85bb204509ee029901500ae411c2829051067201543a983370e1a1e2403a892700ae411c02990150a0a414403b84fd2e321d8c02a9029089e09ec81a815704260f642909043082a0f5c1f594411181148603b97190ec601548148053202a13ac806976d1066227c058850385fe0d464ac9026856b22641a442b3aa3a349213dc4fd0a0a41443c2971883530c0c4f840d988460594404401384f6452c00990dd0352486c0ac80d90566421c281921f06a2446c0cd977b1fba0ad4817871124290d4613d914b002643740d4921b02b203641599087025220ac421850309fa0d4491185a10ab6060c45480930fbd140e159908704f6452c0d4921b0026207486e43518566421c0d4921b04f6452c00986d8856706a490d827b2296004c86e81a503323f7490f911b012e0acc91185030abe662a159c27b22960acc90a81a51fba066488d8097243e03640d4921b0026437415a998b00fa156c41c93f71a1e40bc4ef944e856b09ec8a581030026437427e8505241a10aca4d933d2da10ace90f81a90b6e486a0d4d21f04f6452c1da91f90b8e1484900827b229605dc00990dd0352421c17e890330722a24418830d2392206402a8351242a0acc7ee80fb05690ace0598c6f2eca1954159902e86a309ec8a5810306a106a613d914b01b247e42e3801321ba055c78a81a503323f7488d80970352157c2bf922328de13f409e883927ee343c05b902f015218ba0d4c27b229606947ee81992236025c06c81770306211c27588192412117cba09763242a40bc0d48a768b8f09ec8a5801321ba055c21b8433087610b490a9209244a483422c822113aa) (ReplayFast.packedGroup 6 0x25b448f93790cf2076c3938609002a0f1cc1e89670be626e40f782c508322ac2290c7e32c891436395873932fd142e0b683668a07090418f44ef82c6239a00fc01f0a41072e00f81ca897b007c5164195803e0652126c01f049911fe00f847e8947007c7104493803e154203fc01f00fd123e00f8e008493007c12441af803e06ba225c01f0895118600f980e8893007c38443ff803e2a8a1c6c01f0db90d9e00f8a1886af007caae4041803e0102189c01f10d90bd600f8448855b007c539428f803e1bb212ac01f04a9098600f8a6a849f007c1274259803e298a0f1c01f2f49065e00f8a5882f7007c52a4123803e1dd2079c01f14a5032e00f89248123007c524407b803e0d5a03cc01f148d01de00f893480eb007c5204057803e28f202ac01f0121014600f88bc808f19f40cb4025ac5a0ab2010c69b0979007e01089ab003e011c012992f135e2744b1f872f131d009601089ab008e00940f18b45003e1d0c0108079161a048c4c140478042007c3e18050804b007c01087c300a214fc00f85910e86009424d80470b7e23ec96c87c8808f011c29f801f0b22008403b80252e3201d403d84c10042007c3e1802500ae167c960929900aa05ea023c53f003e16440108077004a5c643e1849b0b0215fc029804715c6167c27792c100aa2cca029c3972fbe2512010c02103c62742010c0210196009403a807b0982007c079805311fa23ec9d292d927c20964356846084b32c2456c858112a5014e012801f01e61e9402b8053004214c429d849b132616fa0f1c02500ea01ec12c4021804a01d403d84c103c6008400f87c313a216940be8587003e06444cf8a5d06cd078e3f481e284b31cdc1cb936d3172130a010c01f0f860084af385a483c70094a248737072e4db4780419da6161f12065c02500ea01ecace84ba803f007c06587eb008d032e065801f004a01d403d819d1676130402ac05700aa1b6cc6c419d81962d3400f802500ea01ec0ce87e916a212ec065805700a62b9c595867f03c614ec29f8b0109a227346bd84f114be1d7c1f28a81067e1e020f1c6030cfe1c9c39d8a090ffa374c580858112a2252c2688b150e0e1feca5d85db28522a6c1f2837b2ff2283a0cec0cb003e009403a807b09864b8c3f640cb803e1f8c02340b1a3b20c449184079961a131c57c4051804a01d403d89e30975007e382801f13a2009403a807b322e12ea011c7350f0d007eccd80250936015c02a8053003e279c3ab89c509a25bdc6bd85870a76008c8f4929f0b7e23fc47e890b274a1feca5a805100f22b6456f85e50bc6374a03cc6c50dea1be44dd89c90bc61d9a028c07700ea01e403d8b0480471e944c940219eb6009200fc9ab004a007c029910700ae4a7c285849b0a0a16fc47e87fb09fa666c130401f89fa009403b807500f6007cb8c84c1097665f42d0874d2bd6174c010802307460bd200fc58100ae014c02890fb220616e4862999b004a01d400f802300f6130425d817b0d5e57ac33092fd12b206740cd83a512820962028c58133360144058802500ea01ec06585090a1a14147c584c109761abc0bd95eb0cc208e40f183ff091e124c48b8a111631078e5438ad5148619fc668417b96120ffc56840cb80ae014c94d85ab0b7214fc951948309fa009403a807b09763eac4d789c90a065ce2023c607004b05ec4e089a900ee01e403a807b0bf25c740128313071a078c2c38051016205ec02b92f912da247c023828f02ae0c4463b8997002627dc1d0839b07720b844d189872922096ca5f80c501962a9c6908ef91f69011e03b807900ea01ec2fc971d004a078c2c392f912da247c4b98313071a01440588057008e0ed41d9949100262cdc0aa8211053234649ed867d094626fc72e41e380ae01440f145f99352009431d44538582004a1ccc82f2ed90c4e02880b100ae014cc9390fa83c7184c4d4417b804a05ec2fc86a50d5e078c571868b08a5078e0bd85f90d4a666c012807900f60c4c2fc81e3073227420f1c02502f617e435286af03c61a34229c0350dd1078e012817b0bf21a9402b80510c261f540f18ac5155627ac2298733147e006454241e380ee01d403d80791cc2008c0f1802502f617e4352849f0e1e6444505470f806a66c2352c02532222d422fcc17b00ee01d403c807b2e3a00942fc863b871a014405883a50d4a004c14c89868bf300943578ad50cfe1cb41d183a5073e602c5338a1b150e33dc4f7438d80a202c402b805523ba122c8f14313806a18ea147d241091648ea130c057296a4a7c577940d163105ee3e18260804b009413087e11391048e3978b9a804b048c012817b0ec61e94147417b8fc60982091c9d10fba0982063c3932b7500964d48261004a666c02b89af1376279c4d5858f07fe4a4c24f959d134500962c58261004a015c0288123018e5dc4189997d00ae014c0bd8af6818f0094130812300a2015c029853b0a62031c57e412380a2015c029838d09fa048c252806313164a4a091d99b00ae0144091858116662cfc1ff997d252616dcbb8412380ae0144091417b8eae5bda063c581024500963f487dd13521c141cb992f00ea015c02a801f004a014403c807b0b264b8cb1592d702f6048c063863f0cae289438785f901422ad2387c05700a24a8482b848b25691c1603b807500f201ecb8e46d98daa))) (q (ReplayFast.packedGroup 6 0x172c78b8327079a3b940fc8861105a22ecb8287c71d1a3cd428e96f8879b0c349ae8ee91d890c9e10982191dca085e9ae8ec482bf0f347a6411b80c23954186805b1be617442e583271e92010477f811b118601ac79884e909c6057c3718ec5042e3c5c17f81dd329a4cda08dc3271e92018472a8df30b9620d442e83cf1d1a3b2c289811b1e6213a40af86e31d8a011478b411b8236575479a8ecb09fa173c2e6806b082a5baa193c32700c239541ab8f3100d622e44618835079e2314746831d1d950f3e02d956286af0c346f985d10b9a13a427186e31e2e08840fc8ee5065a0cd42b9432780c2395402d8df30b962184434882d10aa22ec466806b1e6213a427186e31e2e0114762815f1e920c7476595631d190c762e785cd09fa147479a841b0805057e21980412ce2584c117803103920d5c77e960e80d705b42e785cb07da0fbc73287c7082610842278f391e6a3d24081979f0a3a0ab4aca4061861a37cc2e885cf0b9a172c030815f1d463d0403581a509d63b947038f3103f2117c43088bb07dd01860308f171be6084c0358ee482bf0c3402d8df30ba2173c2e685cb09d63cc40358ee503f2218442f88bb10920fb403481ba80d70cb419a86b680c337cc276405b9be6016c751815b02c605840aa8e551e7a3c5c73884ed00b63a8c0aa8e7102b6395408b81631e7a01b42e785cd0b963d4cb2c84fd09d63cd4ba88f3080b7016c0308f1702ba055c72a94df1ce101861e78f4c80b7019403585d10b9a0c3402d8f3d02be05640b28e551ce23c5c0cc831d064a0c9c7468ee503f221849fb8df3034a3d0470380972e1e139c798405b88ae39c40a98e5500ca018402d85d10b9e06640d28f411d1a381c08880970fde204cb8784eb1e61120e0cc8e8c88af0c34030805b00d617442e785cd08ae38b424181090236045c7468e55013a05743f88f1710c20c940fc8ee489070c34036806b02a237cc2e885cf0b9a58dcaea935309fa3cd420188cb10ce07e4241445780da01ac0a88df30b9e173407a87f92c6e57549a984fd1e6a100c465886708ae120e7728325065a3c5c35b815d1ca9115e2e885cd03ee07e414a830d01a6009c62744018fd6189c13943c38e9e1fac31395a0872b53e44558568804319ec2cd874300424e544b6891f0a22087c21f869d11b2125c071849507f2013c4688a9912d21fec2c2819d13d226042a08f32871f257c4b6848327ad0e2ec7d85c286df52549af8d30852f10fc34e867b11a2236448f892108d246e414b86c6869708bc06542eb8d8e0bac4974319839664d4a6782db06960ffcce142eb8f32110c43142b38fea5aba142c69d1219028e26b82f30ae5014e2c684a900410036006839b0509003605193c50b46228c570992f001a18d41c597df28c60e6c1fa80532ba20e7410583bb076e0ef403f81b3143a1f645038e8b0c0d028e006992f0ada0bac244838b2fbe2b849e282850d36028ccc387c512da247c60386bf0cee1a6c6a586c2814764bc2b682eb050a1a6c006848907165f7c05182b30f8a25b448f8319325e15b4244869b0f8a25bc4008969274a25ac485896d123e23441c597df06de582c688983319c50dbebef80a11d2219ec220857f0b86594c2b581b90166324a18ccd751b821824b0542b38b1a2fda051d3c510f60bac142856d01461cdc1e183e529290a16006992f0ada2b841428639181a305439486030d4229bc720428595c23012051c00d325e15b4175848915c218d41c597df0e6e1e7429d827d0566145c1ce8abf014630546068baf0c721f144b6896b12d225bc9bc941512164e94400828506de32ec6bf8b1b114207ccc75857f0c1e1834380819d0b820c64255970c86df180c394987f314e4422142cdc32fea32ca051cae10ada00341ce8abf0a7664bc175848901461634b15938912da21dc49597f317ed028e175879d0e6e09f4159851700ba0e2c38a851b001a64bc2b6848915c218d4bef828509d60e3c3de97850802067c25c839515160eec1db80a10146244469392b5200a44240ab8772850b2b84006838b325e18d4bef946307760ef41db82850972244449e8d27140e3a4c17e8cf9195d0ace175879d0e6e13449e2857305e60acc2d28a0c85671e7439b84d10ae60bcc175827d0a9600341c597df15c24f1428a839d06de29a456483bb077a0edc0d987d9154221ec303857b1dee45d2006c79d0e6e115c268875b0ae60bcc178838b07365f7c570992f25ae195c00685f7011a152c0a382b2801b0e2c96b865708ae1d6c39b84d10f3a58ac59e94630ae60bcc178839b2fbe2b842b693c5011e021c045839d0986051ca4785a510f60acc1db800d0af646c491f82fb24bd181e25c89e50af630d22fbc63f0e7a536a22bd46307161cdc1cd8ae1325e4f1496b865700a65e14ae8839d0e2a0ef403f8f2714f617da029d3c511461cdc1c7992f0ada2b840be80531a46115c5d58baf17623ab4a95445788ae4f5c3038969088215fcc2b4457982a30145f78bfb1732172c39484568c0f2ff45b08b932bf62fda291c7270a7e148a2fcc72f0e4e2e6a1fac3232986053c0a684f3005e02341fa45e5922a18da291c58f2895102e2c0864486371cd42d084d10a9a09cc787831b0da2148c20585348b3f2e2c00a8b888aa333e45cd43c78d76105a162d6450872602a0f7c74130be) (q (ReplayFast.packedGroup 6 0x10c79e85cb0b9e00b45634045adce56d40224043808639540308f39086e005c738806b1e2e05e46d287831e9901ae0218e55005a005c73885cf0b960fb43e3955f2da6108479a830d062213f47a4934b1dc9018601685cf0b963992021c02d0b9e172c0218f4908420fb2021c02d0b9e172c1f6806f083a105479c8f35008638b407c81311e99010e0b980f31dfe10ec00b8e7100860bd45a08f1718ee3b92021c5d10b9a03fc70380431dca0a6441381f6808703fc70380171ce2016c2f7974d187200c427e96bd1c8e0c3414a844d0281010600b8e710ba217340b982f516823c5ccc48ee4805b00b475188b9106e005c73880411e7a018472a817300d603b4077811b00863bfc79c8ee51d1a11fc1e08f1680d700b475188bb1096005c5608e7080c3230c41a80171ce2016caba4049843a087c78b974f1e91011628283a68087039c0cf8e06808300b405c8ea2805b230c41a80171ce200b4bb68e54805b22e401e80171ce2012c2e885cf034a06647038e8d012e04443f74017808a052c022802d02e23a3408680171e62016c2e6952109fa010446383a71e6a147479e95a30649010601680171e6222ec192806b1e7900b6751804529be395400b8f310b9a00b479e841f0b660f347a288b91186231441a97052fc63a3408493c11b5e13f42598f34805b0114a6f8e55002e3cc402d85cb189e530c28e810904ce3cd200bc045002e3ce40168ea30b7a16d479e893b1e8900b60218e8d008a537c72a80411dfe37cc0b49521298200b408e80d51e9201240458f1710b259c4418806081ab0114a9084fd02d2537c72a803900823bfc00b8f3901e2173c2e685cb043e109436083270c3e3cf448d85b1118a3d142018f371e69022e0168e551be6012478b821d03ba59c47624061adc63b12024c4dd0db1010e02280171e7205c4b6d80d91d45005e0228df3002e3cf4274827c802f10c40208eff008a016c0248ea30086022ca6f8e5501aa05ac78b8061043a03b40278419002e4d8427e8831029e0424bf140178b9e173420c801681ab0114a6f805527ca03fc0d6408b807200dc72a8e0702ce03fc02a40619e6a0f6cab085b31e89010e106808b010e0124751843100823bfc02285d10b9e4f940a394df1d1a009c0848e55008600e478b838d146a3d247728427009a03540928e2d013a1fba024c43100823bfc022805b0ba2173c0b48a6102e2040c1068e8d2982537c01381091caa00e40218f17071a28d47a48ee5084e013406a8e2d01c6027474340439caa009c2e685cb00863d2411787d11d8a3b9417f8853052a0a640698e2c808739547468217123a20b4bdd4041808a010421880431e2e0184751816914c203cc106822b1e923b140248f3d042e247442a81dd0297537c72a404982d201146f9804902965d4c3248f4c80c301040218f17008a05347a98e5501723cf42858dc9041a08ac74680611d89053602080431e2e10c402481019e7a02e62dc8f40809304140b6850b01e63a14106822b1e923b9405c8ec4808708c4021404180823a8c79c804901b316f479e4079a9363cd2024c0411d46057c78b8f39008a016c2e885cf02da10cc03c8f4904663c740658e2d01fa01247038037012a03640a58f5302120acc72a40d98b9e13f428c851d1e8a3cd473988292e7901e60b680ef008a016c2e885cf0442109403c8ec50456015463f80fd1c5a381c02480372b7e025419387ef0212052a03cc221008a00ec1938dc91ea63a3472a8061926e0772020c15f1e2e01140308f3d0866010403c83571e921d641158ee51d8a530c05cc03b0b9a172c18e832710b6232a030c10102d2057c78b8f3900b617442e6842300c23a1402a8ee5041a08cc115804d1e923b1410b803b123623e446f807110be1c7c07281f71c0e38b414a969280c3108c0b480450b9e173421a84291e923cd410b891b118a100c27e814c808710c40828042808b0c840228ee500c23cf418685d10b9a3c5c10981f910c222ec05c83251e6102e678b80451dca084c18685d10b9a07e4430885501b239540ee8ec500c23cf443488f9042e3d2441693f700b6584cb38825b0062583c22780c50252381c00580b883bb17442e582ff03b903660308f3d1e2e0c342e885cd008a3b9410981f910d223e410b8f4910c24fdc0b3832d1e6210d47a085b91d4606640d28e8d1c0e00dc06c8233045e3bfc6f58ec481b30c342e885cd008a3b9410981f910ce01340308f3d00aa298406e80d91e710cb618685d10b9a011477281f910c222ec0308f3d064b173c2e58ac6808b4d7402242298b723a8a022c0611e7a0c9478b85cb0b9e0cb419a8df3008a139c798841f07da230446f82171e9222ec425816700b63b1410c83cf1d4608a406e81ba845308a451887d11e6a3ce40278718879f016c0d28f411c0e3a2400280dd0fa23ce2022c3251e2e018479e830d1caa011444c891d042e3d24c8787e71d89085e2e685cb0eca08842138620808b395478b85cb105a21540228216879b173c2e583ec86af089403c43278a3a3cd4027805b063a106cbac411b81de03b479c8eff044a0d9a030c0611caa0c346f985d10b9a046c75183cd09d2138c3718f411e2e0c9c6d482ff1d8a0f3c0fc83571dca643c7a443cf90c220b4b828e8d2e0616bc7a243cd86423cc408d8ea300c2395418685d10b9a) (ReplayFast.packedGroup 6 0x44403e883927ee02a493590391a1e31f2053c19900b101c60cc912280b7069402cc0a700b2457c080926702e613ac92a926b0b76498407f805b0842105493889b324b1016e080926702e6029c8af926b0b76498407f843700aa08342759255007a0164017800f21e205540258071118602bc227805b07d649641ea970a815f0404933915f24d616ec93084372b86029a035c06b24b1029e8af926b014e16e493340a789d649548af926b0b7649847f6845f0366457c073800f21e20554bde83f12071016602c915e80d70c3400790f109d64954210927126965d3c0584041a2be00be07380411fd9003e017915f001e016693785af24d500be0179267001e49bc2d5926a809f06947f6402f9ea200bc28e851f24b201ac21b8a61041a0164084811d022e175c84c92551c9a029c918815d077204a40098415009e20c49b0809f01c66482053cf51005e147c02c811d0bae4954035843714c2147492c8235045a089c93891ab23b25f1c2ec85e31805016602c94c080d7003c9378061a4c216b49354059805e003c937805903360e8c0c3887a80b349ac7f68059005e003c93781b500c26684b2b85ad24c10186017851d24b2003c937977b0b5a40e493084912aa610dc2278f0d31225e7a02ccf51060100be0b48149023e003c9378ecb29860e8c2bb88a2801f362c07c800f005e3fb407483b9240100be007802f00b24962017c0f902d25544bb59039005e039407a405980c2495407c811b246204f400781a522464264086926724d60164900816502d23684930818d01e646acc358e2280c303e408d9231027a003c0d291232132043402c920101ba3d446c98475015e2a7202cd09900b201a44599039014e5d12007d26701f2003c7f681a5027a448c84c810d023648c40b2806124b2013c20c880d043a0864900818d2355018609e9123021a03e407d811b246205940b4955100d61494406820d044228c4938400f823648c49338165027a448c07c8169001e4964294806b2ed60c8c017810921325584930806108b6495406a80d91019003e08d923124ce059420c8037009e032c9b08831027a448c07c81692ac6426419184fd001d032e08d80d8801f49ac9338419009e02cc01b923102ca284c00788e7102e364c92a986b2d4a040c07580cb045e195209ec11b246203e40b48ecb02e25c0c0cc8529061a499c385909924b200e4027841903363fb4bbd903924d6037c6c98103027a15e4558800f30d6506c1a59254827b08341108055087249c208dc3b501f3457c08d80f924cd046e08d97030361046e08d832281b348c410c80d9235504c640b88b700b504960799270823714649338101a2be03e62dc926a80d7108c03580f5aac24982075c1bd01e5027e91888591fda00dc081801301d208743df936124e2105420c925524ce05dc0f18761045e47648d586552a5213aca0d408782a2055c0a98055246242641168086808303b40709201207229f40709039013e03b490080ef24c203747a8846f08ee010206cd231042608848ec990f24e1035602780b9a9364962045cf5101d6037c93080a92071021e8d5822723b208d4938808f00ee004c01d820d033206948918fed0caa03a46f2881710ae5f0c92a879321e213ac770926680f30a04cb5406b8832107c92c83db24a90186587956280b70f5c20a83ea8093113c6774043a7ee2472020c2a501a500b6268852e802f005c73880791caa042c0168f3d008601f441c80171ce201e43698e54805b0124716802d1e6201042188df3015101262e785d1002e39c403c8e550216018402580871c0e02543f8883910421fbc0458f350082016c03589432d6a34e41fc830d052a1c0c0f68ee52c0e3b1402482191dfe11fc78b406b802e39c403c8e550216018402580871c0e025406f806a8117021c70380171ce201e472a810b00c200b4798804b0ba2173c1ed972509fa022c71680952811022e05c802d1e620f6c0438e0700825c2c7a2972509fa3d0407c97e7089e022a05cc0871c0e01040168f311be6037407380e901be5f9c7518eff1c5a11b472c96cd0c85022e03c8e55002e39c44a188390b5e4fdc751973f0171021e0168f3119b6010203cc02d1e6213ac79e8f41045201e470384830086018400b8e71009617442e78111012e5fda03ccf410b7206947514061805a3cc401c80371caa381c0d28ea309d60402020c0411d463ce42dd8f40808300b479880611e7a10cc79c80171ce2012c02d85d10b9e05dc0458e8d022203547038037012e1fbc41580791c5a03d402a80412ac6395203cc0171ce2044403c40418b9e174400b8e7101163a3408880d51c0e00dc02580970fe2218479c80eb005a3cc40308f3d0866016c043820d100e01042128f4881ab03540d28e5481ab3d0400b8e7101163a340888f390096016c2e885cf00720acc049809d1c5a035427e80d90b5a3d1206cc0fb0b4e0e9406940d5802e5b4c738408b8116018479e802d1e623d0400b8e7103323954085817708663ce4025805b0ba217340758711025238b441580f52c96217c02a8295041a07dc4068ee5084a1d847a440b9aef63a32045c19b1c0d01860308f3880f303940168f31002e39c4025805b0ba2173c3f8806b1072122c09e8e7f1e6901ae2e885cf28c101862db8f40808700b479880171ce213f42828078805b))))) (q (q (q (ReplayFast.packedGroup 6 0x269425f8355325e035419b80190b4e015418681af10f603642758779053503660f4803281ab1854ad040cb872602a63f583550ea601c41e983ff2b41006600c83ff0d5e01c43f5962f00320ed403887eb0dd6595c3c7401981961fac1cf80d5003202a43a693d3097e0c6a05cc72d172902a6c9783a5073e1d343f593d307460364c3485d305c602a4a1280b916e62edc5e08bb9177617941e440b98f3602e406f8bd316ea2f445e5874903e60904561867f0ffd037e3cd868501be1bbc3968c0316fa196c5f040df8d0a53d43db88d504822dfc5bb863716f102e66048bd9170a2f9c9dc8681087e285200cc73501961fac357839f325e074429580b90e6a032c3a687eb0d5e16145e88b8d03a200645ad40d98b0e1d345d98b7117462e845d582410b0a1cb43428a230f6e255c38082e311da51142e98ba881ab0354357839f00e21facc97837507a61ddc59395f91a8e03fc18940d58e9a1fac1ae835881971fac03886af0d1a1ba425b962f0c6201443a6863306b2123a05cc74d18122e745e3801916d502c608586a2815f1c345a540a98e1a322a053c6b30c45028e09b840c813f0314124408b8e560aba043c7a30d250206357852080fb1e8c051407987b240d2038c2df05ba01c403bc5550aae0152038c7eb05be0ecc3c782ad2f1604d4266406b92aa0032032cbb30c522e82030cbb317120de45d0405b973e2f241bc8c1e809f42bc17e924a806744bc859924f006646f2022cb9b1ace0ddc6464041a19e09b47d940398fc25692015c43b1681003e01c804100720374007903928b6013a007c02f24ce003c87880450a0a496427e803900d2019c015909902a603940719261240210ac74c97cb00ee292c35d85e12aea49c4c3593a0809f554401581b48073003c878802b2132042c0a98129005e499c00790f1008a141492c84fd009e4984211802b2132054c01c804b1ea220c49b0805b246214cc109821d044246ac8ec920124e2071c2f78e470bfa01e420882a10b91016e00790f1009600ac84c803902a600bc933804f24c2108c4189361105620dc022850524b213f4a1983cb0026087c108927123b2358c9a5404f801e43c401590990216054c027972d22bd013e0279259085600bc933800f21e200ac84c810b02a6012c7a881031d3212ec346844f008a13f429e949b08125f2c99e925507aa1ab438e8ae907d6172402a88c302ea20d4918812b043a0884a0d920124e209e4b09404f805e499c00790f10a0a0112017c04f24de00bc030404f805e498400790f100564264085815300b60194027964b033640e47f6871124d5019602d800f21e200ac84c810b02a604a441588432da613f489181b52d5a40e4a3788a880b7013c14a800f21e200ac84c810b02a604a44158dbf00b6066c7f68d392ef640e202dc00f21e200ac84c810b02a604a44158dbf052a00bc930912300b240e4aa881b480b30394489404f805e498400790f1005642648af80ef1c0900be017802b036210dc0159099001e43c40bb81031b4a01449188437020605dc02a800f21e200ac84c810b1b4a1d8c02791d915120c44a0d9735045e49c2027c7632462015401590990446388c8d5402f805e13f4022402f886e003c878802b2132042c0a98039009600bc0bb95950206066c02a8fed009e01441068129011649644188cd5024a027a017c00f21e200ac84c810b02a6457c017972c809f10dcaca873507c101160159099001e5b4c878402b80b201c400790f102220114027802b24a9013e02d800f21e213ac93396e7017100ae02c81a51fda025c01b926b008a003c878811100fa4984081805b02de012c22f802b102e013c933843700aa022c043820d134e04ec035871a809f01f49308059034a3fb4935845f0206016c0b7800f21e2012c0ac96e7083e4964215805501161c72015c45f00fa498402d800f21e25c3cbb1806501d240e409d9201009e499cb73802b24b1013e03e926100b2003c878843708fe0d5c058404580fa498402c883927ee0114933843709d6495493581a51fda025c06540459072003c8788159010240e40539255083e210447588bb022201f4930804f087210ac93892590a0a01143e386030a91013e00790f102b2020481c80a724aa107c01e883d00b201f4930810302de012c02a804f041a4d82027c0590116013a053c07d24c23d4421880a88103016404080df009d020604e800f21e2056441e88251072044402c807d24c2040c0b7804b12260a54040920101e649c4a8991ab04560154218842b24aa496401e83d7008a393c3f885e123b207041024081801e43c40ac882500b201f4930810302de5eb48ec87d124e2109c10f8a27009d01f603e800f21e2029c89181110936016493581a509d63fb492a847d012e5d0440988430306156c9e18bce80fb126c6c9405b80b2066400790f122460444057805b24aa13f402c808124b206947f6809724d6499c00790f100fa20e46c993f70856032e045970e8103448c00780af00b649541eb90f10222499c27e8059034a49ac7f6845f00fa22fc04040af80b6495402c854b24d602bc28a9259033206948918fed012e117c04581312e1d02be02c807124de49ac02d925509fa016400790f1034a3fb422f80970222157cb78405b89d6016c7f6926709fa01646c980710862003c87881591ea2) (q (ReplayFast.packedGroup 6 0x21c40da80b304ed04c66288cdd1ac21cac30881d709522b6c34e8d50807b08fc1738377023e0da46d388a7087e1a7401e412bb15e65d460c41298e6e134c1a084f902fa0f941b4988d0bbd049633d843f050904861cb97df32ea2f6a08fc2e71a2e08fc1bb988e808b21bc38385cb047e0ddc97494fd284209dc35e845518f50036c9794630fba047c0068ddf0b9615b46b3962b191a08fc3cd87e9182a36c434e8121279e229c1438b9b008a05f4a5c4121b25e518c08f87dd072e5f7c6c8411f823e58ac3dc411f872e047c00694630fba169c2be411fb25e518c3f48c1532a64e6c4b6896925de047c5f2891f001a01acc9794630fd2305433e87dd196217fc5cd960914422f0435a98e10eb658640fe829f080e09646a281231d61047e60a9953273625b448f811d8cfa2e0c62a8be4822f17fc5108200807b0ddc00b8c7a801b518c3ee992f001a1fa460a803d1b9e58ac1cb92e31b2211046b38c8d17360114b048017114e31ec34e8db0807b0034c9794630fd230543ee803d022e58aca31992f0fd230542c6939b023a64bc1cb97df1b022adc55d8d45330a2e6a08ed92f25c6316201ed92f28c61fa460a869b0cf612a408e858d072202842208a030afe199447a88d3007a1084a45835108d2159c2df92ff123e02cc37e80e702c630dc55482bb043e08e412e88e7260a281208ed92f28c61fa460a87dd022f045cb158c75330e4e6c4b492ef2c122e6a08dc0e904d2331a08bd92f001a355a086c9cb152226c2084c68925c1038e0718df681ff2ebc3088baa817b19e4221869d0b16357c25286c7313e125c24a85bf0b86087c071841b09dd0286220857f0952118c1a8404f809e0014125819b034a4f341b9404f800a013c1cd824b0312066c05e81a52ba20dcc390870d09ea13545069594809f0014125804f03360dca043d10523ce0c44924404f876a1c8417982f104c21c340028715325e0e6c1ce96ad077a579425e8789155a072c1f180fe800b02b4144935d07360284027839f04963bf40438109073a06240db81b3189e153427588a3179e479c90e900124d23634108905302420012084c3bd04960a241da80a102ee4d74c3e8e67021206fc2424109873a0a249ae80a102ee013c05681bf049661f477e96f3073606240a38087015e0dccb2580fe815b064412a40a181420ed41258289014237341b9804f073e37b4589807e814302b40278109021a0e6c08080a0821b0a2412595d106e661e411798448213013c12583bd06da0dccbc58199099902b6125987d1dfa12e2050c60b015a0e74144935d073e092cc3e8efd28d615ec61a819110f5023e10e82132389013e125804f0e2a0dcc084839f30fa021c050808e800b4414800928923024abc0aa8004811f092c1cf987d010e1fb4125804f0e2a0e741cd828926ba0dcc084839f07a605c4b25800f002604340c8887b2166023c885410d801e3f9c8e88d8d2069041e859910b249e023e3a391ea809f0e6c125987d0512399c9ae99670c6a023c0278109073e021ca6f810704aa04341de91ed24a24b2c88692c922620c44abe4107809e092cc3e8109073e021c050c1990219023e125987d1cce0a24047935d32cd023e125987d020e0e7c043824b30fa0a2477e8109009e0e6c3f68dd526ba0f4c0cc839d2ba2213c0f2808f2f3e046c1f480a0809f0e6c125987d0512399c084935d32ce18d41cf8087022e062402794c10fda03d4886801324a247b43a390b4809f0a24733824b30fa04249ae9967073e3bf40438dd5020e1fb407a839d109e046c0508585009d046e5d78cc529d2303208bc24b30fa04241cf8087021b1fb41e9410995660e6cc7e83b51f81041e2a88d00820305c4a6f81b681ff15ec5e78f6080eb01d407f80350b4d03fe16e817306ce0eec1dc866c80eb153c2a5807481f703ec6cf85891b2d03ee2c7858b1b6d03e6a66837e8013062c0c89909001103c607880e91ff103d63f6800e81e708fc18f40eb8bfe1ca499a40df85d21d1440240d5ab3613cc0e685f4819718149c989188187442c6e492c080671fac01940a9a5e62d82019c3a1325e0e6c00c80cb07ba0d541e180330186032c1cd992f015200641868763183e2f1c1ba89470482229c45293ef0e0e21bc9bc897101aa3024443837501be4f842c98be681bf1cc417389b719061a0c0eb99832a4903562f58b308067030c065839b01520dd400c83550ea618f439780d50e6a11142ab95a112f612f42ff80330d1a037c075801d29f60b9c2c2930f18ba2bd46c240eb9ac231446a485850479037e35483e7101e529206ac3550785030e1aa80c307860352061c0df0726030a06fc0710d1e4d5c00c992f1936327464a8c970e5a4dfc18c8c908187030c1cd8b7301b30de400740d587362dcc5b7992f170a0de40078b7d0c7a2dbc1cd8b730032172c3978375170e2dfc5a986a10e8208fc50885372c7a334421e8b7b0b0e13142ba40c3b25e2e12019c7eb097e1d4c1aa839b0a9a07a418680190e6a169c061820506521a642b987cf10f6139401940c380321facc97854d00e2269402a85a701ba12fc3a9835501aa0cdc06c96ad0186068c0d78bcf091a21ec927918123ce2a9c88240d980321fac1cd854d00e2269402a85a706aa1d4cad08735097e03640d0946b020e398c364866881b31fac2a6875300e2) (ReplayFast.packedGroup 6 0x3d2133c8a3061a0c8c27587630aaa0154106826700bb017400942679fd64484934922d23fa494c87780e908be5cfc0ab8b5f102d017645185a300ba493c897910b251a4b1c803821d02ae03a4134845f120e2a3c40b8413113609ec2ac4261851234a432a8c5682d30a2429d80631a52195462c816918ba1c9c2f9406f80de1514749411ba49e401c08d910a807f05cc1b3403d807a00fa12ec03d1b31043601e810c81eb00f407a4061807a0182032c03d00c9095601e8c52849300f4325423d807a111a11cc03d06b508d601e82b8846300f4526422d807a1dda114c03d18c5089e01e8e74842f00f41ee4205807a3132100c03d096907f601e8bce83ef00f429541e9807a2ce20f2c03d0f21078e01e8dd083c300f44e741dd807a272a0e8c03d0fd9073601e8bf2837b00f45f341b7807a2e120dac03d176506ce01e8d64835f00f45ff41a3807a341a0c3c03d178d060e01e8c1082f300f460b4175807a323a0b8c03d173905b601e8c3c82d700f45ec4169807a316a0afc03d16d5057601e8c8682b700f434b4159807a302202dc03d00b505563d084df1de505465cf837d16d9053e01e8ec0829b00f423c414b8c7a4eb204cc0992611052635882cf0baa53ca06fc03d17fe30045de80df1751046e0ab811a826300f460f407bab4224fc03d4103b1be040c1a941278d320bbc176844a823b129433240ff847621bc2288274814319ec05040f3a496490422e8fe681b74b1c95b845925190356514981f2469010ec70961903fa299201fcbff0b32307a012c04318022ed400687270cf2036c5ed819717d204c45e48ae5173e0e0c34e83792eea171401f802512ba14ec5c385ff078a221c35a8307024e0352071c1d51815036e5cf80db170e2ed40068197299e2f2472d98d31815036e33c8b9f2fde065c5e440438086036c0068ba9002a2ef434d87a5179e072c5c9850d16c1036e0cb800d0e4e038c06d85f281c71aec30880ff002a2efa06dcea90d364e244b6891f0cf216dc6c14043801a1c9c33c87af30ba255a006c00d183619e42fc8043183a036c3d7895725b2038c5e2839d07366542071c043183a003460d85f90cf2036c3d7895725b24ef45d88b9b03b60e845c140db8086003460d86bb0b0216140a48bfd17ae2f1426992fb173605f41bc80f3072603d2021c00d18361aec1cf8bc5008616042c28bfd17ae134c97d817d094e03ca021c39f178a1aec0068c1b0bf219e44e189c70f5e257c4ab896111a2236448f88ed1002052c5f284a50d8e32c405e821f17fa167426c83a53102590c5c180db023a2f5c25c8b693152378c9848e350726172c2e680170842038c02186208297003460d85f91386271c5f88be501af19e43d789611002257c48f84a50b1e1b1c65880d70b86087c2138541320105262c0819717f904f60068c1a826f03141c981b3036a0ee4099809e8203040427b40c1851603040f080548263394c2508ebe82570b9c39594108253191c44787c082431a7c25640f3982a2e6c5b4867901e5009633c80248147028c91b90e90a024382016d4df005a0fd208fc1730121045e44c834e81a309fc11596e5152a35f432140cb88721dfc260407f82b631acb5a406b834201fa01ec06b072e6244065803d001a04840688cd9159a25b448f97df19a6241466b40d1a5c6003439581212c56624401e80cb0b1a047c39c81290afe110406881171ab6312c3408dfb07422dca094c1171a850486b159891007a032c00687372fbe04840948377129a2d6cc748b6682532e343cb857f08822e645ca8b550d360d4411f987682435f7cc4880cb024204a4672857f0972337c92e4129824200f4065800d2c5662442c68b4316cd048600b97df0e6e58ac065800d007a1ce43cb869b159a25b44b589690e0e242c97781290e560b9ca0884c50242641c4a64129959a25b434d801716aa2e342208c7a824308fc64083688197624401e800d2c5604a4bef92d70cea048467a8cf3019633aa090c72b024235546238d3f0256354a090cbfb02422d8c0658c5e82431a6c3cb8137047e0ddc6ba801702423672094d62b026204f40a492d7050e19d40be8b6705ce0034395823f06ee30140eb8885024e04a20a4d62b05ce003401e87390e6e134c2be82870b0e05f49eb896d12d625a4383890b25de641ca5e8b62827b58ac08f8bc3022e161c2be4117801a00f439c992f0d364f5c4b68707123e04f45b197df1a8230dcb0582c1022e2dca09ec03d001a184468b960b2fbe3112098c00d007a1ce45cc8b952fbe15f434d81310c22161c69e87c4826358ac5c68bb716b604dc5e8411f80d600f43e1992f001a1cdc2cf811f002a58ac1cb8e5b26da2efcafd8c84823f26540358ba1001a00f42cf87370f8664bcb1583971cb64db45d5811f175d04ae30881d70d3612a456d4125a98251e41e9411f8d360ddc173872b03ae1bec308811f10a22b6c1a282cb022a12c42578d2e824310fc96f860481a31bf437f80d0807b00342b6812132ea04acb15839702624b5c32e812519fe2d8c1bb84a90d76113c25c803d24ba05f42bf97391b8d0496090812b001a15b4cba962b0262049461f8c671232143c4998c291216593c1d08c42824b04ac0068121095215b4cba962b072e04c43cd823f024a33c409bc23f0c220b9c1bb8d17023e0b2c487817d024e))) (q (ReplayFast.packedGroup 6 0x4761c387a302f217fc023813106ba1b5404882f305e25eac224960b02d501cea76807280fb164c08e407382e2061c17381590e62189c0bc86770bfe011c0988797036a1d149c5896d12d61c1c69b85db098a0f9439a84f0808f0e8c039937900fa05e41d281b7036a07240de8073123e01f40bc83a5036e1a7ca5887e1076200d409e8047035e56740b5867b09521b0c053c61102b1011e1d281b70eaa01cc03e81790d66011c0af80250b16029a0e8c919004906f60da807326f201f40bc83a5036e06f40e4c1832fda05620dec07d074a1f4c01a801304921f5c3ea858700e605e41c981bd035e009414f841702d506f603e83a5002609242c38025014f01cc46c807d02f20e940db869f094a0a7c221816b092a03149e483f705120724a47407380fa05e403984a5004901ce1cf8073114e029c0d7858b0049029e1d180a6818f07342c78024814f061c2c383a5036e06d49b8817d2e3d01ce4da81bd014e06bc1d2807d03a20aec12480c707260314ac8807283a30e940db807d02f223cc01284430482074409b817d0ade1bf4175867702b1074603e817902e20e940db82410f360d8434f815f045a0efc0ac41bd814e06bc1d281b704822404479807d02f21a7c0b581fd0cf6233c9dd81f50b7e170c07382c11bca058c54b41958b3a1f841d1986729621eb2053c07d02f206543a685d30e6a083c26986cf294e0b8c043949b0bfe01f40bc820f0e6a1d341d281b70fc2363cb3781b5014e0ce4a6c8182832b009409e895100fa05e40ca816b30f6073417c8158832b04f41d281b700fa05e4287815880fb05641d181b5003204f40b8833f00fa0e7c0c38195074a06dc17487e304ce1abcc6989dd02be060c347839330160204162862b020612ec0628072832b5e4409e81bd0a7e06520dec3a32f2201f40d7938502e204f40da8e0312920cfc3958799039a1624263862f10223a3c7c14195a70a073203ec39f00fa56742ce8159039a1abc97e817d030e0e8c00c87e3074a06d409e81b70e964dc401a853f0e522294b17890b0bfe1db4054c33f02e101f6357807d32ca073203ec07d02d60e8c00c87e3036a04f429f802502e2127c19f92ad248e637c1af84ba80fb05ac0c386af004a10fc24f9869074600643f183a5036a56b40db8035124e1aac37493f31ef619d411689648043009435d85a7094a00840e68bf50f2a19e452d93ad17d656745e684b90b0a3dcc14b838e8043009435d807d0de21bcc054959d097206543978b9f094a00845c641958b1e129434e86bb032902a603e80a902e21cc40ac40a980fa009439680a9272a302a054c67912d209d45fb407d8d76009403e81bd111a300443c991d03fa25a43fd81751726072c05441bd83c6129409881af323a131c221991f12da25acb06834703fa060c0be81710e0e04dc0af815932aa37d4a7e81b7307e06d203ec0250b1e129434e86bb2b3a12e47bb8f7300fa0656098816b323a19ec21f999d12da4adc490818311b2247c0e88a6d092a1b0c0db83f71bb101f6ace869d00fa21e44eb89d301ad01f633c858517b6065c1828b8d06f207da012c1bd050e01f40128bdd05322fa40ca85a710f256742c28bca804b0a141cf81bd00fa0a6c2ad8be90d3608dc1458024846f0a6c0de807d0cf20a1c14287510e6a1534af58087046e2f2a14dc19505330e7c142428b87360a120cac07d050e06f45ef8581317e255c96c87cd17d101f614582990ea22f8c14287a30e6a19cc491807d05e20e7c20087eb28ee06542d24299837a0a645ef858117ca2f8c1438285073e2fa41ce839b16ee2e943548691171e14345e598b516b90a660cb828485172f741438285037a0e7c5f4963f05150a1e14381bc8517065c5ef42878e5e2e3a142c287050a0a2c1d08b7685172ee40de8be9171e0de417382c907ce161c43d86852b3a2f2a142cbb9037a2e94143828517d10a1e5dc81bd074a2ddc5c797ef32de1a1c3428be316ba2f2c3f18ce6850b2b745c7427d854e4d6cae883a884f723dc4b1840a84eb16049d287fb31ee1b12133c0350b4903be07781bb10964fdc04a8c6d093e5d8a07fc69f01fd091e0f4801500c908de2ff82368293091c0a44237963e514a117c64712d20de432793eb25d9089e96a95510511079e0eb88b5110e53f49748507061608842108d2e83671aec0e841a5834a2e6a0d3c3ad0762004a0d2c37d06ee06ca0bac67928a665ccc5f83750b0208b41188417176e57bc5c6416fac9e05620aec16b026e057a0adc00d182904ce9d287fb081502be3f59356812f56541dc89a4810f1e341db878680bb00b41814057837e069c275816f07720ef41da8323034a066402e8057073a0e7c1cd95d11146168c1338005012e155402a84e5026602bc2ff802b045e2cbc5ab808703ce19d40ad847d0936057433281750b02199463c415d98e616040ae41e7898211845458226815f57443d180af2b02082c0f38236812f0ee41ff80af056d01761de83b902de017404b80191ddd025e0d284eb012e396423e409780c65bcc6948bd480bb06646dd805d07520a540cc81a5076a0ef41dc88a30b46004c007924f225e401c134809712f9099e2d188a3034a13ac0b785592ea638e47c789a515162bec6728cc5249d01760cc81a506460ed41de83b909d605bc18696d92e3e099c2ac89a500ba) (q (ReplayFast.packedGroup 6 0x23a03bc031005e0064031802b0b0e5c7c07d402f80621d8c01583af077a0ee4009802f00ee015c2d38e952e3e228c859407780560ef41da80c2806301dc1dc83bd005605dcb8c8e390062025c03d83a314dd01ee03b9595085a10cc0bb971900560ef402b83b90b4e004cb8f821d114642cc95b80db251a3d6495140779e4e565401583bd076a01dc03d80c38b4e5c7c451924e80f70e941d19499041101deaca842d08660ef404b81771c725c64015805707720ed459185fb0062303449692508063018c6dd80c6805702b41de81bf00ae0ee41da817703363b2c01580312b2a5c6471c8097082610cc1518d730a722c8c19b807b019a03545e6807721da018409c80c317a901de03b90e6819b03c407a80cd1eea34a467240f59a523332078c2fd1f023312066cb9b0686030c67285850345030e69a8c27002603c4744407b875e0ef40174077a39a42347f291f31b1a03a4134903329020a5410882c7073221fa018c76300563b2c0bb819b075e0ef40df805707720ed45818013005e00c403d80e904d201dc73384a30186418c8768fa705fa55bc08b40c3802600bc03d80371606012c061909123a2054c6c6903529020a54a7998551e4a5bcc92880cd2481030e13480e904360a4c83e8d8d062240341a69481113a0a54440407b9fa23ebc7d987471fcd01de1de83af005e02b41164031877a0ebc01783b9033602b4144822c805706fc01883a500f600ac03b81fb0b4e0962015c03107420e940df81770056066c05683af077a015c1dc95952e32025c219842d054603d46948b23294608d45db931b051230ba03dc031074206fc0bb802b015a015c3e7807b2b2a3c9c219842d040e2c8ca51407b80620e9445185a3052a06fc765819b075e0ef402b83b9076a1d8c03b8013005e044c08d4031837e05dc01580ad077a0ed4018833100f6015c1de81772c963b2c0cd83af07725654b8c809708660a8c9ae80130caa09840788d330d8205a203dc3bd037e01ea018c3a9029e00c4b92953d041200e479340ad875e0ef40df805707720ed40bb839d073e0e6ca9080ad029a00ac0a795d1033604c406183af076a0ef41ce839b029a06fc0bb802b029e57440c8819b2c0e0e7c1dc95952e32025c21982a3018e0982061c14f038214ec3b18077041a030c8fa90851d2647f2061d607165e044c06190b3035646f20a7c20304163c9c3a795a0829b0ebc1cf80ad073654841de805707720ed4098808f020e00ba098c39f0b4d023e8fa908521b647f48e2808f05fa28ca056c587015a228a089c00f00262cb41118106818f168c4518afa81531b7c81b925f24ae122c656407d808e04c2039c37b1615014609886a900a2057c023801f027a06dc0da8013057a0afc0a78389001e099405481b5008e007c0a78131027a0e2400781dd03c2095439c938912d6505444380150ed614fc2a285470e3622bc1c082e50f8220741844051836e011c09881b5003e057c11d813d0e721e5c0ee81e105760ee40b8872b067e0b9444981ed07664e243b591551e5225b44b5816310ee50544859411053a1f043b484ff022603842139852803f011c098801f037a01cc0af805102f219f4017822d07360e740da8249277a25b448f86c700490146039815f037a05c40238131006606d43a2807d036e1aa411d80c70f8a25b40288a4f03d650940a640c7808e0ea40988587015a0792028c07302be05c403e81b70476011c09886a900660ea43cb805104d605642e58921018e00920a4c197035d031e02381310f2e4f3c221816b2bd606ba028c159037a005c437870700e6057c0b8807d036e08ec02381310d5200cc1d4801f00e226943cb94fd0d064ba413b85ff12421bac22a816b096e009402889db0e2652ec0d7407d806606d417286bb02be07740f08295073a061c1008159047e5f94a9281d70d06229c452870710de221c974942132ae141c210821f067a519a039c07d018e01c434780af030612fc01981bd008e0734039816b029208e2039c0470262164403940c98e8a1644bbe80c91a3204e418b41bd82e2007c2a68393039a0dd4023813103c2057c0de8033036a0b940e4839d030e056411f97e50b96075c3418731114e229416a886f0992655c0f341c98066011ca1e41bd82be011c0988179323a069c4b4824925de0e740de40c782f2008c03ec54d003d008e0238020803f01f43dd81b50046060c0b88db9008e04c43a0879704e607342c893e112d6007c0d784c713f6056200fc4cd1b56068400f407d818e011c09885ff0c6205e40ac867700f9047611f815e818f031ca7681b4818f008c0c1811d1e1e073402381310f1e17fc06381c927c1047618680470262008c0c1817105ca04743bd81f5046e25aca0a8640846f0d7402381310046060c350874127161f140bc8587097e19ac76441f58bfe011c098802303061a840e681c904ba38aa0e4c96d26f2256c01241bdac12061a08ec17105ca0ce402381310046060c35087410f2e05643988273039a04740bc938b0c0225b44b59379282a53542f38509062d0476028835d0046060c0238131051e12dc2c8816b00e700949f088db0c6d008e3a7802302e21d3c02381310f2e17fc313862d02f2056433b873100e60e6c0da874505ca4e2c4b6896b0e0e247c69b94fd0bba13140af81d3023a59ba03ec07d0049) (ReplayFast.packedGroup 6 0x3b740288161000e0eb400782bb03d608941538d4d01e65744522902701f62a541708fcd020a02541388263236631b466586ab090e21ca07dc3bb075a0a9c0f5807f00a2003c01a807101f62e6c1be813c81f70aec07ac38301ea0cfc07cc37d036903d65b78dc50d5203d2079c3ad054e07ac03f805102c2001c1dd800f006a0aec0f480650e8a03cc03881a5048e2dcc354985f01eb08ec9b340f3844a07ac15d82a9152a0b848138fcd020a025413191b3199616d452740d5840a2e6a035c0e100d62394813407f80fe0d8400383ad077608b4007407f800e01441d683bb00fe463c0518b570622433c00794df20f60bf45aa40a38776001c1d680f1001d01fe00383ad0776003c07883b3044a0eb415381eb07763b7c0288161000e003c01a83b916ae353410481cf00fe41ec05180f52ba2291406a80f281eb14b461640a387760ecc3a786b72cdd01fe17e80f9184230fc085810f277e1d142f4400780a20eb41dd800f006a0ecc1dc82bb04b60b5c16d800706c20e6c03f8525019a03cc0b080e1014603d413e80d520f60bf46b488af105e04ba07ac0e102c2149400783f3231e03d417e907b29be433c1888aff036a2ebc5da899127b61ce433c861b0be103d61b0825b001e0dfc456884b2bb5028e007803b05f608641bf88af1136215c38d834f0146077ca9484130ec6185c0e0863f31b647b2079c00f204e0bec1bf88af10ae028ca9481c131b640a2066c00f227e0bec1bf88af10ae028ca9481c131b6450a03fc2cd075a089a035d13f01ce3f3200ac2fb06fe22bc4588857103254a405a8fd0800f001c16692d4800f001c028801502c20b6416b825b075a0eec00783b900fe03cc18680cd204e01ac06ac0e1033e06ec53c80d4819b14940b0803b05f608641a488971132227c09a883710aa01540518413002220240708a172029028e17d821903b101fe0038051002a058416d82cd04b60eb41dd800f076601fc051884b03761dc40ff8e4a81470c34007882d10aa3944831907b06220bec10c81d920fa07046a64007859a00d461282cd006a001c19783a8800f014400a816104b60eb41dd800f07e6001c0518e5f20f5001e02883bb07e6005416c82cd05ae096c1d6800f006a059c02a8413000e3b7c1d48301236e16e48dd400782c200ec17d8349113221540ec9529000e5b7c07080e7205223947e8401584b601441d683bb001e0ecc1dc8ebd227e0bec10c801501e60c34195832f0666450c06686b72a5245fc42a8165056903ce16680350751005602883b9077644fc10c83ad001e0bec01d82db05b20b3416b825b006a0ecc15d90c50096055c079830d17f20c44c7a98db038224a40ec885510ae216444c88af10620d3c1c2837f120600548378d09193a33a409a869f0cf201549c084131006201c49c812081e701441dd83b9218a055c89f8219075a003c17d825b0692225c44c883710aa07640088a1681ab409c6e58fcc80ff058403f82fb04320d2444b8899106e21540ec80112b9e285c831407fa19e409c83d80e100fd028e17d8349113220b442a80a2819b44fc8a1906f18c20f44a9440c7a226409c08c907a81470764a9480112d6e41f2035d13f219e409c23d911280a30ecc1dd80511fce03f41dc9155075a003c01a80db11ca40d407081bb1092212c41b8843105a01ac87680d505b609fc06280c7234206a4848819f223e365412980cd26a2028a06ac3b3077601ac87683b922aa036c0288fe711ca40d407081bb109620b44248843106e36fc06a924f01e6447c12995330b2a22a2079c19f2eda424206ac3b3077601ac87683b922aa036c0288fe711ca40d407081bb109620b44248843106e0eb40078035019a447c0cf9091090227c427e8201032216a2066c253324a22a2063c3b3077601ac87683b922aa036c0288fe711ca40d407081bb109620b44248dbf01fa0eb400782d704fe46840d49091007e067c0b99241223e29c4bad923a80d70ecc1dd83b922aa036c0288fe711ca40d407081bb109620b479783ad001e01ac066893b2e060e6c18080c7223d03361d983bb077203548aa40c7a12204fc116827f234101ae1dd83b3248e0ee48aa85b9249501461d983bb0772455406d80e7075a003c9aa884b27ee033412d80f107660eec03590ed01660eb41dc94df00a2031c0d6406b87660eec1dc915501b64d544248843006a01ac1868051206a03dc52282ab0dc2034c88f836101260602028c3ad0776003c1d983b922aa039c06d935510964fdc066827104b621246df8f2d1e5200d4bb197331a7210fc14a92d300a225b41be9903173d01ae1dd83b3075a003c1dc915501ce036c9aa884b27ee033413691a10456212441b80b3006a01fc09d8a1f1572424400584fd223e02dc035803f01e503c61cd822c81b73cbc0b181931dce491c18094de81ab493c2d7924a819b5a9405a911f012a031e5229034818719c4333865f08ea1b32056c81f26a102a628e94c2812f18f43d7408f97922e7c5b6872f00e501eea6f906e80ef2d645e29883030d015ea148c04807311c4c0d4031a2aa45fc6329188805f152c4c28530805700bc03b803107461d3402b802b015a0ed401c85a10e6a174c0aa92fd2c1e14e203bc077006200bc00c8063074654843a683a500ae06fc1d783bd07720ed4a588e591872547c14880a9020e)))) (q (q (ReplayFast.packedGroup 6 0x3b0c0dd884b27ee00c486a8213009a00dc6bc8413012a31b4bb1844f093a657c8804031aca20002014c0012ca2014401882130442019c0148027002a00041dd91ed1fa25e848f1803920522b0404a884b27ee5d0405b804923b500e61dd80510062084c013822123da3bec000822b01ee0b84bdf86cb0cb100c60148027002a0ee41dd80511d86000411583ad001e00c465f8b1705c231fc06e810500762b04426889b00720d2201dcec3061a0c44b038fd123c603bc81440318052012c013801507720eec0288ec3000208ac1d6800f05be00c418683112c0e3f4401b80e7158235e44258413105a0154481907d02e64794211842723c65e848f640318052009c00a83b907760144761803115e25bfc1d683bb001e00e601c839b040100e607c8b5680630b7c00096c92fa100a6013801507720eec0288ec300020ecc00392d507720eec7df803715e200a402580010062584c8c4403187720eec8bc8fbf20462bc401b80511a9e205c2b897628053012c000822b00a20eb41dd800f07660ee408297a105c2462411080b120de01d48bf9469084e4d8a013c3b907760054155829500a23b0c01390c5202a3ecc04a8cca804f0ee41dd801505560e84153839d052a01447618001075a003c1d98027000e0192013c02700f20192013c06519960c4404a8fd0802b06340004007861a35bc5fc400180a20eb41dd800f006a0ecc1dc8007002a3af489f82fb0432009c034806d00023efc020906f014600c403590c50216573c5fc8225054e3534c7a820901f62a5401486ad22f200e420e916880630ee400a83bb07660eb401a8051000e009c034806d00023efc07e805f001e44fc17d803b1d7a45fc0188423083e10648bc916922de5b94bd080c30efe04b4056406b81460eb402096db018d01061dd83ad000e003c07883b9002a0eec1d983ad006a0144003802700d201b40008fbf01fa104c75e804100d62fe411282a71a9a63d410480fb1d0a2a5401486ad22f205cc01c8e2880d70ee400a83bb075a0144007913f05f62e22020c3b9002a0eec1d983ad006a0144003802700d201b40008fbf01fa017c209800f227e0bec01d8f5302ce015411991890062106c28e916e800344fc10c800f05f609b4000889906920d3c18680cd06c2091a013c3bb075a003c00380f100a20eb41dd800f0772005489f82fb000e00d41d982bb004e05b461f8c2b019a1d141b0824701aa01c461d86790be217fc3c7803507760ecc1dc83a905a60b44153849329862fe2013c05107720eec00a913f075a003c17d8171004e0eb41dd800f0772005489f826d1f7e014417d8ebd000e0ecc472902301ca45e4116839d01e603ec5fc8b88804f0eb41dd800f06f60ee400a913f04de014417d803b000e00d41d982bb004e07a40328a3b0e8a63541d4809b054e17c45fc85ff29be379c0184027877200541dd913f075a003c1368fbf00a20bec01a82bb073a23942928197173e003c89f82fb04be08648c187ab04de00ec75d8eb71726009c3a28b6f277e4b844b585610aba50441878a4e804f5b7c6d4807b1d85005602883ad0776003c03582fb01c201fc10c8161000e00d415d81bb1096213442a889b06920d3c3b1873f173e05c45aa822d0f2e1a1c393825f073a2dbc07a86a9277e07acb6b830f12da25ac4b480150b96504449087fb0322025c2b08b92802b0eb41dd800f000e01bc020807f006a0ea41b080e100a20eb41dd800f00d60bec1dc8027035a0054a6f8815019e445a013c051075a0eec007806b05f601fc1dc8027222e033ca6f81b0804f00d403f83a900a20eb41dd800f00d60bec0138007303657ac0f1804101c208640b083b3057602940dd8b9f17122dbc5aa8b931096213403c93bf10aa226c6d1896d069e110ccaa87632dae03d2052c07f006a0ea402883ad0776003c03582fb004e001cc0d95eb00821e8c070816129be03cc27080a91276184c43d8da320b1009e02883ad077601ac03f803507520d8407083b90126005401380fd0149009e1dc83bb075a0144035807f01c200d41d48361001e0bec0498015004e445c05f80cfaaaa42e205fc7a300fe0eec00383b901e6313c51540a580a20eb41dd800f00d60bec1dc807f01c200d41d483610126005405f80a504ae009c02085250f46086401d8161000e0ecc06780f3028e313c0468cbf0ede5f4c2a993da819f06ec5cf8b8902e22e3442480791b7e210c06793ab0309005600781ad002a537c1368fb31fa22a9c7da404180fe00d41d4836101c201441d683bb001e01ac1dc80f711ca034c049801504da3f447da81ad154e537c02040e181c20aac96a40fbadca0894c7a86431529038600383ad0776003c11683b907762bc40038e4b2dca038472280dd00fe01441d6800f00d60bec01a83b3073a03ccbd0901520b603ec13e9019205201e41e09583107d03ee72283710c862c5c65f8b891d0a01e2079c39d2dca0eb4a6f80c706e24f943218cbe818f0ee40d8407f80a201ac1d683bb001e0bec003803507420e6c10b400190aa4fdc17d826d000202d2035c007075a0eec00780f1000e0eb41dd800f00d601be1ce822c80d70eec079918f00a201fc1d6800f25aa01ac8678311036a0df45c4406b87760ee403580f3231e01340288161075a003ca6f907b018e5b6c8db806f085d03ce03f83bb1db2) (q (ReplayFast.packedGroup 6 0x25b438384d102e213c40ac83e505ed00ae1cd800a803f0e840db400b808e002c6f7807d036a1d14005802b00e2061c9c5896d123e01540b5960b0d3630dc10f84a90cf625a497781712c1225aca0a88d105d2007c1b5805f0ca6091443e846707ca23bc29d854d0192073200fc07d036a1d14005802b00e2061c9c5896d123e01540b5960b0d3630dc10f85ff095219ec4b492ef02e25824468801f008e05f46819653035e0edc39a81431b75015603e81b50e8a002c0158071030e4e2c4b492ef02e258240af94cf026e63440db402d99620092005c171036a002c0b5802d00ce25ac485941500e204f403e82e50e560cfcc1985ff02b2180c5658183039a01540f5831480cf01f43a293bf036e0944033802531c606ba016c1b5005a05c4011807d03ca4edc4b5890b12da23640d7869b008e00942d28443094a12541fb866f02de04f2016c00b2bd605aa005c197001619ec03e869b089e06d43a281e103ba06bc22081fd03ca12a41a880a1005a4edc0ce88d1123e25bc20f96532c162004074838a80bf06bc03e81e51c1a1e9a005c39d036e017c0af8197089e01f40d781fd03ca002a02fc07d036a0e740db874530be25a49d2896b282a25b446c83870496009403e81b70d52164c4f083f700be0dcc0be87a70291017e0db8071027a06d403e871505e2017c0b8828d030501c6025801e80df1aec25340158d760052014c6bb02e9001e014800680db040c00340118022001a019c033000d006600c800680d702040034069aede001a033c723000d019610a800680bf6584003405db26a001a02bcce7000d0156c0e800680a762d40034051849e001a026c941000d012e3f5800680931ab400340418d1e001a01fc6bb0d7100ee3f1800680731b9c00340378dd6001a01ac58b04ea4f1a016c67b00a5009e01381e0805708a403e4029800202ba008c7e327e5002e22086a90f9625a49d285670dfa1be4084400982fa04da003c0090ab61ed40bc8009000e002c60c86630049002e0148179001209ec9f783a3074a2ebc5618b80800f00444ab800b000e3062014c39f1785001e0bc839f000e2f0a008c00902f2644c602400b82f200242c092d90f9900265fd800909a652ec5e1800b02f22fec00492fd02fa3054393801105d201cc2538b668013002c60a800900522f52005c00b032e2fea005c00b00222fec1d280010fc21d34004817917862e042e98241005a0db401583d306ea4fa49f7896300ad00b60bc83ab01b22e62005cbc3183205e40088add173100265fd819700221364186802d0ea2153400484cd11de537c2354009802200b43a8854d09b20c3426694df0a6a1cd4043803506de17b447792fd0ba605e40d081990012129c239800b0c4900b60168036806b00b401a854d032e00de1868c84806b0c34ace805c805b0c340bc87570b3a0e941cf959d002a305439380012e3e062cbbc986d04b212e4a358089298e197433883b1077a00d401689ec806b05f40bc854f0182002ca6e8365178500465fd8baf02f22e64397839b17860e8c1428c1909f62f542538010806305f4093402982f22fbc2918024802b06542a689ec802305e4173872f25fa05f40398b668017026c1bc837b1875001e1bc8b98800719e4c5f87b10b0208c2000c3ad07760ee400780010006002c1cd8007064608b413f8fc0800f002c1cd8001075a0eec007800704fe08b2003c00b00060514199839b0742000400383ad0776003c01a83b9057608b402d82db01220044013801529ee056a013c98d06f2267200ac739002a2e644c48b8b16de19e40f785f1172e17fc20285fa802b0de45e195f7177d00460b8801f030e04f40db81790e7209049c5896925de324ca2a400b800600449f28085011a5b6c1dc83ad29be000402883bb001e00d400a82cd05b609fc1d481cb0016130c1b180270a4d0056001801107725b6c1d680010776003c11687a3073a0054080402785fa376a00ac0d11b29004600194df00020eb41dd800f077206b413f822d2ba25f42005c00b07760ee401a83a9032221ec8c3400b806a0ea40c885a4800f0a9c19796068007009c000801504fe0b6c166825b07720eec0288ec304560eb40078035076600a457880031d7a001c7df9023006e025405a8817105e20ec481814120de13f400591890022520c70f974907be1b92008c43b023d002e02582211a9e3b848bc803f22fd000e025827f04b6003c5608849109620dc42f882d1206002c7d78031143e285c001801100723f440e3960706520cc401d82212ce2402201dce1d27b62bfc2a186b71ffd00e627e821303f24f6c2f083fb0826103c7fa4031861a0c44b038fd08017212c9fb8849106e02d40058095142e0c34b0380788053000400a828104fe0eec014803101ce1b5c70e82b080630eec000801504fe0ee40148e7700ce2914013827905b20b340288ec304560eb400783b31d7a001c888917901620444837969d01a600fc05580cb28d100a652280270002005413f82d9059a096c02883bb07660ee401480071f7e444408896a52816285a014c0291f6a2a9c782995b1fa100a6560884b27ee02d404980d2804f000400a827f04b60ee41dd80511d8643147d980e70376212c9fb80b52d4e025485c8a45202900561dd8029004e005496a9014802b0eec1dc8029218a00547d980e700a2) (ReplayFast.packedGroup 6 0x252c0dc89bd0b7e59ec05d402b84b6002c0048c010b021a14a64895f12ba255c468890b11da380c2a3802510f6127c9848035194e1e9a00dc005001230040d98009173e006c005402393ae2e7c071800a8037160400d89611002274c4ab88ed12be247c4eb88d9000f1d8c0104005801230045cf8bb505ca002c3978005183a3aa4007815100b606240e58bdb299225742e3890b17ea60cc2ff80072c9e302a003c00100ca00dc09285a5009e00bcae14005801600240028151001d001600480231792001c00080091802002c5cf85810036257c468867903962f6c25496530166169400240078012008c5e4824b176a01041ce800726862e1c60981f30b4a002c0048c010b02070c8f3402380122e7c06c800a804302f4012400980161f0c0048023005600840188231177a037c26d83a116f500c6005802100121cbc01880470f6500c6011800b00121cbc1008379006201445db40318062002a010c0230012002c01e802104020de401f4021807a002c2c280230012008401f8add00a62e8c1d08b753126076c5eb86790065014e01e802100a304dc0c580438726000404f403f8726015c0fb4021807a002c01180090e5e00fc5ac81f70d0e4bccace92fd12be161c5df818b031e1c1ca7e85ff00422dcc35489312fe201dc0198ba0804300843e180430b4d00fe01e800b0b0a002401f89a116b64bcc0ea8bd0807f002cace8587045d00f6005802b004600243e18231177a26b4173887b05922dec02c8b6125e607545fb40218056008c00580090e5e00f43a0803f045a01440108b6080a3002c004802b007a1d0401f8023045a014c2c2805f00ba0b9c56e86a10e5e0154028817d00e62d5c5ad80332b3a2da42c3863d2ee50146005858500a22d6c010c68700410176173954d00ba2dec6768b7480bf002c0298023007e08b401e87410d4200ac004872f16b22ef40fb868732d2567202ec00b0e5e0b9caa6807316a500fe01e87410056008c00580090e5e1f0c01f8231177a0b9caa68b7b00b21ecc4ab92d910f64f8202cd4cf03f900fe01e87410046002c004872f0f86014c2c2803f06f20b9cbec405580160de43a0872f30b500fe3d08bb7297e5fe412694cf103e00fc02e4053807a008c005800900be4f844b487fb29a252d41bc8bbe807b017c0048023178208bc005402b80460024012800b0cc64eb41bc867f177d008e004800b032e008c012814b00161cbc5b0868706fa34b43a2839b1751008e011839b032e2ea4012800b0b020e6c9d599bb00a62e8a011c1970016002439787c30e8a009443d86a70f8a25a43fd9453039607f4a5a8bd08013002401181971725008e328800a801300ac5b7802300161f0c5c58217007a08c42c0858d13fe0e540048b8c807b002c011802b0f86085c5c58b6f06ea015401e8585171a015e12683c700b9015612086a900161e5437786f30dee1ea4c2f896d12d22484977843d15a64c8a01ec00b007a01540198b9b1b8a25a43fd94b51729015600598bf008f255c96c9903004900f600580610b3e1a44a5b8b9b171a012c02b402b8046002c1ce822d299e2e34015803189f60092015c0b90015008e0058023173600ac5ca872d00622e2cca483a1171100c60118b9b073a00ae5b7802b172a002c33c83e717161cb4498839b171100ae005803317124efc4b487fb28522e52011c00b0c9a1ce40058727004334b4012401f80162f6cc318b86801701f4011813d00161814012400b80aa00844b492ef0016007c0b84021804604f401880a700fa1e5c011813d0e7225ac02c8171025625b40158021035e00f42b28675008204744904021804a01f4011813d006217fc0be896d11b200ac00580210ebe4bf40b5859313c20fdc0348046807b01f43cb8023027a1ce44b58059006217fc0b8812b004213444b688d9035e158c2b2803d0092011e0c1860302b100f6023803d004a00ac00580210ebe01f4011813d0e72000401c849b0b4a12541fb9631033900c601880598b960562018c031036e0e84005403180fa25b49bc80310306202c4a7817d11b225ac015802109fa008c09e87390f2e07840ee81f1004a0ff402c855b25fa05ac0b8843f093e04ac2c98497022a0274267405992da4de401084d112d6242c015800b0ebe008c09e804702e21cac2d29632806300c403e817d12da009402c92fd02d6642c0ac40598062009403e817d12da1e5c0d7844302b26554c85815c8063002c0db8025259a0fdc0be896b121625b446c802b00fa008c09e873902b21ca471787670062016497e8c9902d5016608a870102ca00944b688d912e200ac02381e103ba06bc01e844302fe132c24a84990846016407288230fe61c6c121821904260712018c023027a25ac03e87390f2e04ac0b8402b805601f2010c07d004200ae3538024804301f40e68025272a25ac48588e1004604f400580470a7e00ac0d785970b060fdc0c180210eba01a40758158805700ac0be80471b7500ae0b8800b006200ac0c3896925de007e1739323003d00c603e81cd272a0092011c1710016019c19582ed0e1a008c1d081b7006207343a981270a9a525409183db1a6100c6005805505ce008c03e87430b2200c4650406780461a64005405f8b26009202ac00b0736061a011c07d03ca01f400580330d360d543a98735004615343c685ff0f96))) (q (ReplayFast.packedGroup 5 0x1cfc172833f22aa036c07681bb109620b400a8b5925e6222c4ae976d1121005619f82e500161c9c4358129114a5db4a8b401180162e845ab987516e100361d2800b0e4e0e7ccb9895d12ae242c987800d30660b94141860910d62f02006cba12c122d5a003c00b17362f14a7d8b828007000c0028393000e0004008806b00da005cc5540078016000c2fc8005001a00544af895d123e006c003890b001a593c0058679073e2efcbf783a516f9006e001800d000a002c2fc801512be247c0e88b94802b002c1cf8028800f009448c8baa8007001400c820f0016001c002839f0fc200641c9800f04621604013874d0ec600543c387250006257c4ab89610e0e236448f88ed100204340104015800a001c1c987e1003200541da8001002e5d5c6ca40178d2a031472b40158016006433c874d0fc20e7c3c5878f0e4a17fc001895f123e00b2003c00500320e941cf8025094a0054031800b0fc200040098679072601bc0079757004e3dec956800706f208f45b78b91171a62a4161858f0a7a15042c288fb3202170a003c00b000a0e7c5c58999007e2eec39780d6800b002c0048b9f000e2db497989d7000a0e240718bc8800b002c0048b9f000e2db4979895d110e257c0a88005176a0b9400b800f0056006c047817d003a4bf45ed401d801200140038b6d001605445cf92f312be005c4ae8887001e00ac00d8bc9008a302a00dc00b0f2a0e74af58b8717b60b0407f4007800a065c0048b9f0726001c0058bc900b6006c5ed94cf018a2e1ccb7804c8037002c39780090d0a1614a29801d12be2e1c468891f059a588c1448041016612a46058cfb08ca17648d34007872600140048007001e065c02d400780122ed41c9800703a6006c0bd8004803700245c38b9f00162f24cb78c7100960e0a003c1d304b600245cf800b0e5e1e5414a839d299e2f2402d8bdb002e003c342858528a6257c4ae88d1123e221c04589f9183a0cec02580250d3a02643634005800a0e4c004800b176a2e7c600858116da51f44ae8887000a0dd4003801b0012002c5da8b9f0e5e0b94600858128fa18745fa895f0e0e2e7c6058b0729f9001e0058009180216045cf8b6d28fa258440089d312ae23b44af891f13ae2364002837512ba221c0158007036500ae0048bb5173e012c00dcc1d0106302a002c00b001230042c08b9f176a0b94002801b00963074754838300562db44fe8c0a805700245cf802b17b601040008c01004a21ec2d28031129660cc2ff8c0b0c06304c0248039093600ba018c009001604cc0e5805a805f096c000800b0b0200245cf872f13a6275c605867f0c32185c13a803511fa) (q (ReplayFast.packedGroup 3 0x16ca688007072649a2003c0090006008c5b64001800e000c0048b9f00020e6c5e482e7001605f40c5800d011e010c3428bda800f000c004800107362f245cf92fd000d00360018009173e0004005850307422e1a003c003000200241d0801e800b0e6c0004003874600060028003001a003c1cf800b074a00045b48b5316b265bc00c4001874a00041cf800b25e6255c98780072c1200643f0845316e5003e1cf822d17362d5400c83a50fc22dbc00782c1034d0036002839f000608b40058727001a2e245c58b551106255c9878ac3074a2dba006c00500060e7c116800b00020e94006803b001e004c1d583af0022) (ReplayFast.packedGroup 0 0x180010b4a002c0048c010b0221ec5cf80051792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39505 : (runProg 6 (evenMask 217) (s39505,get4 s39505 0) p39505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h79 h90 h95 h96 h103 h106 h110 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R Z6878 u110 110),(R u1 Z4 1)⟩,⟨Z961,Z4175,(R Z7651 u64 64),Z961⟩,⟨Z1787,(R (R Z5035 u15 15) u79 79),Z1787,Z1787⟩,⟨Z2667,Z5978,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z166 68),Z3548,Z7108,(R u68 Z166 68)⟩,⟨Z1115,Z4368,Z7806,Z1115⟩,⟨(R Z1974 u110 110),Z5183,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2759 53),Z6224,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3761,(R Z7282 u64 64),(R u68 Z377 68)⟩,⟨Z1303,Z4620,Z1303,Z1303⟩,⟨Z2194,(R Z5408 u90 90),Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z6454,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4050 u15 15) u79 79),(R Z7483 u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z4933 u15 15) u79 79),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u48 Z2351 48),(R Z5695 u114 114),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3096,(R Z6674 u110 110),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,Z6943,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4222,Z7685,(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),(R Z5057 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2690,Z6034,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z206 65),Z3589,(R Z7157 u64 64),(R u65 Z206 65)⟩,⟨Z1156,Z4478,Z7830,Z1156⟩,⟨Z2033,Z5221,Z2033,Z2033⟩,⟨(R u53 Z2817 53),Z6306,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3800,Z7359,(R u65 Z430 65)⟩,⟨(R u95 Z1373 95),(R Z4682 u114 114),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2226,Z5476,Z2226,Z2226⟩,⟨(R u121 Z2944 121),Z6521,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4075 u15 15) u79 79),(R Z7521 u64 64),(R u78 Z684 78)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R (R Z4952 u15 15) u79 79),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z5730 u103 103),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,Z7013,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4270 u90 90) u103 103),(R Z7722 u64 64),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5100,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),(R Z6098 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3639,(R Z7198 u110 110),(R u78 Z268 78)⟩,⟨Z1186,Z4506,(R Z7847 u64 64),Z1186⟩,⟨(R (R Z2081 u103 103) u112 112),Z5303,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2878,Z6354,Z2878,Z2878⟩⟩,⟨⟨(R Z518 u15 15),Z3839,Z7417,(R Z518 u15 15)⟩,⟨Z1403,Z4718,Z1403,Z1403⟩,⟨(R u48 Z2249 48),(R Z5526 u114 114),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3010 57),(R Z6553 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z811,(R (R Z4108 u15 15) u79 79),Z7567,Z811⟩,⟨(R u96 Z1644 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z5823 u114 114),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨(R Z3209 u110 110),Z6793,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3500,Z7047,(R u4 Z149 4)⟩,⟨Z1082,Z4314,(R Z7758 u64 64),Z1082⟩,⟨Z1944,(R (R Z5142 u103 103) u114 114),Z1944,Z1944⟩,⟨(R u117 Z2742 117),Z6158,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3719,Z7241,(R u4 Z339 4)⟩,⟨Z1231,(R Z4546 u103 103),Z1231,Z1231⟩,⟨(R u121 Z2128 121),(R Z5355 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2905,Z6402,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z563 4),Z3878,Z7461,(R u4 Z563 4)⟩,⟨Z1447,(R (R Z4913 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2300,(R Z5576 u114 114),Z2300,Z2300⟩,⟨Z3050,Z6634,Z3050,Z3050⟩⟩,⟨⟨Z891,(R Z4128 u90 90),Z7620,Z891⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z5862 u114 114),Z2613,Z2613⟩,⟨(R u96 Z3297 96),Z6831,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R Z6883 u64 64),(R u1 Z11 1)⟩,⟨Z968,Z4182,(R Z7666 u64 64),Z968⟩,⟨(R Z1813 u103 103),(R (R (R Z5045 u15 15) u79 79) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2671,Z5990,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z170 68),Z3568,Z7118,(R u68 Z170 68)⟩,⟨Z1123,(R Z4398 u114 114),(R Z7812 u110 110),Z1123⟩,⟨Z1982,Z5189,Z1982,Z1982⟩,⟨(R u53 Z2763 53),Z6234,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3776,Z7290,Z387⟩,⟨Z1312,Z4632,Z1312,Z1312⟩,⟨Z2204,(R Z5414 u90 90),Z2204,Z2204⟩,⟨(R u121 Z2932 121),Z6474,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4057 u15 15) u79 79) u90 90),(R Z7488 u64 64),(R u78 Z631 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z4937 u15 15) u79 79) u90 90),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2402 48),Z5699,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3100,Z6682,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,(R Z6970 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z4238,Z7690,(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z5072,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,Z6054,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z213 65),Z3595,(R Z7162 u64 64),(R u65 Z213 65)⟩,⟨Z1161,(R Z4491 u114 114),Z7834,Z1161⟩,⟨(R u48 Z2044 48),(R Z5247 u103 103),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2821 53),Z6322,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3806,(R Z7387 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u95 Z1378 95),(R Z4690 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2233,Z5486,Z2233,Z2233⟩,⟨(R u57 Z2948 57),(R Z6529 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7528,(R u78 Z692 78)⟩,⟨(R u95 (R Z1605 u79 79) 95),(R (R Z4958 u15 15) u79 79),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5745 u103 103),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3176,(R Z6730 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3469,(R Z7023 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4290 u90 90) u114 114),(R Z7727 u110 110),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5109 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6106,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,Z3647,Z7204,Z281⟩,⟨(R Z1207 u32 32),Z4512,(R (R Z7851 u64 64) u110 110),(R Z1207 u32 32)⟩,⟨(R u57 Z2099 57),Z5309,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2891,Z6364,Z2891,Z2891⟩⟩,⟨⟨(R Z541 u79 79),Z3858,Z7431,(R Z541 u79 79)⟩,⟨(R Z1415 u32 32),Z4726,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2266 u42 42),Z5531,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3014 57),Z6561,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4112 u15 15) u79 79),(R Z7577 u64 64),(R u65 Z843 65)⟩,⟨(R u96 Z1648 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2507,Z5829,Z2507,Z2507⟩,⟨(R (R Z3234 u31 31) u64 64),Z6800,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3506,Z7071,(R u4 Z154 4)⟩,⟨Z1090,Z4334,(R Z7763 u110 110),Z1090⟩,⟨Z1948,Z5157,Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R Z6168 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3730,Z7245,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z4590,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2176 106),(R Z5362 u90 90),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2909,Z6418,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z577 68),Z3882,(R Z7467 u64 64),(R u68 Z577 68)⟩,⟨Z1472,(R (R Z4918 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2318,Z5586,Z2318,Z2318⟩,⟨(R Z3074 u64 64),Z6646,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4143,(R (R Z7629 u64 64) u110 110),(R (R Z916 u90 90) u114 114)⟩,⟨Z1724,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1724,Z1724⟩,⟨Z2635,Z5867,Z2635,Z2635⟩,⟨(R u96 Z3305 96),Z6842,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z6910,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4190 u90 90),Z7675,(R u4 Z976 4)⟩,⟨(R Z1817 u103 103),(R (R Z5049 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2677,Z6010,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z174 68),Z3575,(R Z7127 u64 64),(R u68 Z174 68)⟩,⟨Z1127,Z4406,(R Z7819 u110 110),Z1127⟩,⟨Z1995,(R Z5196 u90 90),Z1995,Z1995⟩,⟨(R u117 Z2787 117),Z6262,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3784,(R Z7306 u64 64),(R u1 Z398 1)⟩,⟨Z1349,Z4644,Z1349,Z1349⟩,⟨Z2216,(R Z5448 u114 114),Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z6486,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4061 u15 15) u79 79),Z7501,(R u78 Z635 78)⟩,⟨(R u78 Z1536 78),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2407 48),Z5706,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3104,(R Z6690 u110 110),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,Z6982,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z4250,(R Z7696 u64 64),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R (R Z5077 u90 90) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2709,Z6070,Z2709,Z2709⟩⟩,⟨⟨Z225,Z3602,Z7170,Z225⟩,⟨(R u95 Z1169 95),Z4498,(R Z7838 u110 110),(R u95 Z1169 95)⟩,⟨(R u48 Z2050 48),Z5283,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2836 117),Z6338,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3827,(R Z7397 u64 64),(R u106 Z470 106)⟩,⟨(R u95 Z1385 95),Z4703,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2237,Z5500,Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z6537,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7554,(R (R u78 Z701 78) u110 110)⟩,⟨(R u96 (R u95 Z1636 95) 96),(R (R Z4963 u15 15) u79 79),(R u96 (R u95 Z1636 95) 96),(R u96 (R u95 Z1636 95) 96)⟩,⟨(R u48 Z2459 48),(R Z5751 u103 103),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R Z3180 u64 64),Z6761,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3486,(R Z7030 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4296 u90 90),(R Z7732 u64 64),(R u117 Z1064 117)⟩,⟨Z1928,Z5114,Z1928,Z1928⟩,⟨(R u53 Z2731 53),Z6122,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z3675,Z7220,Z304⟩,⟨(R u96 Z1213 96),(R Z4524 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5326 u90 90),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2897,Z6382,Z2897,Z2897⟩⟩,⟨⟨Z546,Z3862,Z7439,Z546⟩,⟨(R u96 Z1425 96),Z4732,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2276,(R Z5541 u103 103),Z2276,Z2276⟩,⟨(R u121 Z3028 121),(R Z6568 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4116 u15 15) u79 79),(R Z7587 u64 64),(R u65 Z854 65)⟩,⟨(R u96 Z1652 96),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5837,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u95 Z3246 95),(R Z6817 u64 64),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3534,Z7082,(R u4 Z158 4)⟩,⟨Z1096,Z4350,(R Z7768 u64 64),Z1096⟩,⟨Z1957,(R Z5166 u114 114),Z1957,Z1957⟩,⟨(R u117 Z2751 117),Z6193,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3737,(R Z7256 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z4602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5372 u90 90) u103 103),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2915 57),(R Z6434 u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u68 Z586 68),Z3886,Z7474,(R u68 Z586 68)⟩,⟨(R u95 Z1487 95),(R (R Z4922 u15 15) u79 79),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2334,(R Z5660 u103 103),Z2334,Z2334⟩,⟨Z3086,(R Z6658 u110 110),Z3086,Z3086⟩⟩,⟨⟨Z930,Z4154,Z7637,Z930⟩,⟨(R Z1738 u42 42),(R (R Z5026 u15 15) u79 79),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2658,Z5872,Z2658,Z2658⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R Z6931 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4210 u103 103),Z7679,(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R (R Z5053 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,Z6022,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z181 1),Z3582,(R Z7136 u64 64),(R u1 Z181 1)⟩,⟨Z1135,Z4418,Z7824,Z1135⟩,⟨Z2003,(R Z5204 u90 90),Z2003,Z2003⟩,⟨(R u53 Z2807 53),(R Z6290 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3792,(R Z7339 u110 110),(R u65 Z418 65)⟩,⟨(R Z1367 u31 31),(R Z4676 u114 114),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2222,Z5453,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z6494,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4065 u15 15) u79 79),(R Z7511 u64 64),(R u78 Z679 78)⟩,⟨(R u78 Z1546 78),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2415,(R Z5723 u103 103),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6700 u64 64) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,(R Z7000 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4258 u90 90),Z7715,Z1023⟩,⟨(R u68 Z1863 68),(R Z5083 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2715 u114 114),Z6082,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R Z253 u14 14),Z3632,(R Z7187 u64 64),(R Z253 u14 14)⟩,⟨Z1178,Z4502,(R Z7842 u64 64),Z1178⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5298 u114 114),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z2857 u103 103),(R Z6346 u64 64),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z503,Z3832,Z7401,Z503⟩,⟨Z1394,Z4707,Z1394,Z1394⟩,⟨Z2241,Z5507,Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z6545,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,(R (R Z4102 u15 15) u79 79),(R Z7561 u110 110),Z758⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u48 Z2467 48),Z5794,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R Z3205 u110 110),Z6787,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3493,(R Z7035 u64 64),(R u4 Z144 4)⟩,⟨Z1070,(R Z4306 u90 90),(R Z7753 u64 64),Z1070⟩,⟨Z1935,Z5135,Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6138,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3684,Z7232,(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),(R Z4536 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2121 121),(R Z5336 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2901,(R Z6397 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z555 4),Z3874,Z7448,(R u4 Z555 4)⟩,⟨Z1430,(R (R Z4907 u15 15) u79 79),Z1430,Z1430⟩,⟨(R Z2293 u112 112),Z5564,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z3038 121),Z6618,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z885,(R (R Z4120 u15 15) u79 79),(R Z7596 u64 64),Z885⟩,⟨(R u1 Z1668 1),(R (R Z5000 u15 15) u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,(R Z5858 u114 114),Z2576,Z2576⟩,⟨Z3258,Z6826,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3543,Z7093,(R u68 Z162 68)⟩,⟨Z1103,Z4364,Z7801,Z1103⟩,⟨Z1969,Z5171,Z1969,Z1969⟩,⟨(R u53 Z2755 53),Z6210,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3756,Z7275,(R u68 Z367 68)⟩,⟨Z1294,Z4612,Z1294,Z1294⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5403 u90 90) u114 114),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2921 57),(R Z6446 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z3914,(R Z7478 u64 64),(R u68 Z592 68)⟩,⟨Z1507,(R (R Z4928 u15 15) u79 79),Z1507,Z1507⟩,⟨(R Z2345 u110 110),Z5685,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3092,Z6666,Z3092,Z3092⟩⟩,⟨⟨Z941,(R Z4166 u114 114),(R Z7642 u64 64),Z941⟩,⟨Z1770,(R (R Z5031 u15 15) u79 79),Z1770,Z1770⟩,⟨Z2662,Z5962,Z2662,Z2662⟩,⟨Z3327,(R Z6873 u64 64),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R (R Z6880 u64 64) u110 110),(R u1 Z5 1)⟩,⟨Z964,Z4178,Z7661,Z964⟩,⟨Z1789,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1789,Z1789⟩,⟨Z2668,Z5982,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z167 68),Z3550,Z7112,(R u68 Z167 68)⟩,⟨Z1117,Z4374,(R Z7807 u64 64),Z1117⟩,⟨(R Z1975 u110 110),Z5185,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2760 53),Z6226,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3762,(R Z7286 u64 64),(R u68 Z378 68)⟩,⟨Z1305,(R Z4626 u114 114),Z1305,Z1305⟩,⟨Z2196,(R Z5410 u90 90),Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z6456,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4052 u15 15) u79 79),(R (R Z7485 u64 64) u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z4934 u15 15) u79 79),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2356,(R Z5696 u114 114),Z2356,Z2356⟩,⟨Z3097,Z6677,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R Z6945 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4230 u114 114),(R Z7686 u64 64),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5059,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2691,Z6042,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z207 65),Z3591,(R Z7159 u110 110),(R u65 Z207 65)⟩,⟨(R u95 Z1157 95),Z4482,(R Z7831 u64 64),(R u95 Z1157 95)⟩,⟨Z2036,(R Z5229 u114 114),Z2036,Z2036⟩,⟨(R u53 Z2818 53),Z6309,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3801,(R Z7361 u64 64),(R u65 Z431 65)⟩,⟨(R u95 Z1374 95),(R Z4683 u114 114),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2228,Z5478,Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z6522,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4076 u15 15) u79 79),Z7523,(R u78 Z686 78)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R (R Z4954 u15 15) u79 79),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z5731 u103 103),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6716,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,(R Z7015 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4272 u90 90) u103 103),(R Z7723 u110 110),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z5101,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),(R Z6099 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3641,Z7199,(R u78 Z269 78)⟩,⟨Z1189,Z4507,(R Z7848 u64 64),Z1189⟩,⟨(R Z2082 u112 112),Z5304,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z2880 u64 64),Z6358,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z523,Z3840,(R Z7422 u64 64),Z523⟩,⟨Z1404,Z4722,Z1404,Z1404⟩,⟨Z2250,Z5528,Z2250,Z2250⟩,⟨(R u57 Z3011 57),(R Z6554 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4109 u15 15) u79 79),Z7572,(R u1 Z814 1)⟩,⟨(R u96 Z1645 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z5824 u114 114),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3211,Z6794,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3501,(R Z7052 u64 64),(R u4 Z150 4)⟩,⟨Z1084,Z4322,(R Z7759 u110 110),Z1084⟩,⟨Z1945,(R Z5143 u103 103),Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z6160,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3726,Z7242,(R u4 Z340 4)⟩,⟨Z1235,(R Z4548 u103 103),Z1235,Z1235⟩,⟨(R u106 Z2164 106),(R (R Z5357 u90 90) u114 114),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2906,Z6406,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z564 4),Z3879,Z7462,(R u4 Z564 4)⟩,⟨(R Z1469 u31 31),(R (R (R Z4915 u15 15) u79 79) u114 114),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2302,Z5583,Z2302,Z2302⟩,⟨Z3052,(R Z6638 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R Z911 u90 90),Z4130,(R Z7622 u64 64),(R Z911 u90 90)⟩,⟨Z1706,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1706,Z1706⟩,⟨Z2623,Z5864,Z2623,Z2623⟩,⟨(R u96 Z3299 96),Z6833,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6895,(R u1 Z12 1)⟩,⟨Z969,Z4184,Z7667,Z969⟩,⟨(R Z1814 u103 103),(R (R (R Z5046 u15 15) u79 79) u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2672,Z5998,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z171 68),Z3570,Z7122,(R u68 Z171 68)⟩,⟨Z1124,(R Z4400 u114 114),(R (R Z7814 u64 64) u110 110),Z1124⟩,⟨Z1984,Z5190,Z1984,Z1984⟩,⟨(R u117 Z2781 117),Z6238,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3778,(R Z7291 u64 64),(R u1 Z389 1)⟩,⟨Z1313,Z4638,Z1313,Z1313⟩,⟨Z2207,(R Z5416 u90 90),Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z6478 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4058 u15 15) u79 79) u90 90),Z7491,(R u78 Z632 78)⟩,⟨(R u96 Z1530 96),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2403 48),Z5701,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3101,(R Z6685 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,Z6976,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4242,Z7691,(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R Z5073 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,Z6058,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R Z7166 u64 64),(R u65 Z214 65)⟩,⟨(R u95 Z1163 95),(R Z4492 u114 114),Z7835,(R u95 Z1163 95)⟩,⟨(R u48 Z2045 48),(R Z5263 u103 103),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u53 Z2822 53),Z6326,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3809,(R Z7391 u64 64),(R Z464 u42 42)⟩,⟨(R u95 Z1379 95),(R Z4692 u114 114),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2234,Z5487,Z2234,Z2234⟩,⟨(R u57 Z2950 57),(R Z6530 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4088 u15 15) u79 79),(R Z7530 u64 64),(R u78 Z695 78)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u48 Z2455 48),(R Z5746 u103 103),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3177,Z6734,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3470,Z7024,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4291 u90 90) u114 114),(R (R Z7729 u64 64) u110 110),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5111,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2727 53),Z6110,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z291,Z3649,Z7205,Z291⟩,⟨(R Z1208 u32 32),(R Z4518 u103 103),(R Z7852 u64 64),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),Z5312,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2892,Z6370,Z2892,Z2892⟩⟩,⟨⟨Z543,Z3859,(R Z7433 u64 64),Z543⟩,⟨Z1418,Z4727,Z1418,Z1418⟩,⟨(R u106 Z2270 106),(R (R Z5536 u103 103) u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3015 57),Z6562,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4113 u15 15) u79 79),Z7578,(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5831,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6803,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3527,Z7072,(R u4 Z155 4)⟩,⟨Z1091,Z4338,(R (R Z7765 u64 64) u110 110),Z1091⟩,⟨Z1950,Z5161,Z1950,Z1950⟩,⟨(R u117 Z2748 117),Z6174,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3732,Z7246,(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),Z4592,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2177 106),(R (R Z5365 u90 90) u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2910,Z6422,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z580 68),Z3883,Z7468,(R u68 Z580 68)⟩,⟨(R Z1473 u31 31),(R (R Z4919 u15 15) u79 79),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2319,(R Z5655 u103 103),Z2319,Z2319⟩,⟨(R Z3075 u64 64),(R Z6650 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z917,Z4144,(R Z7631 u64 64),Z917⟩,⟨(R Z1734 u42 42),(R (R Z5021 u15 15) u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z5868,Z2639,Z2639⟩,⟨(R u96 Z3308 96),Z6845,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z6914,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4194,Z7676,(R u4 Z978 4)⟩,⟨Z1818,(R (R Z5050 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2678,(R Z6014 u110 110),Z2678,Z2678⟩⟩,⟨⟨Z175,Z3577,Z7131,Z175⟩,⟨Z1128,Z4410,Z7820,Z1128⟩,⟨Z1996,(R Z5200 u90 90),Z1996,Z1996⟩,⟨(R u117 Z2788 117),Z6266,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3786,(R Z7319 u64 64),(R u1 Z402 1)⟩,⟨Z1351,Z4646,Z1351,Z1351⟩,⟨Z2219,Z5450,Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R Z6490 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,(R (R Z4062 u15 15) u79 79),Z7502,Z644⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u48 Z2409 48),Z5707,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3105,(R Z6692 u110 110),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R Z6988 u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4252,Z7706,(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),(R Z5079 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2710,Z6074,Z2710,Z2710⟩⟩,⟨⟨Z228,Z3603,(R Z7171 u64 64),Z228⟩,⟨(R u95 Z1172 95),Z4499,(R (R Z7839 u64 64) u110 110),(R u95 Z1172 95)⟩,⟨Z2053,Z5288,Z2053,Z2053⟩,⟨(R u117 Z2843 117),Z6340,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3828,Z7398,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u95 Z1386 95),Z4704,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2238,Z5501,Z2238,Z2238⟩,⟨(R u121 Z2973 121),Z6538,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z7556 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z4964 u15 15) u79 79),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u48 Z2461 48),(R Z5752 u103 103),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z3181 u64 64),(R Z6763 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3488,(R Z7031 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4298 u90 90),Z7745,(R u117 Z1065 117)⟩,⟨Z1929,Z5130,Z1929,Z1929⟩,⟨(R u53 Z2735 53),Z6126,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3677,Z7224,(R Z328 u79 79)⟩,⟨(R u96 Z1216 96),(R (R Z4530 u103 103) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5328 u90 90),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2898,(R Z6386 u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z548 4),Z3866,Z7441,(R u4 Z548 4)⟩,⟨(R u96 Z1426 96),(R (R Z4904 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2278,(R Z5560 u114 114),Z2278,Z2278⟩,⟨(R u121 Z3029 121),Z6602,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z864,(R (R Z4117 u15 15) u79 79),Z7589,Z864⟩,⟨(R u96 Z1658 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5854 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u95 Z3247 95),Z6821,(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3538,Z7083,(R u68 Z159 68)⟩,⟨Z1098,Z4354,Z7797,Z1098⟩,⟨Z1962,Z5168,Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z6194,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3738,Z7266,(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z4604,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z5391 u90 90) u114 114),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2916 57),Z6438,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3898 u15 15) u79 79),(R Z7475 u110 110),(R u68 Z587 68)⟩,⟨Z1498,(R (R Z4923 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2336,(R Z5661 u103 103),Z2336,Z2336⟩,⟨Z3087,Z6661,Z3087,Z3087⟩⟩,⟨⟨Z935,Z4156,(R Z7639 u110 110),Z935⟩,⟨(R u106 Z1743 106),(R (R Z5027 u15 15) u79 79),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2659,Z5914,Z2659,Z2659⟩,⟨Z3321,(R Z6862 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z6934,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4212 u103 103),(R Z7681 u64 64),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R (R Z5054 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,(R Z6026 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z182 1),Z3583,Z7146,(R u1 Z182 1)⟩,⟨(R Z1151 u31 31),Z4420,(R Z7826 u64 64),(R Z1151 u31 31)⟩,⟨Z2030,(R Z5206 u90 90),Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z6294,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3793,(R Z7342 u64 64),(R u65 Z424 65)⟩,⟨(R u95 Z1368 95),(R Z4677 u114 114),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2223,(R Z5455 u103 103),Z2223,Z2223⟩,⟨(R u121 Z2941 121),Z6510,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4066 u15 15) u79 79),Z7512,(R u78 Z680 78)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R (R (R Z4949 u15 15) u79 79) u90 90),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2418,(R Z5724 u103 103),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6702,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,Z7009,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4259 u90 90),(R Z7717 u64 64),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z5084 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2716 u114 114),(R Z6086 u110 110),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z254 u14 14),Z3633,Z7191,(R Z254 u14 14)⟩,⟨Z1182,Z4503,(R Z7843 u110 110),Z1182⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5299 u114 114),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2859,(R Z6347 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z514 u15 15),Z3833,Z7405,(R Z514 u15 15)⟩,⟨Z1396,Z4708,Z1396,Z1396⟩,⟨Z2242,Z5508,Z2242,Z2242⟩,⟨(R u57 Z3001 57),Z6546,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4104 u15 15) u79 79),(R (R Z7563 u64 64) u110 110),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u95 Z1641 95) 96),(R (R Z4970 u15 15) u79 79),(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨(R u48 Z2469 48),Z5795,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3206,(R Z6789 u110 110),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3495,(R Z7036 u64 64),(R u4 Z145 4)⟩,⟨Z1076,(R Z4308 u90 90),Z7754,Z1076⟩,⟨Z1937,Z5136,Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6142,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3686,Z7235,(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R Z4538 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2123 121),(R Z5338 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2902,(R Z6398 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z557 4),Z3875,(R Z7449 u110 110),(R u4 Z557 4)⟩,⟨(R u96 Z1438 96),(R (R Z4909 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2295,(R Z5573 u114 114),Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z6622,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z887,Z4122,(R Z7611 u64 64),Z887⟩,⟨(R u65 Z1689 65),(R (R Z5001 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z5859 u114 114),Z2581,Z2581⟩,⟨Z3292,Z6827,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3545,(R Z7094 u64 64),(R u68 Z163 68)⟩,⟨Z1105,Z4365,Z7803,Z1105⟩,⟨(R Z1971 u110 110),(R Z5179 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2756 53),Z6214,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3758,(R Z7277 u64 64),(R u68 Z371 68)⟩,⟨Z1299,Z4614,Z1299,Z1299⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z5404 u90 90) u114 114),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2922 57),(R Z6448 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,Z3915,(R Z7479 u110 110),Z595⟩,⟨Z1509,(R (R Z4929 u15 15) u79 79),Z1509,Z1509⟩,⟨(R Z2346 u110 110),Z5686,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3093,(R Z6669 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z944,(R Z4167 u114 114),Z7646,Z944⟩,⟨Z1773,(R (R Z5032 u15 15) u79 79),Z1773,Z1773⟩,⟨Z2663,Z5966,Z2663,Z2663⟩,⟨Z3331,(R Z6874 u110 110),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z6881,(R u1 Z8 1)⟩,⟨Z966,Z4179,(R Z7663 u110 110),Z966⟩,⟨Z1799,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1799,Z1799⟩,⟨Z2669,Z5986,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z168 68),Z3563,Z7115,(R u68 Z168 68)⟩,⟨Z1118,Z4376,Z7809,Z1118⟩,⟨(R Z1976 u110 110),Z5186,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2761 53),(R Z6230 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3763,(R Z7287 u110 110),(R u68 Z379 68)⟩,⟨Z1310,(R Z4628 u114 114),Z1310,Z1310⟩,⟨Z2198,(R Z5411 u90 90),Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6462,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4054 u15 15) u79 79),Z7486,(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z4935 u15 15) u79 79),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u48 Z2362 48),(R Z5697 u114 114),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3098,Z6678,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,Z6946,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4234,(R Z7687 u64 64),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5069,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2692,Z6046,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z208 65),Z3593,Z7160,(R u65 Z208 65)⟩,⟨Z1158,Z4484,(R Z7832 u64 64),Z1158⟩,⟨(R u48 Z2038 48),Z5233,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2819 53),Z6310,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,Z3803,(R Z7384 u110 110),Z436⟩,⟨Z1375,(R Z4686 u114 114),Z1375,Z1375⟩,⟨Z2230,Z5480,Z2230,Z2230⟩,⟨Z2946,Z6524,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4077 u15 15) u79 79) u103 103),Z7525,(R u78 Z689 78)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R (R Z4955 u15 15) u79 79) u103 103),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z5741 u103 103) u114 114),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3158,Z6719,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3445,(R Z7018 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4280 u90 90),Z7724,(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z5103,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),(R Z6100 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3642,(R Z7201 u64 64),(R u78 Z274 78)⟩,⟨Z1192,Z4508,(R Z7849 u110 110),Z1192⟩,⟨Z2083,Z5305,Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z6361,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z529,Z3841,Z7428,Z529⟩,⟨Z1409,Z4724,Z1409,Z1409⟩,⟨(R u48 Z2259 48),Z5529,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3012 57),Z6557,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z833,(R (R Z4110 u15 15) u79 79),Z7575,Z833⟩,⟨(R u96 Z1646 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z5826 u114 114),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨(R Z3232 u64 64),Z6796,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,(R Z7067 u64 64),(R u4 Z152 4)⟩,⟨Z1087,(R Z4326 u103 103),Z7760,Z1087⟩,⟨Z1946,(R Z5146 u103 103),Z1946,Z1946⟩,⟨(R u117 Z2744 117),Z6162,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3727,Z7243,(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z4550 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2166 106),(R Z5359 u90 90),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2907,Z6409,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z566 4),Z3880,Z7463,(R u4 Z566 4)⟩,⟨(R Z1470 u31 31),(R (R Z4916 u15 15) u79 79),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2313,Z5584,Z2313,Z2313⟩,⟨Z3072,Z6642,Z3072,Z3072⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4134,(R Z7626 u64 64),(R (R Z914 u90 90) u114 114)⟩,⟨Z1712,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1712,Z1712⟩,⟨Z2633,Z5865,Z2633,Z2633⟩,⟨Z3301,(R Z6835 u110 110),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,(R Z6900 u64 64),(R u1 Z13 1)⟩,⟨Z970,Z4186,(R Z7672 u64 64),Z970⟩,⟨Z1815,(R (R Z5047 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2674,Z6002,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z172 68),Z3572,(R Z7124 u110 110),(R u68 Z172 68)⟩,⟨Z1125,Z4402,(R Z7816 u64 64),Z1125⟩,⟨Z1986,Z5191,Z1986,Z1986⟩,⟨(R u117 Z2782 117),Z6253,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3780,(R Z7292 u64 64),(R u1 Z392 1)⟩,⟨Z1341,Z4640,Z1341,Z1341⟩,⟨Z2209,(R Z5417 u90 90),Z2209,Z2209⟩,⟨(R u121 Z2934 121),Z6482,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4059 u15 15) u79 79) u90 90),Z7494,(R u78 Z633 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2404 48),Z5703,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3102,(R Z6686 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z6979,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4246,Z7694,(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R Z5074 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,Z6061,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z218 65),Z3599,(R Z7167 u110 110),(R u65 Z218 65)⟩,⟨Z1165,Z4494,(R Z7836 u64 64),Z1165⟩,⟨Z2046,(R Z5264 u103 103),Z2046,Z2046⟩,⟨(R u117 Z2833 117),Z6330,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3823,(R (R Z7394 u64 64) u110 110),(R (R Z465 u14 14) u42 42)⟩,⟨Z1381,Z4695,Z1381,Z1381⟩,⟨Z2235,(R Z5494 u114 114),Z2235,Z2235⟩,⟨(R u57 Z2951 57),(R Z6531 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4091 u15 15) u79 79),Z7540,(R u78 Z699 78)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4961 u15 15) u79 79),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u48 Z2456 48),(R Z5748 u103 103),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3178,Z6736,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,(R Z7026 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4292 u90 90) u114 114),Z7730,(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z5112,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z6114,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3651,Z7212,(R Z302 u15 15)⟩,⟨(R u96 Z1210 96),(R Z4520 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2102 57),(R Z5315 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2893,Z6374,Z2893,Z2893⟩⟩,⟨⟨(R Z544 u79 79),Z3860,Z7434,(R Z544 u79 79)⟩,⟨(R Z1419 u32 32),Z4728,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2271 106),(R Z5539 u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3026 121),(R Z6565 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4114 u15 15) u79 79),(R Z7584 u110 110),(R u65 Z849 65)⟩,⟨(R u96 Z1650 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5833,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3237 u31 31),(R Z6805 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3530,Z7076,(R u4 Z156 4)⟩,⟨Z1093,Z4340,Z7766,Z1093⟩,⟨Z1951,Z5163,Z1951,Z1951⟩,⟨(R u117 Z2749 117),Z6178,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3733,(R Z7247 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),(R Z4598 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2178 106),(R (R Z5369 u90 90) u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2911,Z6426,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z581 68),Z3884,Z7471,(R u68 Z581 68)⟩,⟨(R u95 Z1476 95),(R (R Z4920 u15 15) u79 79),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2320,(R (R Z5657 u103 103) u114 114),Z2320,Z2320⟩,⟨Z3076,(R Z6652 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z922,(R Z4146 u103 103),(R Z7632 u64 64),Z922⟩,⟨(R Z1736 u42 42),(R (R Z5024 u15 15) u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z5869,Z2645,Z2645⟩,⟨(R Z3311 u112 112),(R Z6847 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R Z6916 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4198,(R Z7677 u64 64),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R (R Z5051 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z6018,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z176 1),Z3579,Z7132,(R u1 Z176 1)⟩,⟨Z1129,Z4414,Z7821,Z1129⟩,⟨Z1998,(R (R Z5202 u90 90) u114 114),Z1998,Z1998⟩,⟨(R u117 Z2789 117),Z6270,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3787,(R Z7328 u110 110),(R u1 Z405 1)⟩,⟨(R Z1363 u31 31),Z4648,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2220,Z5451,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z6492 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,(R (R Z4063 u15 15) u79 79),Z7509,Z645⟩,⟨(R u96 Z1541 96),(R (R (R (R Z4946 u15 15) u79 79) u90 90) u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2412,(R Z5717 u103 103),Z2412,Z2412⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6694 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R Z6991 u64 64),Z35⟩,⟨(R u68 Z1016 68),(R Z4254 u90 90),(R Z7708 u110 110),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),(R Z5080 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2713 u114 114),Z6077,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R Z249 u14 14),Z3613,(R Z7172 u64 64),(R Z249 u14 14)⟩,⟨Z1174,Z4500,Z7840,Z1174⟩,⟨Z2068,Z5289,Z2068,Z2068⟩,⟨(R u117 Z2845 117),Z6342,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3829,Z7399,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1387,Z4705,Z1387,Z1387⟩,⟨Z2239,Z5502,Z2239,Z2239⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6541,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7558,(R (R u78 Z703 78) u110 110)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4965 u15 15) u79 79),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u48 Z2463 48),(R Z5790 u114 114),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R Z3182 u64 64),(R Z6778 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,(R (R Z7033 u64 64) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4302 u90 90),(R Z7747 u64 64),(R u117 Z1067 117)⟩,⟨Z1931,(R Z5132 u114 114),Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6129,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3682,(R Z7226 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1217 96),(R (R Z4532 u103 103) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5329 u90 90) u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2899,Z6390,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z551 4),Z3868,(R Z7443 u64 64),(R u4 Z551 4)⟩,⟨(R u96 Z1427 96),(R (R (R Z4905 u15 15) u79 79) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2282 106),Z5562,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3036 121),Z6606,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z869,(R (R Z4118 u15 15) u79 79),Z7594,Z869⟩,⟨Z1659,(R (R Z4998 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5855 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u95 Z3256 95),Z6823,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3539,Z7087,(R u68 Z160 68)⟩,⟨Z1100,Z4358,(R Z7799 u110 110),Z1100⟩,⟨Z1963,Z5169,Z1963,Z1963⟩,⟨Z2753,Z6202,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z3739,Z7269,(R u68 Z365 68)⟩,⟨(R Z1282 u90 90),Z4606,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5393 u90 90),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2917 57),Z6440,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z589 68),Z3907,Z7476,(R u68 Z589 68)⟩,⟨Z1500,(R (R Z4925 u15 15) u79 79),Z1500,Z1500⟩,⟨(R Z2342 u110 110),(R Z5681 u114 114),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3088,Z6662,Z3088,Z3088⟩⟩,⟨⟨Z938,Z4158,Z7640,Z938⟩,⟨(R Z1761 u114 114),(R (R Z5028 u15 15) u79 79),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2660,Z5954,Z2660,Z2660⟩,⟨Z3323,(R Z6868 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z6935,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4218,(R Z7682 u110 110),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R (R Z5055 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,(R Z6028 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z186 1),Z3585,Z7150,(R u1 Z186 1)⟩,⟨(R Z1153 u31 31),(R Z4470 u103 103),(R Z7827 u110 110),(R Z1153 u31 31)⟩,⟨Z2031,(R Z5207 u90 90),Z2031,Z2031⟩,⟨(R u53 Z2809 53),Z6298,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3794,(R Z7349 u110 110),(R u65 Z427 65)⟩,⟨Z1370,(R Z4678 u114 114),Z1370,Z1370⟩,⟨Z2224,(R Z5462 u103 103),Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z6514,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4067 u15 15) u79 79),Z7516,(R u78 Z681 78)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R (R Z4950 u15 15) u79 79) u90 90),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2439,(R (R Z5726 u103 103) u114 114),Z2439,Z2439⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6706 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,Z7010,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4266 u90 90),(R Z7719 u110 110),(R u53 Z1030 53)⟩,⟨Z1871,(R Z5086 u90 90),Z1871,Z1871⟩,⟨Z2717,Z6094,Z2717,Z2717⟩⟩,⟨⟨(R u78 Z262 78),Z3635,Z7196,(R u78 Z262 78)⟩,⟨Z1183,Z4504,(R (R Z7845 u64 64) u110 110),Z1183⟩,⟨(R Z2079 u103 103),(R Z5300 u114 114),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2866,(R Z6348 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R Z515 u15 15),Z3835,Z7408,(R Z515 u15 15)⟩,⟨Z1397,Z4714,Z1397,Z1397⟩,⟨(R u48 Z2247 48),(R Z5521 u103 103),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3002 57),Z6549,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4106 u15 15) u79 79),(R Z7565 u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R u95 Z1642 95) 96),(R (R Z4971 u15 15) u79 79),(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩,⟨(R u48 Z2472 48),Z5810,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R Z3207 u110 110),Z6790,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3496,Z7038,(R u4 Z146 4)⟩,⟨Z1079,(R Z4310 u90 90),(R Z7755 u110 110),Z1079⟩,⟨Z1939,Z5137,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6146,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3689,(R Z7237 u64 64),Z334⟩,⟨(R u96 Z1226 96),(R Z4542 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2125 121),(R Z5339 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2903,(R Z6399 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z560 4),Z3876,Z7450,(R u4 Z560 4)⟩,⟨(R u96 Z1439 96),(R (R (R Z4910 u15 15) u79 79) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2297,(R Z5574 u114 114),Z2297,Z2297⟩,⟨(R u121 Z3040 121),(R Z6626 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z888,(R Z4126 u90 90),(R Z7617 u64 64),Z888⟩,⟨(R u65 Z1692 65),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z5860 u114 114),Z2582,Z2582⟩,⟨(R u96 Z3294 96),(R Z6828 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3546,(R Z7106 u64 64),(R u68 Z164 68)⟩,⟨Z1113,Z4366,(R Z7804 u110 110),Z1113⟩,⟨(R Z1972 u110 110),(R Z5181 u114 114),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2757 53),(R Z6218 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3759,(R Z7279 u110 110),(R u68 Z372 68)⟩,⟨Z1300,Z4616,Z1300,Z1300⟩,⟨Z2189,(R (R Z5406 u90 90) u114 114),Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z6450,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,Z3963,Z7480,Z599⟩,⟨Z1518,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1518,Z1518⟩,⟨Z2347,(R Z5693 u114 114),Z2347,Z2347⟩,⟨Z3094,(R Z6670 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z956,Z4170,Z7649,Z956⟩,⟨Z1777,(R (R Z5033 u15 15) u79 79),Z1777,Z1777⟩,⟨Z2665,Z5970,Z2665,Z2665⟩,⟨Z3333,Z6875,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,(R Z6882 u64 64),(R u1 Z10 1)⟩,⟨Z967,Z4181,Z7665,Z967⟩,⟨Z1805,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1805,Z1805⟩,⟨Z2670,Z5989,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z169 68),Z3566,(R Z7117 u64 64),(R u68 Z169 68)⟩,⟨Z1119,(R Z4380 u103 103),Z7810,Z1119⟩,⟨Z1981,Z5188,Z1981,Z1981⟩,⟨(R u53 Z2762 53),(R Z6232 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,Z3775,(R (R Z7289 u64 64) u110 110),Z384⟩,⟨Z1311,Z4630,Z1311,Z1311⟩,⟨Z2202,(R Z5413 u90 90),Z2202,Z2202⟩,⟨(R u121 Z2931 121),Z6470,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4056 u15 15) u79 79),(R Z7487 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1528 96),(R (R Z4936 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2401,Z5698,Z2401,Z2401⟩,⟨Z3099,Z6680,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,(R Z6958 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z4236,Z7689,(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z5071,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,Z6050,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z212 65),Z3594,Z7161,(R u65 Z212 65)⟩,⟨(R u95 Z1160 95),(R Z4490 u114 114),(R Z7833 u110 110),(R u95 Z1160 95)⟩,⟨(R u48 Z2039 48),Z5234,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2820 53),Z6318,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,Z3805,Z7385,Z440⟩,⟨Z1377,(R Z4688 u114 114),Z1377,Z1377⟩,⟨Z2232,Z5485,Z2232,Z2232⟩,⟨(R u57 Z2947 57),Z6526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4078 u15 15) u79 79) u103 103),(R Z7527 u110 110),(R u78 Z690 78)⟩,⟨(R u95 Z1597 95),(R (R Z4957 u15 15) u79 79),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z5742 u103 103) u114 114),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3175,Z6725,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z88,Z3446,(R Z7021 u64 64),Z88⟩,⟨(R u117 Z1053 117),(R Z4282 u90 90),(R Z7726 u64 64),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z5107,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z6102,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z277,Z3644,Z7202,Z277⟩,⟨(R Z1203 u32 32),Z4510,(R (R Z7850 u64 64) u110 110),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z5306,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),Z6362,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),Z3854,(R Z7430 u110 110),(R Z540 u79 79)⟩,⟨Z1410,Z4725,Z1410,Z1410⟩,⟨(R u48 Z2261 48),Z5530,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3013 57),Z6558,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4111 u15 15) u79 79),Z7576,(R u65 Z840 65)⟩,⟨(R u96 Z1647 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z5827 u114 114),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6798,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,Z7068,(R u4 Z153 4)⟩,⟨Z1088,(R Z4328 u103 103),(R Z7762 u64 64),Z1088⟩,⟨Z1947,(R Z5147 u103 103),Z1947,Z1947⟩,⟨(R u117 Z2745 117),(R Z6166 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3729,(R Z7244 u110 110),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z4552 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2171 106),(R Z5361 u90 90),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2908,Z6410,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z574 68),Z3881,Z7465,(R u68 Z574 68)⟩,⟨(R Z1471 u31 31),(R (R Z4917 u15 15) u79 79),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2316,Z5585,Z2316,Z2316⟩,⟨(R Z3073 u64 64),Z6644,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4142,(R Z7627 u110 110),(R (R Z915 u90 90) u114 114)⟩,⟨Z1718,(R (R (R Z5010 u15 15) u79 79) u103 103),Z1718,Z1718⟩,⟨Z2634,Z5866,Z2634,Z2634⟩,⟨(R u96 Z3303 96),(R Z6838 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z6904,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4188,(R Z7674 u110 110),(R u4 Z973 4)⟩,⟨(R Z1816 u103 103),(R (R Z5048 u15 15) u79 79),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2675,Z6006,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z173 68),Z3574,Z7126,(R u68 Z173 68)⟩,⟨Z1126,Z4404,(R Z7817 u64 64),Z1126⟩,⟨Z1990,Z5192,Z1990,Z1990⟩,⟨(R u117 Z2783 117),Z6254,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3783,Z7301,(R u1 Z395 1)⟩,⟨Z1343,Z4642,Z1343,Z1343⟩,⟨Z2210,Z5430,Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z6484,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4060 u15 15) u79 79) u90 90),(R Z7500 u64 64),(R u78 Z634 78)⟩,⟨Z1535,(R (R (R (R Z4941 u15 15) u79 79) u90 90) u103 103),Z1535,Z1535⟩,⟨(R u48 Z2406 48),Z5705,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3103,(R Z6688 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R Z6981 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z4248,Z7695,(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R Z5076 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6062,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z219 65),Z3601,(R (R Z7169 u64 64) u110 110),(R u65 Z219 65)⟩,⟨Z1167,Z4496,(R Z7837 u110 110),Z1167⟩,⟨(R u48 Z2047 48),(R Z5266 u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2834 117),(R Z6334 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3826,(R Z7396 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u95 Z1384 95),Z4702,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2236,(R Z5498 u114 114),Z2236,Z2236⟩,⟨(R u57 Z2953 57),(R Z6532 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4092 u15 15) u79 79),(R Z7551 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4962 u15 15) u79 79),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u48 Z2458 48),(R Z5750 u103 103),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R Z3179 u64 64),(R Z6747 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3472,Z7028,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4294 u90 90),(R Z7731 u64 64),(R u117 Z1062 117)⟩,⟨Z1924,Z5113,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6118,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3671,(R Z7214 u64 64),(R Z303 u15 15)⟩,⟨Z1212,(R Z4522 u103 103),Z1212,Z1212⟩,⟨(R Z2105 u42 42),(R Z5325 u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2895,Z6378,Z2895,Z2895⟩⟩,⟨⟨(R Z545 u79 79),Z3861,Z7438,(R Z545 u79 79)⟩,⟨(R Z1420 u32 32),Z4730,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2272 106),(R Z5540 u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3027 121),(R Z6566 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4115 u15 15) u79 79),Z7586,(R u65 Z851 65)⟩,⟨(R u96 Z1651 96),(R (R Z4994 u15 15) u79 79),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5836,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u95 Z3244 95),Z6808,(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,(R Z7081 u64 64),(R u4 Z157 4)⟩,⟨Z1094,(R Z4346 u114 114),(R Z7767 u64 64),Z1094⟩,⟨Z1954,Z5164,Z1954,Z1954⟩,⟨(R u117 Z2750 117),Z6190,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3735,Z7254,(R u4 Z352 4)⟩,⟨(R u121 Z1277 121),(R Z4600 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2182 106),(R (R Z5371 u90 90) u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2914 57),Z6430,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),Z3885,(R Z7473 u64 64),(R u68 Z583 68)⟩,⟨(R u95 Z1485 95),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2321,(R Z5658 u103 103),Z2321,Z2321⟩,⟨Z3084,Z6654,Z3084,Z3084⟩⟩,⟨⟨Z924,(R Z4148 u103 103),Z7633,Z924⟩,⟨(R Z1737 u42 42),(R (R Z5025 u15 15) u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2649,Z5871,Z2649,Z2649⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z6928 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4206,(R Z7678 u110 110),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R (R Z5052 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,Z6020,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z180 1),Z3581,Z7135,(R u1 Z180 1)⟩,⟨Z1132,Z4416,(R Z7822 u64 64),Z1132⟩,⟨Z2001,(R Z5203 u90 90),Z2001,Z2001⟩,⟨(R Z2805 u114 114),(R Z6278 u110 110),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u65 Z415 65),Z3789,(R Z7331 u64 64),(R u65 Z415 65)⟩,⟨(R Z1364 u31 31),(R Z4674 u114 114),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2221,Z5452,Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z6493,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4064 u15 15) u79 79),Z7510,(R Z651 u79 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2413,(R Z5721 u103 103),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6698 u64 64) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,Z6998,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z4256 u90 90),Z7713,Z1018⟩,⟨(R u68 Z1862 68),(R (R Z5082 u90 90) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2714 u114 114),Z6078,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R Z250 u14 14),Z3620,(R Z7184 u110 110),(R Z250 u14 14)⟩,⟨(R u95 Z1175 95),Z4501,(R Z7841 u64 64),(R u95 Z1175 95)⟩,⟨Z2072,Z5290,Z2072,Z2072⟩,⟨(R u117 Z2847 117),(R Z6345 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,Z3830,Z7400,Z493⟩,⟨Z1391,Z4706,Z1391,Z1391⟩,⟨Z2240,Z5505,Z2240,Z2240⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6542,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4101 u15 15) u79 79),(R Z7560 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R u96 (R u95 Z1639 95) 96),(R (R Z4967 u15 15) u79 79),(R u96 (R u95 Z1639 95) 96),(R u96 (R u95 Z1639 95) 96)⟩,⟨(R u48 Z2465 48),Z5792,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3183,Z6781,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3491,Z7034,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4303 u90 90),Z7751,(R u117 Z1069 117)⟩,⟨Z1933,Z5134,Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6130,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3683,Z7227,(R Z330 u103 103)⟩,⟨(R u96 Z1219 96),(R Z4534 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5334 u90 90) u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2900,Z6394,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z554 4),Z3873,Z7447,(R u4 Z554 4)⟩,⟨Z1429,(R (R Z4906 u15 15) u79 79),Z1429,Z1429⟩,⟨(R u106 Z2284 106),Z5563,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3037 121),(R Z6614 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z882,(R (R Z4119 u15 15) u79 79),Z7595,Z882⟩,⟨(R u1 Z1663 1),(R (R Z4999 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5856 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u95 Z3257 95),(R Z6825 u110 110),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,Z7089,(R u68 Z161 68)⟩,⟨Z1101,Z4362,Z7800,Z1101⟩,⟨Z1966,Z5170,Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6206,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3741,Z7272,(R u68 Z366 68)⟩,⟨Z1290,Z4608,Z1290,Z1290⟩,⟨(R u106 Z2186 106),(R Z5395 u90 90),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2918 57),Z6442,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3910 u90 90),Z7477,(R u68 Z590 68)⟩,⟨Z1505,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1505,Z1505⟩,⟨(R Z2344 u110 110),Z5684,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3090,Z6663,Z3090,Z3090⟩⟩,⟨⟨Z940,(R Z4165 u114 114),Z7641,Z940⟩,⟨Z1765,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1765,Z1765⟩,⟨Z2661,Z5958,Z2661,Z2661⟩,⟨Z3325,Z6871,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z6940,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4220,(R (R Z7684 u64 64) u110 110),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),(R (R Z5056 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,Z6030,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z202 65),Z3586,(R Z7151 u64 64),(R u65 Z202 65)⟩,⟨(R Z1155 u31 31),(R Z4472 u103 103),(R (R Z7829 u64 64) u110 110),(R Z1155 u31 31)⟩,⟨(R u48 Z2032 48),Z5208,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2810 53),Z6302,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3799,(R Z7352 u64 64),(R u65 Z428 65)⟩,⟨(R u95 Z1372 95),(R Z4679 u114 114),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2225,(R Z5463 u103 103),Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R Z6518 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4068 u15 15) u79 79),Z7520,(R u78 Z683 78)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z5728 u103 103),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6708 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,(R Z7012 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4268 u90 90),Z7720,(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5087 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2718 u114 114),(R Z6097 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u78 Z263 78),Z3637,Z7197,(R u78 Z263 78)⟩,⟨Z1185,Z4505,Z7846,Z1185⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5302 u114 114),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2875,Z6350,Z2875,Z2875⟩⟩,⟨⟨Z517,Z3837,(R Z7410 u64 64),Z517⟩,⟨Z1398,Z4716,Z1398,Z1398⟩,⟨(R u48 Z2248 48),Z5524,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3003 57),Z6550,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4107 u15 15) u79 79),(R Z7566 u64 64),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1643 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u48 Z2475 48) u64 64),Z5816,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨(R Z3208 u110 110),(R Z6792 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3498,Z7042,(R u4 Z147 4)⟩,⟨Z1081,(R Z4312 u90 90),Z7756,Z1081⟩,⟨Z1942,(R Z5140 u103 103),Z1942,Z1942⟩,⟨(R u117 Z2741 117),(R Z6154 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3706,Z7238,(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z4544 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2126 121),(R (R Z5352 u90 90) u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2904,(R Z6400 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z561 4),Z3877,(R Z7452 u64 64),(R u4 Z561 4)⟩,⟨(R Z1444 u90 90),(R (R Z4912 u15 15) u79 79),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2299,(R Z5575 u114 114),Z2299,Z2299⟩,⟨(R u121 Z3041 121),Z6630,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z890,(R Z4127 u90 90),(R Z7619 u110 110),Z890⟩,⟨(R u65 Z1698 65),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R Z5861 u114 114),Z2585,Z2585⟩,⟨Z3295,Z6829,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3547,Z7107,(R u68 Z165 68)⟩,⟨Z1114,Z4367,Z7805,Z1114⟩,⟨Z1973,(R Z5182 u114 114),Z1973,Z1973⟩,⟨(R u53 Z2758 53),Z6222,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3760,Z7280,(R u68 Z373 68)⟩,⟨Z1302,Z4618,Z1302,Z1302⟩,⟨Z2193,(R (R Z5407 u90 90) u114 114),Z2193,Z2193⟩,⟨(R u57 Z2927 57),Z6453,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z619,Z3967,(R Z7482 u64 64),Z619⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4932 u15 15) u79 79),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u48 Z2350 48),(R Z5694 u114 114),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3095,(R Z6672 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z958,Z4174,Z7650,Z958⟩,⟨Z1782,(R (R Z5034 u15 15) u79 79),Z1782,Z1782⟩,⟨Z2666,Z5974,Z2666,Z2666⟩,⟨Z3335,(R Z6877 u64 64),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39505 ok39505)
