import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s37761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 8117504231320823922724) (lf 90117)) (node (lf 3288670245) (lf 126454441230366) (lf 3288670245) (lf 3288670245)) (node (lf 51132458688525) (lf 1022405085873045518) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528037642313) (lf 8191075022739054264334) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 8560145035292481929272) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 102266258800686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 1022424878559035428) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 7231844335302459260950) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738740763) (lf 3441023) (lf 1153049062452035672) (lf 50031738740763)) (node (lf 34638576050203) (lf 112162668904506) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 1022425980218163268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 846764701210902554) (lf 16712130791) (lf 16712130791))) (node (node (lf 122606352326799) (lf 917511) (lf 122606352326799) (lf 122606352326799)) (node (lf 13490495683) (lf 125358687682646) (lf 13490495683) (lf 13490495683)) (node (lf 12913288357382577569822) (lf 7231862344203410636812) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304358953151) (lf 7010591498306157215776) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597603) (lf 3424565) (lf 7010591507102250238000) (lf 1597603)) (node (lf 8560118009301034123428) (lf 837765192095219756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301325) (lf 1022401787874983958) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 846777894545326094) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044522893318) (lf 3391845) (lf 140750240579646) (lf 81605370723245044522893318)) (node (lf 7583703081) (lf 125356003328046) (lf 7583703081) (lf 7583703081)) (node (lf 1761491) (lf 140752723427366) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510795824) (lf 846773497035620374) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 981886983952621706) (lf 1116979578067157022) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227823600260169882) (lf 126456320278586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 1044959922616074328) (lf 16711885001) (lf 16711885001)) (node (lf 141303956300009) (lf 8560081968405024210970) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8191210140627843072142) (lf 783713199668428830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127007486173379) (lf 8486529214475047567450) (lf 127007486173379) (lf 127007486173379)) (node (lf 827491) (lf 7674674273965792755724) (lf 827491) (lf 827491)) (node (lf 17249042680) (lf 140750106132512) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 139269) (lf 3547567) (lf 7305766433879904206896) (lf 139269)) (node (lf 26941055082509) (lf 1116994970222805036) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534031) (lf 1022413882771505178) (lf 52232104534031) (lf 52232104534031)) (node (lf 1941675) (lf 7305766415188206534670) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3285391) (lf 140753059151976) (lf 5435957263)) (node (lf 11363716797751741530148) (lf 963872580610506804) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 2007261) (lf 124807187726392) (lf 2007261) (lf 2007261)) (node (lf 2007251) (lf 855787293360242710) (lf 2007251) (lf 2007251))) (node (node (lf 1810621) (lf 95666572230702) (lf 1810621) (lf 1810621)) (node (lf 17114325179) (lf 8486484170782192386124) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 5903633720499123699724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812229816) (lf 8560172040397571784730) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013887651) (lf 95668115193886) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 139654620758136) (lf 5973352521) (lf 5973352521)) (node (lf 130307497435301) (lf 1153042460281896972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195149) (lf 8560181050895361425440) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646761) (lf 3408207) (lf 8560226095687728234544) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 15301640236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 1022421579755667488) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 5903651740395191353366) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 3424633) (lf 8560280149878373056580) (lf 14027202705)) (node (lf 16577454231) (lf 1135024762163740724) (lf 16577454231) (lf 16577454231)) (node (lf 122610110882003) (lf 124808529936464) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 8117450180428713984022) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 112159246647372) (lf 52228882915351) (lf 52228882915351)) (node (lf 1597507) (lf 117661569302606) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 1153006176397639692) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065690716) (lf 6789149504627947126816) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10846892702916925472774) (lf 837756399626174494) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107537483) (lf 1022413881831981068) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394310) (lf 7010456380421731205134) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 846773497975144484) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3391789) (lf 8560081975002093977638) (lf 548871)) (node (lf 7046832169) (lf 139648580960286) (lf 7046832169) (lf 7046832169)) (node (lf 59929625468997) (lf 1022418280012775438) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835916005) (lf 8117306060842591354894) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 8560172056890246201400) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 918829989012013102) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 1022438072698765348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7449731119) (lf 8191075027137100775446) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404369013426501148690) (lf 86870478651422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11585104749883086422042) (lf 7896134307331279798330) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076798001593970114710) (lf 1044959921273897028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 8117288053041151606810) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218076311) (lf 16912539772) (lf 122606218076311) (lf 122606218076311)) (node (lf 15369543875) (lf 138552827412566) (lf 15369543875) (lf 15369543875)) (node (lf 140202699612367) (lf 6789194529629104635916) (lf 140202699612367) (lf 140202699612367)) (node (lf 140204310257855) (lf 8117396142730743578656) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 565253) (lf 3309881) (lf 8117396151526836600880) (lf 565253)) (node (lf 3959791659) (lf 1035923578652311596) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 1022413882503069718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 8117396132835138928654) (lf 892971) (lf 892971))) (node (node (lf 113810124955787) (lf 3408231) (lf 936857586761334854) (lf 113810124955787)) (node (lf 11879694504) (lf 138550143057966) (lf 11879694504) (lf 11879694504)) (node (lf 14430134467) (lf 855780692867924016) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 8117360108436166410262) (lf 958563) (lf 958563))) (node (node (lf 1269901) (lf 3490021383) (lf 1269901) (lf 1269901)) (node (lf 4228341807) (lf 139650460008506) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278171) (lf 1044959923018727518) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775325369) (lf 7674674281662374150170) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846481) (lf 927828389891768350) (lf 2214846481) (lf 2214846481)) (node (lf 8486430125394151096454) (lf 15301738596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876195) (lf 936852085981970444) (lf 1876195) (lf 1876195)) (node (lf 3326211) (lf 7969849211738563002400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 204817) (lf 3260741) (lf 8560145030894435418160) (lf 204817)) (node (lf 11068532859376786292748) (lf 112157702848556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929465358) (lf 1022424877887946778) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 8560145012202737745934) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3457393) (lf 1153030369009254462) (lf 3288604689)) (node (lf 12819308723) (lf 13690830900) (lf 12819308723) (lf 12819308723)) (node (lf 48934106587207) (lf 1022438074040942648) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 972880883672088598) (lf 2023635) (lf 2023635))) (node (node (lf 18144022454295) (lf 425989) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819226783) (lf 13691125836) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 846759202713157644) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 8560289133987883630618) (lf 1024123) (lf 1024123))) (node (node (lf 29140078370853) (lf 9371729702649489375262) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 9298194966416557129828) (lf 14027399367) (lf 14027399367)) (node (lf 9003056068993060733092) (lf 6493929531958414721038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 8560226086891635212320) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1812045835) (lf 3178833) (lf 1153042462697816112) (lf 1812045835)) (node (lf 97318524477583) (lf 16912449580) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 1022431475360464928) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389500973) (lf 7010456384819777716246) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256524826167014998022) (lf 3187075) (lf 8560226107782356140102) (lf 10256524826167014998022)) (node (lf 1107989974287270038) (lf 15301640244) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610110881943) (lf 124809335242844) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 8191246163922941165590) (lf 2040053) (lf 2040053))) (node (node (lf 34636696838159) (lf 1026938369496236037) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624729795) (lf 125358150811726) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 6789122472035066576908) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 8560036935707285307424) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10847144907794593103878) (lf 112160789856286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214411) (lf 1022421578413490188) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 8191048001141289992206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 7231952429390097743908) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 140750106181670) (lf 286739)) (node (lf 12416524455) (lf 9298185920734395400222) (lf 12416524455) (lf 12416524455)) (node (lf 100344827885064449117683724) (lf 1022424877082640398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899593) (lf 846773496498749454) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13758505101) (lf 3244381) (lf 8560280143281303289912) (lf 13758505101)) (node (lf 62125695688745) (lf 8486430111093989425198) (lf 62125695688745) (lf 62125695688745)) (node (lf 941365585509941392) (lf 1022418281623388198) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114718415) (lf 846766899965755414) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698143899) (lf 918821194462494750) (lf 14698143899) (lf 14698143899)) (node (lf 103916399648923) (lf 9298086856935755857978) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549304248486510664) (lf 1022439174492110918) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2023639) (lf 7231862351899992031258) (lf 2023639) (lf 2023639))) (node (node (lf 105014031999119) (lf 1117018059967332359) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 9150621006130030886998) (lf 1630279) (lf 1630279)) (node (lf 122609976598687) (lf 7305703363693911605260) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445881521099733975230) (lf 855787294031331360) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 319495) (lf 3473723) (lf 855787295105073200) (lf 319495)) (node (lf 3959775243) (lf 1144009971319816236) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898083468) (lf 138001326981142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 855787292823371790) (lf 811083) (lf 811083))) (node (node (lf 7600770206283894702214) (lf 3309929) (lf 990906279848018000) (lf 7600770206283894702214)) (node (lf 11879645328) (lf 9150611976940543574062) (lf 11879645328) (lf 11879645328)) (node (lf 1810643) (lf 1022438073504071728) (lf 1810643) (lf 1810643)) (node (lf 974931) (lf 846777895082197014) (lf 974931) (lf 974931))) (node (node (lf 14832328845) (lf 1105964) (lf 14832328845) (lf 14832328845)) (node (lf 8523341871) (lf 1144016568390123578) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357895706) (lf 5903597691702104670220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 990895282450038810) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 1035914782559272990) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 15435956326) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7305766414088694906892) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 1153025968949411872) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3211591) (lf 8117450194722365145136) (lf 598041)) (node (lf 26941189349391) (lf 13825065004) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 1044959918455324698) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056363) (lf 1153030365788028942) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3359091) (lf 1153042463637340222) (lf 10805715087)) (node (lf 12819308695) (lf 981897974504865844) (lf 12819308695) (lf 12819308695)) (node (lf 52232641470487) (lf 140754334187576) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859763) (lf 140750106050582) (lf 1859763) (lf 1859763))) (node (node (lf 18144022421519) (lf 12482723845) (lf 18144022421519) (lf 18144022421519)) (node (lf 1144019321196232862) (lf 8486529206778466173004) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1567320846287716428) (lf 8117243009348296425484) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2072827) (lf 6789140497428692369440) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 10603626526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 1144052852273938544) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 7231799294908138962958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293455) (lf 8191345248612301635616) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10403029131) (lf 3342673) (lf 882808893406216248) (lf 10403029131)) (node (lf 105015105904807) (lf 138546787516460) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 1044959918857977888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484301) (lf 8191048005539336503318) (lf 16980484301) (lf 16980484301))) (node (node (lf 117658348609670) (lf 3416479) (lf 1153042464174211142) (lf 117658348609670)) (node (lf 1515577) (lf 16912449588) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 17181409379) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 8191345243114743496726) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615255) (lf 14630469639) (lf 88521357615255) (lf 88521357615255)) (node (lf 55530236715075) (lf 138552290541646) (lf 55530236715075) (lf 55530236715075)) (node (lf 69825364451407) (lf 7305631306099873546252) (lf 69825364451407) (lf 69825364451407)) (node (lf 9335178535360133824700) (lf 7231916398394055458848) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503515811) (lf 8043708244528061857822) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 1022435872064864268) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 6125039686479826386958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178789) (lf 855787294299766820) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 1153040263003439142) (lf 1138823)) (node (lf 15637749925) (lf 9298194927933650157598) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 1044959917650018318) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 8117360104038119899150) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81604190059559036492267526) (lf 3277151) (lf 882809993186279486) (lf 81604190059559036492267526)) (node (lf 3288703017) (lf 963865985285799982) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 1022425978204897318) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7231871356900223533078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102815008776331) (lf 10603446279) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 9298122885732774887482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900403601495359512) (lf 1022439175163199568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164312) (lf 7231916395095520575514) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7010483411371519295630) (lf 126452897808486) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821732469624815622) (lf 14630649946) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1004422578034032798) (lf 1153018271025725452) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304291885304) (lf 972880884343177248) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1368199) (lf 3375425) (lf 990895283926433840) (lf 1368199)) (node (lf 12550758563) (lf 7516618796) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 1044959918186889238) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958125) (lf 990895281644732430) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3441003) (lf 999917877149286488) (lf 1187857)) (node (lf 1466531) (lf 9298194936729743179822) (lf 1466531) (lf 1466531)) (node (lf 16443449541) (lf 140752723509296) (lf 16443449541) (lf 16443449541)) (node (lf 679987) (lf 8117396137233185439766) (lf 679987) (lf 679987))) (node (node (lf 1810593) (lf 11677319175) (lf 1810593) (lf 1810593)) (node (lf 69823216705567) (lf 117661435084876) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350171) (lf 7674485122781442850828) (lf 122610379350171) (lf 122610379350171)) (node (lf 141303956054201) (lf 8191210137324945391642) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476967587) (lf 7527055295275178770462) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 16643981424) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 8117450174931155845132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 8191237162221244547104) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3342663) (lf 8560181059691454447664) (lf 1384583)) (node (lf 34637770711055) (lf 117655261069356) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606508239) (lf 1022413883174158368) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194661) (lf 8191345238716696985614) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3539315) (lf 1153030369411907652) (lf 11879456909)) (node (lf 12819259559) (lf 14362001460) (lf 12819259559) (lf 12819259559)) (node (lf 65426780905495) (lf 124807724630084) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389599349) (lf 8191210135125922136086) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165839) (lf 1135009369739460666) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825606689) (lf 9371972922318135263308) (lf 3825606689) (lf 3825606689)) (node (lf 1810651) (lf 6493947545257412608012) (lf 1810651) (lf 1810651)) (node (lf 2072701) (lf 7305649331493499338784) (lf 2072701) (lf 2072701))) (node (node (lf 125355601207458) (lf 1144001175226843166) (lf 125355601207458) (lf 125355601207458)) (node (lf 15638143177) (lf 1022401787203895308) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288199) (lf 8559964868217642598414) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277079) (lf 1153043561135718432) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11476787339) (lf 3178841) (lf 140750106329144) (lf 11476787339)) (node (lf 131403384938639) (lf 11677368366) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 1022413883442593828) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523751535) (lf 6493974572352735019030) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 3539325) (lf 1153042464845299792) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 126451354222644) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976533143) (lf 1022435875420307518) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 1153049058022850582) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357582479) (lf 15435874309) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 1035941171509903438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 52232641437727) (lf 8560009903114404757516) (lf 52232641437727) (lf 52232641437727)) (node (lf 14093884496544902398014) (lf 8191147090228696973344) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2751782949) (lf 8412679154799943008286) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 140752723214348) (lf 14698504331) (lf 14698504331)) (node (lf 66527500754985) (lf 7010483402019495477262) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326245) (lf 7231979450987862016036) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8560226089090658467876) (lf 155653)) (node (lf 3825541157) (lf 10604118046) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140421) (lf 1022407284896333838) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642281) (lf 8560009904213916385294) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3359067) (lf 1153025970560024632) (lf 1155085)) (node (lf 8781505959783715651726) (lf 837765195719196718) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 1022425978070679588) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 7305631311597431685142) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738707987) (lf 3473791) (lf 1153049062720471132) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 8412634134196832010298) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076798002144061571222) (lf 1022431477776384068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 7010483408616565243930) (lf 16712130775) (lf 16712130775))) (node (node (lf 122608365609119) (lf 1106032) (lf 122608365609119) (lf 122608365609119)) (node (lf 125907571876035) (lf 126458199326806) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610245099727) (lf 7674584201973245181964) (lf 122610245099727) (lf 122610245099727)) (node (lf 141304358887647) (lf 7231952427191074488352) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 106663500660870) (lf 3473717) (lf 7231952435987167510576) (lf 106663500660870)) (node (lf 1400875) (lf 918829986595848236) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1022405086409916438) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 7010591488410552565774) (lf 893027) (lf 893027))) (node (node (lf 87420906365067) (lf 3424613) (lf 936856487249707076) (lf 87420906365067)) (node (lf 7583703057) (lf 126455514972206) (lf 7583703057) (lf 7583703057)) (node (lf 1794259) (lf 1022418282294476848) (lf 1794259) (lf 1794259)) (node (lf 13577312605488242360368) (lf 7010555464011580047382) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1319067) (lf 1134993976576671774) (lf 1319067) (lf 1319067)) (node (lf 16980091067) (lf 12483166266) (lf 16980091067) (lf 16980091067)) (node (lf 136354006221000) (lf 140752723837016) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956299993) (lf 1153018271965249562) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8191210140077751713934) (lf 86864908615710) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044291) (lf 9298185953719744233562) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 8117396131735627300876) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 7231979448788838760480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204805) (lf 3178821) (lf 7674701315354766327856) (lf 204805)) (node (lf 11068262641749675245580) (lf 1144016568389681196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232104501263) (lf 1022418280818081818) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958115) (lf 7674701296663068655630) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3375473) (lf 8117450202418946539582) (lf 2214731789)) (node (lf 1387172460663054386) (lf 12482723892) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 2007237) (lf 1022425979412856888) (lf 2007237) (lf 2007237)) (node (lf 2007219) (lf 882808891124514838) (lf 2007219) (lf 2007219))) (node (node (lf 14832607373) (lf 1116988373152940039) (lf 14832607373) (lf 14832607373)) (node (lf 105015911243935) (lf 981896876469731404) (lf 105015911243935) (lf 105015911243935)) (node (lf 9224371956933029609626) (lf 6051207673089068548108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9187586568371679461560) (lf 8191291202118238208026) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8338730055520019054755) (lf 8412499010814847860766) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 139654889193596) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 1153049057351761932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 1153030366995988512) (lf 3244301) (lf 3244301)))) (node (node (node (lf 109962438246534) (lf 3440975) (lf 1153035865627951152) (lf 109962438246534)) (node (lf 105015240155307) (lf 15435874348) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439694991) (lf 1130507970812559392) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693645) (lf 6493947550754970746902) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 1153042464039993412) (lf 7674638256168252850316)) (node (lf 16577257623) (lf 14630469684) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748119) (lf 118759873077336) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 8560172038198548529174) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 981897977524863054) (lf 34636696870927) (lf 34636696870927)) (node (lf 4765294659) (lf 963883577471844430) (lf 4765294659) (lf 4765294659)) (node (lf 1810637) (lf 6051252709085342334988) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 846768000148488224) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811084653856798556166) (lf 9150422816960100646942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394278) (lf 7231817309306648477710) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 8560081973902582349860) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 1153018272770555942) (lf 155659)) (node (lf 7046897705) (lf 8486529181489698734110) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 103363623280654) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608659657) (lf 8560027918612425900046) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9887797121270128132100) (lf 3490139) (lf 8117504242315940200504) (lf 9887797121270128132100)) (node (lf 26941189365801) (lf 9150503890549486485550) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858316945) (lf 1044959919126413348) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 8560009908611962896406) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404369013426501148682) (lf 783713205641134110) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94905178124557991190806554) (lf 113262180548666) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 140752723673156) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 8191075029336124031002) (lf 2089207) (lf 2089207))) (node (node (lf 105014032031887) (lf 17046683653) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758963909) (lf 139652339056726) (lf 13758963909) (lf 13758963909)) (node (lf 122610245034143) (lf 846773496364531724) (lf 122610245034143) (lf 122610245034143)) (node (lf 140203773386943) (lf 8191183119025716002848) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8191183127821809025072) (lf 1105927)) (node (lf 3020251147) (lf 95665028186156) (lf 3020251147) (lf 3020251147)) (node (lf 8707800064226900869260) (lf 1022418280549646358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 8191183109130111352846) (lf 909411) (lf 909411))) (node (node (lf 113811198697611) (lf 3424615) (lf 990900782289879110) (lf 113811198697611)) (node (lf 97318457376912) (lf 139649654702126) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569923) (lf 1022421580829409328) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 8191147084731138834454) (lf 958547) (lf 958547))) (node (node (lf 1548443) (lf 9060122668) (lf 1548443) (lf 1548443)) (node (lf 4228341791) (lf 1026922977138868282) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 140754334498910) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956283625) (lf 1153022670011826202) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1297054836638023696) (lf 963857187447603230) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8486466154191170060422) (lf 136354743648356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 972880883000999948) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 8117423164328507850784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3293509) (lf 1153025970023153712) (lf 335889)) (node (lf 11068532857727317475340) (lf 1117004865827602476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644899552838074382) (lf 1022425977399590938) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 1153025967741452302) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3482023) (lf 8191291221909447508030) (lf 5436088337)) (node (lf 12416606375) (lf 1026932871938015284) (lf 12416606375) (lf 12416606375)) (node (lf 52232775721031) (lf 1022439173552586808) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 990895282181603350) (lf 2023603) (lf 2023603))) (node (node (lf 18144022454287) (lf 425991) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 136353133035596) (lf 17114325167) (lf 17114325167)) (node (lf 68725718605901) (lf 7010438364923710062604) (lf 68725718605901) (lf 68725718605901)) (node (lf 1040507) (lf 1153043560733065242) (lf 1040507) (lf 1040507))) (node (node (lf 55528894308389) (lf 837756396002246686) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 1144039658134306916) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 6789077437138304417806) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211535) (lf 1153035864554209312) (lf 3211535) (lf 3211535)))) (node (node (node (lf 5033271307) (lf 3211601) (lf 8560289146082511536176) (lf 5033271307)) (node (lf 105015240155279) (lf 17046683692) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297862) (lf 1022435873407041568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 7231817313704694988822) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 1153035867104346182) (lf 84023517438318590189256710)) (node (lf 1107986675349635222) (lf 15435874356) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415303) (lf 122058407960670) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 1153030366324899862) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882882575) (lf 1026938369496236039) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161600707) (lf 126457662455886) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 846764700271378444) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345131196) (lf 6789194540624220913696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745435815) (lf 8412634118803669221406) (lf 11745435815) (lf 11745435815)) (node (lf 13758980291) (lf 1022424876948422668) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 8559982882616152113166) (lf 1908841) (lf 1908841)) (node (lf 3244321) (lf 7674674287159932289060) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3359023) (lf 7305766428382346068006) (lf 548883)) (node (lf 15637749927) (lf 9371972897029367824414) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 1022425976594284558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899561) (lf 7010555459613533536270) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112159850864778) (lf 3277149) (lf 8560289150480558047288) (lf 112159850864778)) (node (lf 3288719377) (lf 9298086850338686091310) (lf 3288719377) (lf 3288719377)) (node (lf 114912791199888) (lf 103365233893414) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114718383) (lf 7674584207470803320854) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627467) (lf 927828393717252126) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 117660227125306) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549287205854838808) (lf 1044959921408114758) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2039929) (lf 6789194537325686030362) (lf 2039929) (lf 2039929))) (node (node (lf 122606218043535) (lf 1135032458745249797) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687948871) (lf 9298194958719975735382) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699579551) (lf 7674638245168773726220) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099197104318) (lf 882808891795603488) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 581639) (lf 3506491) (lf 882808892869345328) (lf 581639)) (node (lf 11745452195) (lf 102258474123308) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1022424877619511318) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 891816089842401294) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 1044949475376562256) (lf 7600842263877932630150)) (node (lf 1466419) (lf 9298185929530488422446) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 1022439173015715888) (lf 1728709) (lf 1728709)) (node (lf 974899) (lf 7010591492808599076886) (lf 974899) (lf 974899))) (node (node (lf 14832607387) (lf 125351036813317) (lf 14832607387) (lf 14832607387)) (node (lf 8523341855) (lf 9372062984415078187066) (lf 8523341855) (lf 8523341855)) (node (lf 104576584816600607743361050) (lf 6493893502061884063756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641107641) (lf 1044938477978583066) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2617548835) (lf 86868935147550) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 136354877866086) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 7674701295563557027852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3227975) (lf 8560172052492199690288) (lf 598057)) (node (lf 34637904994343) (lf 113257214492716) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945543) (lf 140754333941786) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 8191291195521168441358) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3391859) (lf 1153043563148984382) (lf 11879456911)) (node (lf 16577454265) (lf 13825065012) (lf 16577454265) (lf 16577454265)) (node (lf 47834326425623) (lf 104466221916222) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 7231979443291280621590) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121431) (lf 12482723847) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228325425) (lf 1026932872743518284) (lf 4228325425) (lf 4228325425)) (node (lf 191323345494092) (lf 8559964867118130970636) (lf 191323345494092) (lf 191323345494092)) (node (lf 2089211) (lf 846766900636844064) (lf 2089211) (lf 2089211))) (node (node (lf 125905424130211) (lf 1026907583170379806) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012101) (lf 16845865059) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 7674521152677973508110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 8560280130087163756576) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11476770955) (lf 3424599) (lf 936852088934760504) (lf 11476770955)) (node (lf 96218744414351) (lf 139646433361964) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 140752723378208) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371768524) (lf 8559982887014198624278) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 2214797335) (lf 3441021) (lf 1153043563685855302) (lf 2214797335)) (node (lf 3825639465) (lf 17046683700) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631447) (lf 17181728956) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 1153042460952985622) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357615247) (lf 14630838362) (lf 88521357615247) (lf 88521357615247)) (node (lf 55530505150531) (lf 139651802185806) (lf 55530505150531) (lf 55530505150531)) (node (lf 52232909873183) (lf 7674566187574735667212) (lf 52232909873183) (lf 52232909873183)) (node (lf 2089087) (lf 7674638256163890004000) (lf 2089087) (lf 2089087))) (node (node (lf 15503581351) (lf 113260301500446) (lf 15503581351) (lf 15503581351)) (node (lf 14698537163) (lf 1022438071088152588) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642343) (lf 6493974567954688507918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 936852087592583204) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1153042462026727462) (lf 1335431)) (node (lf 12416589993) (lf 1144001175227334686) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 140747018625038) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 8191147080333092323342) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 936853188714823742) (lf 81605370651179753903570950)) (node (lf 62125695672361) (lf 9298122879135705120814) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1022431475763118118) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 7305658333195195957270) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120407194820747) (lf 10604306462) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029082) (lf 119859250413626) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1549304248486395928) (lf 1044959922079203408) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 13872496543863466164280) (lf 7674638252865355120666) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191075032088930599054) (lf 1135033558995271782) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217821735768226848774) (lf 136354072559706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144036915530088606) (lf 7010591487311040937996) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304291885304) (lf 990895282852692000) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1630343) (lf 3408193) (lf 999902483181191216) (lf 1630343)) (node (lf 12550758539) (lf 138546787024940) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 140752723296278) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 999902480899489806) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3457387) (lf 140751985410136) (lf 1140973581)) (node (lf 12550824099) (lf 1135002771931398190) (lf 12550824099) (lf 12550824099)) (node (lf 1777861) (lf 140749300523056) (lf 1777861) (lf 1777861)) (node (lf 111830139851395718072385586) (lf 8191183113528157863958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894349) (lf 11678048302) (lf 12684894349) (lf 12684894349)) (node (lf 69823216607263) (lf 963882477960216652) (lf 69823216607263) (lf 69823216607263)) (node (lf 122610245066907) (lf 8117206980551277395980) (lf 122610245066907) (lf 122610245066907)) (node (lf 136904835801273) (lf 8560145018799807512602) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013838499) (lf 7600842271570151194654) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 16912449648) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 1153029266142167052) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293449) (lf 8560172043696106668064) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3457357) (lf 1153030368069730352) (lf 1646727)) (node (lf 91276186993368266130636814) (lf 14630469676) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122609573945487) (lf 1022418281220735008) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 1153042460416114702) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3252619) (lf 8560226106682844512324) (lf 14026940557)) (node (lf 12819259543) (lf 1026938369496236084) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151174) (lf 108864268427334) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 8560145016600784257046) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030448159) (lf 927853682484691020) (lf 52231030448159) (lf 52231030448159)) (node (lf 175926021652528) (lf 1035940071998275660) (lf 175926021652528) (lf 175926021652528)) (node (lf 139103053766861) (lf 7231817308207136849932) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020088513050675347548) (lf 7674584212968361459744) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15302172834) (lf 7527109338470707314718) (lf 15302172834) (lf 15302172834)) (node (lf 1663051) (lf 1022405085738827788) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 1153003977508569102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293463) (lf 1153049058693939232) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13624270987) (lf 3211609) (lf 7674701319752812838968) (lf 13624270987)) (node (lf 131404458745999) (lf 1026916379263402030) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 1022418281489170468) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 6789122477532624715798) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972959257) (lf 3359103) (lf 1153043564356943952) (lf 5972959257)) (node (lf 16711622825) (lf 1117019159478976564) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 1044959920871243838) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 6051252716781923729434) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014166282391) (lf 15435874311) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953940559313576148996) (lf 9371981930616901648462) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69825364418591) (lf 1153009474932572172) (lf 69825364418591) (lf 69825364418591)) (node (lf 14093884496544365527102) (lf 8560081971703559094304) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288670247) (lf 8486466131094915432478) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 140754333827084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642341) (lf 7231844330904412749838) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 7674728330355460833316) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 8560280132286187012132) (lf 548869)) (node (lf 7046766629) (lf 136350046027806) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1022408384407977998) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1153009475066789902) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 7674728341350577111096) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 9371783754641110941742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 1022431475628900388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735119) (lf 7674566193072293806102) (lf 8523735119) (lf 8523735119))) (node (node (lf 10404224882845061103626) (lf 3506559) (lf 1153049062854688862) (lf 10404224882845061103626)) (node (lf 11585104751532957909018) (lf 918836586081779770) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076770979996205891734) (lf 1022438074846249028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040055) (lf 7231844337501482516506) (lf 2040055) (lf 2040055))) (node (node (lf 87421577519247) (lf 16644104312) (lf 87421577519247) (lf 87421577519247)) (node (lf 13758931139) (lf 14362214486) (lf 13758931139) (lf 13758931139)) (node (lf 140202699612375) (lf 8560027917512914272268) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887615) (lf 7674674284960909033504) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 106501) (lf 3522869) (lf 7674674293757002055728) (lf 106501)) (node (lf 3154485291) (lf 963865983540641836) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 1022407285433204758) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007725) (lf 7231952417295469838350) (lf 1007725) (lf 1007725))) (node (node (lf 96216999387275) (lf 3457381) (lf 1044942878306795588) (lf 96216999387275)) (node (lf 91882494582086001678942224) (lf 11677859886) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728707) (lf 103365904982064) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 7231916392896497319958) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805797005) (lf 95666571690028) (lf 10805797005) (lf 10805797005)) (node (lf 16912982202) (lf 136351925076026) (lf 16912982202) (lf 16912982202)) (node (lf 1794139) (lf 1044959922884509788) (lf 1794139) (lf 1794139)) (node (lf 141303956299961) (lf 7010591495007622332442) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1318945) (lf 837756396002181150) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 9372081016405773746266) (lf 127008023109831) (lf 127008023109831)) (node (lf 811075) (lf 8560117989505461846028) (lf 811075) (lf 811075)) (node (lf 3195139) (lf 7305766425083811184672) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335877) (lf 3195205) (lf 7969849220534656024624) (lf 335877)) (node (lf 11068532859376786292772) (lf 13690830892) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465414) (lf 103364428587034) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 8117423154432903200782) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3408241) (lf 7674737351848366751806) (lf 3288473613)) (node (lf 1387172460461703204) (lf 102262098051124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098999269854691524) (lf 1022431476971077688) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056439) (lf 891816090379272214) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853200012) (lf 112155286732805) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866543) (lf 125358016593996) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224362949183415074970) (lf 6493929530858903093260) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445854497302006923448) (lf 1153035864151556122) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1351717) (lf 8486285987109820284958) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1035953266137808996) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229092) (lf 5682272792713718054926) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 8117504229121800667168) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138699) (lf 3457359) (lf 1153040263674527792) (lf 1138699)) (node (lf 97318524510351) (lf 917548) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491847) (lf 1022424878290599968) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315693613) (lf 6789095455934860443670) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 3473785) (lf 1153049061109858372) (lf 1812127763)) (node (lf 855785096216887446) (lf 119854284357684) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610110881991) (lf 124809066807384) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 7674737329858134196246) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915343) (lf 13825531982) (lf 52228882915343) (lf 52228882915343)) (node (lf 13356277955) (lf 119860592590926) (lf 13356277955) (lf 13356277955)) (node (lf 2072797) (lf 6125039685380314759180) (lf 2072797) (lf 2072797)) (node (lf 141304224653501) (lf 7010510433512864399392) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10847144904496058220550) (lf 9371783745845017919518) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107521091) (lf 103363489062924) (lf 6107521091) (lf 6107521091)) (node (lf 8781695141208057757862) (lf 7674539167076483022862) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277083) (lf 1153018272636338212) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 8560118003799113007142) (lf 286731)) (node (lf 11342766245) (lf 1026907583976079390) (lf 11342766245) (lf 11342766245)) (node (lf 59929625468941) (lf 124807187382286) (lf 59929625468941) (lf 59929625468941)) (node (lf 128108608659625) (lf 1153011674090078222) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9887797121270329483268) (lf 3539291) (lf 8560226100085774745656) (lf 9887797121270329483268)) (node (lf 3288719405) (lf 9371864819434403758126) (lf 3288719405) (lf 3288719405)) (node (lf 114912791199944) (lf 140752723410980) (lf 114912791199944) (lf 114912791199944)) (node (lf 16040911055) (lf 1153009475603660822) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579275) (lf 86870478716958) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 8412643141396086767674) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882121) (lf 1022431477910601798) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 8560009910810986151962) (lf 16577781975) (lf 16577781975))) (node (node (lf 122606218076303) (lf 17046757502) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369609413) (lf 8486529212276024311894) (lf 15369609413) (lf 15369609413)) (node (lf 140202699612319) (lf 7010555458514021908492) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099734106334) (lf 8560118000500578123808) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 122887) (lf 3391803) (lf 8560118009296671146032) (lf 122887)) (node (lf 3959808043) (lf 1116988373152940076) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 103364160151574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 8560117990604973473806) (lf 909387) (lf 909387))) (node (node (lf 113811198828687) (lf 3457383) (lf 140750777450566) (lf 113811198828687)) (node (lf 11879694480) (lf 8486529190285791756334) (lf 11879694480) (lf 11879694480)) (node (lf 14564352197) (lf 1022425978875985968) (lf 14564352197) (lf 14564352197)) (node (lf 958515) (lf 8560081966206000955414) (lf 958515) (lf 958515))) (node (node (lf 1810587) (lf 102258474057733) (lf 1810587) (lf 1810587)) (node (lf 8523341883) (lf 9150611983537613340730) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961290) (lf 140753059471464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283609) (lf 855787293628678170) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805829777) (lf 981871586225520670) (lf 10805829777) (lf 10805829777)) (node (lf 8486466157489772093574) (lf 138553766936676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859779) (lf 990895281510514700) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 3342661) (lf 7305793455477668479024) (lf 598033)) (node (lf 11068532859376786243596) (lf 1135019264605519916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858300615) (lf 1022435873004388378) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 1153029266276384782) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3506545) (lf 8560226103384309628990) (lf 5436219409)) (node (lf 12416606359) (lf 112157702848564) (lf 12416606359) (lf 12416606359)) (node (lf 52232775720983) (lf 1044959920468590648) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 999902481436360726) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121435) (lf 1105972) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114325151) (lf 138552156323916) (lf 17114325151) (lf 17114325151)) (node (lf 191321265094732) (lf 7231799293808627335180) (lf 191321265094732) (lf 191321265094732)) (node (lf 1007707) (lf 1153049058291286042) (lf 1007707) (lf 1007707))) (node (node (lf 55528894341157) (lf 918821190502875166) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1135033558256975974) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 846759202847375374) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 8560262115688654241824) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1812062219) (lf 3244369) (lf 1153043562209460272) (lf 1812062219)) (node (lf 131404458762415) (lf 125351842578476) (lf 131404458762415) (lf 131404458762415)) (node (lf 8191291231262545068174) (lf 1022438072430329888) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484325) (lf 7674539171474529533974) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777031044749778950) (lf 3375485) (lf 1153040265150922822) (lf 10256777031044749778950)) (node (lf 1107989974287171734) (lf 917556) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441649815) (lf 127555966140515) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 8191291199919214952470) (lf 2072821) (lf 2072821))) (node (node (lf 52231030431767) (lf 1135024762902249558) (lf 52231030431767) (lf 52231030431767)) (node (lf 8338874188302428700867) (lf 13825343566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 7010483400919983849484) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345000124) (lf 846773497706709024) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503532199) (lf 9150503881753393463326) (lf 15503532199) (lf 15503532199)) (node (lf 14698520779) (lf 1022425976460066828) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243941) (lf 1153006176531857422) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277089) (lf 8117396144929766834212) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3408175) (lf 7674701309857208188966) (lf 548899)) (node (lf 11879653541) (lf 1035914783230836766) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 1022431474152505358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117020816129425608) (lf 7231916388498450808846) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1171471) (lf 3342685) (lf 1153043562746331192) (lf 1171471)) (node (lf 7583703087) (lf 117659421818926) (lf 7583703087) (lf 7583703087)) (node (lf 114912791167120) (lf 124807187578918) (lf 114912791167120) (lf 114912791167120)) (node (lf 16040714415) (lf 8560027923010472411158) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698111115) (lf 981871589245796382) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276699) (lf 963872582355566650) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248486510616) (lf 1022435876628267088) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66528440295513) (lf 846773497304055834) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122608365592727) (lf 1135032458745249799) (lf 122608365592727) (lf 122608365592727)) (node (lf 98530627489893313900199942) (lf 125358956118106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699514015) (lf 8117360102938608271372) (lf 140202699514015) (lf 140202699514015)) (node (lf 9408965512754617893054) (lf 891816091050360864) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171591) (lf 3522875) (lf 891816092124102704) (lf 1171591)) (node (lf 12550791339) (lf 112155286732844) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784587) (lf 1022425977131155478) (lf 52232238784587) (lf 52232238784587)) (node (lf 614443) (lf 936852086116188174) (lf 614443) (lf 614443))) (node (node (lf 7600842271574581174406) (lf 3359083) (lf 140751448539216) (lf 7600842271574581174406)) (node (lf 3959857203) (lf 1035923579323858990) (lf 3959857203) (lf 3959857203)) (node (lf 14832836805) (lf 1044959919931719728) (lf 14832836805) (lf 14832836805)) (node (lf 811091) (lf 7231952421693516349462) (lf 811091) (lf 811091))) (node (node (lf 1319053) (lf 126452897726508) (lf 1319053) (lf 1319053)) (node (lf 34638576082975) (lf 113263388508236) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825607806998102042) (lf 6789041407241773760524) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956185305) (lf 140750106083354) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422855203) (lf 1144001175226777630) (lf 3422855203) (lf 3422855203)) (node (lf 5436416071) (lf 138553901154406) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 8117423153333391573004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 7674728328156437577760) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 1153029268558086192) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 14362001452) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 1022407286104293408) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 1153035863346249742) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3424627) (lf 1153049060707205182) (lf 14026940559)) (node (lf 12416508055) (lf 113257214492724) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 124807321976894) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 7674701301061115166742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165847) (lf 12483354682) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228325409) (lf 9150611993433217990732) (lf 4228325409) (lf 4228325409)) (node (lf 14832853197) (lf 1153003977374351372) (lf 14832853197) (lf 14832853197)) (node (lf 2056411) (lf 7010501426313609642016) (lf 2056411) (lf 2056411))) (node (node (lf 11275640994) (lf 1035914782559338526) (lf 11275640994) (lf 11275640994)) (node (lf 14564335817) (lf 1022395190134030348) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 8117243010447808053262) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211543) (lf 1153042461624074272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624254603) (lf 3473751) (lf 990895284463304760) (lf 13624254603)) (node (lf 105015105904783) (lf 1144052852273938476) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 140754333990944) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1153006177068728342) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 3473789) (lf 1153049061244076102) (lf 3825410071)) (node (lf 3825639449) (lf 1035953265466703924) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 17181409403) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 8560289131788860375062) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014166282395) (lf 15301640199) (lf 105014166282395) (lf 105014166282395)) (node (lf 55530505183301) (lf 1026933972255146062) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451359) (lf 8117288045344570212364) (lf 69825364451359) (lf 69825364451359)) (node (lf 14093884496544902529118) (lf 7969786161343779700768) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486285992611741450374) (lf 9150512888952648220702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1022439170599796748) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 6789122473134578204686) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 999902482375884836) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3375413) (lf 1153049059096592422) (lf 1335435)) (node (lf 15637815465) (lf 9372062969021915398174) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 140752723230734) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129196200) (lf 8560081961807954444302) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 972881985733853246) (lf 81605370723237347941498886)) (node (lf 3288702993) (lf 119858445107246) (lf 3288702993) (lf 3288702993)) (node (lf 6107586627) (lf 1022435873809694758) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 1153012774138593302) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120409073901723) (lf 1035914784774340638) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 9298140900131284402234) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384969) (lf 140752723771472) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466033208) (lf 8117360110635189665818) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191210140627843104918) (lf 138547525812336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393167559) (lf 138553095848026) (lf 118211393167559) (lf 118211393167559)) (node (lf 1144036915530023070) (lf 7231952416195958210572) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 17249059068) (lf 999902482107449376) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 204807) (lf 3473729) (lf 1044938479454978096) (lf 204807)) (node (lf 837765199679471754) (lf 12482723884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61029271347279) (lf 1022405086678351898) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056429) (lf 1044938477173276686) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3506539) (lf 140752253845596) (lf 2214731791)) (node (lf 31339638579237) (lf 1144009971320356910) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007257) (lf 140754334122032) (lf 2007257) (lf 2007257)) (node (lf 2023669) (lf 8560117995003019984918) (lf 2023669) (lf 2023669))) (node (node (lf 1548429) (lf 1026916379263352837) (lf 1548429) (lf 1548429)) (node (lf 12819325103) (lf 119860458373196) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 8190993956846249820172) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302812360920) (lf 1153025968546758682) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11476983971) (lf 7895990176750040891422) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 17046683760) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644005) (lf 1153035863212032012) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 7674737335355692335136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3490125) (lf 8117504237917893689392) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1035947767908483116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 103364831240224) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 1153043559927758862) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 3375481) (lf 1153035866970128452) (lf 11879587985)) (node (lf 12013854871) (lf 1035945568885194804) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 124807858847814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 1153025968278323222) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 13691314252) (lf 17044242358287) (lf 17044242358287)) (node (lf 175926021652512) (lf 9150621000632472748108) (lf 175926021652512) (lf 175926021652512)) (node (lf 14832853197) (lf 7305604284502109274124) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065756268) (lf 8117306070738196004896) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15302197413) (lf 102265185058846) (lf 15302197413) (lf 15302197413)) (node (lf 5302231115) (lf 1022407284762116108) (lf 5302231115) (lf 5302231115)) (node (lf 131407143297191) (lf 5903651735997144842254) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326231) (lf 8560036937906308562980) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11476885643) (lf 3227993) (lf 7969849224932702535736) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 95665028235310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523155985) (lf 103365099675684) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 846764700942467094) (lf 7584210991) (lf 7584210991))) (node (node (lf 5973155865) (lf 3383707) (lf 1153049061915164752) (lf 5973155865)) (node (lf 16644513960) (lf 1135033558256894004) (lf 16644513960) (lf 16644513960)) (node (lf 135804116066455) (lf 140750239850558) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 6493974574551758274586) (lf 7986798679) (lf 7986798679))) (node (node (lf 122606352326807) (lf 15436144742) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940561512599404548) (lf 1144027563506401358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69825364353055) (lf 6493992581253686394892) (lf 69825364353055) (lf 69825364353055)) (node (lf 115457101795695841518534718) (lf 1153018272367902752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825541159) (lf 119857371365406) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 1022399588314824718) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 7674566188674247294990) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3375405) (lf 6789194543922755797030) (lf 90119)) (node (lf 3825606697) (lf 138549069316126) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1022413881966198798) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205353373736) (lf 6789140487533087719438) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887797105876965343236) (lf 3440987) (lf 8117450199120411656248) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540187664) (lf 1022435873675477028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735087) (lf 8117288050842128351254) (lf 8523735087) (lf 8523735087))) (node (node (lf 10404368998033136959498) (lf 3539327) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11585104751532957843482) (lf 9371864826031473524794) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076798002144061472918) (lf 1022439174357893188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7674566195271317061658) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014032031895) (lf 16912449541) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907840311491) (lf 136353804124246) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099679) (lf 1153011673955860492) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358756543) (lf 7969822190140798730272) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 303109) (lf 3277113) (lf 7969822198936891752496) (lf 303109)) (node (lf 3020251171) (lf 11677319212) (lf 3020251171) (lf 3020251171)) (node (lf 8707854109071898132676) (lf 1022408384944848918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 7674674275065304383502) (lf 893003) (lf 893003))) (node (node (lf 96217938911371) (lf 3359079) (lf 140750643232836) (lf 96217938911371)) (node (lf 97318457376912) (lf 136351119769646) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698602707) (lf 124807187660848) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 7674638250666331865110) (lf 974965) (lf 974965))) (node (node (lf 12684894363) (lf 3490021381) (lf 12684894363) (lf 12684894363)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 140752723869788) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456441) (lf 7231952423892539605018) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846489) (lf 918821190502809630) (lf 2214846489) (lf 2214846489)) (node (lf 7896134315035445444742) (lf 126459138850916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811043) (lf 1153022669072302092) (lf 811043) (lf 811043)) (node (lf 3227907) (lf 7674701306558673305632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598021) (lf 3227973) (lf 8117423173124600873008) (lf 598021)) (node (lf 90673421184014633310388236) (lf 1026932871938015276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364581849158054887438) (lf 124807187480602) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958091) (lf 8191210130727875624974) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3441009) (lf 8191246185913173721150) (lf 5435957261)) (node (lf 1387172460663054372) (lf 1144016568389681204) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1761367) (lf 1022435875017654328) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 936852086653059094) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 112155286732807) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 126457528238156) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956382669815962) (lf 6789077436038792790028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854496202495295672) (lf 1153042461221421082) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 29140078338083) (lf 783713204097630238) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512069) (lf 9150621013826612281444) (lf 13490512069) (lf 13490512069)) (node (lf 8707908163813707907236) (lf 5903633721598635327502) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326221) (lf 8191291205416773091360) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006739467) (lf 3490127) (lf 8560280138883256778800) (lf 1006739467)) (node (lf 105015240155303) (lf 16643981356) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439662223) (lf 1022425977802244128) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501005) (lf 846761402407534614) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 3539321) (lf 8191291226307494019142) (lf 1237015)) (node (lf 1107989974287270054) (lf 1135026961187029044) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804653084887) (lf 120958896332892) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114405) (lf 8117459187627968741398) (lf 16712114405) (lf 16712114405))) (node (node (lf 52231030431771) (lf 14362402902) (lf 52231030431771) (lf 52231030431771)) (node (lf 13624713411) (lf 9298140911126400680014) (lf 13624713411) (lf 13624713411)) (node (lf 16980353229) (lf 6493974566855176880140) (lf 16980353229) (lf 16980353229)) (node (lf 141304224522429) (lf 7674593220167616217120) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10847144907794660253702) (lf 8043699237328807100446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107521035) (lf 124807187365900) (lf 6107521035) (lf 6107521035)) (node (lf 9076843046387410583718) (lf 8117261024846317568014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178785) (lf 846777896021721124) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3506477) (lf 1153022670817132582) (lf 548875)) (node (lf 11879653543) (lf 9150611968144450551838) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 1022421578547707918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915945) (lf 1153012773601722382) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758472331) (lf 3195229) (lf 1153035866164822072) (lf 13758472331)) (node (lf 62125695688749) (lf 113261375242286) (lf 62125695688749) (lf 62125695688749)) (node (lf 941365585509941392) (lf 1022413883576811558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040911023) (lf 6789140491931134230550) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550660251) (lf 837756401169678366) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559963) (lf 927843785336537146) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882073) (lf 1022435875957178438) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023655) (lf 1153009475872096282) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 1035953267681312868) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026932878649893058) (lf 9150611998930776129622) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140202699579599) (lf 7231916387398939181068) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445881521099734106302) (lf 1153022670414479392) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 188423) (lf 3440955) (lf 1153022671488221232) (lf 188423)) (node (lf 3959775267) (lf 1135002771930857516) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 124807187447830) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 1153022669206519822) (lf 909355) (lf 909355))) (node (node (lf 6420178585566483398790) (lf 3506535) (lf 972891881338503248) (lf 6420178585566483398790)) (node (lf 97318457376912) (lf 1026916380069101614) (lf 97318457376912) (lf 97318457376912)) (node (lf 1777875) (lf 1022431476434206768) (lf 1777875) (lf 1777875)) (node (lf 974947) (lf 1153018271696814102) (lf 974947) (lf 974947))) (node (node (lf 12684845197) (lf 360453) (lf 12684845197) (lf 12684845197)) (node (lf 4228243487) (lf 9371972912422530613306) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961242) (lf 5682236762817187397644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 882808891392950298) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805821584) (lf 10603560990) (lf 10805821584) (lf 10805821584)) (node (lf 8486466157489704943750) (lf 139653278580836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 140750105968652) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335897) (lf 3162439) (lf 7674728336952530599984) (lf 335897)) (node (lf 1433647) (lf 1144026463994478636) (lf 1433647) (lf 1433647)) (node (lf 122609573945547) (lf 1022438072027676698) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 8191246159524894654478) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3539313) (lf 1153035866567475262) (lf 9731956877)) (node (lf 12819308711) (lf 1144026463994478644) (lf 12819308711) (lf 12819308711)) (node (lf 48934106488855) (lf 140752723574840) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 1044938477710147606) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 9060614196) (lf 52229017165851) (lf 52229017165851)) (node (lf 140200551768223) (lf 139651667968076) (lf 140200551768223) (lf 140200551768223)) (node (lf 191323345494106) (lf 7674521151578461880332) (lf 191323345494106) (lf 191323345494106)) (node (lf 1007675) (lf 6493992592248802672672) (lf 1007675) (lf 1007675))) (node (node (lf 88253503491431971867082756) (lf 927828389891833886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 1144040757645934694) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 7010438366023221690382) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260687) (lf 1153040262600785952) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597722763) (lf 3260753) (lf 1153049059767681072) (lf 9597722763)) (node (lf 131403519221903) (lf 126451354222636) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1022439171941974048) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676941) (lf 8117261029244364079126) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429708439) (lf 3391869) (lf 8191345269503022563398) (lf 14429708439)) (node (lf 1107989973884518550) (lf 16643981364) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415255) (lf 127558584074344) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007269) (lf 1153035863883120662) (lf 2007269) (lf 2007269))) (node (node (lf 52231030431759) (lf 14630469637) (lf 52231030431759) (lf 52231030431759)) (node (lf 1613893) (lf 136353267253326) (lf 1613893) (lf 1613893)) (node (lf 52232909938719) (lf 7231844329804901122060) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513899808129212) (lf 7010555469509138186272) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745419427) (lf 9298077834343338311710) (lf 11745419427) (lf 11745419427)) (node (lf 13758980235) (lf 1022431474018287628) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755045) (lf 6051252710184853962766) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 8560118002699601379364) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 1153030367398641702) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 9150620975343705309214) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 1022435872199081998) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425576) (lf 7674638246268285353998) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 43433863667727) (lf 3162463) (lf 1153049060304551992) (lf 43433863667727)) (node (lf 62125695688721) (lf 8486466139891008454702) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912656949392) (lf 1022424878693253158) (lf 114912656949392) (lf 114912656949392)) (node (lf 62129722499121) (lf 846767999477399574) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14698373275) (lf 10603446277) (lf 14698373275) (lf 14698373275)) (node (lf 105015911211163) (lf 9150548933142830039098) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601495359512) (lf 1022438075651555408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 7010555466210603302938) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122608365592719) (lf 1135032459483644004) (lf 122608365592719) (lf 122608365592719)) (node (lf 98531217785703672605851654) (lf 126458467762266) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915530088654) (lf 8560081960708442816524) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002361) (lf 936852087324147744) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1237127) (lf 3350935) (lf 936852088397889584) (lf 1237127)) (node (lf 11745452171) (lf 426028) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139599) (lf 1022435872735952918) (lf 44535523139599) (lf 44535523139599)) (node (lf 109412288176133264657432618) (lf 972880883135217678) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842271574514024582) (lf 3391851) (lf 990910677894529112) (lf 7600842271574514024582)) (node (lf 1532083) (lf 9150620984139798331438) (lf 1532083) (lf 1532083)) (node (lf 1810649) (lf 140749300326448) (lf 1810649) (lf 1810649)) (node (lf 811059) (lf 7674674279463350894614) (lf 811059) (lf 811059))) (node (node (lf 1548449) (lf 9060614188) (lf 1548449) (lf 1548449)) (node (lf 69823216705583) (lf 927853680941187148) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350227) (lf 7010402336126691033100) (lf 122610379350227) (lf 122610379350227)) (node (lf 141303956185273) (lf 7674701303260138422298) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11208532131) (lf 6862972508620426952734) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 139653412798566) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 1153025967607234572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 8117450185926272122912) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3293511) (lf 7674737344151785357360) (lf 1187975)) (node (lf 34637904994319) (lf 1035945568885194796) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 1022408385615937568) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1153040261392826382) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3473779) (lf 8560181070686570725444) (lf 10805715085)) (node (lf 16577405079) (lf 1135020364117164084) (lf 16577405079) (lf 16577405079)) (node (lf 65427317907479) (lf 107764756799556) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007157) (lf 8117423158830949711894) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121423) (lf 102263641997370) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228259873) (lf 9298185946023162839116) (lf 4228259873) (lf 4228259873)) (node (lf 16980353243) (lf 5903651734897633214476) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 7231862355198526914592) (lf 2056379) (lf 2056379))) (node (node (lf 125355601207458) (lf 86868935213086) (lf 125355601207458) (lf 125355601207458)) (node (lf 15638077641) (lf 1022399588180606988) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 8191029986742780477454) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227927) (lf 8560289137286418513952) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10403045515) (lf 3490135) (lf 1044938479991849016) (lf 10403045515)) (node (lf 105015105872015) (lf 918829986595897390) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 6051252714582900473878) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893719) (lf 3506557) (lf 8191345275000580702288) (lf 5972893719)) (node (lf 8120639541) (lf 125351842578484) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 17181925564) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 1153043560464629782) (lf 8121147479) (lf 8121147479))) (node (node (lf 122606352326811) (lf 15301927012) (lf 122606352326811) (lf 122606352326811)) (node (lf 11953832472922519257092) (lf 9150611994532729618510) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825364418639) (lf 8191075021639542636556) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529086) (lf 8117360113933724549152) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 1044959917515800588) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243881) (lf 846764700405596174) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309861) (lf 140750106165284) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 846777896827027504) (lf 1597579)) (node (lf 15637881001) (lf 95661001654316) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 140754333843470) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020815994978472) (lf 1153018271159943182) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81605370723245044590043142) (lf 3375461) (lf 1044939579771912254) (lf 81605370723245044590043142)) (node (lf 7583703085) (lf 9298140893534214635566) (lf 7583703085) (lf 7583703085)) (node (lf 6107586579) (lf 1044959919260631078) (lf 6107586579) (lf 6107586579)) (node (lf 111225344864161882050265136) (lf 6789194535126662774806) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 120409073868939) (lf 86870479208478) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 125356808634426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885015) (lf 1022438076188426328) (lf 16711885015) (lf 16711885015)) (node (lf 13872496542763149099064) (lf 8191147086930162090010) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843104910) (lf 1144050653250650119) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393151171) (lf 139652607492186) (lf 118211393151171) (lf 118211393151171)) (node (lf 1144036915261587614) (lf 7305739392490930634764) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 17249059064) (lf 1044938478381236256) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 598023) (lf 3522881) (lf 140750106263600) (lf 598023)) (node (lf 26941055131661) (lf 102262098051116) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784527) (lf 1022407285701640218) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 140750105985038) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3539307) (lf 140752388063326) (lf 3288473615)) (node (lf 64325255864357) (lf 927843783054671924) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810629) (lf 103366441852984) (lf 1810629) (lf 1810629)) (node (lf 2007267) (lf 1153022669743390742) (lf 2007267) (lf 2007267))) (node (node (lf 1810573) (lf 1026916379263352839) (lf 1810573) (lf 1810573)) (node (lf 12819325087) (lf 8412697194487219961932) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 1152999579327774732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 8117450182627737239578) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013854883) (lf 8043564129339985739806) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 138555109113976) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 1153040261258608652) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 8191246169420499304480) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646737) (lf 3359055) (lf 8191291214212866113584) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 119854284357676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439695047) (lf 124807187529760) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194605) (lf 1153049057485979662) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 3408249) (lf 1153040265016705092) (lf 14027071633)) (node (lf 12819161239) (lf 117655261069364) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038389123694614) (lf 114361826566224) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 7674728322658879438870) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 1026932871938015239) (lf 34636696870935) (lf 34636696870935)) (node (lf 175926021586976) (lf 1144026463994773580) (lf 175926021586976) (lf 175926021586976)) (node (lf 16980353243) (lf 8117261023746805940236) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756252) (lf 8560027928508030550048) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1368103) (lf 8412553054010376405022) (lf 1368103) (lf 1368103)) (node (lf 5167996995) (lf 1022408384273760268) (lf 5167996995) (lf 5167996995)) (node (lf 135805189808295) (lf 6493947546356924235790) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 6789194542823244169252) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13624369291) (lf 3277145) (lf 8117423177522647384120) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 7527109347266800336942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434513) (lf 124807187562532) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 7010483406417541988374) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269787) (lf 3408255) (lf 1153042465382170712) (lf 1269787)) (node (lf 1531963) (lf 139646433361972) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 140752723623998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 6789122479731647971354) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014166282383) (lf 917509) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953940561512800755716) (lf 119861129461846) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 12913148743045081579550) (lf 6789140486433576091660) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304358953183) (lf 846777895753285664) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 7046766631) (lf 125354929586206) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 1022401787338113038) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227497) (lf 8117288046444081840142) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227943) (lf 1153030367264423972) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p37761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e742b68b888f8345f43e0526b806e00e417752698dc6235647188d50d75207e478881e90fb236c43e52678fce499647487c8a4c721f4930c8db0fd521d637e84db10ea174292fc86b24bb23ac3e0525b832a0baa92cc0dd00c5495e1ea873ca4ab037c031525392ee018a928c05503a21fcc3da524f915a208a926c51b0f7301543dc887ea4970f0407d851b0912492643e88db10d9491e3e687f591b61fd2922c0d500c5490e88c835aa48308a4183523f8ea215948894835860e20d429a523d894e0dac1d3523b81e20bba91cc36b06ca131291bc0df035d47463a9869323a120d641a8841111948d63a987070d161e3a8c5c7550aae462a919c229045e073a898c7510dda44c2918c0dd035d480e901878e90e7238c43946178946185a45bc67b08f618dc45b844490cf2274433522f908220d2456c8cb115948b6146825e91f723ec41587778e961ddc3598302a457454c47652298c7a18e41a69106a44f018415852258656447290fc757068a1a4c32a853d07f20fdc90f832090bf23b447e885ea32b168c8ca52238df219fc3ba522181a602c290fc2bb0045487632586cf0a89486e1c985d0a37345748dc52198bda1a7290bc21b05f9449e3ab8641224d4856146835ea4270fa4213521187a6018a907c3ed094615542a2520d8eae443c18f91110576471a905c3230eae1594376879f0ed91f7e47487dea4131ee402a510f8eae194c11c823b221d481e10c861c916f22dc47888609053226c41452058eae0d143c941bd837a19523d8c7b1100d480e3658318a40319e43ba48bb917618da8ffc7090f1947f63a486fb0ef147163ab86d3057647142a348ef8eae150436983208f571eac47751fb88f61a828fcc2b723391d6e3a683e10cce1d6a8fbc7b111da1d728fac2350ca947ce8e18654a3e31d5c11a83450d261e543658320a3df02b423851ed871a109a8f5c10f23b1220e47e8882a3731d34298852f0c5a46e23bdc74b0ef547a61d2910aa3cf1bb42b2876ca3cb1a143bd51e386be478647788f1107545763a488fb11fe1ec43d588ed110a45728efc4a10a05477611d81192375476e08791bb867e1d5c8dd518d8eae0adc8c651d98eae0adc19f831a855b129401142a9855a017415445078e2203bc17745018a0e1b2428043f187ea0fc401151d7a33647563a586f90cfe1dda2eac5a30ba9474e2d5868d074a1c342f451d1868a1e3a8e7c34b0f1d47362d585af03e9472e8928774916b1ec445a8636911718dc47688fd11691eb63d6888aa34f1d5c8d351c991e222128e3c3f9238b0fdc01151c387de0fac0114493892622128e0c65f11f61ec446191bf853e1a728ded199120146ee15b8320a3731ac43ba51b78b5a16bc01151b58df615dc3ba485b9196216a8d9c47708e146c634e91af91de23c446251ada22e230a8d5c4a10a0946a61f0874b0eb5469e19187708eb723fc3d5888511f61ec4476854b0eb61aac29651a58cf2468e3a58776a3430a7c3505189856e1d5c19f82352311467e2d486eb0cda17128cec71101de0ba28cdd18511f5206636985088f5f1ebc40c519991c622aa8cbc225051e0972891d1230c6d46561c985d490eb22b44658874a32711dc350519181b20aba8c7c6371112232c45d518d867e0c623bac74b0ee9462e3768768a313043c19051879106461647e88ec902f232c40b5183902e232c481518180aa209c3dcc8c10f7145fe1b283a8a2eb08348ba517d91d61fa2085c4a70a810426085800b021145ee38880f0a2171c3c88551798d961b4c27f44e189c2139c36a5177a2ee3dac1058f7aa2ef081c1048f8ca2eb06dc0eb516da2da3eec1dd8fc89f673ecc1da83b31f693ece7de83bb1f6545ce8b98fc107663eea8b9c3b9077e3eca8b8c45f06d20e9a138c271062e45be0de823ca2db0f0c1df8fb4a21344248b683ad0756114c1b28426a2db0f1c1e48426a213117c884516b8d1a0fa432a44f78072084403144f189ee13c436a51698792114c24a516780760f3403151659fb61a647e551639fae1e1c7ed51618b561d4c38386d4a2bf0f5c39b861c8fe723ac3f9484f91d2213a8aec52f0a621aac31387628ed71d4433686eb0ed5456e1eb8062a2b3455c3b188ed0f6220ac46883030c661aea8abc6230c521aec18188d511c620ba42ec85d0c6e1eb445e51558d2a11d28a9c8fd1055124e3d588fe891b123402f8492a2a303bc0d1510da21a151a897c5a10dc61994897514f81de140a8a6c19d04d6066a2e1c5a90b85452e3eb88db0f99452638886d4a28f1d541f68544a28b241c1af883f8f5e20fa8a1c755094e160c1f9853ea2831d54253858307e6151a89fc5a9071a172a89ec6e10cd21d7289dc757056e0c6289ac74b227520b63a591350f6223b4896882d0f5623fc89dc7790ef61a9c310875ca25b0c14356912ca27323fc89bc8f1105944d63a5882b11f60c143598778a2670ad418151318aca1da2897c1cd0b7144b618386290eb944ae1e9861ca2531f244748868a24f0adc18f51258c6e23fc891c8f1116d448636c86670eb9447e36e82f70e3944763a68101060d446e146868706620d6c3bb91199072445e47e88faa22b19a43b051138dda1dc2888c5450da60c7a887c545221b12ac011510b8b561a3c0f985e8a2130da41d751078e161e5230bc5570a7d185630a80610c2d) (ReplayFast.packedGroup 6 0x486e89188a8a4071b8c95651cf804a4a428d4c235243d20d63a78834916f0f7445b51598e9245628cbc03525bd21d62d18874a2af49ac91d510d8eaa4432312c62522ad44b63a4912ca2371d2c88d51858196492a899c6fd243544563a99202a223196c8d451098076442247ec757222123c63a592e291d71d2c95f48e98eaa4ada471c753239d23863ab929291b71d3c89948d98b464a0a46bc03924fd234610d925891971d2c8c248c9804e48ca460c74f248122fe3a49114917319f48cb48a781b20ac2183c74f060d16d62d085b48ba3168c2e841d1804e07420e7c027039d0df6014837c86f300a41bc437780520dda1bdc02906f502260128088811700940454085804a0212043c025010d0236012808c81d700bc07540ed805e03b2074c02f01d102660168098813b00b404e409b805a026a050c02d0141027e016809e83c700c40f141e5806207920f0c03103c107a601881e886ff00a41bf41e78062079a1cbc033072d0e660198398872b00cc1ca439b80660e6a3bcc74b0ef1174e2d185d2901323c440448a191e2228244ec8fd117121be47e88a6909323044244801918220023e2c8c10f891f3e46087ce90ab23044374853918221523d3c8db0f4d211e46d88468fff236c3ff47d791b61f5a420c8db10a520964208824902321044084877913a21da45dc8cb117522ce46588c89147238c470482191c6208244ac8e3114520de41b8894909b20dc42648b1906e22ca440c837110121c641b887090b320dc42c489b913622c2401c89b10051fde44d87f68f4b23ac3d2488f91d6223a422c8eb10891f8647587e08f4723a43d1489791d2225a3fdc8e90ff51aee46c86ba917b235c35d48b991a21aea31bc8bf0c6d1ef645e86368f7722e431b40558f7a01523dac7bb00a91ece3da80548f531ecc02a40178f52005a3d3c7a7002d1e963d28016a5cf241c3be52e58aea0ce408083050d721d2c18386350d6618bc3be888591fe23c44428534a3cb1d2c8f243038e9e0c0a185c74f06150c163a7830486131d3c18447638e921d8a3b0c7490ec144863a491208efb1d2c3be45318e9a14c229ac74d0a6914b63a6852c8a5f1d3429745338e9a14ca2dbc5a10b6d16e62d085b8a59b00ec96652cf80764b3a964c03525914aee2d692baa44300d4910523d807648f2902c693240947fe3a991fea2f700dc8bd51138ea2444a8f3c75123cd45fe01d917ea36b1a148da410b8eaa042a8b8c03b22e109c603e8270a2bf087c8af41f5807207d21d5c03b07550ebe01d83ae875300ec1d443a780760e9a1d6c03b07591e463a987908f1f1d4c3c747938ea61e4a3c6c7530f191e563a98794a20f1d4c88345438eaa150a2a0c7550a810c863ab83208a8f1d542a3453f8eaa14fa2a2c7550a89185e3aa86168edb1d443b641c38b5e070a1b6c5ad06d902ce01a80b2816f00d405b45e98b5617a2078c03701e102d601a80b4815f00d405740b1806a02c22e2c5a90b8917262d485c88bcf16ac2f345e58b5617922f1c5ab0bc517862d585e086331d5c18c431b8eae0c6a18ec75706390c7e3ab831ea27b1d2489e45c78b52171a2e5c5a90b951dc63a887708edf1d443b747698ea21da2228c03508a14b163a492c4974b1d245d2520f8eaa483a90ec7552439473601c91cca5c70cec2bd92be8f471e8c00b52e186b23f6a96fc0af00f24b7603d8654a5b7397c0a58f4c94e341bc8328717205d28be5388295053e28ba538cabb051a29c21b5c3ab0b5a0dac36a52d98c9a08ec11c86d525af12a401152d58c9a192c04091b6a4b7496c17352d39f424b4683c8359207d114606a845125914b3e22692cd86d20ea2965c6bf0d8e1cf2964c07b01614b1e01a803905014b163a6874f16394b0e33281cd04894b0615b833f0a0d2e963a6874b17494afe34186f90ef91d1e38186e90a3e1d023a2c7450d7a1d1a95ec3f50152020295dc3cb07a20db295cc3e908e14ade37484a30da94ad6382926b05ce4ace17d8062a197016400d81d8a18f391c865843b218d4ac67d28df908763e9a957cdfb1d0205747824f099e123a1c0ae8dfea3ef1ba4290873c91f71d248fb482b8e9223ea3d8c7b110554ab62d0889f103a16dc16085eb05e21cfa955c6df0cc21d763a4875ca5530ccc8eb52a790462036465880c9a230e4c688475f8e921d7a899c22d22654a96374873ea30b126c2b6852e91f71d748c288faa13f4a9484f486591962192952c5b321314a8e2b68774a3ef47dc41552a191f220fc1ad51d78e92475c3ae529b839a4a6a94fc2b505814a7616088a5914a232c411529b8dc61684332828d044a16dc122880b9146238c405528d851a4a3294cc8171061204e47e8812a52f073463f52958b6634b264fc1f9193d49ce9398054a52709941358320a5230154939808ca51f454c41c528d844a0972455c8ab11c6218a945c2b705cd4a2628f84fea50f232c4525285805a0cac194809ea50719fc2e847b791b61edc02a47ef90e206ac41b87eea503228c47188f28f931f2447487e7035549fe13381f4a4fb139427681a0a4f721e43e9c8e90fa5234e47888d30d7549860d592610fad49e62a58b4ea4ef0ef428d5273a4ba1ed2668ccd124e632f293ac54b12b949ce1ac8c74a4e349c45b9856b171549c62b6857116c149be5cf926d96ca15dc5bf517d9786)) (q (ReplayFast.packedGroup 6 0x3e8c1b2942f0f2a00ec08d94312422183c3cf8fb0a8630f047d383b71f4a115c6fc83a5078a3ebc2ed8f650bae0ef47d18365076203842458f6f050a0e3c12a8609152a1434553411b876e3e941e28faf0bb2175c1d883c11f4e0ef47d18365285e1e542ed8f650b9a3eb401d804d00a6125406a80db01c237e41428d6d1ede019c12a8a8f155615f42b889c101322a740cf87cd0236008c3ff81b103c550be22984f9074d50b60058086a8571fec3f8542180ce5082a14d25d0f95509e033809ca84b4fcc3e65421813650843e547e381ca041c07587d70fc5508e25d8fa8a8434974043541f80d20214a0ec10728371f7c3df541980de033c0584777a22e454c3bb5417907620e489b91170eed505636886c705d5504e3a79411117620c44818776a8231abc35b940fa346503689c8302a81708540ec51b1a3621d8aa04c21703ad501e38282e6a80b054407993f701ca1f343eb80eaa80701bc049540191461c6a9ffc56d17294a0694085b4a7fb1acc18153fb81ca03a29fcc0bf017a3dca9fbc06d01354fd606580c11be54fce3eb80e8a7e31c3c2f453ef8782346a9f6c1b303c94fae6878c9d0b9e3482303c7b51136181a9f4c21b054d4f9e96b850291b31be48ea91bd11b14f96116825ea43f0f1c90f53e3914624029f0c09b00da30829efc26b01a60a9a9eec757056e45229e5c2b727954f6e06880b4a7b31a340f885e8a7af05746fc53d590420b0a446c55911194f4e15b82e8911b22345cc53d1840a48228e8c345046a47443658320a79f1b643af53bf856e0d049de93be86370c6c18e86cb0c921e3a9e6c2b706820c6a9e5c33d279308d419053b1a4124ec29e3caed1752073453253c58de61de29e1c0ff063d4e0e1a29382a76321fc28b53af85660c7a446c565111946e6372873c979b1bec3bc4b3b83e60bba59bc0c70912497c04448bf8cce1d82446cbbb111a22fc9d888bf111a15242b193af166d22fe44682b716762f3407f88bf064e0ccc1978321046a2af245fc88d167615245de8a65117e23b488b87790ef61ac4316852c979b152429883e12372158c5af4b3b856e1d5c385834124d62cec07f83210c92193411c823b277e1e8437482ad0da92cee44685490ac62cda446c88d17752aee1978225271d22362a487ad11ee223491788bf15764f0451f4abb8a9214943d68abb167623dc45f879d0efe1d4c3d082b70dd21d7c36f8bcd09621b525e6c5a914d92aee48281470ee60ccc2cd859d17a2488c3bd8bcd0d0e2aea5e8c90511ee1dec3bc86210d4e1d8a59dc7ad11ee2cec5e853c182020cac8964bd197a2152445f8a7296772cec446922f11c62c8c552822d24494efe38583410f1d4ef63248320a7770adc36a53b98d1a1c341d285e0a76f0f6430f53b5839a1b8c2db53b38c6a0c2a9d8c549177a46e49d7c10116454eae19d93aaa75b1acc3be53ab8d0e1dea55dc3a522162aea471c70b0d26238a9d4c6e50e814e9e37a88d4a74b0ae40fa539b839a0b0259dc341056e1c2c9cd878e966f2cec298858f166d4e8e18886d4a7434b6418f53658d1a4d929cfc6690ec54e763338b48a7371924190813306314e6637f8790a72f01bc01153958e0217a29c9d15d0ef148ce3449232a72317ac2f14b3b8a6214bc1f0849b16752cde1f183e1166d4e3e04b868904bd4e3644e88eca7171edc3e653898582209435d538787d216629c2c5eb0b894e0e349823522294e0602f81aea6ff18d429a537d870a13129bdd19b23f9483608b920ca6f3228c417537787da15742a2537586564d129b9c2f705854dc63d689050ef14dbe33086df0ec54db62b38770a6d701e405b536984724d9e11d82aca6cb0e9423552ff87da4bfa941c60925054d8e383868b0f194d86334875ca6bf44e43bc535d84ee17a29adc3330ef14d662f5873ca6af17ac1c885e0a6ab142c38c5353894613129a8d19b0eb94d3e0dd81d4a69b0354141534b856a4d129a4c365074d4c469889283268f0f6429144dd829213729a2c75d24560c129a1c1511cb54d06345870707960f642f0533f8d161c1c2f485e10426187a99ec4a109894cee0a48edc814b08dc0528282a6730e3c262533790a221141bc533591ee1d8a999c84706fd4cc61bb932f909a0152996c66d0dd61da2995c86f11b94c2e336930aa65301dc05753278dd214843a053258f56237a991c21f0c314c8636d85ef0e354c7e374873c910f0f8c24d88a9115e472443388770a6a112c0ae84de89b7136c4398886a63b08d418c531b856a0c1298cc1cd24054c5e03b80b6a50719bc9415315871a158c2624fcf9fb63f3c38b8f8ea6270fcc25185590a7d4c462518555071a1312987c7a50f954c3637785c2a6171bac2e151ed8cde47b2984c07724414c1e03b80b0a60b1a4c981c6ff0f194c061f685550a7d4bfe2aa84a30a7d4bf634991fe8f271a4c3c952fb8cce1d8a948c66f25214bae33886ed25d54be636c92f78cce152c97491870ec54bd606a80b4a5e7219444452f18d2247fa977c4e50a454bb633892eb8ace1da2974c49b0a964b8e1f0852ca5bf38140a98ddaa57f08540ee52b78dca1cfa956c21d0c314a4e1f1852ca5231bbc941c38d0b8549fe10e861ca4b31bfc925c6910f194906431887309b548ee06980b4a467089445d446d8c8e11b280cd0190b9e43b290fc3650755) (q (ReplayFast.packedGroup 6 0x443c19054cba30e14caa64c763230e4a4aa63d361235e46fa99ac7ad0cb64cd23f8c2050fe153167b98fa706a63e12437c86f11d9530e47a88b30d3547162a383f923894a8e37d92a2a9831eac3ae54bf8e0a4eeaa5ec5fb0e3152ee2b09112a2d716ac8b5485f90be1d8a9ddc757277544fe377913ea90f199417b81cd290d52e62f68677237d206e2c880ef0a010a9610480c5010a0a9492e881aa6571c6499585d0a96f468c3178302a96b1c6ca59c8a3118d52c614f8244a95f0bdc94f54ad8e1a17828dfc65f237d52ae45a8806a95322ec45e54a7a7c6468aa52c2f7056a234c46f871aa94708640ee54a18cf20cb4a09549f8c121d0aa4ec393236a15dc48188650889526e2c4848ca933040498d4875872621d2a4bc4770d495256947835aa9270a7c1ad549184520c0aa38c6790de617eca3891a2a6cf1b4ca309367063d523e1f683f7071d52361b7842ea8f351e4481548b91422312a00d401120152262fd94878b6e520438d54858942148aa41c5fb0b69520645088dea8ff445c8d1547d8cde109c21785c301b6184c3088062a8f717b42da547991661a72a3bc6c90e8551d688b8774a8e746b43ba5471a35a1a6aa37c34d01e151b6246849701aa11d2a35c15d284151a612c81e08e531cec39482d50bc5519e347827ea8cb13b407854638c72191c21544318c324e5430f4429886218fc21447ef81961fbc2425461857608e418f545f8b9e078aa2ec0cb0fd621b40d58485028e10cca0c545b800e021a3fdc7d30ff603a40f08147049e02ba2ddc5bb083a0e3aa2cc5d909d60eaaa2bc6410ca610b2a2ac0d1242150c61ec943088e721643ee446d88da11ca928c68b0f291fc60188027036649440f187fb0fe21ea42fe81d0a8a70ddc42687c6a8a31c2c1a68790a89f416c2218e1ea203038424b5019a0324402a26c421092d512e06d8494a8931f6c24b401181d200440f0544791c60aa2a22c29f0109510e251855902221502a20c3cd07594ae634892b8a87f18e4323842ca87b1c2c925541f82c2149ca0f543b8e161e42a1cc83906b950d634c9104a4a3009c2fa85ed24a150ce030805d092950c639d861ca85f0b4481751b18cb646c2a11c3b90f6d500e03082ae9f4b196c7d1c6e10eb9206638880ef1032141a7b2c70f0d1e07cc2f147db8832108c32a42ed807207ac03142e585da1b2c1724375843e0f6439d861e823712b425c86d4807f046c7d4803f1ede0dd407087da86eb00fc7b794231f460efc1d98fa51f5e08748b3403f86ea3e941da8fa7007e35b41d98fa3083e036c1d884969eab0a3c4d7437582363ea41ba87db9f4e0eeca1747a7819e500a1bac7db02363ea41d8837508a611547d887350a4613ac3ca87350f3d0dd601f8d6d01b60ec424a43718376076201fc03f1eaa046c7d4804d00a60ec425d84b71f463eac1df83b30776102c7d78fa51f4e08648b380d51bf2019c04387c30ffe211c1b885cd0bb63d9412a81e686e350dc2d8837d06c250d41d5403fa8463e8c1dd8fa707663e943ed824106ea50cc1098f650366046c7d4804d008e00fc02983b1096e3eac205808d0f861fd43ff81d106e23e440958f0300d21e9c0728e7f09da50c40f28df90b9a115c1d6543382363ea48b38fa5076650be25d8fa286eb0dd43edcfaf077e508c7d14375a8463e8c1dd8fa701aa37e40338241009a1f6c02e94231f460eec7d380d51bf250bc00883b31f4a090402983b103a216c41ba94370b9a176ca198f64a86f017430c542f80ce0ecc7d2824102363ea40268053076202143e187bf0fea4994a1781d1036206cc7b285db03ea093ca138433075a50d628f861ca85f0ecc7d28047007e0ec42d883710f4606cc7b285db0c31508e08d9422a8570b5c16686d498c70b7436a47db8fea1f0c042411b80a2013402983b1078a0f041db83bd1f5e3e9c7d28fa306ca046c73f87db01aa036c0708df91ada3dbc0338c63071e50ac2d885bf0866114c7aa8fad048213340b5809b0f9a1f5c3fa80eb00220742631c3c11f4e1f6c06d8d6d01aa37e40708f6f00ba0ef47d183b71f4a0d941e28faf0762318463183fd082e107424583a90b9a175c2ed86551eca50bca1981b103663d542df81d6a85f09047aa85bf0372075a3edc11b1cfe0ef47d183b71f4a0d9401d83c11f4e0f147d7850b00a2014c1d88c6118c648441098219043a3d947aa8f6f036650bc1fe841f082e10746b68241286237e422b83a70752131c2e685d703ca195440180790fb602c40a380eca8630134029825500ce50c40f0542f86ca0e3c248860d08a6487c25087110a0550ae1e28faf077a3e8c1db8fa506ca0ec41c785bf1eaa16c41e08fa700a60ea424885cd0bb6036c0708f651ada3dbc0d982552855046e08d8fab077a12fc7d1411b876e3e9401d83bd1f460f047d383c51f5e01341d8811b22fe10cc22b8df9285e0ff420f848b1ada48440338213043208747b28f551ede0954120942728520222a17c3c11f4e0edc7d283bd1f460ec408d917f08ae37e422a8433243e13f427a84c7259e0d94a178fad00760f147d7804d18c2318c1c786ef0b761b5432a81c10046019403e8f030a4e05942bf809b11331f3c44c542b8482078ca1581d0a8670134029825500ce078ca18c08924ba1ff208dc3b71f4a0f147d785d90bae0ec41e08fa7077a) (ReplayFast.packedGroup 6 0xeec904560786c60ecc1bb5605817a5772b01c3d500c55806a918086abff0f2c031559580da5652afec025019603cc0a4802f2a4354843d455fb880e51aaa8cd519176157e60b19594aa0f064ca8355f78e2e146aafac457074d57ce90495f18fda06aa0f3c5cf03cd57be3e6809aa8a71014a2995e6abdb16c41bd48499092144aaf5c36101e2131c1ca55e9830206ba44cc41f091d1606060843f0a4e026c44c8580abcf031c2028086abcb101caf1c069010d57862018850ab731c242c79582908321b4435884124ba56e41da8394abbf149c4fe55dd81e6052493080eaabb7087c03155d9abaa3842aebc4a30a89575606881aeaba718fc23a55d18176101421f9420ab9f05c407855cd80ce02ec04d55cb828e06baae4c2db05c21b52ae3c3cb074d571626a8394ab87064407842d385a60b2436a55c18432459aaddd25d108a56eaadfc4a30a8156f625784bd285556ee20583772b73003c04354238066508aadbc01900c556d61da8439090956ce0c49570ab63004c005840b28a6021aad7c40b010d521602f9484ab5b0f5406f848e86cf0d9c1c755ab87aa114c27283a6ab531c0c38083aaab4f00cc1b19330ab4b087c30d55a3968a2e542a58bacab430554a89559f8d1a178a03ac07300ea1952acec5bf071d566e21f81590135566612c8098ab2f0834a7255958876026aac9c15d04aa0262ac8c15d27ed563e1b185cf072d56360c59328ab17019c2028088ab131bb43b6558789421422ac2c0e105611f961ea84968f8b1f8c08380490fca1f14043485187660d8c1ca8377108a2142ac1c6910f29560619488daaaff1b643ae557d865a08a43bb52f18b1e4bc2abdc26504de1952abcc18901e155de26780eaaaeb0904044424d80420e840fa4243848618a412652638356498c28955738b7a45d2ab8c4e901e155be01883b90b9e1ed4ab6c80303c955ae01380f7005e0f149e8556981e603940a4926101d1559e27980f0aacb118c9645563875a0ebc02f801f0165558623383a6a7034e04291555f843e085c2e2555d88ce4c1a002c853241200141ca555b80f209940595559878e119c9a4515b81c2456aaabc06d013155560cb9196aaa7157c0a2555186aa3352aa7c8a11151553665383591981552e03b91b6a80b02f4a025549806e00e4a0a5547817a3052aa2c69918d1550e36386d102fe05e417755398bda2d7264fd539193e322aaa0c0cf00de02baa9fc0c300d20212a9ec5a90b5e502aa9dc181050d54e610281ff18ed54de21994eeaa6b030c0658beeaa6701bc05955038796540aa92c0c300d25492a98c8bb10620c22a97c05d05f954b603082fcaa571a6465854718cb251c293dc0eb24f6144aa94c0bb2411549e06180690292549604295238f8206aaa90c7d301d1547e10f82fcaa3b16a42d794089a3f332438b8d1eaa3754645d385fb176154662f785f31751545e8a9881caa2b16cc632551381e603aaa88c033005e30d2a87c6c70d9e16ac2d685050a06114c1d44ccf9a5a348c38b8cceaa1b1b1c36885ab0b5e07d41a582e8aa1716a42d7950984320762a83c45b2831541644d87b4aa0716ac2d684e50755540620d83cf071d53fe2c994fd87aa148aa7dc055109a0dfaa7cc3cf01b6107c24b54f791fe44dc18254f58b5216ac02d80590c3153ce0bc82e8a9e333341ac8cb4930331b46648359196125ee2d485ab12fa25dc2f6898292eb16a42d5897512f617b44c0544d81b65132a77c0db091d53b605591b6a4af1b1c35f83d724ad15de2bb89f2a4db15f45b04d118d8e190c32586cf0b5600dc01a803b12fa142423a89671a222592331c77324e249b220acc73199e0d6465c43df83260a1a1b9c66306e60f7c20a54eb80e246da688c5771a2153a61eb932781c21252631c6eb0ee1307e08a802293231a442ca9106928719e437991a28f7315b458945dd805e17746ed47298f72144a2efc6390c820a0a2eec0330062394470793270bb617742ef94e912861cf4394873e9287307460f80311c1e00cc72893270bbe53a42ed89911286395c16e81ed023653942e449438062383c16a8e2f264e0b7c7259235128526460188e0f05aa38bc60e8c1f0066394499385df29d2176c8ba94eb1cae26442598c62a9d700c47078c1d183e00cc72893270bbe53a416e84af0da953a60198e510062383c99385db1cbe1bbc16a91751c5e53bc70653278062383c0198e51006e307c60e82e305ba0b54717932709da53a43a38e570dde45d4a768e0d29d6397a993ce2f0062383c0198e51264e1ba437791751c1a53b472f94efa9d612f472b54ed842653b2993c0331ca2487c71780311c1e307c1b5806107960f349938e5729ca264672f8e4d1c1a17244c854ed879a186aa75c6ef0dd226442618e4c93231c5c2d989909093212443f499f87e611c24a1c0311c1e00cc72885db03e6397c38b899f0662250aa74c4f509fa1b52a73d17b18c553960db81d4a9c7083c10e85e6a9c31b8436f8a7a86330aec11c8318a9bf172c10c85c2a9071b6ca4154dd8e4a1cbc36a54db806e00d40d154d9823a4714a6b53c3a78614d2a6bc11d221a0c828e2c6d323894436329823904764432a6ac49b0a6951d61a0910691bb51d446e54d3842e0772a68c7cf0fc9533e9a88774802f213400b51338b4644caa66c1691bed14de36985370a76)))) (q (q (ReplayFast.packedGroup 6 0x16060368580ac471bccb1155fd81ca57f2afdc0c12bf556ee06195baab2701b4ac947b98f722c6aa35c0bb28d55276342949ca863087ca1854118c565042988c6ef262156a638495a891330f1444c5255806e4952acac0c12b29566e060959aab1f0efcac7557781ee55daac5c0c12b15549e0799526a84302eca105455843e5152a2fc1ff28bd22362b4888ca6431bd499055ab8e0e56aaaadc0d92ab54bd622d92f49d8b0f3476245bb87ae16ea22ac3cd08a956761e9959ca9071964a41555d831a5572899c68122654f6638793d8a84f02eca1353f981824fe29fac0cd27e94e7632d939ca5071b9c94148d7841e235ab30c21b114d177601685dcaa67033ca994991869a2642928c70724a152ee33894baa6930f1c9a4517f878e45fab2fc695015a0a1ab2ec6090f3d44962d1912523a901fe03f8120acb70a54b294e2b82a205547155659852a4a847d25657868244eaa57c6dd295d594e19494952b0159460d68062ac9b454c181564b87da15742a156158ae214c2afbc6210c52503aad5c59324a156a6345925109f217a2abac21b00c5556e10a82b08a2b087430f45118a22014428a55558dde1722a91c4b309861b52a74c185260d516638685e6a5eb064c97a52cf805e03dc3db516783fe16cc0d981d0a2b71b9c2e2512981a602ccaad92dc84f308dc13c92dc9d8b176c1d44e9781aa116c748c18d260d352634a846e9863082c07e87b6913303f4afb40098052211c3db800906ed17660699328889b02ec033843f2b3644a424241bd889a399c0de8ec307663b1401d83bd1d920efc76783bb1d8e01341d885d9113235240968ecb0a46102c6188ea11d22018c24a82130866115c74b8dcd04aa019cb06942901393a460de8ec307663b141de8ec90bb20ec429184e51d9a22646a4844d1cce04b4765840b07763b1c028804d01be035473e8dcd02b2548cb064c31a9d20e9493f4899889a04a473345c188165082226c1bd1d860eec76383bf1d9e0ecc76285c122ce086474882131d2e06cc10e8ea100a6226422b844d1b9a1f3412a87ff03c122661d881bd1d860eec76385c1092917660de8ec3077e3b3c1de94591d9117060de8ec307763b1c06f80db01fe0ef476485c1096e3b2a2e0c549028911360de8ec307663b141dd8ec7009a115c2ec806d1b99107699f8614882f052caab41bd837a3b141db964a837b59342e083b1037a456c6a480db113106f6967801d07620d942e085bb08aa06f4733841d1d2201346188c2f0866114c22b844d1d9a373432a816500da08cc9fb96530f963a8492e96151a92105c1fe9574a59f0ec41b285c10b76115401d8c31185e456c6a480750045456e1d883650b8216ec22a81bd1cce1074748804d00a630c46178069082e0ff404387c30f7e1ffc93285d9269245fc2e6870d0bb63a5c0d981e3049e594c75095ab04a6373476084b309760354aaa85028bb310cc22984571d9a595c6e64417837a399c03485c1083a3a4401d804d082e10cc22984571d9a37340b2809b0f96497404282411d42175e10e915a882f12342e041bd8b820d9401d83b1186230bcb288d4909763b241e28ecf08aa16ec20b84b3037a008c1fdc07f00fa19520dec36507620e3c2d886ef0b823b241e28ecf0b76115420e8e91186230bc00e81bd0daa070432a844d26920fec29e8502837b06c41d88455186230bc2ec85d7259e06f474b441787620d942e08c2f186212ec76483c51d9e16ec22a803b082e195403e802303820e3426184b30daa1764ad48614aca7038410e82aaa48f037c24b45d7809a014c1d885d92b520ea493f843308ae3a846e6824104aa0744923942688ab175c22a83a8aca31704038961581b65852b27c2b9004556ae02680530762095403681e3013a173421983a8a8b31cd476845c19d8e0f04b25441d86ca0ec46188c2f083a5164763441dac9e0ec41b2841d186230bc2e095ab089a0e34b2682190c320d9401d85d70caa06e401145c187620d9420e96512b55107620e85c1071d56ae1d8934922fe1c3425084bb1d92140c1e295ab1d9e0e34a515651aca635240268c31185e10cc22a845308ae113432a8ecd1b9a01f473381652ca25082b2bc1650135594e1b283b1186230bcb298ec701b6107c1c785c1091e1154b2ac0750125594e1b283b1186230bca2cc3c107863b2476785bf043251641b8811aaca30ff4b27c36507625674b26cecf078a592e25d8ec8ab570ec41b295ab2b3a3b241e28eceac93116cb23c0d5091d591615a95812a2e0b0a207c66707c2152c207484990920ddab21c693069e1e3ab20c2f725564c94990563f822646dab1ed57b01a6465ab1dc3dd081d58e614f93612c6f46bc3505635852a1a72b19c3c907515096ac880e5284958c693287d3013658be00580e8850b017c291427d850a192413e425f8cfa097ab16c6091ec958ae4f9859316c1318e3368c62ac53150c2a284a70b3d4c7615b931ca8f71964a3d5627aace55e42a25625894e161429f54d78da614dca6b56238db2533ab10c6390f29587e2a281770a7d58760e68fe0ab8b0eec1b184392b89586e27c80f0908356d421c8840ac334974af1561780ba06bab0ac41f01255416a828604ac270e9cacf83aaac23101cb06c0672c19583e30a913f8cde44fa0f3c25903cd583605d8086ac1706cc0f056098052) (ReplayFast.packedGroup 6 0x15b49b888caa4db1a1c8d14577a4da15ec2bb526da4da27daa08c6790cb659aa46ac82f282118ce31986bb11aa48bca08c901296d18ce3199410af135e24594833115015e4ebc997990afa15d45b25799973e15cc5b957978342067403b80b2af2b38fc0ac8fa0af2728244fe857113e55e462b88b0aaf1f19a4b35578d8d821422bc5c13d08595e26196832915550a9e10782a6af0f38fc05e9568a3eb1d4c34991f4af0b047c8db578387da1574b1257818b1a5daaa01c05f28055dfe2c4924aaefb043c2cc565985ee5962bbdc117221d5de62c291feaeef0d34bbac70b0f1d52661959498aee70cac181564b8222592abb8c32b060d58aeb1589f30b1e27dab15c1470b2a58aabb7ce451dae05447d5576d87c60404195857310695dae1a69106aed30d342c99106aecf1bac9c25765853e0a54513576383321e1c0cd57618b2a560a536ca6d0bde29babafc28d2ca55236041948caebb0c8c98e548985ee5222badc68b0bc158ee14a96c290bb2174b1d574b8e121a4cba5575985ee2bb2467c329118a230c4679137102620fcb8d57578cda172abaac34f0b2a4942ba9c2952ea5596e17b965aae97164cba557538cfa1a82ba8c70909fd5d3e2b496deae9b1a4cba5c34f0f292726195832913915bce3349361051a0894b7988f4ae93168c34083e311754e9e2d193a6ae8f209447c41198d8e0adc19f91bb02325d1693591b6a5b31c4496c5743a2a65cfaba0c68d0bc15a26b38968909555cfe31986b706055cf607381df05dd5cde1e19736ae775c2c81457398b660de2b9bc0c72e6b497c04357338dce5a6aa3bc6c128ed5cc61e187b6ae5f04748dd572d87861212b95c0f92be55ca6018802d04c15c9e36186cb0e85456e337915aae4b1ffc0f257238d1222ea8c0d18105f14e2e9fb80f927155c8617c83c323015c7e2f58f64ae3b00e401d85e89003078440087d8ae370a5433e970927ca052c1af56cf8cee5b3a209c3e108255c66197938eae175c2c823525fa4be1212a49d36123c2524ab8bc1510355580603480c32c015c561a983591f555c4e2f986f50e354ef615b8341277a51d2b52c3412d494e2e1e1938aae2319ec34e56ed8b465bb2b45c2b92d155c3e11b823300455c3623d963a96770d2459d570b86aa3ddab84c329045a0c1ab83c5a30d0222eab82c4a70da95c0e34088b4ae0300841c3969aadff08a412292a7295d52d6b49869d0d5e52d2b7ec67b2de15bee34a83f30ca95a3e7b2968f22155be61ac8f9eadef1a5423556f59b42100c6ce56f3901a0922a44c65f039a17eca4485b70d664a72b78c47b0d355256a4a9666a327464c21656ef842209f29c8c329206122e633e8817116622e49c891beaddb1bf446a56eb902e22cc12e869d2723077c9c856e99062454c40b883904ba0d6c0ef82f105cd5b9e34587070bc55b960808834adc70e4c4439132adc3494430a56df8d260d2c88356dd8fd606aab6dc47107b622ea1ffc3ff0d415b6632e865916ad5b5e06c8092adab3de477e81611cf15b4e33588ba9f1737ec0b58e809d9b37fc743816b1fa13aee71d8ecd02b2373271dc15502a238ea715ce2b1f1639ec0b58df49c5738ac75d81591b9547ee33d91faada305646e456cdad9a3daab67c5f30d394716789902b0a4e40a2886d10d238a0c7ab66cf13029e40aab65c6c90a8d4f261a293c8a9131964a44548b8cb217eca41948b0d395b2644e889ead8f18e43238426ad8b0dbc21356c38cfa1a72b60c7010bc538e671c8f9b02a23b2a98ec33d26393e1e02a8871090928c67c38a3114e554161e19504ad7f00ec1d18022a33b0adc8ce92c12d7b08440fa56bb8c8e151ab5cd17504fe0a1c10a969ead6f19642f694b929164ed2b5ace1d08864162a33c1f328cd5ace10e82b09f0f0a7c1468abc96771c3c59d4f759f0e0d4c1aa8f74ad63017c9134f87a04e0d5c7c356af806e00d40d048ef91de194c2a14a31852a28c2b56c27f24420a1ab55c61d0b895aa6a6f861d0b855a9eb4d806107a607542e2431d821e0c72b52d13b0c92441ab51c65f04915a868e1842c9083101c420569f81a60ac2b4ed10d238a0c82b4dc5cb29be07528fec3330af647f28f7c69523dd5a6611a834306415a5e19985750ef15a5619985750ef55a4e8df88b511855a462fd8659250e2034459948304921014352568f843e0f3430f568d852a51e2b45c23303de070ab44cf6522160f3491e91710a8958d633e9634ad0f12ac60f85432d0b0fe401144ab89560fdc29f56838bf65a06a008942aa631d3ca9854798cf219644a185fb28f159fe0e696672cfb545ca57567b8cb259d43d89666acf30a34b3bc225258559d60e6822929615936476862f2c9959ce2ba81010ef61de4317862d0d6220d2b38d10b1eca59be1e683a6a4330a5490c54ab851e0894a558248acdb52d434e53e3a7c6250a408c81111f159ae9a891a2acd33e8c91588daaccf0ad4a48544981b65122a3ec6e728f94e863ab93a0a62b1bbc98a51258e964492424c3bd1091599607d92629083031c42055a78766569aab7c1ff2add00160198004a90f1b8ca43566387921242443c573110d4b663ab92d886d700ec1b548b78cba22da618c3c51861170605d85c0ac73196cb1c56358cb658d2a12c15d284958160729604abbb0394aee41e783fe079aafcc0c12bf1)) (q (ReplayFast.packedGroup 6 0x58561f19614b18f084c17258c3865e630ac62c5690ae6560c5b75371a6e214c22b0c5490a620f842b08b4aae0b1d54b8258238d721ac4355964d865a57dcc11964d0eb9630e4718aa693430a7c4d058c187c2448ac5fce2f1d7e05447c758bd8936040429a57f5918248ac95556f18b425fd446196f0a6571bdc1c98681265547869b091e124293f467ea87871fa15bc633d96f0a467168491957f58e9e5fd2c5dc653084d52f682a85b31fc90a9e0698269054d4f8e37993e329794cae2f7932ab17319e437988f511e623b445988a3222e1a7438d8353128562de2a4936eade317ecb7858b5819a031c12452338cca48ca8e0c67923814d6e379935ab1670cb49fe58b1a3361deac57c22522454f668ea8b20a6cb0e949b293d907e14ff63bd87790c5e4ff2230c65308c20a1ab9ed73d09bd62b62c6974cb15708b4b9158a98ade2e1ac53c0cb2be5427e84f8ff0b14b48bc48391e4ad8b1524b6253ad8e961a141ee88bb1062240c9d68302b147199445d58a18bda285ac4fd19b2555627633c877ab1370a3c12f580d8bda44cab71c6fd2dc55e062b792e8ad775e042c681112d75175601980310ba950063799401301958d647a88b32c69461e8c38534b1331ba43a0589787960eaac4ac3f30b1214fac49c7030e8562461c4964eb11f1564adf8617025618fc91f588d8ce252ec09e842eb11704e4262588987f60482c43c0dd0561621603b8120b10715f48f2588187ae576ac3fce5d02a23bda8a8c5eb22a15f8617b86dd0e35162e1f9858b0c2d4f9e2ca9258a3df0a7c8fd515185e2206e3828742903304449074775869a5f82283c6f30ee90e762b19354834303bc38885910d2a02b41a49151034247bc28381ef03d620649f3881b0a0601f41ce86d305062344174481980c60f2c1ea846c8a0f0d242c888190a0e597c1cf82372c9d47be056869501be03748f7587d838a467aa31c4b528c561ee250851f0a0561e6235846f015a166ac3bc405048561d637f879480231f5c3ff8010b0e7019c04c58718dca1da2c37c1b32add420e1ab9082aef723f42af977ab0db15bc97b586b893615ac949440f877e103ac34c1c50bd6467ac33c8b31061619693d80030e51618e1f088bab0c3467cacb85e2b0ab159463152e586724b92c04c5a93011603e1a3980eae730efcb9c57018cde5c02b7dc7552df55a36198968cabf301b4afc458182ca1602ac9c0bf2b25175637c85d48233193408c56d98cb65b629dac6652769515601a9454a81306eca0448fd8abe0c8c08b831f0d86615447e585f80ba187a94ec665276a073494e54818cca17bc9da94812641617631c91feaeb71c1cbad53898b424e22c2dc477085961663d88302b0af02b48aa485d87ba2172c2ac63f0ee14e260e69388b0a708b418151fb8cba47eac17c70d305d6146389984b8dda612ac27c617309b18fc88957d78abe5f5ac25c5652f5161261b2838ea76744dc8e493b2aa77060ca9d58478cba2932c22c6852da54d563779291071a17ac9aa84c4b0871564adf527b81ee49ea9d9d3b30a696106323842eb07f1d3c114865f117552f636d94bcb07b228c46a583b8f4e5b5c1fa8470ace71564beb52e5a5ca44e4b395839a45e241c41987ad093615b43be98378c5a14d2c1ac4c70fc560ce2f99132b063155cadf582f874a1422c16c6850ae21df2c15c70d0d1e178ac14c10d014e067ac13c08f021a0512c12c08f07de10b2c11d5f72cd5091e112828f048d52b634794acaeff17cc50056cb8b120fccb65977eb04360841815811b022240ac10d22b0ec5607e51e913d1585607631c943f085e0f3c24a536d8ce24db2c0dc39f06d9606633c868516d94f569ea88f2b00317bc3329800a6af0f7434d93570889605e08897caafeb08b4bfa5815846a604e191831cb0231d3c11496d387ba5b4ac07c58d29b1603637992008927124c951580b8cf24a8ac04c5ab0c2a34b2c03c659051e4ed4405c80b25855d063879740b00b0ad4162580381e20b92c00c1cd276a5ffe45282c4af3719c4bcd57fd856a08a40e683092a2f545c16244dd8af61372bfdc569033d503e19b8687045a503abfcc4a727b947be8f7865305055fde04a8286913f454c44f57f58d120f7445a572387c65c8abf9c70b0f231e3c3c897f18d221662bf7c1ef05cd0e1e1c3836cad0b12acb42853ea96f445c8a994b6afdb07bcb5657eb8d0a15f43ba57038b465c0a2eac67f0ba95fa62b689f6afcf4c7418c81f4afcb10b459a57e38bf62e9a9c6c2b5271a3e8abf0c70b2f7d5aae32c88baad4f0754b5396aaafbf0cd4b3457dd969a2dc423d8bbaafa35f4456457db8b0a5b7abecc1bb0da95f5e08897c8afab0cb44165779ac4a191cbbc57d3a176430438b9078afa32bb423d8ad2af9f1c2436a57cdaafa201abe5c3f30b16150abe4c58702155f1e17b86f322355f1633597b6a0fb3dd483e57c3a26e5cfc89157c18a7e04cc2a357bf8f421e42bded117100d5eee08b9140af7344e446057b78d0a0f74a0957b58b1a5b7abd9c2f729295ec62c49582af5f454cb3357ad8cfe4492bd5cf6f1d4605447094abb851a2aeabd4c79f0ed95e9e09381a0a2a30d248a857a5815a09f2bd1c57b16fd5e86b2d8a86af3f5d94532828d15495e763339668af37156c3b846338e9618cabccc32323d5468632f91a09197) (q (ReplayFast.packedGroup 6 0x299c5779667245e241c40791d51765203e077982e8ac314ac592852d17820cb42b08a668c6f299c2958b250a5a2f04196856d0ac333f447f913726a114b62968bbf0c6e19c45a583e1112a2dbc8b5880f0ac145ae44a8b6f2b720c9c2958b250a5a2efc31b866d17562ee48b58a66912b14b45df86370ce22d2c1f0866d175616842958b2514ce08a45dc86570e9e19ec89188c5112a2e1ca5c98c5140952e6ba58aa7051e47ea44ac6370cae14b45df866d175616843388b4b07c214ac592874f14ce08a45dc867b0f76225431c856b116e0e441c98bb30e0e17842f593b515dd515e2b98530a71f1684b554f1d845a4e3c94c911c8c6f18dc533480f970e126c40787ad0a562c9408098a90a6920f637687688c6f18dc313862d07c62dbc41e852b164a08a42968bbf1772264478e8a0517664474418880d116652c48df94b928ad3c763838bb90d2220f42958b2504522644502911d106222cc45c91bf2e3e2a9a31bc52b164a14b45df8f1d318a2814baa8bb910620d344c886370b42168cb9f8bab17660ca437595ab154e1ebeb38910b00420d94b4d46378e160a7c32f852b164a08a43a7863730fa5a4c3d78bab0bd617b45d9868b1eca178c55381df06520972c62c52b164a08a42968bbf065644744189755916620342958b2504522ee432f983f296246fc2d09457838a17ac8cf8baa9e3b14ac5928f1d17562ee433d8b6f107a45aeb3d8aee9e3b2ee42968bbf0b5219d4310852b164a08a43a885250cf619dcbaa8b6f1766281441e911d311220c440694b1038a467c2f5860d0a562c94114829f107a4474418880d0492020c8a98839116614b45df875106be1a9423b8f1d169645ac2b394569e3b14ac59281010a5a2efc40787ad080e14c42b298c502b23c749ef8de6b0fb1d3c114987caeab19ec33e867716de2a9cbaa8bb2b0fb22d4b4988070bd661f4a5858d38452630e32f9692b1571ec4184452daf7e14b2bb3c08f085d14b6a3f87590a5a2a9c3d088e28a5b51fc2968a0513222dbc2958b2506525d9cba1c74f0eba23d447697433155222e2d0866111164aaa296ca670a562c94195810128fe14b45a582290cd22304bfa88311756203489f81c529622ee247dc8fb0611456635a86a90d5e1adc8ac452d8a96199c1f0880f0f5a14ac592852d140a04042988533318a1aac35c8327268914b629697bf8dc22bba296c54b0cce14ac59287590ec623b48a9852d0d72126c5c385930e125d2cbdf8aa7064e614a296c54b07c21d6440787ad0a5a15a4c618b870e120d34bdf58c3901e1eb4c3598c2b02f2814c0b8b6eb19b5604c33963ab19316ac2d4861a8827199c2a58412b12314ac5928339319215f42bd8b6f22862e1abb3c66914cd51fe5dc8bc10a562c9432d867914ce5036114832d105720aca3f86ad281951fe8d186a71055203e4079891106614ac59287a114ce08a41818329065a51fc553480f8a562c94c66880f17826244419852b164a0cb4181480f95de20cc2958b25101e2336c698a04901f14ac5928aef31aa2d2c3388bb9119a203c4c88b6f0cf6299c114865f296259d48df81c52ece2eaac6acbb9119a6354502899116de47bc53358d5906614ac5928aef31a70cacb338a66b19b08a453358c393222dbac48c52b164a0ad4577580f8cb61d72a3fc8e317814d46b338aee99fb14ac592832d31910da62f485e306d259ba4c2c66d0f41241637785a90e161d4c3208237055a1b54c48969a907b14ac592832b0ac326445024239857608e4190452b8ac24f2c482833f28fe14ac1918bbe8a572a9c41e8bc10d0e1d2c5338225120a1584c6189850eb219a43cd8f3d19fa4d445778569227a536447a8b9b0a5622ea41ec985120a603c5cd874d068e2a9c533828d044a630c57798cd05e254bc4c893e916de32a41ad883d2e46633e32f8bb8b19b24141a38aa714ce0a3411298c3056e26443858b6f05ce1a240ef825d102a1eac89e9799177d51fe482856123b124162b098c314ce4f2c5538905034a51fc9e68323319d51fe5338aa7051a630c5e0947f05521e7c5df8323207d2416c668561056e2414191831f31a3190491f4905977e2bbc53386690ac24f2c553828d044a2814c6186e1227a23d447c8817107e4e3c1ad8b6f05e263445e08687120a056491658d1856e0d0438593bd0b1e03c417458cf977e2bbc37091e0a8ff1a1c90a91e110721a9ca3f58cd94ce15849e58aa7051a630c1548f6f06821e7c7be45618ac2045c5cd4561b186299c2b08bc1319a633c1918bb90f420a7ca23904ab18b631438498a8b19f6334c674e319c623e440a88ec0b19f630c5338bb9053e40c498e82a8b19b15841a08bc09d773aec3c398cb9da2054471f4e219c42054475845618ac215d40878a048ac315849a8ca67177e19a4c618aef0dc224169a898c88ac3630cc66880714ce0c8c07f856118c62eac577967931951586c6185610f5a2414c6458cda22e63268f2877b0ef2488c5b786870df62ecc55391e9170d60de88b8883093615b4c1b92a2b187632455393cb319a0c8c0878a0506662f043d098c2a32b1a048ca58cdb192632e98e8aa6b193299c5778985065e28141988bc1301e2e6c4c88b6f07c61d343858119056e0c9cc648bbf021e0c849b4913d277623d4377923317556326197979914094e163b293850d39) (ReplayFast.packedGroup 6 0x3414c968c490a4e1b3c29f85a90b5e076c6408b9515c6073452d592d82563362c95c0f3035564a60a08cd8b24f00d4aa55925841e09a48e659238e861c5c295592184d60aa2c8fc241323b01a40628084ab1b09acac64d0b8f0e342ac8dc179035d646606581aab22b00dcc8a98d4b22f03d4a12591582f248c2c89c03725a964460fe81e0b21f04348db5145a28a475294bc6430c9a4a5cc57590d817a03246035551aaa23302c84d909321705240a58bfca35f1a748d7980eaf771b1c2d485ab0d7e5eec39f59099846057460056b38452608267fd8a92d65309e6138c390b9e30d265ccca1197233fa59bccef19d231fc6538be719c2101c1208699166d6416c828c66a7df4fbc1e283c31a294fbe9f78d20b20f0ee41db8d20aa0316a42d69500b20b315c2e78c70b20734042d98c82b203086cac258ff9a5a342c2d98c8cb1fb0a1c15458d98c9a1b44c6c58fb82fe06ba65cc2531971227e9da889f2ccd63e61ec821d319163de09e8ceeb1e716a42d5821f31e563d65f38cd9080a3382c79c3d30c3563c693c8bc2b1df4f2c095931cb1db2f6c62c824118a9590637a9640984330845ff8151187963ae10981f4988330fc620824117b163a610791ccb1cf036496a545782564f2a661c28106a131e6101820718f132461f19456991f32441ac8cad0b9e323a648cc910b9e330ac72c1eb044153cea7998d4b1c7107c1c758e18b5616b427683aab1bf0374bfa4c7798ee16cc64b58dda39a0b9ab01c0e12c05636e2f7852aa5434a8495558d9ac7e0c7ac6bc6c70da216ac2d782e911ae5052a8ad51518a9635609a812325a9633e1908324a4f349e45cf57678c9618ecbb3443187b210c2c3ec5af0b5a61f2c62c1932ae12dee33b867b16f562e607d93b0aa5754ac6924bf9991a32e41208bf8b15f084c8e64abd957a16a42d58a6b175e2edcb5b8af2b15316a42d5943780be50dac48c677298d61f660f921cb0b31d9c29f583981a253ce36386d1035e05fca79581ba9e231c2c0bc12b027a4b52c0ac3231641601e34c8cb8afef16a42d781daaedb1b1c368826b04d20b9aaa2d54d18bd4a9e638954518b14a5e16f8282957b2bfc55e951d252e16a45e58a73039a323294bcabd2a3a16a45e59297166229cc0e68c7f06461e7255ed29716622af43ce85a9179616bc53981db039a0c8c63f4abda52e2cc42d48bcb0d8e1b4495385eb2eda0b9c19e8abd253629cabfac17b035d4a5e57f92970b522f2c2d78a7303b6073463d8c7f2fea5ede11482b506b20d54c2c92c2a54f16a45e585ab179e1b1c35f97b6a52f4a5c14482f10b522f2c57f8a7305830ad43718229039a4b0c95382c0a52f4a5c17885a91796547457f86e3056a29cc0e68c79058220748a9966706ae5fd609b8c54a52f16a45e5951d15fe4a5c53957bb8e820f6495657b78e7e14ac2f78d2caedb1b1c2d485ab0d7e185410987412eab0f6430c56bb87aa1252b55c5a92d554d46112980684774d4411d56ab89421bbc9ee524587aa4912ae9c6692afd4d4608c91f8a5830a5483451f989424d428cec4a10dda4f7211dd2c1067e47e41088711056e49ac077810f2a5a54bcb4c8321233a594411d80b303311d8e9ea8762a9b3147c39e5149ac9e4522360c6bd0d82536287bc6392ba543be87b8e59087643bab4ece55088643aa879d0fb21e610ec72e56938e12129ca6c4a0587e62812b12c69107d211d2affc70909425362283c6850a0d545e1c98b20a9731a2c383971ca5b74b6c7ed54978cb61b64c5c957ea5af19a4c57519d81de164419f91bb047208ec8ce92d7305d51fe5c2856d173148b6112922c99fb2c8c67e947f2972525aa6cc03700761422a5cca03177a15f4bdd8b6ca92f33f4a3f8bbd170a15ec501547f964604742b4947f29b65362a3fc33f16454c3e987809aa7671c4415c86d499fb2c8c1a08cfd16454d4637493dc99fb15a44c18cfca32f55ec8cb43e587ca14d2979c70511d14656203843f284145ae07b87e2a28f0d5c8505125807657fa723c3e9070a606a67ec1172d392f060ef97f6977f23fc89b8bb9865a599a5d9c323247e1904b2b47b1a21648e4b384261ab021ec4b3c425b84c218bc12d4bab845a5db25cdc6fb30712e1e33f82290cd644925b7c34330292d2e2a592fa964b0f8cc3592f308952a9e0a58e4694cf128c2ac9894940b1a4423a430b8ada126cc1c93b3061623fc317877c919b1bec2bd877c912b1ab43ae452d8dfa4652295c52d173623342ae8895177e51fc1f696250a562c94553914701fe299c9888bab140a5fd2553c52d09462e6a466c52d1736128c44a8bbf0a562c945a5866715de3e8c476915328fe14b45cd96bb119922565778a0514ce2a9c44a8b4b0a562c94b338831101a22cc5dc8b6f2cea2eaa5b7c52b164a08a42968b9b07da19c42af829f296209240e28083233e10b42f59496954f633c5334895940a22543358a66940b14b45cd852b164a0cac1968329140a2f04bda8aa6912b299c2968b9b0abe14ac59282292cce20c491788b3120e22545e08bb923de2dbc1f985890c2d22562968b9b0a562c94bdb9891302d203e0e695168f1b208416246378df21df229dc6c90a761e322b0d21d0eaa15042a283f307ee0fe42cf964f0e161b52296c52b164a14b45e0832d0c6e2e1c2b085690aea15c45028b6f0942))))) (q (q (q (ReplayFast.packedGroup 6 0x46da045cbeb0116186c04e8a5d307200d425d8137026a1b1c368951d166e028457d8061324a4f7cc8a82ee966f03441e784f72a8606ba57dc5af0b5a4fbc0118065166d297609c808a813b186c045809d024604d4c6a8c6110d1186e045861b29ea635230dcbeb011654dc04580d10c362fac1e985a914ba1b1c36786d10b56307424a86190c2a116c109873509fe342c175408b8c3602745f5808b1801297639b98f2811716a42d6808b07a60e3c01a864b0c7616bc25f8a5d272e10b252ec5ad0b52022c25d8c6b07a60e3c1fe85ab192e30748af8c3117b618646338c5b18b251540fb8033076e03f4a79408b806a57e41e780d514ba55d425d8c6b0b56307452e9925320a542462a8c710d8e16a435f8c5b0e861c5c0458bc7039a2bea52ecc9717b63164062950931da31c42d58c1d18ce0ee401985a90b5a0f3c1c783fd2a0231b406a8c55040a192c36784bb324e31ac0458c3d0a8a316c03491cf010e13dc07b87c318ae641461187ff0366078c52e824f0a4e4bd463755f998e2542462a8205004e00d42d58c69078612ec635973518b24a9cafc80cd2e8a4b3c61191b700de63b453782d50b5218ec2d69905078e12fcc12838eae8b033401a886d097e31b424491b7080e01bc5ed573598d200d42d785ad2e6a031cba25735aa12649406980350b5e16b4b9a9745a72e2f6ab9acc57006212ec6358c7118d20f0c62a8205004e5cd4904887f2e8a226462d574598e2315462b80272e6a06cc10d8063078e55bc6335735897631ac07e8c5b0436018c1e39905071616ac25f8c6d080e2d1aafccc5b18e21b1c35f850b32455426a8e8c5b18e21b1c35f84bb324631aaa79c0c5239d022e2d485ad079e0e3c1fe8c9717b631acc938c3d00d2022c3e1887d1131186e04e861b18e551562d485af2a1263b295ed2bd236d186e5f584bb0c35307622b917e8c372fac96595370c36515460e461b8b520f4c35f80df0d8e16ac3a0861b00b253caa9bc3d30143192c2d4863b0b5a02841c752cba59653b469640a18ac60282685c17901e121a62d580350072304c60c8c050b9e25f2050c135085902765f5809d01422fac04a88691a154a5e68d843b1a25475e072927a90d32fac21983cf0fa3037c24a41e783b2327a050c5ab086645fc633843b18d216a42d683cf071e0ff464b8bdb2c1a1f0c43e8c9717b602ec01283cf0b5216bc25d8c6b076e028461184cf259e03dc0fb851703b21c4c62a98c9040a31c2050c7ff17b602ec01280950b5216bc0ed81e718aa31c4618929718b2315c10082552c15027604a809d0142319c01d981718bd02865f585a90b5a02841e78c97071e0ff443487d117d921a664b80df012a21a4630c03b25a921a601d990f035d02865f580951a15027604a8beb10d2027468580a10b5216b41e7838f07fa1f46a108147246d028664b80a117c2048c05f8c9717b21f445eb815d2b221f343eb8c608fa30254c89417590061f42050cc97012a05d45ec806d1a3a028402491d70135028664b950117e6037c050824f31d22f7c12c8be92fea2f6468e806d17ae198c5fa951b830648c2331c52709aa1f8a0bacc972a020e4436386430c961b3c91b961f02e205dc0ba847517ea1e5433140a1992e02545ec8d1d00da02848ebc7cd0fae3184c898bd69a3b037c0b1815d17d25fd45eb4c6181ca55dc25d8bf0986316a42d592ac813b16a42d585ad18d20f3c64b838f17b60ff401280670176021c3e187bf24ca02741278c31315e315c12a92ad18b130c663881e7097631aa0f3c3b90ffe00b46188c5b2a3a315410292cf18460b4416a8c6103ce315a434cbeb10d2347425f8c6c9a3b2fac04a84771a1704d409c8d1c90d3025423b83b517d615244348d0b026a347632585a90c7616b4216838f00b66352685cc3d025203045ed8067080e5cd2617c7870b3921a604a88690b5a16a41fe838f00b6605cc6a8c5e90d30ed4060848510d24994afc80c100da1214434926510d6497404395911a16317c5f38c2f19aa035cbfa4d0b827a04dc5ed4d098cc21b7c8eb4d019a5a601c68e4cd98cfe533a64bc5a90b5a0f3cc714337866e2af2331cabd0d8e1b3c2d5917f0a12198a640c03729d53196a14808498931f0c43e851297d72facc994c338d8e1b3c608c037007614125f5cbeb0072325c02c805b1a163204a818d010b5625f428f85cf319234225f5cbeb19b231925f5cd0b190213a461984c7325a31246088beb1a07030caee4c119a1632042748c3301e6131ca8d9929236e64b462480e501d61f643e797670a3a540c680806f18225654a0295371a0553b6683852a9a17320436386d12e8a03c4a7682ef326a64bc685859ab26b3204c9995031a0253b464b974501e250542d594311a12173c619803500ae24746088151035e3192a76d745190200e4c9794ed326764a4c98c6cf0d7e1312c97d92930f953b6a81803901e21b1c321864b0b361664c978211059e47343c7873929fa53b4237592f8d8e1b4435f82e92a1a1e1c03082130e7e148aba2cc810c961934ba280372af2064c8db993101015d166199745325e3122ba2cc810d8e1b44086818f2e8964bec978cd9826e3362c97d92f326304f466c592f98ca2fac0619568aa3705240a88c49324e3042683c5a90b56546a682c6c70d9e16742cb81930a09320632599291a0e) (ReplayFast.packedGroup 6 0x10b417680a5011630c44ba8b0307fa16aca87861b243e09dc2f8c5f106b2331a2f8c5ab22be348a176c5a90b5607dc30c4277aa220bb41208c2504ee320a176d511239e02341db925d186a1fa4a9381ab189605442f840a5811602745f583d30c7616a42d6838f0c9610b461889752a162c0c2d58bf117c22f7407d8201014a543c5eb921f005e2fb413bc3b70141029601b80a5302e2f9a052c08b17d60f4c6188be101aa484410f835917c502760458beb0d8e1b3c36885ab013a0f3c64b8277006e029417680b90192030c0318bd517c23074c92821b05ce5db4ae192f509fd0bb65f5809d192e0f3c13b80a50b5a16bc01b802300ca16a41c783fd011616ac176804f01f62cdc60b8bf12a3a0b5460e8087190e32749f587c303665c92176cbeb013a325c1e78277014a16b42d7803700460194c3e85a9071e0ff43f882ed324e643c60c8c1717aa03c41e28087098e3122176c5ad17d600dc2d483cf071e0ff43678c9701161b1c321864d0da216ac96a80d5183a018c44c81f712fe03c427f92f505da0b9c10d827e92ff16a40a3897f22ea2c0caf98033189658045f6497f8d8e1b44173951d16062af4af947f1806e2fac64b86c70d9e16ac2f892d5183a570c27f845b25ea0d2c68245f1b24e04ac60640a597d602741e786bf0b5a16bc13b8037004601942d4838f07fa325c04581a50d8e18ec2d58095017a605c3b8982703b603c426380a50be2014444c917f0916018c3f882d10e861e84667852a8fe316bc2d481db011656e43f882112aa11fc636386430c9a1b441738287256a086c3cc8bf9194232e46968c8d0fe228aa2f8cb03017a00b42f8960d0f861efc3db926501f62cdc16882d519f232740ab9598814b00dc32181f7193e297403182df01c202922f8cb0317ee2fc45ee80fb12fd09de04e85a90b5e09dc0ed808b017a16ac5f583cf2a1e487c44c861b2a22325c58185f117ee2fc45eb8bed17ba133c4bfc2050e5117c65f58c971606022c05e85a90b5a0f3c1c783fd0c8616bc033960d0f861efc3db926503ee327c52e8039049e008c031809901c202940a88c79059e30aa13bc5ab17d602741e7950f243e325c04585a90b5e17c4c9381db04ed17c60458beb192e0f3c2d5950f243e22644bf85a90be209dc86592d48be3022c06180250b562fac1e7950f243e54442d485ad071e0ff464b85af006a0354011806300ca07dc2f8497f97aa2fc45eb8bed324e133c5ec897b8292475a4bac0c901862f822f8c61b0be12266c838d0f078a344a30dc0fb01e630da2f8d2090f661fb492e81ab010e2f5c0a48bd884ef2c0ca888c19182e300c5ea8bfd18260f1407d8205018602862678728813b022c13b838b01422fac57d889927de186c04e8c191a42322c65a802d01f6009c10092090fda0d5c0d58cfb02a20b4461c409d8c86186c5f58afb113209dc045838b27de192c2d485ab1a0e25d44bd809d078e11bc5c38c2717622ea44bf85f1186630f49e38c82987b10ec1c998b9182d30ce6868d15072662e2613c38b0b56309c6868d15190a32bc07d8027040a4ec414f839314c5309e34c8c07087632b25c3c5a90b562da45b585ed16d9186e5f5864b0b5218ec2d6861b170e016cbc5838e970f186c13b98168c37186c2d58037007200ec4be8c3327d6309c4b384cf19b9186e5f58afb013a017c158427797d62bec44c808b034a18ec01a987d013a017c9658277236e01bc03b9825028a0ac430d4abd806600c464c461b957a16a42d5879d0c360c8c61e8c3f170e298c5d88ba715d62c84196967a970f31042f68b9514c22e1c58f4c4197322c8c5328b8787c20cb45c34c3f9a36101c5fb4c3d8b5216ac5228b4915922d14b5b8b4684ef09dc5aec0350b5a16bc9cb461b8b52345c644952b278d09de5f5861b006a027402f86430c9609dc23596df2ed602d213bc08b034a649c0a292cb04ee14ac3cb864d0da21e1cc67427781422fac01a809d0e2654b2050cbeb15f6226413b80a095f7018402c809c913316a42d781d88143022c1c58b3727de2fac44c8c19182e3024601820b0e2e009c0508afb181a04ac5ff40a1806600ac0508c1295f748249d887ed098e06ac0a380f132152266045838b166e4fbc0168afb16ba30f46268c51187e082c013920910fe226261ed3ef01162cdc1c58afb16ba00b4095812919de2c0c105920910fe22646724b5d805a33146648ccd188631ec1028129004e1ecc5f1925d2c212cde07d80f9198d2c0e013802517b92bee016808b17d616ac0a58a470356093c3f387ed24ca4fdc219917f14ba48240138c852b2a320a52ec1f7239a327a523c14b0f92105a1c5c0cb2a8d09de5f58035013a018436386d10b5616bc1c5941503ea09dc174438bb24e022c0d280350b5a16bc5f5802300de027403085a903b20e2c30d987d14ba064c52382df27be1b1c35f874329e22d740658c3d15f6101c5f68bf117c62f745ef80fd004e61ba57dcc8f15f5291e2d785a903b21b1c35f874301161934368832105ce6494a788b5d187a2cdc57d98db148e2cfc58189eb0202310261ec6c70d7e1d0c68f852a96bb32bc1ac8cc4966f101c5f18be906a62f8257dc5a90b562d6c5ae85fb16a1297636386cf0da213fc07895c33052637204ec5a90c7616b404e461b806a02862d4863b0b5a0f1c04ec38f304a)) (q (ReplayFast.packedGroup 6 0x14cc313876098f704a409a8f0098f3018caba821d0e7d31de07085d72aea1cfa635c13702560662634c03700c5319e014840507764cc2632c1511a5d3186b1a8fa498af38748248259201131466288e5e98ab18e43c74c51a1aa096480e4c4d812e312e19a8e4898930a3cb3b4c4382ae05a473c4c418e160d049454c3facce07348a99202987b1964b784c3785ee425a619c6e327352f563328bd4986319641988687243246b48ea4c29880e413a613c2b5281d3096285911e983b490c3bd4c178cf21a7260ac235067a519a607c5eb181319e48df4c07846a0adc8f481f30e1e597c8ab4bdf97be10ba602c5a124d1300e3cb88e29803196c3b04bff82ca05747444bfd9c0205846e34bf1880a58325f6c65b17d71b849a54be99e064f5c73f4be19eb63f242d98fb497bf0fa424a4bdd8cd25aca5ebc06701763194c394bd58b4222d440392c28e3f4c9438f480b90164ed24b1c039006e1b4c36482ee922700e401a86530c8e0a1a3fcc7f90aea15f44b147f9922615c448a4089818a09048b387f90fea21343e19739001e02225c7c3c730912e3603c865496ef09a41574a85804a00b4a9449f986660cac54248d7818258221d5c4af097a1b52176c2ed014a04d446b8c6901820eaa46bc8d73202635a46bc2ed014a04d462c80bf07572d7460042ed814a022c1b786cf0d7e0bb406283ab11ae622c62c48d7b1ae640446b43ab8756235e17680c7018a32bc05d8c15324a029463480b90d8e1b44c7d82ee875702e41ea849501160eac17680c50176301c5f58cad185210cc22d8cb309aa214420584b719610eae05c83ab11ae0f5401d98d7017255d24bac03900c5235e1ea8c2731ae06bc10d83d50c86192c3268495055e54ecc2b43ab87aa0bb406280bb014a02e46008c590756116c24a43ab97d602945f19925320a31c46338c2301160dbc36386cf0b5216ac637850909aa2e34a9e9514871721e4289433781160dbcc9842ed85da2fb401d8bd7014a2f6c024808b06de1b3c2d585ad0d7e04e40918bf317b21314a8183cb236e2fd41d580650a4e0584c1a42ed97ae02e4045836f0c9618ec17684d5099e2fd45f8833717aa03045f783d5096e10bc24b42ed81160d8c5eb82ed17de03045ea992717b203941c58bf508720584581438b81822f5419bc0a517b602e4af442ed814a2f6c045836317ae0124026833717aa02fc5f08be317ee048c5ec80e51a3a03ac3ea884531ae0bc417685b306f50cde0528bdb01160d8c5eb80b9324e2f6407295cb160610cc09c808b06de192c367863b0d7e10bcad684c4814b013405c808b018602f44ba838b2a6a2f545f1992517ee2f7c5f58bed06c6173c0528bd7324e2f640728149066e0e642399512866f2fac5f684d5099e2fd45f8845b2d750296061838b017a2f5401a954b014a0e2c0618975017a2f54c928bdf2a6a2f8c5fb8beb17da173c04585a90b5654f45ee85b3066e06440d48a0a866f2f6436386430c9a1b442d485ab17d20c840a68b211416064c0538795066e2ab21c5c8d716ba0e2a46bc5af12ea16a4a0580bd01161b1c2d586bf17c62d7460c8c030b6630946098c31183a305c602803911ae303c4fc8c8105aa2ffc3a18c091866053438b8b77141e0e4c0778b8e93f3303c60b8c13034a1b1c36785a917fa1414267815313f253ac0cc4c05817a2d7460e8c251826022c4ba8be3183216bc2d4940b180616cc60285cf320230ce60b8c190d8e16a42d586bf0e86302438b8bc6983b02f45ae8c251826022c4ba8be3183216bc2d4940b180616cc05c85ab07aa30cc6138c050b9e263c60e4c3387aa022c05e8b5d184a304c1b1897517c630642d785a92816300c2d9804d017200dc031820f180a173c025884b06f5012e0d9804b2ad930c604580bd16ba3094609836312ea2f8c60c85af0b52502c60185b3009a02e42198c31006e30cc1ea806306f6083c4218c05109e563a61ac20f00c530ce4ba9661017a2d744ba8be318321b1c35f874329d930c621980bd1826022c4ba8be3183216cc36386cf0b522ff461883d5182e14142678b80986302f44ba8be3183202f40458975009602e46138c052b1e173c42b880327d9309e01c8c1c960701240268b02984b25d405c83c9289a00ec045836f0d9e1afc60e98e109893076aba98d697d7115c5f54c0d81160dbcc8185cf18ed2fae2d585ad2c652f8e1eb8c3096072c0c0754b8786c60e5259bc04901d1200640080e896071f64429839492eb64345ae897495f716ac30a408b97d612ec0454a5d876a48224bfc3b92411079e0fb85a90b5e079a44cc0d32b191fc6b0c87b28c37034c74845f188de1662045cbeb097e022a20ac6430c9a16ac2d7821103ea13dc16780e126990bb65ee951d17c509de2678512814b00dc8db409d87821214924851281172fac2d485ab013a0f4c0458c9715f61862045c09d014a09dc5f5861b17d60f4c2d485ad071e30c46518cb1011625d41fe81a50b5e55240118065010e1f1c41b85530eb20d54aa6841519560c941a0879c84ef0294045809d17d60f4c31d85a90b5a0e3c325842d186225d41fe85af04ee00dc0118065010e1f0c43e861b05da17c230dc3d30b5216ac99142ed986200dc36885a90b56186430a82130e26501caa698170a22131cae1427797d602741e985a90b5a0e3ca85863b0c96) (q (ReplayFast.packedGroup 6 0x26c4008866926c208948f0828d2de623d447688b5018601ac4068817222e0914946922d0ef607240e381e508821ffcaf749d58df2200437d89fb123a1bcc50b82b70de21b9419193a090031bec37c89fb123a1bcc50b963f23f1026637d86f9013208ec1989189152d026637c833131de2712008c9d504762b72006c1fb00221f3404c800b001a2002a6cd5752ddd532e27494b182fa03c2a55c15301d91f2605d87c92649522634693f1074202b41a4970f050d520e24d8c04a8cf0f2422b9646a8ab0f5463b54158d720c12541ca83161e47a458a46378cfe18da5c8c2290cf20a7cbe696a2942f285c11d8b90a81f0ca4ba14b4b87c22d2c2a594caa817128427f538b8d5a603a9b2c0ef251f1c44c3d514b81da452cae648db86be4a3c46d529f87ae125a27fd3b923a6084c0f883a50e1e1a34b8e936509fe0fc49228474a2b31b8c0e697b705824a7c1ab97af1039078620b817503c109768ac822d0e92196c33e82950ec223d447688f9102e22cc45d9153107e097c12e97532c765c2497a835f06b6030421b81ff2715096e04a835b04b60bc40ef82eb03220b9aa03c28f2d854fbe3a69862a37b00d406795da924f1b8449342478cbe091a499c025004e0a7c121492da26646f48da4927804e60122dcc027124e24cc49686e3056a5ffc2dc527384520ad4012802717720cb4418882f101a208412582c50d4e57da920d7ff225d16e601380290dc616e2123c025004e091a828c0c503f649ccc8e4d958dfa0e4c340856b07c6126c9208444814303dc0504c299b2a30a482e840520a130a62058c289b2b36546c984031b1d40d681b9035087638429f5cdaf04823fda9ebc7532f9d4f4614287e4a78f62c4c0753b38d261a2c0fa52dfa5be05a40ab8e8ca76303d407452cb8cfa4b2a52ec03314b94e96061992a964b15ac59252d78e924b5a445c74911150c2e37d830a9e3b0cd478e532b8db64caa9cdc56731194e5e3329674994311ec65048d7805a235a405c22910154d5e370929ea69b00dcc0b534b81a263ea1b4c64706d147962d793b288c31a542304e478d025b8a685c6db23c9320e3498d0a970f0ecc5c343f587ea320a603c33d180d12760fc960a882f02f420b43e5893a0f92254c4a91c8d28162c48a04a64b02ecc3953238b0a5a4a97ac3352e354b2e32f94aaa56b1b74c00529d8c8e607226ec6fb09b94a2e3a59844a5131b8c94e52698dc65ff2929c74d2e45492636e9488a433197ca585211ae2a5c2a901c6f32d0147963799682a3bf00a4ad351cd8cba5c328d3d59b24ce333a633c40500121f0c0438007001e319a1b5d5730bb60daa8afd56729cd29760658a5ca223101465650d3a1a63ec47ec816f1c09434e88890d302ae3972888c15b02b2392a877cfa106aa41e286bc7ab226e0ad47d186290605420e37d964ca03b1c2c077851f0b26477a685c2b9069a08cc0f78d0b050d3efe374811923ba043ca5f8239055923c632683208d835e1490e433b93061b044c6833b007600d4236859b12360fcc237868d1a92348c7df8967127625f447888ff0f564074c078988a03b575c09591129f7f1b044c6833b007600d4236859b07e611bc3248d4912763efc4c486e112993efe35686a7281e23f44aa4e538dca469a696c6e50ee123ae7798e5b02a23f5241ec14b1ba91df60a48ef28677394c360898d123625744c1914312e600d401d8d2308da15a433c833b0d2a3524489832711d625f437c877d222212844c48d2d0f3e20f2475c70d2e390cee8a18973007224ec19d91d312f90cee19d865d0cf20f843a585a311d6240c45d822512613e3e1918c629ca71b0401d803507d211bc3468d23084e0dbc6a4898d08da15a448d8983127625f419d88eb12064a1c02b805900b612848f68d2d24a6520c2954dbf807600dc381851f2355348e31c863f08dd1b06360898c8ff3055c0b48e848d831b0448d89650ff2167c2538d2d0a561bccbf589011146348c285911f1299348e253803b006e348a696c03b006e147c38185049a471c442824d119a9a101c76f47f9923615f469187f91a5e34b23fcc57d00ae006401a8f8f1ca64bfc4ae8407012634f2360c59d131a1fe448d897312ca34441f18d2f1a5a36fc8f288ff23921b047c7c03b006e0544774cee908763bb2360c9731236006401a80371bae05246f485350242126424d89670d824f726dfc035006e055c0a98dd69a5f015c0d74d2d807600d47e38e0108763efa691c03b006a43ba690c2db0da9347e23484630ca934760ca80f09a2b54bc0d74d0f81f606aa686d5672855342eb6f870b03260bba683c4d52bb91fc601287f09a0b05240754a47817a291a67dcda71b861c5c6df48538f9e214c04d800f072933e61b183b306f533761dd8029019603e43d94ccf82b206aa663c02501761ea2662c4a10e064a2265cc71109fe1414077859c996b017c02e861c91571bdc33d83930be61744455844499670b949d282e899630f548804cad8186578a655c3bb0786435a651c67b1166219423d935699430f7433d8444993b1c0c37494d88f1b0ad40e686e30f1a23ca64cc6e30452202c94e8353113d325e1149772991f323c7d883531f1d323e1ac90829913009c9e84c8781ee03aa641c23701560202640c47b1615189e37285eb0bda1cf43808b208a6720cc91787ad11f2) (ReplayFast.packedGroup 6 0x384ac67c4cd2c094b7e96f8e4b1f62054476e58b9ab364302c58c4052bce319c3e185ff266562be0168dc6a19f423c1aa90ceb15b01dc0c58120b11b032c7bd959bafc614aaa29c0672b353d861dd94529a9705440ab8d4b1d653b4e7b08ed28d4b1a943c393f8b10303d4633587b8c0617fc2fb8bc6aa8f00d4aa35879817234e401a8062a2233c8c6cc911120a961ce83083bf209d61be1058cdcb0c706ccc88563f9b9e58fc0ab81531b89615ea84906cb09341b42668eae8cc705843315845890611fc59a5839b072030c0658d92b073359c0638f72affb37cc6b38e792ffa3dbabfad7f51be602ec6b34d399a726114c1c5807b00e37f2c22c0c7018234c2c1ccd73017637f269cc0c3019602f469c5835a04a0d5482158298a4e1532c12cf0f1c0a0574746581d9d0a05ac7e358078ff23e9a70dc15102aa386ac02d02d06aa4122c00ce5502a23bbab78c0f32de15ffe26a8850aacf00d40678062a7f32ffcab353f5a7f24fd470b57e38be65f8abfec16928415fee6f98e7902d63de2bfac0c3017a34ca352cdcf2acd1a8e1aa8f128c431a9431086a2a35f196c36c91aeafd740bc7be835520955fa61e98365171e18241d457cfaf2634aabe6c29f12612f7e5ef8496885b18f4327842ca5034aac36f9280af6f0a7c14a8a22af5f53d452257a385124b4ab8ec68f2e395e2e7a28fcb02923bbabc2c8e32ec95dce84783591f954b7611b92dd05015406a808a86aedb02fc6fe57618c3a52e403157458e6a1e82b2ac6732ca95d0e2b29714ae730634c425735819203347e4573184820232b92c49b2ce95c8e0a595cca9e70904a7940b3ae9a02ca050c02f01415c6e14f8a60ae2b1ce43d0570f9df2054472f570d82b2054477a570b82a2055c76d5709853e0a54492497f806625faa22d25d28895bce14f91ceade305443e456ef87aa5b9606d8496ac431e843cf9621247d5b8e06f95eea83f0394a0f56c98aca1e82b61c6e70b855aceb4187c2aa17542c5795693879613b429150e380524cc2804c3bb201140366e090e31e8e01a4804c36328a519461708650998718ec325842a8ca30b6c1d5464582f60b7c16d917b026a637c01b81af0246034496a83ab0eae19143288753198537c6018802d1be1401e8049007041207ec8065007a012401c0ff902ca01307f410582072011403e80781fb205d3d860ff820b1ec13b4e7b481fd1f19352e0168d4b1da63b6c76a80670416579c92e8cdcad07082cb984db5827a373269dc15302a236d444c8d3aa5b30adc96c56818712008ab3bc5fb113d1c7e36c82f70e3e55fab3ac3e12dc958fe7348f0302a237826e7cdcf02c605340af8dc69b9f2fa40a581491b9d003612a800c9a43138c6904bff97fa2ffc0a4814f1bad2ff6b1f8bff17f958fe6ee8e6102d63c2ab1dc17f27b5437686e963b1b82100c6dd563b880a101c87150dda1ba36f420590f8ac6b387c21d905aac6743cc21f84391ca1588e3cb86e52c33159409b876cac170eec63353eba7d640fa1c2c385004557e62b8962290eb1a0443a55f787121722af7c3cf092d57a601a87a700de470c9bfc36d0045136e24d84db30d522561148669112a0c0a88ec1011106454c9bf911c905708a441555c386a64b0a922c035248956b6b6f879eab4f06e40ea558d8782475aab6c6c30da61312141c64b0c8611ba03ec07700fa0a0a000c02f2c62026c00087a8a9d30f5c24a512981aa00d4c40426984d244a22dfc5bf22e952769e582b7046a0d2c385869305de09fc14380d3060e53a29c6c7492719420e15a86e12105236e19488da925b527434c892c97ff052c5ff55679bbe3bf40a88e62aaa3168415a874f0dfa5b242e8554d8d2a61e26f3c9d113ba26bc44f89fe81cf039c784814902a2379aa87d50f14b5462e2ab918b0c7e575aaa5c3c10a35551e06980629df737bc73b94251df55426a848a09171615bc5cf55438c7217a2a9dc033249954de2df94a2aa6b00dc01c82e4aa5717b45a352718d1a49c2a94d1393139549e01c821300c5544e0dd81daaa230ad461f4c9d8bd63272548c67d0cf619dc548550f8ada2952a85cae30ada2b62a84d5092f4627f2a84c5752fd15406552847b151d53d623d8a50914b30cc452912ea9e716cc53054f1964632066408b00a9d73c8c7a286991e9936060148027004a360298cc665263149c6380860930c149be938926ea91339c40a88de88c0f16cc1df8606a74f17acb9353a1838219529bcc58d2885478615a83029f7f1b54262836f0115326637f98ac980f447c9bc931a8e330ad464c45d18bda4ed2264c6f72332228c9d385d109921c621ffc67904520a7c196957d1722504c46183fe97271a3c11a833d03e64f2c60396ad00ee0a1a56ec33f1f7d2a5e1de837a94af0ad46024a19973a4b8c5a64a1783e652224fdc32d234644e498d49d58a3e14aa13bc0f7076e09da424c0fb109122de32e88b307fe22ea400c5a3072622da2c1c16317ad13fe253858309fd0c1eadc976101e1096e072815d020d0726114983f10620c1a04cc5a90dce1b52008c6fb0df2004411d80992f322e4a04cc6f90df6004411d833f01320adc37886a714ae4d8447a88ed11f2205c88b883f03924f2c54b868723c20a343bd81a504b65fea0e4c10f00231be44ea8a1910024f2c4e286870df6026435786a70e96)))) (q (q (ReplayFast.packedGroup 6 0x551c36a8c7b037e00e4095976305520c9433991f123ea46a41f88598868b0d1463dd0b3040603e4763802f216236a485180c318f50d16214812b068931ee2058d10868b0aa4192867323e24f241a286d123ea45c41aa90cd01f240546d990c50366030cab749758e6a12ecaaa8b5703961e5c39c852101b204f461a89751fe6036461a80d90ea60aa43498ec719c242ccb2a83fd005e080c07c8c7b2146344601385b3077e53ea63dc0bd1c6a09ac1724b57896e072c3cb87230e72148439a86e90ea631ec25784bb26663444aad8b569a233e140708c351efe33760958d1096af072c63d852116ae3a140708c351a7639f25abc4bb0ea61ba439a8723095e4ccc6c095550f2e148401780f51aa25b9c69d814516ae3d6c6b18f5f1eae038424a83bf08661a44154824f1a8633746f74d43998e4994a134b5796ae32c41fe82a9049e3e4c7cf85b3077e0dfc425880330c63d8a69dc7530dd21cd439184af09764cccaaa87970a4204ac6a18d3b1eb5354601c820f2a8e580cc3c8dfd1f8a3ed48b68d731a9b1edc03387c32b5d350eb738b571a7703846884b5796ae3f22688c49517be1a4432082a9064a47c41a2845b050d2d5e7e28fb522da35cc2148f670b66102c1bf8acb16a22d5c42582bf0cee1fdcb1c916699bb226474b987498f71ce429080d9186a04f47cb897581b232c424a8419011e108c34882a9114e016446bd1b7110f1d4c32a826305c9072e25b81ca8ff700cc0188e9a839711dc3cb87230e72148428f87350dd21c4c3a984af09764cccaaa87fb0396034caa38c3503ee5b9c46b84291b0225d466e88871d7a31ec6a348878776032c01780f318ce582402a8da30fda224c438888699bb11dc21490891b3a421c2038c89aa562d124bac4770852032caaa80f912ea350c07c80cb08ee3b8474c8d4d1dc63444761803107861fc40958e6a92eb03e46c0847708525b9c0659555005e25d41dd8c6719ba582402a888f0fda21c46f88887029234ec6af497588ee10a44ba8d7511320d54861497592ea04ac44c8355213125d601780f9019655a47a08f111ab60f0c20391cf168a073456448d7aa8e07dc094813d12ea3ac4079907111ae41d24bad54703ee03e44ba8ec31d96235e1dd80cb0806002446b497581f2551c0fb80cb005e25d401483bb2c121edc3f688d701f206ac0a48f3091af0eec201945c83971fec3a993332aaa11dc46b84291a7a35446a981cb19123ad26a9cfed040a42420e5c40315922d142ff81cb1fdd3546029804f0196080c10590051d2a3ff46c28e0b2b76642a69ec4770852555469e8d511d7a351c75a8c7b9d1e31ec75c4d519b02032c23b802f01e632241dd8c6700aa35fc6d18da5109a16ccb7a837e991303cc01780cb211238947f483c319125c5a69ecd8108ee10a4065955501f234f46da8d438776319c6a98d431aa216cc6dcc403168936d66e88d4d1dc63b840168db49a7b03e4065802f1b720eec63396090fda37c469bc15502a6054469b87871a7937c607c991898cb05246324db9805e032c6dc812b1be20f0c8524df181f248243f6835503563aec84c4db99be235d68708db91aea3cfa443c3bb0196100c2a681ab090a477c5a28b39168e19ec37e8887301937c601780f9019655a47a08de31ab636d6b4187c32c2135d61e195fc91af1fec3a9933302525d8c76998f32aaa235c6da8e071d1e3fa401680f31ae936d66da8dcb1d7a3ad473285b3029627fa6dac02f01e641c46bac0cb2c121fb471081aa91af03e4c7980cb1aea36d47338ec311ae052caf84d7581f2032c017897519ba582442287ed0fb235d47988e3901ca4ec26bac3bb01f2032c20181ab06fe0d5475d909e92eb032cab48f2e8ff71d4c999955508ee37c40698975186a1fec2148d751f1235a47c68f511f0631ee2038c7a9aeb55546ba8df781ea0bd477d4d759b0211dc214916d2aaa3c146fb8d751a82319c7404f059ac63d5c0638c669aeb00bc23b842922da37dc6ba87b500aa1edc401884d0f8657947c9812b1e09579663384031aca0dfc6bc85ed27d93c166b795e51e0937de06384831af235bc63dc5b316891fee069813d1efe39f407a8e7d1ea601bc23b916d18f63e7c7b18f9b1f2603940d985b308061fec421837e9be31d4c9998df11f6e37dcaadc20304163d7a999d53d042a5f640ea4df7a30255547db8f5905ea37da8c0c02f315d3ede23b916d1f1235a47c699071ea23e0c20387c30b664cca7accd8108ee34e48b680550f6e21343e199031aea46047ac8c671ac535d66ba8c671f6d3d667ac91819ade58446fd4df79b0211dc69c916d1df637dc01791809bef11dc2148f891ad23e347a88df71f05460607a91809df711dc2148e871a823a2c73b8e811bef101c2d98aca9be304a406c955b31e625d461a96e71cfa3dfc6f8847722da03d46fb80c11df6009c02a8f9f1f363e4c4268f598b66100c1bf4c35807230d277dcefb1bde10cc21d83ad1eb15c5e3f69716b2171fa4b8b59079f1235a4b088df4b2073f4c70196111af163ee18783249da707dc453497583ee25d476958f38552229c1928693041e08d41a28286b1db0344c8d58e99ace05246a24ea39d463c5c0b48e629d47058c0ae8ea2b1c74ccc3e158e1ab9a4fdc6ac58df9efa387c0a88eaeb1bb3df40a48eaeb1af372470d81530f0e) (q (ReplayFast.packedGroup 6 0xfe94883fd020a1d4c2d8837f077e3a2c6bc8fd3053e0d4cb7c803f064a458c187941f1e190dfe69b8c231a8212bc36a837f108e1f0cb9895131ced0dfe745837f06ee16cc1b083631cee3a0c663d1752c2500260048e0b198d34de014802f01ea477c99880090f660d8400787c3108a021c1bf8d791ae216ccb0991751ac516c61fe8e811f7616c4699c5fd2e3516c607a802f2de635ba1b8c7350e72072c25d800718b214841a281050b620dc262cc2090402081c6d18fee8b631ce439a85b118b20eec1df8d370fca03541ac8da51d7a34cc7164d3786b2423269ac1d5004206dcb094c5998b20d6475a4c5998b21f9406a83591b3a3894699c15116af0a7c14a8bd68b6316c46998d350fca123406a84331a6e0d646e5802d16ae12dc75c81a70b8134de1ac8d469a6b0d6475e86991d6d34ce014802f01e634cc3f2848d01aa10cc69a8cc716ae0d6425b8e289a6b03cc01787b70f9a34dc1ac8295013e34d2699c0f3005e34cc6638c6706b212dc8454d3386b2368434c8da48b6316c46998eb51dc603e434c8edf0fca123406a84331ba200b45ab4d33805e03cc62c87e5091a03542198b5706b2389262cc359210a1f2e34c90888b630d646ce43718a420d1425d8007020a072c39c873522ee1f2c1b8916d22e60efc246946708a63a2c6bc8e0308663f5c0b585c1096e3f4a1b8c7350e720d1425d80070a4204140e591770f961c8c374875318b234c46118e8b0d323a143f2805d01aa371c03384af096e1b54743840b2b5e1f0c423837f0b6216cc1b88e769a6345dc69880f51a763e1425b87e5091a3e2406a84331bea170471581690f0e3e02698c02f18ce331c69887e5091a03542198b57096e37fa698c4b71f89331e01487b70f86102cad7800f266131663e580291ad235e46a08699005e03d46b987b70fca12343e680d5086634c4ac88d57025635aa3e5cd6f1d023eec7c1802f01ea1a647da87e5091a03542198dfb00ce2d5c8b984531f723e2c04d94450f952d5e03380250f6e350c3e1828f0109041605c80c9019a02fc0628d311ade35046b987e5092a0ff4219845b08ae35dcbff8d70800f12ec1a281cb0e461ce4290851f0e6a1ba425784b71a664a446d98d6708524a441fe87970dd21d4c6a88c59000e331c1df8ead020a04ac5ab41059b2e051479081050649331e6c78ea5206604ac1928f19020b0bfc03480e5029232b4a0d8104800f1d4c62c80f91bde00a400491df0f86001c998800f198e021c0958d8a800f00bc00380871a89331e1b0800f010e364401d95f5198e0e9a6f7cea5005e38d4095903298b33dc473c8f7b18b200bc07a8d110daa544c7a74db388521d4c05c82ed2fea125436a924508ba116cc3a951305b20882699c4b709760d140e587390a421cd46d98d331acf36247b590231d3e40b48148025005e03cc1df95bb1c0e1eca699c52103960d146d984b7095e12ec39187390e6a1ba46a88d85091a1f94219805701aa353407c8cc7025634cc6f7845320660efc6cb90671c3a5c342e04d3381f234cc6a28ea91d4a372401295bb005a1eca699c0f9005e40cc01487a90f6649946c595bb1c320544ae64cc78d2210cc3cb8753028a4b5435286d51a66331c6f784531b6a61d2699cd451d523a942e08dc8998f00bc66380290f521ecc93298e11c3256ec6994cc7805e363c78c8e152b2249946634d4d9ace3dc473c8f7b1eee46046f9802501ea0efc6a64d859852388407c8d851be2356409590330052002499887c3001e021c6c54df19b0a00bc0038d451d4e3ab4c588ea49b0b3614c394d5981f230a471a802900124cc43f587c3001e35640438d929ab303e46338d5931d237c271acd8f0fe23c62710cd671ee239e48b698811ee5381e1028e069c171f0ca2d4e079b463f7a6f7cdef20a60ecc82c4def877e0ee48264db5861a0c926d9c0b9092e60e26a8cda31b050d160e587230e72148439a86e90ea612bc25d813d068a407c6a890732dca4a448388d5faa8a0a7c36a8a6120ee544c2d98fe6868b1ba439a85210e721c8c0e584af097604f41a283591abd35d6a8981db0b5e1b526afc6e90e6a148439c8723039604fc25784bb025204f41a28d5f1b4635d43a986e9194e40dc36a96e52522544a6bacd851ae9368e0fb94e5200d36161dd83c320a535d607c903301963c5481c8ea10292100c00496dc9abf360c6ba8b571fc2360c07c8753206636146af83fd2dca40da6c2c0b905da02f436a90371c2212549228457044206fcaf44d838406082c7f14d7596ae032c07c90331fc2357c20190389abf34440178ea0868b45dc7bf87531eda0d147cb80db092e0ff4948808f1abe432ca8991b70da9357e7cf8f9305463d4c1df80290b6639f41bf802f01ea4cba6a8c69920ed34ee7b586991f1931ee1ac903696af5be481e43458d325be20e5c7970e461ce429087350dd2072c5ab8975068a34ec25d84b718f635448394c7b8256356c0708c3518f5356e75b908d210a3fac6d0908b1e5200bc07983bf040a030c20587f09a77148439c80d91a7525d63a984af26650d1625b8b5703961e5c39187390a42147c39a86e9095e12ec4ba83451aa3038469dcc35055233761a582e498f7038466e43459b02555407c83451d2640046c18ffb200600bc06183bf041656ec3d9434588521d4c1a2820f2a1a) (ReplayFast.packedGroup 6 0x3d4004c40b001135be8c08fb71bee3d626b5c3250289288606498388f9760e406680c51ae5041651081050f96001c0958d378e165882698d16d1b8a34dc34c8fb51ae63a140628d309453007c09047cb800e5b249288071000e12ec3e583d529fa1c24adc95870f2a4b342468639085d1f2e03884bb2b7e067400392510c2a10a46038dcf0f9628a44f84c0785521a4c3ca8709145b0a1491385229453378c28447cb88521854614959b1bb227a2082ca2100e2001c3a98781145215943e5810507b2187c30a805d043a4d1c250982f092a12ecb6f8dfa8f9715943768323247e051431d84af0d4b0c5436a4105945215943768781144201c400387530a1612bc25d8d830d4a04aca5d923f0c761b543e58cb10fca02e406a834d01fe0c9cb6f82d9200e28b450f81051416379a516c327143e28b23e5c781095e28a437686a501fe360c03884bb0aca0c9c003850b0f965d341548a1f1be91f2e3a98781095e28a437686a5025648fc31d86d50c7e52ec6c1988f097615943c28a2100e2001c09080772dbe0b6423882a9200e1f2c6b58d3d180d1f2e6e287cb1a6e1a646ce46a5897628a42b2878100e2001c0a287651ade1a94bb1974d1bf603546a64dfbaeca37d62148c2915922c04bd0852a9a6f45dcc1c8e211ed51a96003807114521bb42b284af097605143b28d6f1b06623c193850b1a6e353406a96df13e22ffc50f86a49b075b9c16c91609a6f01c425d8a290aca10a40038a211ade623c6e789f10a1234dc6c18de38d3237666ec8149029e3bd26ecce7302aa3d226c1d6cd1b0636126e7cdc514165b5434c8f071f8e372e0b08e849b8b45b47bd8fbb1af23a2cb9a8d309b431a642844d4d87aa2f7a603ce3b1d8d1f2e3e58a0b1f9128b66a68f6a9453001c3d045f1949a17c2510c6ef000e12ec4c2c9850b95287e14f8295143e28a45168a210dea301a507ce031b8a3a2a505cda1141e17cc5054dc787964bba6e2c1691f5d36ce2d486ef2aaa13849a34caba8624d1c27285e8978f0ed465546018bfa18042fa8bc69aa7054c75b4d359aa6080c10590048b87170c2e48d351a45367e4f48d9f13f9368eaa085952a652fa6b1f8be89b4317ecc504d9f8a96281a6ced81d1bf930f629589e913ba27044f98c3d13fd293634b8c812a020a3ca7a8a4d2fbe28d26cbc6413175364630a955b30f63e326b1c0f301f23ada659c70b19651f2e640950113fe14ac4f48c3d13e5120624089e88be33d54a8040718252001c03887a10f0e12ec2f8952d242e547c17e85232616164c2c79433283204f4a5d87cb2c7e355c45390368f972fa46b145f1800e1e843e585f1000e01c43d0878709765d8cb1f813d29765bbc3d08565247e18fc25785450f0e52ec0398c630dda1dfc3a98d910a3a163c272841d1ad5364629185990796348a2f8c0070f4217c43e5c7cb0f4d17c600380710f421e1cbb18be9027a52ecb7787a10aca48fc31f84af0a8a1e0c6c8851d079617c26c8c7a10aca318ca5d85230b1e358a038c00700e254b46c887a081275b7c38580930165364638587530dda148c250813d247e588431d82d29b1f52ec3d04d6fadbe0aa26a2c15f1e0127c629589fd13a235bc453c29f135d01c603880070f421f2e376813d26d901c63d380708167033c03780b3283114266a28149029e3bb21d4c7cb2045024e4c8954080e312ec00383a900be01841ec83d5079611b43d0930b114e024c03897631b1e04f42848d5713e1363e3d0930b17fa355c09e8f969aff1a2cbb54c7b9bc6054473549f582b237124f8cc7b20e5273e4d489f113ea273c14f8d6f85ee47124d0c2951341359e0df802293db269c4f689ef139a197c38f43a98252001c3d085650dda5b941d484bb2ec6359c6bb85231ade131c250982f027a318c2848d5718f6389c79496051d6d35de30e861504325d5a6b7cbfd1ace5d8c00387a10aca5b94257813d0a46318c30a982f1ac5359e0038d67027a148c38496209acf359c00387a109764c2cbb186ed2dca0ea43a987850f0212bc09e923f0c7e14242388d6b9aae357e63d90851abe40926b3c0070f4212ecbb18bfd1ace18e409e923e9acf5b943d0930b027a48fc31f84711ac73e5c6abc9ff2fa214ac92489ae87530ea40394d47986a0b923fccdd30ff23b52039c8a705525b5c107869300e60a1a1d4c007075135167a181551cd91fee01787fa87531e043c280d90fca229cb6b983b043a083c00f96e70752561c2914d4181924fd2284c50927f12fa65f48dcf1bba05a47304d37819a6232699c0592c9d331eabd82a8807f00fc9fa4c5b8a56566c4e882f71f19308e731814f1d5516c60a4815302aa3ce21a2d5b90e1249441a2450986b238aa1b8cdd30d3237621a2d17f0a11072e6319744820b635c70d81591d55023663187a0807f0334bb640078dd21cd428f85210e721c8c3cb81cb068a12ec003810518b20dc41fe8563007e0d642d88c23077e369475e829f06ae0234840925d0f0e1fa48498c2b82aa4e92611d29107fa1d4c6118c5b1d7a30ac1bf8e8f095e544c36a4c5b805e03ccb794c238052351c6d2802f01e6344499891df1afe0d846638d9e8b634a441fe90891b3a3ad469980f3005e1fc4793812b20e100fe94883fd020a1d4c01f8f8318b635a47c684af0daa0dfca898f5086ff0efc2d998e32e61))) (q (ReplayFast.packedGroup 6 0x1cd410c861f0dde51bc25080b481470224003875324a212f425784bb04a2028c07842518a3e13bc3d082bb1ae9028e044925104a212ecacb870b2452028a049d4c5012660d2128c7350631028e986951305cd024e1ac835720f5022600380a30976024c04483d9097a51bc276898508390226049800701465a4c25d87810f0a1e843e58088847f08fc1288bd694435ad48354089a8de147425b84bd0ea60b7cb6f8d21055218ec325808b247e4e6c09e946d17de326c68b8caf190a346c20580888f9711dca3784b7097a1d4cb6f94751a420aa431d923f027a37ea049c4bb0146001c049851d09de56e43ca86390c8e1f2c3ca8693091a12dc3d09621027a0c8c6038dfa8127001c0519693096e12bc25e84bb006e1d4c29180f129fa1c2cb6f91070c92191c32191db06da1b54b27810d033e024ca018dfa8c375d94c1a8f728973196c32f98468753196ca618fa486eb410c7b9814d1e35071e1b7808b09721d4c3c08d2128dd028e00380370ea6142c39a851f0a421c8c3cb84bb2aaa0dd492898752b0618e432386750c861a4c1d680f1028e2b743e596d9095e12dc1d5836d0a7e0b74b27810d033e01bc0518d8100c6088414480170d42231489b87ab0c363e940e383a88c375b6430d87612556568a00bd7d11902540446d8017065200cc01890128f97158c2178427012212520e3d581038d186e56b8afd15ce365457043a995262a6c55c8d95153d005e6409501308a5b6400b98cc86eb147ca378006838f2c8458c8b111b2a2c7200bcc812a02594c07c96832db9001e0038017038e085c17e41c7802e071cacb82e486330f6490342bba6160f646bb41c78976005c00384bd095e06fe3c087531aea02d63c087530b521b540dd87a100e319b4b4d4017800e02d400b807107aa148c2c7952f092901c600b9743037e01c40038017016a1e0c3bf8753097610a418c81c7028a371c1ba975b242e1e0c3bf87872a5a54bcb8a852309ee48fc2c782ef0c823a4415b827f0576566c69b42bb8b1e3544acd8c812a025c2c62541c7800e02d400b8dc70ea61dfc3c1807109760c641ba975b085206fc90b87872a5a54bcb8a852309ee1d942c9858f05de1b4409581c72aca2e3405841c78752071c69b41bf896e001c00b80b500e212ec0df8145097a12bc15d4319aaaa36cc1658caa857710a490b8dc70f0e54b4a97951f05fa5c5429184f726165d6c95380590b0a163c9ee8c3d2e7253620dfc429242e371c3c187870ea654b4a97951f05fa5c5429184f726165d6c95380590eca164c2c78c3d25ba02c4a6c408d94421f2a00bc0b5000e005c0468d8f1ab1023600b80b50f061dfc3c38071000e1d4c25e84af097612dc0a28dc70632023446b861b0f4248fc31d863f0c821b541b68bc7006a063403b8023057606fc082827f050a4ca25e3d75b18b21dfc3a98d3d1abd186e6e388d7145a163c30d8d388c0318045e390e90766436a69cc77f0f0e1d4c3d0923f0c761b5415b8d391a9741cc1aa909a9a73163cbad84291aa2566c6408d4b065639221a2c15302a2390a18cc071016a1dfc25e84af097612dc00b81451a72001c6e384290f0e3ecc6ad808d11ae5d6c6c8834514ce163c291805b1ade01dcb9c846306324dfa046c017096e001c0464d5b9f6a3f146b98f851d0a36747c282031eb534e63a980b91a72356cc4a8e909ab702e41768d390daa00d40c680772aba5ce415d956526fd35669e8858f091934c66988fb31f7a3ed47e28d731f0a3a141b1840b040e03d49984d518b26131c4f4847b2c5534c6019802f1dc92f862cc95652bad0ea6bb18be91415005e05a878700e2001c3d086ed0aca1d9425d85cb002e235c1d483d517be53f409580d50b2613945f4975b14162f84688d80518b70d5c1ac908097c32fa462d48d787b2371c20e43a980e2005c05a80070f421d9425d8565085234c451086ed0b9604ac6e3975b18b20ea46ad83591b090ea63d0975b18b2319c5108565178e34441ac83a8802f02d400387a10eca1bb403887830976172c2b2812b145a14742c78a1f0a2a235c00b4a1fa866561246bc4290b96235c6ad8dc72eb61e1c17282a72ec62fa450583552199235e2e58787038e12b615382e4838f5d8c5f48d56802f12ec2b284291b8e5d6c15486ed0b9636448b6812b002e35bc1a28035054e118c1fa88d6802f10a46c08fc51ae63d6c7428fb517c23c1c7de840b005e298403480e506c633e456581c7002d0d16c22959b1f7635e474598811f1904162c98585024102d60038105068a12b492894312aaa02d450f4d37a19a0d5c8304c3d891a1f2c61e8f731f8a3f246b98f5b1f6a0dfe205837e987b566ca808faf1ef6094c7b44a1f800e34da05ac00700e20d14a96952f2e861c2cb6f910709ee560c31c864705de5e5c05a842f056e04ac5f48c3c895b001c03881050ea6142c193952d2a5e485ca8f84f72dbe0d04b739743095a05146a680ff143e329a256c007020a01c41a283412dbe12b26a6c4bd095e0b4a256d2172a5e5c543b28d4d1bf50d163a9836f095a0f4425c808b05a60d142914c598c2a3162688cc67144235646e74c5998b261ec6a8902c98cf37146b143a987520eec6338da50d3230a46f88def1a22319c6be4dcfa046319c6c44d5198b235426e2c0f301f23a7c34c8ebc9ab328846f88d589b3b) (q (ReplayFast.packedGroup 6 0xb2416c8431256d273637f8007091a5b2c3c884af0dd21f9402b8753302e32ba4d3c9ef139a276cb3489b88efb1df425d8c2901e2001c09b813d2f16418c14f90dd134d1df625d8c2901e21bfc2b480071ae65b2c3c88327026e04f486e877d1afa4cb41918d7f95922d14522967b16011df63be89e89afb001c25d86ff1ae65b2c09e90dd026e12bc3748c2901e2367c5648d37006a35f42d48d01236e568c2f58a4507ea4d445434d7dad961e443a98cae9ae712bc3748c2901e2001c2cc8ab9026e34dc01a85609adf43e48348699220535ae31c9776985330a437f800727ce1234b21976520c534c60468c4b1ee635cc39d80251a6130a61a684bb096e04f400393e7246a072c37f96432a02123414a8c29166a2ce45a3839320b531ee9578c7b029605246e84d37b04a34dc6f681511ce9357ea5e906e9ab716ac2d497551a013566c128359317d352ea808c812fa20c6414a82c12f5d34f687c92c12a0134e610c934e9a6f052c0a48dda995f36d436a4cab9c3e366475795fb1e45326e0698c788efb1df47e84a9baee6418a41ed8dd1e451df63be8f4681cf2a6c073883d1e1132160af8e4298af4efc1924c4ba2ca3df24cfc15302ae373203fc99f00fe11c261ec0770b860fea611ce8702d237fa30dc61b1e76052476d4c079f4e3a140af8f06978f0fa48f6400d81ea00325c6c1172ef92dee1f7808096a344fc8f6959706d12c760178ee6963340ec7b681551d412c4631d864b084d2bf631d864b085d0e168e1838501112b9e16e828695c33a2c7eb81611e192b5ea0c8be8957327a423d89f2953f099c1574a9b81ce39ba549cdd91b421f2a4c2d73b24220d5c83f4975836e4eca3e5cc2302aa052478f478580c2148a322c21d2a8d186e0a681531ce5170ea8182828b03352c7cb431996d211ec5a242bb940227fc4fb89f3265614aa128d76b01e1074e2fd85f316a1072e1e583ac838f08a4a9841b98372076a0dfd30b03a65a0200bc67916f5001e00380170e7254b468a85230e160d342c98318802f071c28f96c9038e147428f84a10c8a005c00384bd0976072c3c38785037e06bc3d080df01a2318ca5d923f0c7e11c40d7805d0c3e037c9188135097612f415d834b06fe566ca8082952079072e0e3851f0c8a09440e5861a84a3001c12880170c8a071c28f85c3035e48c43d0805d01a2160230dc8d72dc1170e30d975a863b56dc09041c7896e001c00b87cb035e035c06880df0172017491896230e46148437481c70c8a094425d831d0866170c09181dd06fe25d434c8ecf1c7a3cccc8b907692eb3c546c58e11207257ec750431d835e037c06b80d100ae01749188753095e048cc6a86d5269e0c722f8c69305010c762148773279a15842cc96df06fe17c418e47cb800e005c9c0478186824f4a0e4c1010391186e2729250802f001c00b8593038e186c9a094b92dce07b4b28461b800e005c2c981c70b2a1e1c0bb82510f021484b1187cb12ea06b424a82e52a6a4764acb965131ca261409c84bb0c35261609c84bb026a10a41104975800e094400b87870f0214840d68d468f970c94a9a8adc8f03001c00b85930f0e060412887a10a4628b403081370b0348fc2ef8cb2802f264400b42bb895e360a00bcd7f000e0aec29087810e46147c39a82510f9604d400b431da07240ec78a85811c21005e1d681ad092a5d340a381a5063a05fc1a384b7097610a400b431d8f2a192418e81ad092a12dc3ca943f2e9a0b94acb84bb04420dfa3e5c0070576588c09393bd06491e0615d87232e9a0aa215dc7a10576191609b80068c3704d41bfcda921663fcc85190b1206e03141bf425184a255c4128861b0a3e03c230dc00704a206bc14284ef0c8a0c6609b962084a3001c0be817b24a205e40b880370ea6094428f85210e4661d4ac186490c8e190c1d684af097604d41d5836d0102593a15dd229247d0946003817d02f61e8460381710aca5a4c0bc81ad028e069438596df220e03bc9de89912c42148ca7e813b07a24a7400bc0172eca413c82e90571c2e417c1288d92802f5f44a7895012eca236a003c007002e1ce415d84e9060f54b429142bb802e001c3a982cd0e160b4488386430755094622185c0814754b407785228113008c156836c802f001c0449571000e02242748017016a1ba40e395b30efe12ec3c39597014607543cb89750326165413e943303b64c34948864123760c941288d4b298909461928221a9e2540414a9390802f001c04484e9002e071e39a9346802f001c04495b30efe1e0c27484bb0f0e00dc3a99555096e63140788307038e14843cb8add057608841d582dd2dce0eb4128801684434d34aa24017828e1e1c1108063002e02446b5401784fa1234071813d002e5d9481b42bb89d203c418398c52b6600dc3a982bb006e0b7461a98e707550aee92d86d10576018c06c8d6a857750cc15d8d9731f90aee02e96551ad5094601480271fd23fe41aa8f56838f022400384e901e21dfc3c38307318a12dc3c184bb2aaa00dc3a98dc70a460a143d094fd2eb6018415881c705ba0eac31d934d247d071e92d86d10572071c6cb867123e5071e13e861b04fa566ca80976518ad005ebb28016816b148c030959703aa51bc051c1bb0e160b9a044c089000e1d4c05181c7016a565cb7384bd095e0944a3740b587b2) (ReplayFast.packedGroup 6 0xaae095938281c702649e880732b66001c071858d0a464d1c9a08123055616a46d242ab80e60264071858d0246148c9a09347097a12ec9e895b3000e0aac2e48da4855702640718523095e01cc29e92bb18521d4c38584af097a1b540dd8c1e81c71c2c07142718ea61e2c6d940e3897602640398007050a1e1429193470b324d040c796430f1e18e498682ab2eca566c837409980e604a437f8073000e1d4c25e84af0132649c36a80e30d2216243c783152e71038e0398099031a001c6ce4099895e12f43a9800700e61bfc526837f134202640c7878b0ce6038c2c48db331521f942e140e38ea6001c03986ff149a026433989a10f16063c1bf873b0a4212bc25e812d2b6612342cc86c10a7a16aca5c860f22c20fec32a80630d4a048c13881c101c6221c11e4a4d825a04ac6bf46c1897601cc4d0818f0b3214f425781cb06da0dfc04c85210c3201643c584bd0dfe04b43a9867330fa307c9d086d48d4b1b04352409986fe1d4c37f84af013201cc4d08315000e16a409586090f16063c29095b30246352c8808a4d0b1242d46c1cab91a9f632c7d04d4b80e6048c1bf800702562e3639d92d293430dfc29084af097a12ec37f8073000e1d4c91a878f0c72190c34886930daa04ac30992ad091a2e346c146138c264d3c2e5437f800e511c03980070dfe12f439f8753097612bc6a794d306fe1e2c0c7812d025635fc3398d4b0b1226846d9c6d5062a62226a5c0070dfe12f439f8753091a34046a6437f800e01cc09686ff097a1cfc0958753097612bc6a782f10f1e190c34886930daa50245c682a9091a352c1bf4da9ab4e19526d2cd932b365c3c55c90fc9b4738b40a88ebc9b435c3c7ed4d9d91c64c5a6cbd30d1415364eacd8fda9a83312cb8798df0d32235a63dc0bd018634fa4d3d25d2b5d268665398ff2e3512e625c90dd134e268446b4c7995922d1444f8b00949b16645149889312e348a4e6d235318e31ea4d0ca4d31bd235ec008fca8be30f6430e82192c1d122e1f693868637350483740738be253f400380730636158c2458091035e03c42f88a2d241e16645e388d71ab6268419397f2934301cc2b185f1241e0c6c2cc8bc7139a0c6c24585f1145a001c8e8813d134117c618d8073241e001c37f87910a421ba42458091011e16641f486910ea606bc2f8845b084604f425780f11b2631e461094490daa070418988e30479364ec8097bb186a221c1544c79914e40fa2f8c48b000e17c44718da28be301cc907831b0b32158c37f86e90916024400381af0f2214841f486910ea6170c23780f1007631e469b813d097612bc6cb86d513420b642f849a1934240fa245c0730ac6122c6c8d4fd1b1f12ec214448b80e6158c907831b0b32001c97587530dfe1ba43c884bb095e10a457e86d5091606bc6da814498436424610431b80e6158c18d94ff000e363a642d46325390c6e2ca8073000e14842b1831b190a12546c7c4bb2d8e5dda6c5c0f301f23afa6becef91d5e1a647774d41a016173c82d4c85812206b40a2431b8ac614842ca831b092a2f8625d877d827a10a218dc563012212ecbbb80bf8c72610201fcd41007d003605f800c860f0c1c7368de502d23cda183c307190a374a183c16302ba3b52164d77f0a5501ce25b8072816b0b4c39f407385920c6c05a80f100e6148c9a09347050a12ec9e8800723ce0c1c2c495d717c218fc986877d2f16319a3becab92b364b6a183c007145a08866b78d5b1b3d02d62ca807305920c6c2919341268e12ec0a293d1000e02d41a79403044102d61838007317255543d380b503310c6e039852326821e141428007060e06bc0be818318f501ce039831b01e2162400382c90efa0514a0c848d1a6e2ae485a477d863601cc37484a3035e015c2b0431b800e0b2485e80730a421ba4164800723ce0c6c0a286ff000e1df44718d848efb03c4b728d9f1a6e356c8de92d286370b2400380730b3210cc37f877d2a360c6a655c95d1312152c4b9431b800e479c6cf95d5035e037c06b80f1097635f447190dd2f6e32aa039c5210dd21bfc164800727ce590c0398183028a0c6c6c2c0d92322016463c431b891a001c110d0b52a020a5481f40738dfe001c9f382c906361234b218d85028a368c0399765044240da6c2c5210dd206b46c28c7900b20aba6c2c48d1b07088485a4d7f8dca1db26bece551e8a05747774d7384d648ea6a7cd4f013135ae06c8c789ab7312ca7581492f1620f434c8ef89a9f555410b934e85930b24003944698cb31947878e8d02be3ec2688cd9f21f240348784c67941643f262cccaf21ba32b262bc7530e1635343c742c9800e0b249e8934729d612dc62b84bd0ed2371c8c58d4f0b32348c3d38caf01e24cb4291934107621e146ad84af050a12ec3a981af05fa312c0468c672b36316468887890daa0b643fd90dd0fe134466888c4a9a9f315c25b84bd000e35ac3b44cb3a1ba5802657cd991b861a646de4c7b91c632ca62bc00718ad31966328f3d02a639d2632c14d267530a602d852293df032cb0484031126154a4edc463232d273629589ff135e2744b3b89dc8efb1e3c3c886472bad0b260038141288e0b22218cc7b01ce60946bf8403081631946a742c998521bfc00387530efa0f54b2487e5091a017437484af2d961a442298791139a61c4996863b0daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x582a6e9c0cb234d374633c93c69b9f1b4c8ab49058466241254fc20f153d2ffe07f8bfe9b9b1d34ba44dc98cc24a026e3c0fb2a95371607994aa9b83197ca0343ff8cba0ffa682c0f31a0936f60fc93ec9a230614c42427380f209ca2e1c5c31a211e0638587809b671ceca8f49758dde57da1c3c3eb070d083610689749b4b19f4b754d958dd64e126c8c0f730c91fc606187f090d300ec43447638dc21d8a6c0cb7308f62d3a6a9cd5320f531d68258f2302ce41b2629cc7518a6053c6954d4b9c2637240af8dde98875eac6218dc902a637ca300c3390c0131660aa81591ba90c567ea8ef326860c525abc59d2f9d27e669184e508e126a619789f88c0354a418240bf8a3e02fc09e813702560bf4051951f2a5e07dc10b82110476128462b84bb097a3604aaa89a9011a312c68094eb0852316492e8b5705a6067427294590ff6180486e87b303a603cc77c4b578ea20c924d4cd4b064913860878324862b37048348b571cb502fe09e8137097613840958c770a3e12f40a380bf062a03bc4d443158b264d8c6c18639062926a609584e11b2212ec63b8d952f9243740a38da51faa37047a389a92c01369605f85eb21ba2754c7894971699367614f8a44817f43746b794eb189602fc62c84e90f8e2e3441b98289b2b04dc09584e11b2231dc25e84bb064643743b486391b064cb46ca85eb0ce536560a380ef017d2c760198b1c9b23363c270c12b07aa138492387e5091a03542c88d6781de066a270c4bb1b16147c3d083fd098e13846988457086602b4bb2905510a2416a270c0ef0256362c25e84bb15fa147c3d081371ace33440cd8db509c118f631e864f085d362e28f8c5725d536161a183249b07164c8ff4d67833213a40cf4d4d8d7a5e326a5c3d5092e19c45ef4d41831e34ca69dc1871a67323cbf54d3181aa5aea688c64b0c8611c2642c59108d931de28f8c57800e1e7a61ec7572745096e036825a982f508472f4b8da1f650d48364b558b36167c1f995d695c3543c535427384e645ba53fc331065a29fa15dcb8127fe2eba0e9c1d3057528b68d291ad182d289655588db1651282e31c864104fd27c67eb8f790d323f1a4e7cefd1e1a1a6478349b19a763e124d5c295053e28924d4c0f901e63ae24d0d4bb0f4d235e08781170b351e4e8e395d68ce72c045228b4f168a2b24196889e8c932c6c2a58b268be300ecacf83a11acd1426a3986a08133196432f8a6080e701cc003943d01310aae1558f0f1d1a05847ec44b99416440c6e190e50b82397a248c0d526510aae1558149029e3bda1bfc13d25a50aeea9c8b54850b08548659602816751440784099816628b4059809929fa0aea04cc4bd000e12dc142813d0eda01cc09495bf06fe026407880b3268e124411042bb8166001c03993630be20dfc1428099283203c46a082ba89230f54a77437f95c20a1625b80b31b22026407884b7097a02cc003807326c612e49a38285311e4cb4ac48769025618e431d8c5706fe02d44d0850886ff356c4f84285800e01cc9b180b3096e12e404c80f10396142c142847707aa02d4248952f137a56fc1bf81448a13282c3e5437fa6c60c94902837f0c92273ca27906c850b001c0399363016612dc25c9347013203c425d81cb050a148c1d88509260e35045c64509ab7e356c68844b9813202cc9c0431587b25aa430a40bf989632bca758d8b196502d61ea9646816701cc00380b3016a4c1437f84bd136102d625b800700e60264059923101e24d8c0e5930528064c0c3c984bb017e4c9c5c6837f0256360c46b40b380e6001c05a809901e24d8c0e586ff026a02cc290944b171a04a469b40b5896e14240038073013203c405a93030c721d4c32186ff27324c143399871064e12ec25e84af017e1b5418a84b88c9326a414789aa8a1301cc00393030c8e150c05a863930e202640788643260a4e6437f936303961d4c25d84bd095e02fc36a848d044217ac0a2830d0c92142461e80ae8a1314246984c3da9e25f44a8086973199192624686139b3e2ae487c40b5824601cc00393030c8e4c149cc963b0c92020431c87530dfe190c9b181cb097612f425785210daa0db405a86131a66186205ac4af097a01cc00393030c864e6437f8753016926f609592d293770f6493f49b18a4236124d6c15902aa376a4d5c9bd137526a64d589b1135236544d642bb800e01cc9b185f10a164a4415d4b8d949a27ca570c09901ae06ba526d6332d3a43ca4e2c12f25a526fe0618086937b26fc4e28d951379268629e8e2b06b2221e7468fd902d638123c9cd730f2648ea3e5d09725c241ba3c2cdd915c11b0606280c720c51a9632d9637301d19ce0c593168a7b5fec70d96d11d5512e624684b886ff2ff45ff82ab9cea05547a54271a5324f92071c05d28663212057c7cb2da90266039800728a101ce0398129013201cc0968d910ea6001c03986ff013204b425d84bd095e14842148afd017e1b54091812b0f1e0c540c780af0b12048400c8d4d18ee4b4a057c099097601cc0968007025610a40918521264e2e34039812d013212ec37f8007017e1e3c3a984bd15fa353439f409981324f440398007097a12bc07185950b120a146e3827100ee5ce415580ae84e316242ca86910ea6170c691846f187a194c090812b222a1e2413840e3813201cc07182851d21) (ReplayFast.packedGroup 6 0x9b601a823909760222133c0170346139413180bf025e04ac1548d4912260c9411c83f08347005c13195b90f3a02fc0d19231025e1474133803501a6551c61a821504da01dc2ec8265064a0c440e189ed073e008a136c0bf246256e43ce826708ba0aa405f42678a3e10cc05f84c708da434c27683a513760b240958c1684c702fc0d19231002e10cc263826709d2139c272858f0f3a0aa413582630a3e26ecc7d8d370592305a133c0bf034648c400b8433025e131c28f87a105521a54135826708da11c48e984ed09d618fc32789bb064a63ec18a830d182e046c6cb41a3802e02fc62580170b2204bc64284ed04da187c09381a284db0a1405f40178a3e1e8405f801709ce09b425480351ae64884984826f0f1e00742ce84b98ab21e4a254c0bf025e005c13684e90a3e1284263812b2462485c3d08d3709522ae47e58e551e8a3bbc6b1806d0fc614940a0861289534ddc2b1859d31e6363a136c4e90a3e02fc90b851d04da034c0cb8d4684db13842748137017e0a140cc40178a3e1e8405f8017095209b497e82a889534c2491d845d864a0adc470426d817e005c918851f242e1e84097826d05ce2754c7d90d31572038c84742e7817e147c90b812f028256fc4ea979321f61c7c84a426d817e005c918851f242e1e84250812f26022d5c4ea9793212a038c869826d0551038e17b89d0802f147c3ba812f002e138409b80e2850b361415440e3ace6147c3d0851d017e359c3229547042a038c4ea828500de5b5a142c4bb21ba555459a8b4f169a2cf4b6c867b2bf1038e05f87110a3a551c10a80d3186a191428f9217096a555405f80e3229a0aa2071c4ed0322179c6c990cf2fa2566c61b852a802f13842b19673017e04dc28f87a10a3a0a244ea8d6701a61914aa38c352522005c386982b0bc654cc0714017802e5f8c8818f4d235e44142938b9c84df09bc91d426da5fa0c9c135831509de13b46908a4d0dae2dcc6e88b7084c709b413385e8825f02fc1ea932722020fa4097867104c656e437692ed0a3e1e7a131c7510552098c1368654825f30f491b80bf07aa4c9c09795b90f3a0b9c219910101c211dc142822125be11742a4851f186a474c25c445d85122ffc5034285817e0f549939101187a48dc09795b90f3a0b9c1f480e118a600d422b845d1a9a2ddc62c89bb252212a4ac38c35050a1b14365963d0c820aa40e180ab00453166381945496ef1c348e994e316ed314eadc879d07d210cc05f92df18a6147c2b184b993764a4425c4c53874a1a3423a4c3d817e0f54993812f05ce164461e8c4b815a0aa261ed7a70345305e77c8fdb1bce3d32097c12f000e1e7254fcecd18b23bc40a88e58825f02fc1ea93272202038454f91d305ce10cc09792370a3e158c4dd92913242368425cc13d097612e23e5c65b2c6e3002097c137017e0f54993859101c22a7c8e9843322020ff428f89bb252264840a3819b025e566c3e542e7817e0f54880932707d213a427682e70ea219c41548cc722a90b9e05f83d5264e305c0708c35006e55d427684e909de138c88083e9055245541738325056e30f447042e78d860b9a60bc4ed09d202fc1ea9101264e0fa4154826b22a92ffe32d876111ea22cc350867914112ff60b28df897c32f845fe815f02c6376a5fecded02d239d25f0ce4b1dba057479e4b8d9d46352a54dc0d50fc927d61b183b3073127b61f896f6935b2ffc5fe948902aa27d205fc4b7017d221eae68e1e8f97305c6e146978fce1fa43e9925d285a03aa328c0e51a09187e93e846c817f02fc63b851f085b53b4c044315910e26b4c3f422188b634c205fc13d085a147c11084e9062a5a4c27784e318ee02fc34b8651024e27b454d851d18ee02fc5c6861f0c2a01748858de3260e34f43e58d9e971b5aac19249ed8ea24cb4376913129ce550c30a46518a3e088427483150d2e10b428e969309de138c63b80bf0a821944aea81af08da017465a93b726c64cb488596ab06a234f4bb28c751b3d19466d985eb2d26142c25d84bd171a43744f68c530ca2323c63a4b8d8ea244c46bb94e72a851a5e09586969537045c192469798ee0c5411084e9171a35bc28f969309c602fc2a094eb0a4e1a5caea846d149a2d9234bd4eb0a4e372c4fe442d84420c5463b813d25d613bc214842d02360adc19243158a3e088463b84e92d260c5434b47cb864a0c3c869469789c612f46f74315a5d61bb42468ddf0fc9088609b87cb062a147c54d8221027a17ac63b80bf02561a5a38fc2f72fa11a5e28584bb21ba27b4bc5883d0d2e14ac5a6871f1591088609e83150f962a6c63b8d7d017e131c657812b0442149462580f329d6356c03487e295371f2c18a851f18ee02fc9968be107b2187c30a8db31bc6084c38691310c7217a4272812b0556355c54d4be198ee04f40958c4b1afa03cc65794eb1ab612ec65947cb97c20c5628f8c77017e0f5491b8d8b091a5b943f2914300ba521406a82fd062a33443e58de5196a4cb4377870d1b3e1b546da92de8f970c548a193b90f9637c46cf98df025635626f8d32d2b35362e25e84a11b1637be9ee83249b43566c6d04de3a76e378c30a4de7a80a397a6f2c615276e50cc6f1c21323a5377e3b480d521ed372e62594eb1ab6053c2748b8c93e3593c17449cf939e27c434c8dca999f02f46674dd9818e)) (q (ReplayFast.packedGroup 6 0x19e414f8673110a2e0456c889d839a40ec95f8ff4910b126cc1b92a3100e23fc8e485350c6a0f845a292c3159119ce14f8679172a27f45718b7f12de25c419986fb145a30747ce90b90bfa17fc17a81a9249918ce5c28b991692280c37d849b07c22214b4b429b94b6295452289af09361bec1f0969711fe472415b93c28487318c88994bb0c72190414d81450106090c5948bbd175e2bcc535829f2cf645640e68a25064e5ae47a942438c6619cc58d8b13163e2c8c5618679053e073495197bd048519ce1968b91170a2bb4a3f86fb177e1de2319ca3d14b6295451b8a61065a126c37d82b50dc618ca14dc0ff05362ca45de8baf15e629ac11482b5057762ac9cb429b85360aec58d8b13160224bc591849b07c2124e33c84930a690aee339832d057651fcb3d950a85370a6c51e41bda41a06f41884673865a0a6c460922f120e1de4c4e86fb17090a6e5328a55146e19e437d89fa837b318c3ac875122265624a5d86ed0c7e128c29f854526a62e3c2928111025203c42cf8673037a3e6c73e8f950a9e09dc43e8890837b070c2cf85690f3e1c4c5c780fb037a153c58e8dad1d9642ac06183b7099e498c3948b8b170a2b6452a815305360bcc33c8c1c837b03ec448888f10fa1fa428d8dc7009a06f41db81ab02a242a422d8e328ce73e643cf90b71b563b242a780c301e6223c3f481ab02a6054484e8e37113a116c2f590af080e19ca5d2c6e5297d2dde88986412319295e3a78a5696af2ee453049f9822215124ddd437253d262e19689e08edf1dbc696879e86230c44906831113161e7408897cb028a020c4dd8fa1103242ec07d8147091a42d41e080cb24c6293424690b529e2420cbe849bb964e2f0c5dd8b9114d1262e188879d16ae26ec4c58a0893771e745ab89bb13ba280c4d7865b0cf250324ddc79d16ae262e4c584a313f24c042b489ba96af2e245938bc314d2281c19686fb0af608a44c5877922725dc24c5c98b1f4127e646b80ff13f215a4989848d0aee42d4526cd81177927e64dd89dd2faa28224ddc9bb16522ef4579832b17d927b6370934493770cccbea8b23158626de3708dd0931705240788ed0930b1ba49a948e18cd2503244ad1370f562252303c2050c0d235e2518b550a81206ea15881a913b0b4c40d47158dd24df2188c3110e2a47aca8447158f3a1c5485f482da6f61d723f1c6df299d1d061f1888530591c562cd88d723b111ae07f9367297d118e3d6853486230c443ce90bc86231e7423590bb1f4203ec1888b1316522c9c5618b1b125e1b8485f859b0b2e118c1988dd11645118e54080ad1c7e118c523983711d90c4685d8fa101f62e9438a8b8915e22e745e183110df60ad42b6832d184e42fc850830b032e291c71f47159f4242ec38a950b24de10cc4704715a17e165c2cd8fa119e21c545c58b9f15e6126c37086e90e0a1d0417882b50586591440e8aab113a285c37e8bb68e2b42fc19690a1105a06540cb97871da111ae295879b217611ac5c48b2715e22e745e186f709361b7415a832d0c6511ae3cd852b217a1f8c2198fa1131642fc2cd89bb1e6a1c545898b2915861bdc17b9079136e11aa38ac52b0f362e9438a8ad915e61bdc196846a8e2b14ac36c8cf105ee0ad44c29079058614a4a8f881d21821c5444e49bb9f42063c85090ef136f0d5c90b903e93171e6ca85917d11c324bc4c2852711c23cd24c2cb7f21062e7a470c8e1125f1ee459448e1aa1203ec4708e3f1a2262b476890a1099a0cb45c548e1828e02f466787e724ca58c49428ed1030e42823f1c79b0d8b49bc2cb90be8c9f5ee49e24649af222c6a30fc209040207ec7ee4613a42226147c445d98116102c2018bee8a2b0d2417244ef8de60cb415a983d223d13ae06a849489cf192458044e1828e34dc22d859c89532c8c1968bbc88e33bac77c85cf1d390c461888a0688d71de447f91370f56118c23590d7112a28da235caf12cce29a2231d81f164d117622e815302a2391222eced702ae3752218c08b077e0ecc68943a585ee5254b3382412cf90c465e192e517390c360f582e485cf00d401d846c859307c401142a7b14a2ee2142c32d066226da137c32930a509b69728b9884d7198453042658cca544205fc6850cd608a4b3393ad245e1abc9734017802e18ec05f826504d609b462b913084db300c154426b802e099431d851f04cf1e7c8984265802e16a42d5851f0f42566cc044263b0ba1da2097d2c92af5005e05f82a90a3e485c131826b054e099c05f80170552098c13280ad2462147c62b851d0aca4cb428a82a730561bb43b4863f0c72485c097846b025613b44ea959b0556038c84b4265802e02fc154851f0a3a315c2b2932d0a2a098c153982b25d6485c097826484cf13a41724265817e147c28e85150a3e2754acd90fd0e3e425a131c0170a3e315c37685650ed218fc31c812f13f2005c28f8c570dda15943b4863f0c7202fc996851d0a2a4bac1548323025e04dc095813d0976575c13184e909ce1394a5682650b3a1e3c19384311aa2319a132c0bf05520d246354263825604dc00b851f18ae4bac05f82a925fa359c17341c39316254449792731291068eb069429264902ae01a8c9a802f02fc00b82630346139c272851d04ce00d406984632a8e30d410a82a904ca02ac192875704da0c440e1811b0111) (q (ReplayFast.packedGroup 6 0x2bf42d585ad066e147cc4b8415085654f40a0808b0c9604f401687390e6a32c4218886917f20af43cb82a92a9a49bc2cb8d1917ea332c6948c6f2b7661ba15ec33702821054016953d0b5616b428f9897085604f439c8735196210c443485d9159254f42d485ab12ba2d145a38b39169a2cf4c0b92ab0dfa1d2424d992511e630346028ccd057a322a434c12b011631b468b8cc91a6a2fcc62780f9080a1fc2016c415066e54f42d585ad0a3e625c36386bf188e0f545f180e1091e51540558431186a10cc01b812b193e0bb46108869005a31cc0798c3a988f050431d9871082a0cdc28f86c70c861afc623873f0256487429080ab0b864d346108d271b3e32bcbbb8596988f0cdc0a08415027a0f643228d270bb22574c0b4a9b8dfa336205ac3d5092a02d402b9816882b0cdc20a814101160dbc57e8a9b1bfa605a57ec13d15f92fe6095921c882b2fe40a0808b06de2c4419b84150e722604c0d813d187b1764609c5a90b5632245a4441597f20504045836f16221b1c2d486bf0e7e3404693951d027a176420a8b5297f30504045836f162216ac19b85a90e6a5d5410c8d27027a17645fc8a44957b022c1b785a91bed1056045929519190cde20a83368857304cc928abc882b10ac20a8cff187910ae0a09545082b1b34629812d0d9a314c2158141027e547420a873719291056215813f2a3a050436386bf0e7a495c5f18415188d3256c808e0a988f022c0148ce5188e380c5f38c7f194e32541de824100624142215c6cd18a6050462f8e071c22050439b871301160dbc325863b085616a42d58ce531ea33846778c89230938460a08cf29c17329c04585a917ce31fca798cee8f53016c02b848e805b00b404580290f52499400093e09c0f04fc19b4e0398be03ec6724c13806600b46094dff84325d526fec05b00ae125a6fdc3c5259d37e629589770bde25f26fbd8ff17f22982583c05b00b2632253fca7f151a0ca45834df594120cb44ee4df388b61232633cc67201d37c66f8815f02a63bfa6f8ce7b029a39926a2c48b08dd2ae655c8df11a8a39f26f7d2eb1bdd37c60a9814d1ccd2ae67c88ec102923cb219acab9066a54026f7c6ed265a4ce26f4cab91405379e00b80728e3b1bcca53871c9bcb16cc5d4497f83fe25fa6f1c0cb2c11377e1db83bd21b1375639c92169b9714145c784c49b8f45fc65c4205841608147f34dc38bb663aa6dac40501392a2e17b8a8a9b2300bc6c84db3a9e20cb45264dad8d3212226d5c21903a92ab62f985fb155914661e085189b53528c10c866f1b51092e0e686650495368637982f7056a0cb4a5b94389b2f016417e95349b270cc46b2911924d9352e369849907261bf443991991a95362e114874f2e05361637493589b03443cb974d6f839635ba6bec74b0d0e08948e544938936124a351c6a31dfd35e6a9684f69aef0a3452c4d73866249b48c1928c87431ba43a142c98e1e5d04acf83a1059135be91c83ae9acf1a045e0c39310ca22b42258bc10a59077e2b5874d0d02077a6b2c3312429351e37482ad297d2c960638f869457197c147822504911c06114822d1455183ea5086a101060f6cc2d41ed8e02183c0f64a178e1e5c7450b41df8726168c24d9293164a351c4448095044622b40ef82869ac7141c8cd93ce9ab320c41374d578dce1cf26a8c6dd29493536651888898b319bc62c4d4bae7a14b212ec32904b9352634696c0917f1eb447b88be9a8f0f8c8c7986a9a8712949be4c59871a1bbcb4d4119867e0adc08c8c590e0a49aa489c3f907ee244a4b1c33f02322e944b194d69227244c0114d3da1763b4426690be99471974651430b856a0c2a629c6c718a5077e0ef852c9a634aac3ae866914c13486370938c9a231b8436f8ae89a0b1c04373949e8bbf177cbcf4cd18df62c4a663c32d29ee1dea661c38d28f932ce2b58b6c995f067c168819a91e343bc85046d198b21b444784c9b805a350a0f6c1ed2b3d323e2ab984e8ce7155c3394bbf8a56566ca8c4885910a2efc7d6416d97fe3c0c0b68e6093e354d44f84c7782965082633c1fd040e402a62cc6e9297e0c8615b832098af022c1b78cc286434da419045378a6e1512629c6bf0da21b3c7df4c4b86ca5672603c21703a92fb65f68c06987b1afc3638742986f258c9594c2380d201b469f46a398460d5c3514c239e2e0d647924b7b846e2dea60bc6e9311522165df8884980741f47ba8fa906b241123b7c76f0f392a9e00c801b047a1f6a0abc157029a2a9a0abcf3902ae37a25dfcbbf0b6239c40ad8e6892f3038494f47278e621c9c36a429b804a0a6c4bc4bff82c2059c73f4befa28e40fa5f6cbed029a052476a4bed9e6e054c7364bbf829a052476c4b7f84b65344ac84b77855a4df40114b1d8aee2e2c504857916e5289693393f688bb1174611976e925f2914a7a8a6491bb0b14001d7470eb90006b1880010f521f3400193f2913b43fc77984cf21e12216785815f1d111caeacb95a72cbd0a6e6b2829b1af11c8636484c48ce76134aeb46338e561c8436a45cf80be617a235c5f316410c460f982e48537173c6b8426b8cd209aa121c6f311ba1c6a0dec337062206f4121829b14d62ef414f8c63175e2ddc57995090b36227214dc311037a090c37697a90e26444c32b86410dda52ec6318b772a12166c14d846b0c66) (ReplayFast.packedGroup 6 0x19a411481c71b1652a44768529273d0e1e25086ef071a19bc94894df267a0f6403184e501220e1c31e842f07de1b32525cbc315e60bdc15a8acb14d5288e36c86dd15e21b6c36e86a90dae16442c985690ea212845698af315d21a148f28a3718b22b24c0885069373318c53049618c6a0c0a47ec71d14fe1c6a3b5c0bd019611220e9cb390df61dcc4dc8bc7064625848d28903120e20fc0e988fd12ba2cf456e975d0ada0aa42cd979f2075074e3b9876b06465d740e9476b86461e7c3b541d3916648fc5118ac90c720a7c60481d306b61c3c45c8a8a85935d0401d82c89447292c530968d14452d0e191985491fb23f42af86411ca525865e389b916721bec4b0977b168615b43bc8903101a2b342b28f8f16a62924b3c975d15112f1e5ae8b00974b19e432f822917220a7c460921906b61a841af8203078603e43f84b5d959226e45a48b390df6469447f91372cce29125acc2b511aa2d4641086dd26e51cae3959597042a5e924dcc32d06620ccc580832323d65d744dc4b118db21bcca084b07aa12166c154903a95fb44dc3d5938b04dd0d1e1a38afbb0260c8cc68407ba6d601ec05b4ae78e061ba40abc4a10b5d007e00f83fb074e055c27c8be8959f126c2b7911c95971b849ea913c957b48d40ca9362956f05d49924ab5956a36341ac8d6c956b36246cd83571ad12ac6b9c8144916b19ec45a4aadae3e2c82553c9d72cfe26ca549d219038a3652546d361053e478a527ca4f31b62ad42fd8ab6949f2ac45568aae910b10c4573416f951a2b3c5ac9679149d05b6442816f02d901961c9806494ff0f14b3249db8ad6200203dc07b0b611ebe50b87ae8d07168c34187bc939f03fc9d7498f844616c2248c4910629260606a930692b70edcb324001800236a2477c0011a8d23a60008aa68e4f00043934633800218ca434c00129b920ae0008ba4903700044ed47db80024b72134c00104d11e16000915e8edf000468647318002347a38ac00128551bae00093d6875700041d546d5800256f2367c00125e51b3600091488d9700048ce46c780025c1235fc0013111195600097f887f700041fd464d80025bea13cc00104f1192e000952280eb000403a4643800255ea169c00105a518ee00094e68c0f00049dd45f1800252fa08dc0010235176600093dc8b8700043ed45b3800223a2278c00109e116c600086548b5f000436a45ad800247e22d5c0cb1f0d16a60788be88a6f1b8436f8aca89b74cd4648412f8002034c09744a59eca2c82249c785135a4f7c0578a93139d0af6000881a82db221415e816d0b6239a20b7c15b02d9055e249815702ce056c0b78ddc82af124c0ab8f0b02c63802249c493094a2ff478144a5829e05646f0449382ae3eb2218c0012b9110ae00087311a1910561e18dac86d715b424943378d0e35ca176c53711dd06fe02c81be857b053c5ff4283894a1c52015c0f5005508163648dce83cf2f1c5a841d78cca30fa0dfc1bf233d02d6371955081530f341b540a1876e0282052c3b106ed022e36585f080e31bac03840658ad6136a016c669105500ae0fe82f8800300ac00085b30856022c1b7863b01be0f5409a8bde8057105400085a90b5e04dc09a81db066d0006016808b06de16a42d585af00ca016401c803b160e0004c828c71131e075ca8a400180ca00b42d485ab1bf200b40328b07007600dc17680570072016c215808b1a4a30e4689828301e60004219848f07fa079c8ef4001805a2c1c01b8c39006a30640a880f3007200ec21882ed0056079c00040658856022c1b78205057a17642e18065085661f42f585b30116304c2058bdb014a16bc2d6842b004661f405a98170256116c0548bd917ea053caef45d98b86019461e82bd8856170c032987d0bd604f4052c5af0b52076c35f842b0c761dc415e95a280cb170c04585af0b5a105463880a500460194c7b8bf70816021c3e38837005a16a42d5852b168a2d1c56496410aa5170e2d985c30856349401694ec8b8710ac01685a90b5663e41ec95a513010a0e01a803b050610ac045836f162200b45838d1b1832100c94b895a8b671b34629842b8aca00b43d0842a885b56b4154442b805a10b220ac5a9005a2bea19bcc57005a022c1b785a90b5663d415e8cef03a62d4a016c08b06de192c367863b005a105421583371a5a16cc2178d2f2c3e32ac67445b3826a00b220ac415005a16cc06f83d50c9a048c09a8495257a48da2d9c02d0b6648c4215808b06de2c4419b98d90c8616bc2d68ce931aa04d40c0817f00461764c3a80a714fe33522d9c42b066e10542d985c30e6a5fdc31d876f01160dbc58885a919d2338415e800708062d4a2e1c08b06de2c4401686c7026a349c2ec93eb148916ce20a873b0e7200b4a8e8135157910ae09c802c882b1afc016808b06de1b3cc454337826e00b6434954900590af60458c7f0b6633ba016cafd066e1054045836f005a32c4102d767236d00b620a953d005a0cdc15e873510d2022c2158c5f198233bc670820517ce03e46ec442b805a105419b8afd01160dbc588953d057a1cd44348713005216a42d585ad0a3e625c5ae842b0b86317c6608c7f19de338405280f90b660c643034afd896e0cda434c3370e720af2363c6c70b5216ac35f8dff0e7d105619b82bd005a1ce4aa242bd99e600b6045836f0282)))) (q (q (ReplayFast.packedGroup 6 0x9648058bf385aa34ca5f3c3d72a4d2e960ac81aa910f05045f74861897e41521d3c06103ee0e9c1b090e28b871e9c70f427b824a366213ac13d17dd06760ce819b2a6609d413d85c28d831b0403485bb880e507404345018a4e01a48b544f3876e133cb32440188a64d2213bd0691b3203ec0ac80c303561fa42dd90550fd621f43f392650ad232ec65b84f31e462a4cb00952520c60ff42068401079e592470f8a472e461a24112912310c211141db82772cca2e9475744f3825614042798eae8b770ef4add450181f605646cc80c303561fac43e827720b61f9c93283c706ca140426393492ac210cc443450181f605646cc80c303561fac43e827720b61fa492e87e70fa6599434b8c87078a0ff4005906f189616ea22ac18920ca03ec0ac906d08aa3abc26689f70a0204ac0948d99018630acb3287e70fd21a5c1e283bd0fa649741fe906f20aa5684625800b0b774fac042445582b241940c4891b197a04a40788d99098e030cb3283c507820ef41db906f20c6415482d836509ea11542dd83fb09861b320c4c12920ca03ec0ac8d99018606ac3f387e924ca49745f3818920da2fcc70f95cd2c1a10cc1fe848c831336645f3906501f6056483480c303561fa492e87e70fa649940c48e97031e3abc70f904b00ce5734ad784331b8a415426384cf2692416a5f9c7eb10fa06147578277099a416c34b83fd28cd2f9e83280fb02b241a406181ab0fd2497483183c12c22599470f818d030a61225f1c0cb017a418c9228e1e907b04c46cc4159834a056441e812b207d2f560948d9882b306940ac906d029e056c791904b05a226f20acc1591e4613ce0d2812b17a905660ac906517be13e482d83b7006613cc263814717b632f40a5814d1c3e412c1688be30862130c82a80290e52030c187806f1b312f8e16f8c6697bf051c078484188b613aa0acc1472ae20562187c0b9019602c422d906282b32f7c8258be3028e41b40ac814f1c3e3c8c078946509c60c3ca0c95410262450c19e9884861f416c263906d02b2387c0a78f2300ee051c0d28d9925a60c3c09081332f8241a4228884120c52f8e5ef82d120952f7e0a6815b1e4656cc8364bdb997a03ec07c80f320ca40bc7578bd981e20b5c16684bd09c616ba5ead2d3178f0b445f74bc389762f0c8324213843a03fc109900b00620ff410e8f230296087c81780f9017a08647f2802703ee01740d28bc71b32102c82a84bb20ca343c5e187e720b64994c7084332cc52f1e10e821f06fd2f0e1db80a12be61ca47578147174b131c0784b57899a5992596cee91bad0a3e112828f1b49039e073845d062e0c7225cc11709712b7628f989295971a4c3c74a93880e5802545c7e70a2601340d54a7fa47a150229dc6912d9614ecc4a469f918a1a7a525c5f30bda2cb24b0d80f11ea23b447c881722a620fc97a48118cd24d8440882448e1b0534b3246eb89421bb43754271865209c41374659864e0ca43c786931381161e1ff8ba4873b1c0c3634387a2a60404195941522390a9e116940f0d521ab49298d58823b04746c0423f8b220e1c1ce85870b2615a411f865916da0cb41534659865a627447f8659226e2d5c5744659b0320cb4c4e88ff226e240c29585a10e1a196435686e312c260fc51b46598ea21684196989d11fe44dc480882112064a1cc0c852b13aa2b9c1598961307e1d4457382b30dca19642b28a37267a0dbc16185b505e24e9a386c32d313a23fc3d5879d0e1a603c386832d313a2404410874715e20bc4469c2b505851c3636f86e315e11b9e36f980e847f08fc5cc832d313a23fc89b870d15c508fe0a382ff047e2db425482a795da0a9c5324411871a158c99e423fb03208fc5698a3707c60cb4114865f282508fec0c832d313a240c47f885b10ca22cc89b90d71772234c8f086350c52294429586e713aa159499e836f071a291449791fb082208fc2244387873a14ac2c885870b262dcc5cf83e315e60e1c3a886e5177a19ec25089d50aca4cf48f28cb9078e0d94535917f1bde292c5d78d052cba301c8cf4a4b8e9e08a414f8bd49447197c14f88fd901a22cc54943878b262bcc2b485870b220e744c6852b178623f42a49279070e2754374933d175e0dbc3ce8c9d1b9123f65e186e116e62e7c1f18bbd0ebe196c33d88f529921ad4c1f8a6a8a5307347f9439d8b2614a41ce875114d6159457982f70dda128438885af05661c4cbaf8aab11fa2ebc3cf932c91fb5204944971f176d14a61ce85870b22288c0a386f30a522b4c3b5c32d16b114a637684a10ea215a438885af0566141c47f91370a520cb4a488a368a5315a428388ff226e14a4386cbb914b514a61f184c70ad20cb428389011146240c43286850de60bdc6d0876b11f90e7651185910a521bcc1ce8b7115a60ad4b26439d8a52288c2c885870b2615a4250870d0d0a1bcc2838903120223fc45187ab149629fc5348bb50452168c945839d169929fe28388ff0f56240445186f31ac644849b0854926aa2912469caf1177229a2386c4a10e1a0bfc34286f30e261d3c3cd83250a0e33c467b890311fe22cc3d58a4b0dde16bc15988d314fe4a4424690b530465f7253fc5eb1a7244fc3428a7f273a533a53fcb4d17761974b7e4a4b8e9e34c45ce8a69175a0f8c11485a1314514a62c98a4a838f1a042d183e30e9e) (ReplayFast.packedGroup 6 0x547578f7d098e581200ac17f17fa3df400a80f9285d00560bf819520da0c9c00a80ff17fa3df40a3819920d256fc66785270fce1fa43ef888f021260a42a7979d15c5066665e84c1096210c20bfc01501fe02545fe904b17ea066200ac14717fa3df420b87cd0fae00540b98eae802b00545fe8f7d082e05fc0ca906d03660b5481741b3a4ca1f9c5fe8f7d01f2333a0bfc01517fa2fca00ad00b02fe2ff47be84170f9a1ffc24e8fe5108e00fc027805101f6078483281b1002a12ec0ec95ed20a905fe5fe8f7d082e051c3e687d702e63abc93287e7017a05fc1938d3317fa3df40a38cbd0daa343c832417f828e2ff47be84170f9a1f5c0b98eaf209606548368bfd1efa105c93287e7199d05ce07993fa82871f842cb852504b50496266958c807f00fc791812303660bc401f89bd1e4500fe1da803f07fa06cc0a381a501f20494b008d98824b05cc0d9405d884210948318de320a900fe09281b300ba01840a38bfd1efa03e40a18d99007e41b40bf946720c60676b008a93080a2184834417f9efa01a470f8dd320c6123c2198bf8807f050c6cc81b317fa3df407c812500ba01840a3817f20d200fc2478a9320c505fe5fe817f0365050e0a181b317fa3df407c812505e207dc0308147007e53bc83180cb32321fb42e385dd2c1241545c7934922fe1d1c272860d14e214aa01fcf7d0866114c23390631c3e00fc5129918828706cc5fe8f7d01f203fc0928061028e41b40a190690a4e0674109843317f2170a109c96f12e22cf40fb806129de2d94831847d08f257ca0ced7cb14fd04961da81b3024a06940bfc2f102824b4a092c27b1b32030c0128125036603e4791817f20b607dc02e8061028e41a40ce8e1f0636418c247843318ee4fdc3e69423042641ba0cec27b1b3204947918069036603e482d819d1d5e198c1aa906d032e412a0cec1b3034a0bc40ce431bb232499caca4143834a0bc40a192d284f706cc0d2817385e20dfa092d05b03660bc418d8eaf01ea04940b989c51b3105ce09681b320b60c6c75780f5024a3df413d9069006607dc01280c308162f0c82a41259d5e051c092817302ee366470f906d088613548a5431b83660bc45fe8d3a82ff416c0d982f102fe2ff418d8d3b1e450c6e5fe8f7d036603e41fe82f103ee0c6c5fe8f7d028e58040d58d990fce1fb4932885509ee4154a7c90632b2a56d470f819320d913de0198029076657ca18dcbfd1efa02f470f819d832234ca0bfc31b20d20ff482d81b3028e32f475780f502fe3df413d8f2301ca13dc83684d50cc65804683800f1b32032c58190630866067227bc1b305e20ff475780f51efa09ec79184f71c3e171e0cb8d3289ef3abc05e95dd1d5e07dc267906523be304a13dceaf03660bc413d8d4120d909ee7be81b301ea0bc40a384d504f6387c0c58d3284f702f4667869717a905fe0d98eaf01ea416c0a3817f1c3e13dc791817720da135422180ed0fb21f3cae6827a89ef05fc70f8eaf07fa06cc0a380e527621f5492e960d0b8d05fe0d98eaf01ea0c6c834905b028e06040bf817320da3c8c26a80e501da1f543f084f70b8f04d46cc44f79e4601a45ff431b86360ed65fe8f7c86370c6c6cc83fd20b606cc0fb80f901860ed4831841b23be41521dac0c3004a416c01983b50fe23c8c7c3905b2c6a10e4610431b87fa416c0d98421084a418c82a8bfd1efa03e406581f723bd06ce0fb805d00c2051c81784f7042e087c8058fe520de06cc5fe8f7d181a30642e39063187a416c61f83fd0636109482a8d5f06c60de442588431006213ca2f958f049e10cca99963486370c6c83180cb1fca009c80580312be603ec83284bb097a357cb6385c90bca2e9a61fd0630196087c60c82171fca009c02e806109ee402c01881f7027e41a4af980fb20ca12ec25e90551abe17246dc4c3da05e2ff47be85c720c6032c10f8c0d1832085c7f2802700ba018427b900b006207dc0a38c3d24121fb4c8c4c3d80ba016403080f301f63abc83292b32d25171e6068061289640bc10b821f181a53e46af9055183241bc02e806109ee402c219849707fa171c82d8363266e563a2e3d02f043e3034a7c821700c2017424b84230b8e51348348d5f22d241b4b258b950a4e30ee0948f22983341bc1e183bf20c653e482a4c0da05e2ff47be8d990186085c7f2802700ba018427b900b0062087c83781f7028e30ec8328c0d077e304e25d9054981b051c0fb902f00ba018427b900b0062085c7f2802717fa3df46cc80c3181a57cc7be80f305a23aba606cbfd1efa366406182171fca009c02e806109ee402c0d98031043e41bc0fb81472096303470f8c191d5e064c0c28f2300d230ec8328c3d0976415460987c30f7e1fd43ef916727d6050483495b117fd30f61e183bf0772418c82a905b08ae0d9427695c6987703ec1e295f29833051c0fb805d00c213dc10f82171fca402c0d98bfd1efa36648258c0d1c3e030c83780f318324194ab587d901da4fec61cc4cd1e4630860c6906c983303cc6cc80c3043e41bc02e806109ee402c10b81f71fca009c01884bb20aa0efc90487b30fb21fcc9fd91671e4604ac9f54c139b3201a4061953f2b5e4fac0a09068981b030c80580672b321f343ff946897ff3c8c8368c750a4e041a5fec137207d2fe605e8a25199d2fde1fe87a697eb)) (q (ReplayFast.packedGroup 6 0x280c92489ff2d5627dc0ac811713fa03fc50387a10286574cbf988ed306e28220acc159140e0c8c893923e82b305644d7875902fe246c127828d14060aa40a18013064217c43d0417f8dd21bbc37689d10a5627fc50389af2ba623d4406967902b34f2c4e04143940e05041938143068228220a1d41116221bec29585ad13ed050637089d0824b1af439040cf828e34ba015c02b026e38fa015ce3f005638bc01d8e510072383c01b8ddb0bba38140798141028604f40958d3f1bda033c0b98025024a1f6470681f92411050e63d80c92cc2004a0a0c0371c7e04ac69b413f945e004a092c05900360752067c3b3076e393425d8e56814b015c02d8497067500ae01580371bb638fc09b813d0256381463d95dd1bd900ae05280371bb600ec72884cf1cae131c1788c290e261c14952802b09763932052c0371bb600ec72884cf1cae131c05294fc8057395401b803905e20b946ed803b1ca2135472e8e0f03fa03d401480cf0056209c52e8e05030634ba067ce55006e0bc401c82eb056e255417283270566033c69c8e0c819f38fc01b8ddb007639442678e5709a6136401c8e0f03fa03d460d85dd057e189425b81371a42396c4f78e04814b00dc6ed803b1ca2133c72b82f100721c1417586c30e7e015c3f2803b1ca200dc6ed84cf1cae00e4707801b07fa029471780f503fa12ec72683b306c6477c1bb884b1006316401c8e0f00b6432c70698631b7a0a4c2e692ad0025029626384cf1cae1ceca7e405d878203f43da401380260ed200ad2350395004e0098159002a41940528d9900ba418c0678549080e363c4f440cf819e41a202ec05d1e4604b402e8f23002a41941ea80a51b32030c0098bdb02b232f40d587e924ba04ac5f781251d5e04fcb0686971c3e131c2758e9729fa49649899856827f41a40528d99002a41942058c12824b45ec085c2db0755029661d805d814a032c05e906300ba387a052c01520ca004c5ed8159014a387c03680cf20d212ec82a903f035604f43f489a71b31033e00a84b720c9029600a9065096e0174831801520ca004c5ed815920d22a4c6cc84bb2832415421983bb08061fba02ec01520ca03fc0ac801307aa1144420906d096e41a42a195de802b029406780151e4601745f74015802a004c096812904ed017600a805d05a255a4757405d818601746cc40cfa5a2029600a8013027a050413b405d802602f470f806f061d00560098015098e41b426680f11d5d00562858159002627dc00a8141207d00fe3ee87d311022a2a00ad06d02b2004c83484550216577c7914013828e2ff47be80151c3e004c757803f20ca01746cc80c3019e418c0528f23031a062483684cd024a519c20d9055077a5992092c03f20ca004c75780151c3e0294791818d20da13345fe8f7d00ba3664061814712b6416a052c0151c3e033c8318bfd1efa01746cc80a524ba00fc83280131d5e32b41fe946720b6133c68140cf80ba029492e803f20ca004c75780151c3e2ff47be8147019e3c8c888958d024a131c267906d2ab2416a067c03f20ca0f045fe8f7d00ba366406180131d5e005470f8147031a2d5c836405d80ba005470f803f20ca004c75784cd20da065c5fe82751ef9017600a8e1f0f4e033c3ee8881007e41945fe8f7d00263abc079814700ba3c8cac6906329f241541de851280bb033c3ee88810fb200fc8328bfd1efa004c75780f3005e062402e80530a25033e0098eaf17fa3df43288c3a814b1f5401f906517fa3df40098eaf01e6005470f814702e630e4076403f802a387c01f80a5248a418a052cbfd1efa032c0098eaf01e6005470f80a520da06340cb84bb174a1fa492e82752221029600a8e1f17fa3df40528f2303160662052cbfd1efa004c75780f3028e02946cc9601080a304a052c0131d5e005470f8bfd1efa00fc0679567224a0f4482d905509aa571423986508027005470f8bfd1efa00fc0c8819320da04fc5f1924520c6050c8348013019e559c89283b107a2416c82a843906c6100c242886d108e0292009c0151c3e064c83681851e462ff40c8813f1efa00fc9229063028641a42938be32096051c6cc8a93080e1b040288cad00261f0c3df87c70976211c3ef8871106e415408484850aa20de4180843d086a222a0a1c8871ef904fe00a8e1f030a3c8c5fe8f7d028e419407d817f20c604fc0ce8d98827f41940bf90630782050c00a8e1f03262ff47be8035028e04fcb3284c7016604f40de417f8286005470f819320da2ff47be8035007e051c06a806307620f2482d84cb2cc9050e00a8e1f032641b45fe8f7d006a00fc05c80cb0186018c8318d9907920f3c82d905509960d8c5fb8848802b2ff47be80151e4606cc0c7906d030e3abc0798ccf0fd249740a180bd02fd06ce00a8f2317fa3df40ccc12b17dd05fe0968129097641a46cc905500ce56ba0a1c0151e462ff47be8189028641b40c7813317dd050e5fe8f7d20ca03ec00a8f230312333c3f392650286514c41e414397fa3df483280fb199e1fac43e87e924ba1f9c93280151e4606242a480bd028e32ec65b9063026236640338087010a1f24ae6866b044a10cc344844310ba416c1de83c90a26131c26683ad1d5e044455e926e802b2ff47be817f002a3abc07f80950336066407980bd028e0d340b994250faa10cc0a1419997fa) (q (ReplayFast.packedGroup 6 0x223caf58553080e35746b8814d1b6102c61fa80790552038c4d4812e811311941cf84f908ce117c2d8819717d2038a00bc01f0dda147c00b879f0ed1005e00f819d0b3a01ec28f84e50a3a022400b852b09d2142c36586710eca02c427089d7143613bc4f040b19a461e9c25d90dd1691022637695d50f3e4bac3b492471a4501ee00f807b0dda070203dc19d003e1674376933d00f652ec0a296e3033a007c2ce86ed267a01ec0a294bb18c62e3c3b8863f0c725754237407ba976318c5c786ed0ee22684a7c8d22803f1b2c0ce84a10dda1d44384858f0dd6007c3b8876d2976318c31c8641185e1e5c03d81b70c7656a40448a0b110a48c4a0c8ab081131854058959b011102c6154979f2079022629582a9091a29b4527828d206e0a346f497d129e20cbcbd9407b803e318c376876d0f2e139428e933f09d2163c0ce8c2f0dd60acc250875123ca001c6cb852b0dda1dc4320863f18c612ec04480b100f607e2058d5d5026a020203dcad70289007e37686eb0e12007c3c392eb265a01c428f84e50a3a4cfc20e851f0dda379c99684a10ea2238c16982a90a5601ec84b8a6d149e0a34009407baeb214aa038c2db036d007e07187510dda1284384858f0dd6075c3cb8783003e379c99e81e1026e0dbc6cb91e50eca1b2c03884f90c7656a409e807b01620aa4548813b0a565d94a4581b3262a12341ba8335190106ce30a959b16d22c7c6268aa082770aa4097d79f1ede384c0a58f16816309f41438a1f120a5a8430a80b12b363ebc79d814b1c9102c61958c811642292c84683551f9101ee03d812f04fe07643ed890501aa32d41c280b10656320404940b1ab36412462d8fae80e3128428282e517d248e403d82792c9d007e376870903ae1e5c3a88d970dd612848f287830eca163c365852b003e13a4272807103ce038c058813b246e5754b5081b30e3e0c1a058c2e50a56365c5f49419044201ec13482792d422fb4127910b01625f44a788cb505ee2ad4351908120420e9403482a483cf14ac37687512a5e345417e8dd50596557c0ec8be913c22a9c5064071803e13a43a886ed0e12075c3c187970eca1bac2c786cb00e254bc68a8dd50596076413e8be903cd076603d87db016101c600f84e90dda1c240eb87970ea2365c25091e50eca163c3658071027648dcaea96a101c608141834071803e13a428e84e50dda1c24250875123ca1bac15986cb0dda075c3cb852b097601c499f81d903f328544eb89b3256a28320eccdf106560bdc562401f8dda1c240eb87970ea2365c37584a123ca1e0c3b282b30b1e1b2c0ce933d026e07840ec801f0c7656a40fc8dab0c2a32d4895913f29d208740498de9040b0caca7841f983f20cac59141f98a561bb44f08a1513ae26cc19492b5138e283448296a7233e085413f401fa67a128428282e5247245fc1e381f32c9e01ec00f81e7938e0ca44f041e18ede0b2ca8f85050bc645fa0ecc52b2eb23c940718b2302022e620ebcc550ed1070628f97a8836f12846e541b39e4a3acc0ae8e22833b12842ab854507ee1d441fc86ed2282483cc1885850d9a1ea419d419998221b320cbc31303820d441fa80228323101c971418f8de61daa0bfc2251445050e3cb939882831bcc5ac41038a3e01ca071ca030206038c372814313ba05fc50486ff0f2e15940a0932d135e274413289fe82ff05fc0a189dd12320cb433c91a3120623fc483880d116644dc41f89af031719e41968587237d05fe0bf8a090206280c33c814313ba26bc453822907fe2e4432f957d294227a404188c307b6159c338919282ff1bc40a086b30206038c372814313ba1e5c2b2932d135e27440eb89fe8283038c081814313ba37d43cb865881c7040c3a8814313ba1d3c48d852b135e08a40a08a091406229c32f89d101c65bfc36e92492cb652540e289ff13820c9c482919f0cda1a4c2f585b107b652d433b867b140227cc0f9846122150506295814313ba0cb43798b5913a1040e503814313ba280c4e88fa511da454c0819667135d040e08185631406281c32d814313ba27447d288f5116623b48a99581138223cc4108141064e37d438588e30f42001c37488d305e20d4c3a185eb0d3a5c44310867713e611dc50095b903ce26bc40589fe811f023c5bd41039406281c32d814313ba27447d288f510ca22cc476911722a605fc0c589fd2b0227040a089e91b3e040c6fa974f031d040e4f48fa511f220fc476915311e6208447a885b0286277415a81410cb6246448b982117ba0c143178231045e040c0c8819706b60d7c3e582f305ea629a0cbc2a305420b0c16282f50f6649743f987a5323a0dcc0e841918902103c1d4418f9382281c5018fa511ea22cc432885b25ee063cb1596de831f0f8433d847b23de11245eb84128317050c4ee85590946483c2a295bf13d20fcc2b489f331663284b7e8a09072217ac2c2975b13ee0e4c500417f940627440a189dd140e0ad40a0865b01fe23ec11489ae8287050c4d741598ac62dda0a1ca0302fe1ba42f884991236056408988ef056e1d5c57389d1022e27f407f818b140e050c370913d1696081447a89e903de06dc40689c1227e31244ff418b856e1d5c57389f712361ba42f8936902b2045c4fe80ff064652ecb2b89e9141206261f0836a82ff27442958a03249227fc5a189d10a56) (ReplayFast.packedGroup 6 0x33c13e869522aa4b1c2b4831712b209fc4ab40cfae1224dc1468940814b0784196801b0a9203fc3b9813300ae00ec01c805b014a0abc9178907019e19c424a92eb0f3e47541528999032e24d2067cdfd026502960f0832d003603fc01d803513125f542b4893104ee00b44b28675262611d41f48caa80370294087811101fe078400d897312aa259c19681e68037033c052813300ae016c2c8849480331d440998019003619c42d882e70479029605280cf0ad203fc0f0877300ae00e402c805b01ce0c7448a8279123a488c47f915d2392248c29883230dda0f849b6891081cf15a407f81e1022e243c19680e7245e241cc4e891e81cf230448440a580ae051c0d78147019e15a407f81e10ee600ec01a8037014a14e408b845d064e0d4488581e112aa25f431b88ff226e0aba052c147019e03fc02b805900b60c74170830f00b2015c0a38037006a016c073875703c21dcc099859d08b2113c47585b1014a19c43ce430f828e15a40f08773007209e44b9897d0df24e4c9b8898907c2159c4ae42e186660782067c2e1019e00dc01a8315153e07843b985650f39033e06782e18246038c0878955022203fcb57832705c207844b9922f120e20cc3d68039173658544b3896523a647544be42e1ad5e0c9c157d31b1299079e37d88ca83c3263417081e70ea604cc02b803b003200d401b805900b6125c24a81e107fa10cc50286910f0e165409082e7035e2fa448582af11d2247c487829506523c5cbfe8d8d18ee384a173c039006a0164ac2827c83cf263418794b90ea604cc02b805900b60c4c19a869125e2125c975899b133a25b403981e705ce265a19ac13300ae016c24a43138266015c02d831325e21252189c13300ae016c189849486371bfc98f431392ce52e44be8753007600d402c805b0d2228144b9831324ea260c0f3807312ee0b9e30c85ed05cd0c4e4b3831300e6260a189c03b006e2272187c13300ae016c2b18496826704cc4c1805700b20ac4be6801284ff015c01c803500b20ac4009827d04fe0c9c4db4119821e0462173c03b007200dc87a9019099e11c2170c70b0682066a099c2e10eb204cc3ce419b856e49aa099c19b00ae00ec01a803700b252e43c381330b1a28142c281af13062594071896712fa2fa41c9811712aa0cac1588931053e4102099c19b0f061e1c17082e7061e015c0d78759007600d401b8dbf0b320c4c2378cab01c62fa422e8653003204ca189c03b006a35142cc430f85ce066c17087870b2654d4397877f12e652e44be89670b46015c02d86fd0936260c32d8c370c0e2534690895485cf0b9c0cd4133824204cc89d42e185c21c4c3cf819b0e260b9e3c38d9685c326244c1819b05ce14ac37282e1007600d4691923f006a00ec691898d0ece0c8c19d8955126232141ff819716b90b864c6856905c2259418987670eca0c8c4aa8931032e0c3a189d36d061f257402b805912620ac401d8035006e47bc14f88c3222e62741938c6b20690b9e3cb852a85c30cec2af859c857f12cc16942a58d1a4e52149d57d118630220cdc035007611b44b2819b052652e401d803512e625f4991896707264de407185791c9e025cb6f893a8527066c01d8037052615ac15289668527066ca5c803b12fa57fc4b383930526439c4ae847b13050a963849586852752e44be8035007600dc59683e30726393c14994d5111222b489985eb054a4a444bb42a5a97225f4c068982852703fc0ae80e3069a536a0cdc19b0f3909ee19c98828337066c01a803b08da259413d8797131909ee02b805900b61e7ca5c976100ae00ec01a8059130625f429585f3056224c414f8a208337066c13d427f92560a7c4a7419b929a00ec2b286850ee60cec01b827f03361bc437d958712cd09fe3b9833b2f3225520cdc039006a00dc19682b5184e27ec8d194b701fe23fc41c819b226e06945dc835d124a0bc428a427b806a00ec236896484f316748e9859a84ef1a144704275822e610a134c58525fe129c3aa851f0dd24a3c66282bd2fd2098e2ac898484bf040c37f8797275108c637f8797237108bebca90be84430aa45188012842735dc54c41f9852a196c3a7867d045a0ca40fc875d0d521ab4138826f012a20c445988bb2ea60f6c8d941f9845a19f43a788f511da205c459915304be5d4cb9f809508ee5b6a0f3c3e90001076604a81d883c300d401d82e72c4a37f20ecc477257100069488001227d070632e97e129665bf20d9c67b07ba11ec224419daf02152c45f419986461e8209dc3e30275065e33c865f053e08a4abe8b911186183a09dc101070e0cac476912d301e20cc355846282170b8408540b1b00e0d143fc40938dc616d2044d4bb30aa0e3a040c56509421bb43a8870904c6001c99e97510a0610c492895b922fd01ee103820b0d3901d676d815d1c9101c62b28016803f01d41fa401780f602043b2866d0ce21bb400b801f033a1d4409b87110b3a12842d781b700e21dbc31d874723a618542958fcf01c62efc86a814d1e99020625086cb003e06742ce807b002e1bb43b4879f1b7e1d44381813715ce04f4044850523ca0fc431d91d3057a10c43b787130866024c09780b1010104be03c873081271bb499e83d309421d4428291e50862131c3ac838503320e244dd92ad01c6300c04986130a220f0443c887b109e))))) (q (q (q (ReplayFast.packedGroup 6 0x335c1e984b3098610c4669835518ba048c09a8c4517ca0094054821d04323294c8f8c7c8153169c2d1804f192607f40f288030062010c671803524aa02e402e8cde80a3169c2d1804f192607943fe88450086338c2d285a1152d013e0218ce317a616942d185a105aa0b741718cbf0c96335c1de837b1096210c422889b109e1fa40248ced009e55cc2d784a101e202a40a38cdb0732132c67594b10326317460580bd1a1d013e0218ce305aa32fc2d085a505ba0b8c5e9864b19ae0ef41bd884b1136012467682df19a631f4101804f06aa3172027c03d027204d46738be50012376405c8be719bd01262d185a10e2e082c1e2860480872f4c2d385a50b461684021804918ba04e46738459026a12ec6498be519ae079420587fd108a0df2021c043197e2f4c0fe8459192501260218cbf17a60d540858cd280872f4c36a403d97a600f462e80fb01f203cc6718cbf0daa30b201ec049009e169c2d1803d19c603dc07e8c2d197e048c16682d505ae311464981e50ffa49745e98139026a339c5f280692b5e192c66b403d80a230b40248043007a169c2d28139024604d46738c4517ca039403487a30f7e56bc230c4bb19ad117e034845d826a2f920bac06d02e3048c62240518092013c2d385a300a2051c0b8817b02f231146698c0b00da117464981e502ea566222ecbd308b30b7417183aa88ab0794649405180a2013c5e985a50b4603c4a32917b098e336c1cc88571006115464982dd075511562d385a303c91146374876f0e8d113e4379360878f0f1cae94449a65a298221ed33d22fe46aa146c68f03e6442c14682870746029c06744258f82646220bc6772cd9104e06584390009103e03480c70b75101636e832d05ee480a1f8c32d04525f12188d68f062247a450b80f086a71d341f188b4848b0d4c12242818ade62f2124d68b03de4afc14041dfa0621e1c81d41b38dca0c8c9b64191972a052e2ba80e2812b025447186930ea62c9c3cb852b16465b7c2b4877f02960fc451e8ac316360a7c36e82f724922c7c33686bf00e22c4c37b849b032217ac2f998611641064632e871b2cda239446f862f101a22cc8e48249032218820a5c8e307fa025459396df0efe15a43cb852b16461a4cba5859516262c2ca7886f707ba101451e8ac311562394bf09249164217acc308b1e812b5b7c0ef8b132e96038c3ac88e307fa093c2b487870b1e16145858b1b09ce1284207852b13aa2c8ca78848d012a1b8456140958cf64bec26d963911ea216c43291cd082632840d9836f072202540a58583182e4ac2207c6d90cce532435c8ac305ee1d8a0efc1df0a560fc458d840f25f215ac4c88b0a83bf077c071819d07e22c6a0efcb230dfe199c3ac869307fa0d3c64c89912e9a2c6c2738b0b0ad2077cc358d4d1641103e36c986d01c5101632e88b3194611acb7e43f187fa0fc4b6f8b2714ce156437694f1091a161425193790d261d4c471877f0f0e16bc0d08115024604ac88986412d5a0b2c2c043f194ce10141f88b0a880b4de407143f187e25f6c58943f187ba0fc433387490d2615e42958ac30dee0d2c89088f511e6228cbf085eb1eca2c841fac6812e0e088c5e043f18cce299c9bc869304d21bfc58980e3161615e456186e10eba23d44328b231946545c65043c7a3364d6a1dac29f06690ea625086e908624a3a1d2c333065a278a1cfc569281654221c7c1d3169d0e1e0908144870b0cac1ae437f9eca1cdc18843798ae22cd21bbc33313150dd60e98b5e86e7159c0cb42938cf20a4a1b5c22910210a360778b3a812f0f7404b8689045a1d3c146866b15760d1613888150d6e448a19dc7971afd0cd6154801286431b74379978e81db03cc93080ec863b0f041e290e8862f0e240114159852a004a00cc01902b10c5600c84b8823b006408e4313803223ba187c01919850bb600c832085cf006436842e180320bb2157c01916ed06f600c81bc855b00643c942a5803235aa13fc019070909f600c960284f30064a2a42778032576a11ec0191209079e00c965083c3006436641a1803215820cdc019034104ce00c977a81cf006488640cf8032593a052c0192d09018e00c92d880b70064b4340598032307a02bc0190bad00ee00c88d0806f006415640238032008a01ac01900c500061f486910ea60002015c6790a11006e3388196803304cc00c92370056006c0f08773006a00dc07189ad0aca00e60388b54803304cc01d897d03c21be4015979912aa253400c8349184e24ea00cc02b2f32006c09994db066a113c22c80191bf900ae4c4894d0dc200ac38280570072255419f819a807307840158705026600ec02b897d0df219fc00d803906665e3c498403983c200e401b890f056e4f2c175890b05e2446c4844057826600ec0f0894d0dc20ad44be86f92c9900ee02b803b0072016c9f8868d092900ae0f0801b0ee601643cd82fd1b2e0c9c052894d006a00ac0f0803721ae20ec46f88ff019e14aa052cd970266006c0f087730f360294073833f12a9039e0f0890d121e248419e890b2f8e2422067c6f305ee4f1488f8f2b1d7e633c1ae40a5806a00dc0a392371a6d006e0528955019e006c2a4813300ae016c0738e530ce2125a073c0cf064607843b9984a819f078405287730266015c01d8039006a016402d8497092a1e741f495850026) (ReplayFast.packedGroup 6 0x102caf790a680c30184077804d217e33dc085812321423cd40b380e280c3013485f95cf01e2051c0bc94511c7e12ec09c90a7217a04d46d785c12ba210cc22190b50d8a42b41ea8a7e809b0184a65806102fa01340668daf018e48dc85a40cd826a0182026c06101d601840be804d2c3642b2026c0d5009a01840be80f1098e036a026c0d91e6a01a406a9079040e082c026903f2182033402b90b481b742ec1db8033004a41e407e872881ab0b5480882d12142035471f80d91e6a01840be8cf70ede036c075c1351b5d036e12c8163264a1f343ff849d1fee534c60385bd036243040ff946881b3048c03040d5b1da0182066d009214d0186066806119ee347485086d521dd03360308fa1217603ec0788d1d2af2064c8508f351c7e291c12c901105aa43ba026d079040601347fb40c58f86211cb0340a9af3e004a030c4e9217613e485683b709f6131c7d080a919ee031403080cd1b5e03bc3b784c30982429c85e836308162122066c4fb1f4202a426384e9217613e485683b7018a0184168812921421c3479a40c599ee00a401290a71b5e192c0948f352cca053416d90a08153032c06180bd216a36bca838e3e80c341e427490bb09f242b41db80331f4203ec26380610e5233dc0fe820b040640448608ff72ae61e12030c19511e10146072802f0292032ca90403b81ea00d483c82170075013683c81fd041640442df90c0807b031c05d90b5108238fa01dcff70422404410f90c100c200ec009802703ee048c09a8f351b5e4fac062991d0f861fd48b390a7098600f476884bb1bf642ea01eccf70079012e09c90bc808f0b548084045876e0ef48568365214d010e33786ef071a537c94883e90ac610bc90980db07ae00d201ec4b30e2900360068cd70976338c023803d008630b40258be5008a317402880c301d901160258be502e2011c022800d19ae00f41e78043185a00bc2d385a501ca01a43d287d5190e05840ae8ceb1082302a025c047008630b40948c45009604d462e4047898e011a025d5dd009a25ea023c03d001a335c021804b1859011601e800d19ae010c6168025008a011c0208be5026a317402884bb19c63644263804b899a133c675840119b500f601e8ce3001a118201eccdf0096317406680d9078200f4054838a819b03340258c5d008630b406a8c0b02ba05c2066c04b18ba010c61680cd01ca05c2066c04b18ba033460580d501d6048c22f8c4481ab010c61684cd01aa33aa075c043185a00bc2d385a5190e1f5406c87a4819b337c0258c5d02ea033406cc02508b90336060800d19ae010c616802f007a169c2d287a5019a1f54219843b01d6336c2639348819b169c2d2930e8097337c0218c2d009605240a88155188a302c675812d19ce04a45f280cd01ab003466b8043185a131c267955919b503360218c2d02a6334c0a48c4502a2302c44c8ca502aa032c1e0803d0d5e18ac31886a9004a101c0fd835910e221644408485082a033428c844b0e36228c431404b8096337a066c5a50b46133c1cc404b81960f0402580e3034a142c0068cd7008630b425f9665098e133c0de8cdb0b2a4d22025c0cb0782010c6168b5719d500360068ce30b4216940258a9680ab55dc239821c80a3010c0288c2c80a7082ca82400d809616942d0800d19da0efc1bd400d809616942d0837b0b4e168402983bb0766337c66d8057194a003462e81e901be1ff4ae087f318fa0744120845c801b010c616800d00a305240a88155188a302c74b8cea801b015c652800d181644a4028400d80ae32941ec8043185a015413b9527197e003464940558b4e168c06d8be500aa324c12a8ab703c501562ed8cb50e6a33c2025c043185a212c421880324ca079462e804b0762014c1dd83bf0766337c6768cdb00aa329406680d501b6302c5f28151264a573412782550866324c76280211b8503362d385a32a4e115202ac04b077e33b41dd805719bd012e0f28c5d10861f4c4268029008630b40fd804b04360362025c029109a03346718043185a00bc01e805503ee012c6528207041232fc676873b05f9012e0218c2d005e00f4426802900aa07dc0668ce303ca31740fd88430fa6213c2d285a304fa337c0258c0b01a6449466d95c5072e33ac2198e9101b305cc622404b819a338c42387c31086213c01482d719b6012c06c8bf117c90b5e2d285a308760e5a0fdc043185a00bc01e814902a2054c6228c0b19a6226465280c900aa081c0fd8cbf059e324a10ec4cf13e9086e061812917c9033642181e518ba033462281e518ba211c448884510f61fa40218c2d007a18c431186b5025a04a46738be5081630ac2a9854d24ee461cabf40cd8fa6010c616803d02924fea025c84d1096010c616802f007a168c1e5912503ee01540668ca5186a0854649804b18f907a62d183bb077e0ecc66f8ced19b6037c5f395c1192636f463e41e5908600a4054c043185a00bc2d385a5026a048c5f28c4500d203943d1405186b232fa027c21b00930f3c0708c688087010c66b804905ae0b345e9864a808701241688cd3009e324c0218ce30b4e16942d185a1077a01440ff81fb19da32941bd884b1086200c42781e904b2302c32283cd19b60e6426584c719d6064c07840498086338c65f85a70b46013c64981fd03ca2014458804919da1ff492e8bd300a2)) (q (ReplayFast.packedGroup 6 0x3b440af934b2141013e85e80051da2012479a80e5001642fc0b08527026a103c6d74045801604e485d83c1000a3b4407b80491e6a00bc85e800f1b5e009420380c72bc61f0c3e3887d0f6e21c40fb8489006a144c28d84cf0c0642b41e690c0807f002c09180051da23cd4072804f008a429c263800b00c2051c01f4061a1760ef4002927b1da1013e02290a7001612dc28e90bd009e13948568123026a3cd46d78069081600f406295ae809f002c02390bf096e42f402290a7098e002c0028ed1026a36bc205806901ca058429387c4808b12ec00580eb000a011485f90bb098e002c76881231e6a012c026c1610a01011685d8045098e002c0028ed101c605dc2c88f3523ae56341d887d121690126091800a808b002c022804782463cd2022c14700160014768803f82ba575471f400f826a002e7d08045000a3b44079800b007e06ac3f387d3001e04a40b98f34808b003c7d080051da20524023403f819602f485a8e3f08b6036a007c00f025a36bc7d080c3000a3b44ab48f34801f3e846d780c3001615a40028ed101e642f401f90bb028a01140d580e30fd2063492e8e3f2c22003a022cfa10016001476880f319ee054c6a790a11d2e226485a801307820d6483c8045214e130c15f4045880e030c6ec95bb10d60a84244403f9b5e42f425d90a7081612bc25e8fa10186002c0028ed101e6051401f81ab01c61fa40c6925d2c1a38fa01fc0051da23e8467b81531a9e428444c801306b20b4c83c400f800a3b447d080f319ea003471f8d4f2de2019c0d587e70fd2499492e809b2c1a02141ee8689081a08943de886709e61112005c00b0976429c25b9589095e42fc7d080051da2003c26a84d709a242b402280cb017a00fa022d0bd000a3b4485f815501e606ac3f387e90fa6497402281291b5e58bcad740458fd2223c3f387df217a001476890bf02aa003479a85410a4e60a45718b9d02121024690400f9f42001476880452bba003c023c1291e69011606580c3017a42d46d78e3f0f4e036c1fe843308ae2144856403fa16a38fc22b80da801f42f40028ed11f4205540798daf1856102c34b400b800a34f485d8fa1217e0014768815501e6036401f90b5190e19440058f35025a04a485e8daf1856030c3f486972cca49741fe840b078a011404290a7218256744bc93ea800b33dc0268061000a003c07880b301da06f48f584c1096204b421890a1033e02b4bc4400f800a0124291804700c23e8467b83b107a20f2c1ea83d9214e42b485a90c1005200cc065800f2be603e436a9078809314843828cf700920b341d540498e0a01847d0907901f20d6481f86e900c23e8402690bf04f202ac15290b51c7e36bc0338dd2801f082c0ff800e808f00145ef400f808e41e2002c00f214e001485a804d217e01847d0809f217603ec06580d5098e027420190bd00920ef40989665029e3cd2002c09f217601847d080fb098e013485f800f214e0ef4289887d0fd60014856804f28ce333c71f404f8092013485f80611f42027c85d80fb098e003c85383bd0a2621ec44783fd084242f409498291e6901260308fa1013e42ec07d84c7001e429c1de851310f2499443d8005215a03546d780c32b7642f46da90b50092158ca33404981aa01840268e3f045e5732007c005215a13f40308fa1013e42ec26380d5001e0ff402490b500de013c5e3406fb13214acbe9805725a5012607d80cb0139003e00290ad06ca13d40308fa1013e42ec07d84c701aa33dc5c786ef009242d4065809d001e028c03781e0814736bc20384bf2179012600290ad28ce003e0268061045e03bc071400580c23e8404f90bb01f6013426380d507220edc289887910f6213c92e8b87072a429c00780a3216a01240028cc50a5501267d083fd083e26fc6d74005814642d4263809f21760edc06a80611f4203ec2898879109e0e541b08b87214e0e6c43f8049000a030c05e8daf0f4e38fa024c1f70bf2012486080132b3a08047fb40a3898e035404f90bb076e01847d080fb009a42fc2898879109e0e6c2e68b87214e21fc42a839122f233dc0658413090e07dc2fb90c115ce44aa04fc4c701aa13b4856809f216a12dc25d90bd2bc2429a04fc51f00c23e8402680a3013e032406180bd01b640fc6d78e3f2816015c3d390c100862efa051c51f00c23e8467b80f920f2028c5ec409f89da42b426380cd028e03540308fa1013e06ac85e87e7096a213c5c390a6819b01847d0804d217e038c0669794813f051c06a80611f42013485f81ab0fce1fb493288970afe149c79a8187030a428471f8853013e0ee412b90c100ae40fa076c04d016603b206ac0d508660134077945101db510c36240db99ee032406180bd207e36bc71f87a72a661064211864281b3032c1e0966481ab10cc030804d01aa42d406c822f01c503660308fa1009a42fc4c08f35029e038a06ac0611f42013485f843f1c7e038c066c15b029e428479a82d111324b4a030c04d217e033406a90b5024601842198439087e42b471f84f501a205e49ed92c90a8e238cbc9406182463cd403090bb01aa42d41e08139026a42f46d78407018e497caf140d5a46e03bc066c0cd2b9e3cd402690bf01c60594c768e3e819b05ec0bc8e3f2b9e013485f80b3009647648508147026a06b46d79789232a093c85a81a307fa) (q (ReplayFast.packedGroup 6 0x16a2068c6ed01c6585cc438123026e58640d78071247e1e1c06880f10bbe2e32022c17302461c4c2b2808102e603c4b0b98871a2a001cb6f9765026a0bdc02241738102038c0ba96df2eca0aa40b941758e165b7c0ba8639010203c43ca988f01c65d94154853d28ea62b20bac12b247d059ea5d812b02ce1c4c03c808125d6038cb6f842d2eca05ce07880ae82cf04dca5d4079a976159400386ed1a864bac07a867101c603cc3bf87830f0e01e468a80f102cd01e63a88671091616c437680f529760c8c35f85651a86038c0788be900f209cc06782ee81e703cc038417189c610c2003cde70aca001cac4416daada1baa0b3c75113e204dc095816d17d204bc2cc4165894604ac0d0404180825b7a09fc6f5027d0586389920a82bb0cb4a4a415b82662a020accb950a56296c9248b9882ab3674009415387a610720a8cacd160a2d4c1328a48829f14ac598832b15fe29cc5e5967f166104b6196826480bb04b402e414d855205620a4c32701f904fe2f98416827747bc09cd7c31189043614f86791206241c459883f234230241af835b0786032c105972a82170cb433c94170eee52841af835b11860f8c03d80f90d3a1a842fe85aa80370ffc00d81d280a3120c37d81890936014426e953b09bd0266196810a80bb298404c86db0bf616e40868333128651e4a3893e31a16240c47f82a305420bdc9439137146624a42db805d0fee23240e781b5060504364d184051349023e08680a7011d04c6a979802825b0a7c92485fb28f20a4c085c3331395042601f87ae820f197c47e40fd86221ec207ad20f01e704aca5d40eda4861de2032c6fd00c903ae080830a81d36034aa785d081cb08a40e486b51069037e195967a814b1b4c15c80a481bb1d7c3b086ab0d5a18a4299830881b719ec8d04095812a2a0206cc9b101b2354c34c908102a63af206cce9f02a64082022cf13204e36248159029008a3a7a06bc73b268d03566e689032445034e79d8f370d323c5a066d12f291a092a064c3f90045007e34a801e818f1bfc039931e818b19c41b940c181fe5f5205ec7a12469010688581f32d1e586c66e40298dd221a438286330e85009e0138025017a361c0148dbb008254dc25d874519f614aa020c041017b04f40024041804a00a46dd84c30966009c6c38bfb000a04dc02092170e0a4cca020c025017a004c6bd8005004a04ac6b0802500820d5cab48db705a2355205ec025002602f46d380c106b235ea060c137000902f6009813d026a5e8a01fc03f221608cc11b96be817712842ec40398aae00e4adf40b3887e10e472040ad85725fba051c9a913922792004c3bf0011028637485ae813f2ce42bd856d13cd02767e68fc101423a2a04dd291071a19bc8f6842f07ae512a042c6650fc50156acb805480df0a4414b920880db0fb418740698dfe355a033c22d068a4f92030c2a9027d015e192800480ab17a4b3785e2809f377c86f83b321d901364c389271291012e1cf9792809315cc09d40479356084a005c46900150116266804c807f0d24146401f87f6007a01ec333050900ee1db831c802b1d3c6a8400f8d92352a005c0d31035001600580470016003c85a80df2b96001476880e5002a00f401d90a6807b003c85a803f000a3b4425d90bb190e55dc69e8401215900ee00581351b5e01a409c90bd002a001476880e5001e42d406f80450f7e1f7c0838527217e00f485d83d5007603a201ec00f216a002c09a8daf027242f420580df007e0014768802f01ee55dc1de90ad0792114c01a803d074d01160028ed1166e56ba00ac00f216a002c3ea925d0fc2005485d83d5097612dc85390bd026a36bc03480492b5d0056005804b0faa1f840028ed101ee005471f8045214e0ef43ee8881108a039400790b5009e0f5c1e490c1215a133c02a8cf90bde145a027c7d50fc2001476880f7002a38fc02290a7077a00a43ec800b001e42d406f802f006a013c0fb9208809f1f8400580eb0093001476880e500d200f40838527217d01160028ed101ca003c85a800b079e04d46d78069008a42f40838527108242fa022c00f216a0f3c005841b248d00560058015017603aa00ac06d000a3b4407b87d90f9e1f54072800b001e42d406f802f2aae093c00a903f00ae4304ab58ff7042a00d41e783c9214e42b4014836300aa25fc3d285cd202206c40fa4015800a3b4407b87cf0016003c85a80df2b2640445f390c1078a082454280ea801f00fc00580051da2012479a800f0172037406880d7002638fc6d7815d002a42ec07b83c1008a10cc21d90ad2692429c02787d50fb249743e78a852b160a2caab404f80923cd4007800b01a238fc00a90bb000a3b4407b815d27f501160028ed101ee509200ac0491e6a002c00780d101ae308c6d78e3f08ee00fc0028ed1097612dc85390dd28d610cc21d8f61215a0d84ae3400f801604e40278e3f0182012479a80051da242f400790bf0a4e10fc5bf400fa17a013c71f80c100923cd40368045000a3b4425d90a7002a003c6d795af2836096a00ac00b009e38fc0248f35000a3b4429280152bf603aa00ac00b008a013c71f803f086610ec2cc8597215a060c00a404f808a001476880491e6a039423b800b027242f40278181026a12ec6d790a7085201a4af387bf0fbe018408385252b12367a030c00b000a) (ReplayFast.packedGroup 6 0x41e03b83330662041c1928a1123122aca083c32d01d901de3ac8325020e19e43b98131066604d403b86d72f1e0494097413586662c443ac86790f422bbc1da86e1024a5e3a03bc13106661d6419282b70eae197c33c813500ee04fc37d8d112cd504fe1998b1100a60a7c32f867915b625a44b58fa50dc20bd417988f50d4a531c954880d316a541209ac333053e19e4a498c1d0dc215ec2d68ada8263041c071412f8f3a0ed2083c759064a043c8ee833f279608e41da83130f41014e0838325044a088c098812f23b6014c4e14131820e088c8ed8053142104be11191db00a6274c7d288ed27962e4c88b8117002206449004053820e0c941998107044e08ac1128635053e197c33c812f1566538453d893d127e2a3419086a5298e524c95481a70352014a097c679066604948d189031166197c14f8907107e0d6c03d835f0352069c51691a10786203449988ff0f56472445693cb172603fc08b812f0baa5b3c3d987b510520be47d28ba30aea14d41f2849f0f4904be5e48fa515e9049635386f927962e4c08b8bc9174215d46e84107845203b61918b1e818b1dcc1918a61020e277c06280ec820f2c7c1ff92e5168a2e54338855b032d0416114829f2b0219f4083883081db27ac1ff8a1281b3238c1da40d18e061b943a8860901a2467c27884e50376301c68240d18c12179cacb919e813b033c367408b8dca02ea02fc08b0bc1017615a83390609005e2b2812b002d0156336855f00be34b2005c04100160d1c17b80150082002c36e8b23132228f4585829f0cbe492433d813f163e2c84345870730c217acb3686f72ed22c4a00ac2f70082002c00a89910dda159402a87092e965e7cbd99653064e2a94ad580ef000e10f202ac00b0e2601042b2937905ee00544c882b50e9e1b7402a94bb00ba03440ac8bbf013a1c6414f865f027e2e9a068d291071a32d4a74877c80bb015400586ed008226443458707008a017202ac00b00821bb417b8015056a1b7402a868b0e0e017433698610bd65d7c06c86f701a25f8206cc10915290176005871300824de417b8015056a1d3c0ac805d013b1b745c28ba90dee126c9c4405d85ee0054baf871300821594376829f2492001cbd98149154101560058713008200544c88055177e1c645d48b8116d22d1437b81c080ab0104005801513221c4c376937905ee08a43a7866d2ebe015454e8a8f154a2a5454389db154501561a686932dbe320c11e96a72abe07ac1ef830c802b010400586ed26f2264452d8a5107c62994b2d8a272e9629542b58c83002a19b462c8109125e22ac531401580160104389937914b61594532965b144e5d2c52a849b0dee0d3c00386ed14c203f45df85a10029011689f970100a9010636e80450de60bdc02082b5065a52dc40e82c2808301040b08a3c80830114be386f300165e645408041013a521a020c00b00820114bcc97c71502036417b86dd00ba090ca00867f0d0a2c8450b8b0e80bb011417b800b2f325f1c54085eb1eca2c8402080d92446240441086dd00ba2c7a06cc7b90336192204ec5eb0bde1292022c713008a19b4133408da4162ca203bc71102ad0116389920b011a1c4c9058b2914d603645d785a10e2601142b2804102b20bdc005809d22b21c640e686651866229403b82290bd6208c406824b01da2ce401f816e81db4fbc20586750bc6565c7ae8fed035a35e206ccbaf176e0bdc36e932101a3237c40f82c2813b1bc417b8c33114a20941b788e7184a0492046c2b5165101de3a682f70dba1bdc24d86bb104a30cc5d740458e2619c4133404180161b74389856524165f5c2c581111032128c4fc838f30620f6c329864707f20fdc2b482f700820114bc480770e9e0ad41968a6b171659c43358229176e168cb81868129021eec40e84c9175e61a4a574077864e2ca458985071206359cb388b20808b0bdc389800b2416051c36e804512a62ca44a88a3d16261bcc342850701da1c74483829d0532143c286883f2be60d72022c6ed0ea21d3c0a08a6b019e19ac11496670b5e20c43879707176d01065b9818f1615002e02280410016017e0958038808b0114389800b0f3d01768cf81c5058d011600580e30e261594905932d02b201145d78a6b2492053a022c0e325ca2c7c02e8b2280836144005cbb3001629940718b23056a325c5a8882e80171c4c2b286ed01c61d440038167008a03440208323025604f403880f100be31945f487830eca05946f98599001604bc3988467011a09cc9f882e5026254b4a8f803503ee06fcacd861b0536027202fc0710aca038c3c387890f164cb48c58d370b3264846f984670026356cbcf935d0c290106389856530aa038c0b3804501a248fcac4878700be01dc07880d90c8218e41548287041e0ac42e792170082566c50782f71b4503662ef8c4280ef1594ac4877f247e190431c9855000e1bb43a886eb094205b40db8b8f02a61e142f488852b365d94154903c80bf038c02280d10aca56243c381350dda01dc02f80bb0209017e38980450aca56243c380f100be485c256405f81e21c4c071804501a21594ac48787026a01dc094877f00be036474897b12eba0e1a06cc713008a038c0b380d10aca56243c38df330aa54bc2e782f701b1017ec2a9765262e4ca4233805f0b9e4cfcacd903c826b159403881451342)))) (q (q (ReplayFast.packedGroup 6 0x2b0a020c041001228da020ca6722860024020801b15e50106020800915fe00248a1858b13ae01542bd8b8480ab162c38280092286275c195822915be1bec3bc88ff226e0c0c15985b28013162c00480e280731bec9af40098abe028c04c858b00aa157c099858b00b22c8c01c8a652c2e07740d2832b056a10cc11483031062454c943880d10722ea41c2835f039a227c130912f04960bcc17a829d077e326c00495d51c1100e62af80a30132450c02c83f3056a0cac01c83750ce20174114830310624a1c40680cd1751017602c8a6480730cac2af80a3013204cc2c5805907fa031402e869500721e9c12481db14ca0cac15a8229060620c4943880d00be2ea202ec32b056a0d44380830310624a1c4068ba914ca4564897824b08163eaa01cc0390d2a19343b2805c818b0cac15a822303720c0c4189287101a2ea4532805fa2b244bc12581cd08163d7202ec0390abe028c04c914300b21d440de95530e461cd41d580ff022a4c4c02f931b0ad22ec491789070c6e29cc9348bca8073157c05180990266162c02c932d007203fc59182b501c62ef45328ba900ba1b8c40740398146157c04c858b0071030e5de8a65025a2ea2051c00b0a5500f601e80a280b3299c2c5855f22860164061800b018a14ac53580df00aa2eba062c0c3136a08a4005852b056a00e402a80ff0576284a061c55f003602ce15a80e314aa15ec30080ff007102663cb853a80b304cc2c580590166002c04c813315020a5415480130f2e2ca2059ca810cfa0a54154877306620d44009879f147a00c4818817f24e2240c9ec405981661dcc02c40b38266002c2958b290f2e1624982409994ce2cca02cc6950abe450c2c5813300160fcc3a8867900b20a7c29580e316260ccc466857b0e0a026460e80b3120617ac1788b21250e4adc2e880250cda318c4c78a2280b3157c8a1858b0266002c52089a5066602cc59080590bda015453040598e0a23641c880590b6502ce7b285eb147a026614f865f19a228b202cc55f0da6442c1f98545057201641b6836f0a7e15a407f8133010e23fc89b8099263628f204cc55f0da662541f9853f0ad21514020808711fe44dc481928701fe162c099912f2636026402a8b2a8133157c36998950082162c02a8024810f18dcc4e8bb080db01b404c89d906562b1a036c00b00d901062c581330a5600e4989804101fe15a45798ac3146e026432740838a5601045698af315862b241f88a3680ef431c0598e4308864312036c3a5143a0ccc1958b3280d7155403640638ab21b3c15c82ac80a74b7c98b8c6480630044031803100d6014c12783b518621d9c3b28b47032e6052018c0530022018c01886fb0d6601dc12783b5044a30c4198806b0ece1d94041883112060c0cc4e8569010d020e01886f100ee0894198865f0cf21d2c40688b3271e0a3c51591a107b61a3404184772fc900c6198867923460cdc4818031101a091c03b8331053e197c33c91a3145a364c88d89030bfe17f407c880d116628ac59291a080c7093c1da877300a630c403b801107fe1d2c33c829f0b42018c4818331234a1becc4e85690f3a021e1918b211616502c5894063844a203445b8a2a802301ac02980c3181217f433c91a1049e0ed43b9879f0dca30c4031801112062034b3c8aea80230894198829f0cf24694c4e86b301da0042031c24f076a1dcc3cf870500a6030c60485fd0bd619e48d086e500ee0cc432f80c52772041c48188ff01ce203414791c910560adc04380630caa59e431c8499063e34b407f85490a5e2b42083c24f076a1dcc3cf86e5044a0cc414f8679234a62743598087161603b65c883ff282e09c42268d64818b093c1da87730f3e1c140618c090bd6014c03b82a9044a0cc414f80c501ce469435986fb16c2352434691751172587441883031581039e33c807706620a7c32f890311fe241c4068817051e44dc41f96792e521a340c58abe818b093c1da87730f3e1c14198865f018a240c14786390aca34b2062c2ff018630242f5824f076a1dcc3cf805300ee0aa4198829f234a627437d8569018a3524ba081ed22ea09340f8961d2a16039c08f80228187093c1da87730f3e1b94029807718620cc433c88c51186202488b957d2cf24694c4e86fb0ad2030c008940b2a1604cc56040118df61bc433c8b21056e0044b4a8b970d8e2e0a061c6fb0dca03140618b6a818b1dcc9378b0912c615da061c7731616021e11d8655009501de11283310b42197c33c874b00ee5d4c46288c32246445c409989d0882626a03bc2250662168432f86790e9601dc481989d086a10fc8918815245901de1128817246610dcc4d406b8ee6093c0974053804a014c3b9879d00090096029829f0cbe19e43b98077065a08a45c882932afa0ffca0b94a106be0d6c461800500d6030c07c91a10f3e1b94012936d010e257cb59407780a62c7cbae813323d60aa40c88053053e1dcc81d86cb0b35014e0838053053e197c33c8077018a051c0768b912afa0ffca0b94a111860d6c1af806b2342032c07c8425010d03b60768076824b307448182f11166303c56e40d5853e0a4c0ae801b0bd60bc456e40778ee604bc1928077132a264c0838053053e197c33c82352796476c08b8a1117262e8c0928bc90aea28b42fb85f5228a5eb406a802b183a06a407c83e11f0d) (q (ReplayFast.packedGroup 6 0x6e14f85650dda051c33c877300022dbc0e1801b07fe2e44abe832d1072627460e835f11fe043407c91371296580498d401b80b22c4c38280ef0336147c01f843c8023038c0a5833325ca2c8c5898679053e0494c4e40018aca000426380090022007400d802314d628f452d8a650e961bec1918e530366126cc0589b90c820e3c4808189139e3012011c01b000200742b284c70012008c5cc8b23177a15b41918e5303661bec0068657071e0f846be931d1549008e00080110036007438984c700120a7c32f802300561bec33c91a5145a240c4808907250e20344598873107e24cc8d0835b06be0f0c17a82f30196009458d89530f72126c0869683249a1374028886d0e825cb2012c29f168606cc012838f039a61dc897402b8aca131c59483231ca61904004918d263a2c1a011c01d00221594193802316520c8c72986412275008e26383270cbe0a7c00486fb0666038c57d8b1b2f121ee4c05802b120622cc60485eb1eca2c84b5b8b1f2522467c3958db28037000400e80110aca002417f801b064e12a4bc4832b065a038c5cf8a6b0936008c9968baf007a02d401c4023803a29ac11480110e9e131c0118baf2d6e00f401ccbb7142e2dca011ca6b0cbe0a7c0048b9f2c5a2edc2d1867700460714395921916e60d4c4034023b0aa365489f88c531820e3a00dc001003a0044004801b14ca2e645de96670ada00e200dc0010e0a1594008801d00b60ad4263800900362b845358a5b313a1bec61394b711aa126c07588ff144e20e452b80e3226e01741a491e12c5a18d4531802305e21cdc1ad919f125a1cac5284023ac5a19b41a480090ea202b4b998c59243e0e2401180a7003e165c528848d00ed006e2b29667045259ec00d883100ba61540828a23155619dcb168bb680bb2ebc00d8a6080b71c1499682b50e9e1bb426380090186016c37d801b11aa1124a418a5a80b729ac1328bae803b00442b286ed0dfe1e5c976913103ae18e49818569006600741a680e2803b1bfc3cb81d7064e4cb4471801c8067159419d83230f2e4cb437692ed1646017458f80070c4d0076004801d148a289c52d822d2e490076004822904ca2e54b928b44802315943768009146e2b8c24d80110dfe1e5c19d92ed2262075c1918ac90c720c9c56193032eee08a42b4967501c500462b28aed146e131c579801b15860c8c5a180112eba29e2000c52b0016159437684c70012017c51b8ae3053e197c019832300b208a400d8af3000e03643b28001069601b44549199226e231c91296cf00b6038a000c05f0a56002c51b84c70aca00cc191805900362bcc003822900122b8c3a6865f053e1d641548a79065219f400080e313220d345699045208e32a41f1801d0a1a143c2a998c32596019c44986031509000633e83290e1608a424d8bab0ade4894467967515a620c48df8ac900021a4445c8bbe80db14ac0058a3704520024571849b2dbe15a403680e300f20cacb3a8ac880db0d2c295800b098e2644569983300b72bac08480fc806714ac005800900be2b8c3a68a37053e1bb49b6923f30aa612c564864115d20f842d085fb2cae01641149691318620c433d922515a62644071402f806600bc26f4055812a2c0200acac100162c5a004c13300aa1dcc00a800902222064031808280ab00549bc801502222bcc00580630a5500f638c826101d217ac5558f65176d00763a7867b045204ea00ac0f50266005400e8aed15862b2451b83ff15e5007600a8133001200745328b49177a2c8c1f88b6c803b002401e8133003a005404186e500aa2ca45a78a6b16e6599cc3391ee80ab04cc071803d001219e402a91a11186445cabe98831615015633c855f0266038c0048751147a294415a80b30afa331c25380ff00aa58a200ac05b002a017e295800b15d9005602d813300b2016c01e80090e9e017c114829f0cbe14ac00a8ad3159219ec8fd83dd0271017e02d852b002a28da02dc01d0012157c09980e3007a1b943cb86ff30e25de4996865700b601cc11885eb00ba01b45228a512f0a017c11688e3144d01b6114829f00da017c63c406d95a609945b4405f8e9e19ec1ee97c30d3d01765618b01163e28f494d809480b71e5c99686ff0dca05445918797265a29943cb804115aa025c4718a7c80831bfc3cb86e504ca2ea200ec55f026600f400497d129e224bc00582b52cce14ac8a986e5003a1e5c37f932d26320c645d4401d801224bc01e97d1026653c4b33922f120e002c29586e50abe038c3a88a4d0082129c1ce8703003a15a4043989d01a235d402d9629022a01741a880cf0746442a02ed667245e241c00b8ff1039a09ec5ba405b894e1b943a8805587f20fdc0f0401d80125f44005852b0dca00f409994f1125e293402084a70abe1d4402d84ab003a0782020d667245e241c58e81d3313a02fc5e68b62807b002402a803d0b3e005c0204055864e015437287970dfe157c0eb405581c60154195805981462b0a02ac323008319cc01e853918c60c9c004804101c60cac199805501461b9419d8d2d2f36293431c8641091a5ae40998a430a522cba02ac13315850106071832b065e056a01ecc8f09460c9c0208055064600f202ad1072876191cc2c404180825b7c191806c80830c9c0048143064600f430b86530c8e0fe4bf689128013157c02081330012) (ReplayFast.packedGroup 6 0x1bfc3c78691273215a42f580d50726019403985ed00d21cf45a286d710be3282032c6ff0f1e1a4406880d50bd64e6498f850b00ca2e642c6888d01c503562f58b6d00e617b40348b6881a7034437f878f0d2218e49cc8569159648d4069807315462a3c1c980d5226622a445791c90f56219c6508a8701ba510406f986b21e2155454e40df81a2034c03986ff15961e3c31c8647006648d45518691151e035489988a911421eac9cc8569072622bc4338ca1150e19d432d9199118e1a6c23b80df1542152404d40dfa6de1b7cb62947a81bb00cc03490f5154262dc88440d58bd617b40348aa081a71bfc5658aa481a34e642c980e301a24e642c986ff0f1e1a44565805327b6048c5f040d1a732164c3a98450819b0d0c11c831481974f1429540c98dbe07341b540c597622db40288a6517322bb437a86d9056a071a00ac0153109030e02d8012817f0ea402d40bd91c607ccad4837e8037006c2b98b1b153a258402640bb8ab2235a052c0bb01c602f45358333146e02fc51e800b25ca02a402c8a5b0ad21ba42ac80a5073902fe37083330b5a5aac295826b14c21bcc17b92a9254259ac53182890d0e305451340bd81c602ec5358a5523fa23fc3d580bf14c902ee07180bb14aa02f404e8a3c817f3e9451b40bd802e0674522832b02022b3c47693c1255603744198a610a921eb4021809b07b60a0205dc75301c602ec57382b3017a005c5328a3d0cb60cac08089ed146d02f62d680bb813a02de02d800a802f296c05b800f801e045c2ac8341002d003e05d800f144e28f41938a37001659a43c3866725fe291205dc70b001e5ec40718a3d14a2289c116979f14ca5c6457e8814801f5f6c07180bb148a15741f68a552dbe0d2c2b48589013a29945288a3d0cb60cac51b86e11f460ad49a288f301fe1514b44800f14c502ee07183fd2dbe0d2c2c4949b013a24bc51e832b004a426a05bd37914b502d6564854b15c502cec1382ae816318441c196c2815b0cbc5404087a27a23d447988ed101a20848a980872ccd02a686b88ff27fa48ac89a409d813a238c98e93cb293a066408981ef0625027604e805b014f0aa4054409d813a029c08785ad01e1029e1a082e681471cbc3b7409d86820aa4385809d2d4a560c9de81270226043c05b979f1886038a04ec5ad02321e0404e8737002a0d0438582fb05ce166415b82ef02260b2409597e6813b0d049df9775021e045cbf8409989220aaa04bc8b3101a0a7c31a862d07c60f9cb5191a12e6e46fa046d65911c62a02045c0730dd202263a180150e79021e1148669048a4d5a041c01d0015020611a91db172501e60e682292cce570c9ab4077973232cc5c24075860e2e3434c807500ee37ac0af837080ef05a40b18e7280eb2e34183869900ea034a000c001017901c600097dc80db000450c406780021dd2030c0012db1017e0008a2e80bb0004962405b80021e8202cc0010f31015e0008bac80a300045dd404d80022e72022c00115e101060008bb4807f0004593403d80022e2201dc001169900e60008b70806700045544031800229d2015c00116cd009600083248047000451d401f800229a200dc001151e2c2c5b8896116d9005600a812b00c5005e11c82e107ee032200ac73904c61c942d9801507020ae404e8559022a0ab200ac7250b66128c00e8017002a1d5439787390e6e12fc9bc8a67057a09a49a4801f01fe045409181290046523c29f87870f06006c15c827e8037000416587fb05660bc4389848d01c60becc3c8025016e093cb56822300aa0c244179153104220e4195804d06b6427430f801a804b123405882051c61008e00b873712ea027200fd20f2bae0d9c31f85c4803b00043ce401b8076493407d80f71cf9005e10b934f0e4a16ca00ac11728c20c52008c685313e5a52005c00100ad00263778044800f00043ce80608003001c005852b001200043cb80110c72360c8ff801723cd004600487972261001e0038a36800300040038a548013001c0008a55000e0024295800b146d002600480070116007451e4009800e002452d80070022038c04592e5147900465358007800200440038b8b002a006c0518af280372ef437685650a3e4cf41b7875115ce0acc250800915e6006c5d7866d30aa4cb4082838915560784b16801f1b8d00565c5808d01162ca2003c001000e005401986ed0176016200ac03317660052003c0010046001c0518ad8800f0004011852b00160bfc2b286ed00120094015858f00e228a45768007053e03cc99e848d2fa204ac81b96b1011100ae00080230a56002c0408aec804b14ac0058aed0b261c242508007229d008e2b28797067661c431c93030046360c00b40238dda1bfc3cb81d7064e4cb4011829f04be0bc456c82c11701008e0208ade8037073437192408023004400087730036008c591808b1709008e90580588037006c0718aed001614ac5c2801d847e4d9200dc00904d90046000801b0dda009400e80110016008c29540258ee62d0c905808b00625d7454a40118dda002402c80111635006e00486ed003615a4bcc801d001614ac01193650f71008e2b280d4803b1dcc0e1829f0cbe00245618ae3129608a41ff94a107c6042c5648ad300862ba200dc1470ee6006c00e832715f65e2200ec29f0cf26274481880d102e24cc08697291271))) (q (ReplayFast.packedGroup 6 0x2746f380910dfe492cac186910ea6005416882db00dd0056071809900d60bec00a807f026e26b200ac0e3002a4d2c035849281335c9c175402181c60aa4013802081231bfcac182d90ea6028437f9583059e040ca3b4085808a00ccc66803e8103040407240778f0e0ba2037d477005101ae035806f01c60cfc005406f828e01ac91b8099067a002a035c00300d600741a5976480d338c44cf806880d700744c8923701c6027402d87252b0601ac29e8015015d01ae070834b27d101a6a668e7c80cf1bfc081989880cb002ca2b83b480b347043bd405180b60362023c037062e131201ac6d92f7d00be04e8003003a0ed451340278006017c14f80a480431e1c0a3903b1d422c640b595d88023093c0a64009869602f2001c003177a002404e8b2280132bb401382b500a21b84004802f02024dd2001c02f001215d4028833300061d6c3bc86b1008d000e0178021066600242ba805125ca2c040018b2b00224aac68488ed1642445c9d591fd1505008602c88ff0f560144004802f0aea1d6c0108051255601940338687005e00242ba814700690196028802f001215d40a3808100ca19fc01ac0350149019e5448003155d01965ad800317890086353802080b300bc004857500a24eac19991fd019616b4c778a98808f152c5e887ad25c500d60288669299e02143708046805f00bc0718035009f164c80e8066806b038c017823b010500be071800900a22e14013849b005e2d242a58035177a15b497187ad11ee1d8201ac051001200bc5a4854b170a126c292899100ee4b8c3d688f700a200242a580270ec100be028800317521b7c017809d16460084576878d14c900be5c2802f021e00749e580a6805f01440018ba90dbe00245de856d004e0144254882c801300245cc96730e2200bc01a85592ef100d62c2875500b602fcac18268805f038c01a8559228600ba01ac5ad00b614ac17f8cfd01c601440278034805f01445de8aed16da2c8c19c857d015100265cc8b85001200bc2ac811c805f4de40288aed177a420c5914009805e014c0048b3100ca2f2c57f8051255623b48a98a1b0656016498d406594360cac028800316be199c57f86e1056a4d1402cc0ff01750026028800913c2420c4eb400980a215ec8fe88ff0f564aac02c8009241e000c07f97d516550166028866722421d7429586e100c60304562400980a20ddc58288950011014e08b80ba809f0f1c0044047959a000c57b4035822e4f2c110402f81c60274591832b004e2bb415a80510dc25f7c9a28aa501fe238c031805a804f0144330939d00062ea2010c0510eba34c4001939c801302940284003808600840019311227e4a4410c8d392b2e01dc013861d0012165c02c8d2b0e1e1bbc1b485af0962026a004c7070d160022013d13f252208640ea802100064c44295838d07ae182c2b18429025204f4a3080c51645000e010806b00ee009c89f92910432569c0359283004217ac0018a5f14de294c52c8e4723b626ca001c027227e4a4469c806b250600842f5805100062b7c5728af915aa0f8c72385a322661a044eb88a9021e5a6496b8a7c800701443348027227e4a44acb928300420714370802f05e2000c163402f80a21b8433485eb005e22a447f8b851882014401a8b7d15362de201ad133236a2f3a017c6e12981009e9418021252217ac028802716422b1458a8a3f161e44cc370844e804f01ac9418021252217ac89f81c500a21d240138669045200bc56f8ae515f22b542d1868122660f8c90d402f8cd244fc0e286e1056a2372013c051147229bc5298a590dc20ad4162924f2265008625086ef0cde44fc948838d0ac6104410c83d9006a0244217863d07de0fac0f040138dfe2b2c19a801301a21bfc5658046802748d40098bb101a201cc37f8d850026034c91a8bb100823184575401381a6034437f878f0d22004c028803900e60e4c01080270bd644cc8cc88c71b82007a013d0f500d217b402b402181a2014403986ff0f1e1a4431c8acb246a558c1d783ad2882008405887452d7a015c2f68c508027034437f878f0d2248d4009944101b9004e05580d30dfe1e3c34880e701a21bfc032854901aa4e642b4878f0156035c02987910dd21cf437e80d30c8e18e43a98713072644cc86490ed115e466443b88c70026126436984df005e03dc8768549004e192c02790d90a3621fc43e87eb01720f5c875842708064e745a4806f2e2102e60a3821f04ee079c05c81ab1f85004e10f86e90e4e131416583d3202e094c12c80132a8e3942029c6ff0dd21cf43c786910c8e2b2c9cc87530b1a575c071842b0246014a06bc6ff3131035605580650a92034437f878f0d22191c9cc85690a1601cc5b6839310ea43d424d80d717321634b1389cc8157034c06886ff0f1e1a4491a85eb01aa0e4c06e90c901be4a9403987530dfe1a442f580dd0c721ccc8fb80ab202e0b2c106811b0b963ffc6f290d88157094c12c80130156394206fc5eb063503768fb83ac80cb034c06886ff0f1e1a4433a8acb246a019486880dd0bd603541c990f12ac60ebc0e58e5b00421d1412c96bd2035037637e9103288243c41c98b6d01be174c12991b10dc22b4a032c0d30dfe1e3c3488563273a019406e80e796da318456940dfa332231c6e08a5081bb44cc45487ab0ec101962b1939d01a2) (q (ReplayFast.packedGroup 6 0x404e8007003a00140524007813a0074018800580ca0012000c001001a00748c4800a800300040038032801b0034003800111c600ca006c007009e01cc000809d002a158c02d82830066023c00c4007801a013c003400d800e000404e8073007e000404e80150e160d3400680510a56596c011400d80020114194822d0ac61ba414a867d2b02236cb7481a5057200940594007849e001c000c00d0002003c00891890002020a008c02f1501003e00e8010801b000400e82ff001500060078749013a2644006801315a62c2c3708fa5056a23d447988ed101a20848a9826f151e0d3cba58b6109365bb45b580012c5a2da403c8a50802726445b2400d801e006c33d809d0e92002c012801700b6003414f8ae316361b8489e8087019208a4a6388f5038a2e54b6985eb22b6004a00dc67b013a1d241f1801b1f4a3004373980f0a961aa40098ac315d24a4451b85eb31a5006e1f1867b013a196c3a488f511da220c005802500b6003437f88bb0042093cba5974d003601542b4801304524ba452a402180420a9c1148a2680432a041128a3c8037196c1f1867b0e9222ec11186ff1166264404e8693069e5d2cba680730ad2158c141801b147a2c4c8df8d671559006e11183e3045229546b3967114c5003e00d800b001e007200dc111013a007400880cd005d0066ba580730d261d4c6419777019e00dc014805a802b00243858019002626441a68071003615a42c6805d004200fc01e8015006608b440080410d16328c418958100890056026803d0936004c00a848d00e21c2c0398693004e222403685350a92011415a802b0dae1ba4377852b00ae1bdc2d088bc80571ec401e80411ade20041c983012189009e32e83f519460102010c9910071006e1a68991220e5b7c33a803924a20f7432e803f007a00cc020874f045a168c1c986832e06448c43388c31152111c8fd82550a5900660278008802b0f741f0802a802700ec00a8013169d0056001800913222cd49bc80150036603c4769153013a2c0400c9581150d006e04e8b010dc2006653b80b5128e251412e4015802a1b845644015ae9601cc59c834f0d265ed44c8865b0e92603c47a88ed11062cf41f1856b30d60fd42a48b470002442cb3886e92471004e00180130032038c00d803b002a14dc199803b0cb64aa46e8857b0afa2d1c59c84ff1669006e071801500761dcc199801b167e1b7c6848dd100962d0200dc333007600542ba85371ba1005600a801b0666038a00dc015064e004c08786ef05da46242f897b70552030a00ac01501c6004c00cc01923120aa200cc773003a055200ac6ef002600ec3b98147002a09d42b48dd1003200d428f8052803300ecc4e88ff0f56006433c801b0dc228d46ce805922a2307200dcdd10075006600c803a802b0054c4e88ff0f5600ec7d28ac8803300d4c074015828e004cb55809e80272c041968b010076004c0548ac88027005459c8b010ad2004c5a3940b166a0de42be8b3d2ce6038a009c03b0cfe004a00ac015003215a42b68b3526262cf200ccb0100761bec3bc88ff112a291200acb0100761a14009c02d1489003e9bc8009801e0bfc00480b6801f0024001809d007e14ac02d809d1586196cabf88f311461b6404e82f72e262c8491a83270119002600780150006004c07180a5001200647d2922b004d0066571804915a50026052809d01c6006454080952dbe2c042cc800915862c8401096b70bd64a4458f4019853e0274012800b049e0cbc56182a90dc2006c0ef400f802a000c00980e30032003c32d8713053e010c1958895107623144a4894b15a60d7c1ad80db2e2219ec23f81a700f65c82021c09d15850066001809d002a196c00980e31f4a23d447688b322a600642f580a5004e010cba991a1150219dc25240439f4a23b48a98027013a1bfc64097830115009e19596668033027400c80a5004a0a7c010903d1eca0aa200ccfa511da454c47a88b3250e1b8404e865b01c6009c30480a5053e531c9da97110c5e00645864027801e00867d288f511661b8432d829f31225c445b540198656478200ac0150006038c010832b0dfe040c37480890bd616cc15982b90ab2018c4c280ff022a0dbc1828047003220c40309287008a024c02b4021813a00fa00ac003013a004c01f80152dbe15a4071832b007219ec02683e30102007a00ac0e30072013402f809d007e3c7401940138006004c00a95b90bd6299c04e8021158600fc3708fa511ea4a1c51e9891276a2c843048b1e8043038c01080e30656009c56c8ae3033a2b3c56488ed301e010c68840278cb6038c19582b51f4623b48a9949101490086022804d007a526441888330f5a0a041f08097003d00562f58a67013a1a440718327069600840338787004e00540198045010a19f414a88cf056a1974310827103b200ea00ac65b03f20052013ca811586318401f4021813a1cdc005401594f22a740808bea8027027401280150b1e01cc37f801300425c9c03b87448043004c00a8a67013a1a4417d80210f0e038c01398872d3e01a2013c02700d601f4090406b81c62ae491b95d500e9009e071802720620cac0564021802a163c0634013802a1d4c01082d10146004a010c0150b1e01cc37f83a0802b1bfc3a9958324965b7c00a802105a201ac1d0872d02e101ae3488250802b) (ReplayFast.packedGroup 1 0x180050002007a002c005000d00060008007014a00163b9801d0009001e00080090106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37761 : (runProg 6 (evenMask 217) (s37761,get4 s37761 0) p37761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h78 h86 h91 h96 h106 h112 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s37761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7553,(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R (R Z5037 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1933,Z6042,Z1933,Z1933⟩,⟨Z2683,Z6943,Z2683,Z2683⟩⟩,⟨⟨Z225,Z3732,Z7703,Z225⟩,⟨Z1178,(R (R Z5228 u48 48) u112 112),Z1178,Z1178⟩,⟨Z2042,Z6370,Z2042,Z2042⟩,⟨(R u53 Z2818 53),Z7194,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z615,Z3883,(R Z7848 u64 64),Z615⟩,⟨Z1461,(R (R Z5525 u48 48) u112 112),Z1461,Z1461⟩,⟨Z2237,Z6602,Z2237,Z2237⟩,⟨(R u121 Z3027 121),(R Z7297 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z740,(R (R (R Z4659 u48 48) u112 112) u120 120),Z740,Z740⟩,⟨(R u106 Z1740 106),(R (R Z5796 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2425 u48 48),Z6798,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3244,Z7435,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7634,(R u65 Z33 65)⟩,⟨Z1018,(R Z5059 u86 86),Z1018,Z1018⟩,⟨Z1965,Z6170,Z1965,Z1965⟩,⟨(R u53 Z2721 53),(R Z6982 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z307,Z3776,(R (R Z7740 u30 30) u64 64),Z307⟩,⟨(R u32 Z1200 32),(R (R Z5292 u48 48) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6446 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2883 u64 64),(R Z7228 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z651 u73 73),Z4112,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1499,(R (R Z5567 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u106 Z2282 106),Z6682,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3083,Z7341,Z3083,Z3083⟩⟩,⟨⟨Z756,(R Z4904 u86 86),Z756,Z756⟩,⟨Z1803,Z5823,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6833,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z7452 u30 30) u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3620,Z7653,(R u4 Z148 4)⟩,⟨Z1088,(R Z5112 u86 86),Z1088,Z1088⟩,⟨Z1992,Z6246,Z1992,Z1992⟩,⟨(R u117 Z2741 117),Z7002,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3823,(R (R Z7768 u30 30) u64 64),(R u4 Z341 4)⟩,⟨(R Z1310 u30 30),(R Z5331 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6494 u30 30),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u121 Z2933 121),(R Z7248 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R Z4240 u120 120),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R u91 Z1592 91),Z5682,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2344,Z6749,Z2344,Z2344⟩,⟨Z3101,Z7375,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4930 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R (R Z5851 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2605,(R Z6880 u64 64),Z2605,Z2605⟩,⟨Z3373,Z7472,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3682,Z7676,(R u68 Z173 68)⟩,⟨Z1154,(R (R (R Z5172 u48 48) u86 86) u112 112),Z1154,Z1154⟩,⟨Z2016,Z6314,Z2016,Z2016⟩,⟨(R u53 Z2758 53),Z7173,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3860,Z7813,(R u68 Z379 68)⟩,⟨(R u91 Z1386 91),(R Z5388 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2216,(R Z6546 u30 30),Z2216,Z2216⟩,⟨(R u57 Z2953 57),Z7268,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z718,(R Z4500 u120 120),Z718,Z718⟩,⟨Z1659,(R (R Z5718 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u106 Z2391 106),(R Z6778 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7412,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4975 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1879 53),Z5982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2660,Z6923,Z2660,Z2660⟩,⟨Z3443,(R Z7502 u30 30),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,Z7576,(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R (R Z5041 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1941,Z6058,Z1941,Z1941⟩,⟨Z2694,Z6955,Z2694,Z2694⟩⟩,⟨⟨Z251,Z3738,Z7710,Z251⟩,⟨Z1182,(R Z5254 u120 120),Z1182,Z1182⟩,⟨(R Z2056 u48 48),Z6386,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2822 53),Z7199,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4052 u86 86),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1472 u30 30),Z5533,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z7303,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z744,(R (R Z4668 u48 48) u112 112),Z744,Z744⟩,⟨(R u106 Z1746 106),(R (R Z5800 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2441,Z6818,Z2441,Z2441⟩,⟨Z3256,Z7440,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,Z7639,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5068 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z6186,Z1972,Z1972⟩,⟨(R u53 Z2725 53),Z6988,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z322,Z3786,(R Z7748 u30 30),Z322⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5296 u48 48) u112 112),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6457,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),Z7234,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z4127 u86 86) u90 90),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u32 Z1555 32),(R (R Z5571 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2302,Z6702,Z2302,Z2302⟩,⟨Z3088,Z7347,Z3088,Z3088⟩⟩,⟨⟨(R u32 Z766 32),(R Z4910 u86 86),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1814,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6842 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3327,Z7456,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,Z7658,(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),(R (R Z5134 u86 86) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2001,Z6262,Z2001,Z2001⟩,⟨(R u117 Z2745 117),Z7007,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R Z7781 u64 64),(R u4 Z351 4)⟩,⟨(R u91 Z1368 91),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2191,Z6518,Z2191,Z2191⟩,⟨(R u121 Z2937 121),(R Z7252 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z706,(R (R (R Z4285 u48 48) u90 90) u112 112),Z706,Z706⟩,⟨(R u91 Z1596 91),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2348,(R Z6754 u30 30),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7395,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z875,Z4936,Z875,Z875⟩,⟨(R u68 Z1851 68),Z5855,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2610,Z6905,Z2610,Z2610⟩,⟨Z3382,Z7477,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3689,(R Z7684 u64 64),(R u1 Z180 1)⟩,⟨Z1161,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1161,Z1161⟩,⟨Z2023,Z6326,Z2023,Z2023⟩,⟨(R u53 Z2762 53),Z7179,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3866,Z7821,(R Z514 u27 27)⟩,⟨(R u91 Z1390 91),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,(R Z6554 u30 30),Z2222,Z2222⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7275,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z722,Z4597,Z722,Z722⟩,⟨(R u65 Z1698 65),(R (R Z5732 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6782,Z2401,Z2401⟩,⟨Z3205,Z7421,Z3205,Z3205⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4995 u48 48) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1900 117),Z5994,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,Z6929,Z2665,Z2665⟩,⟨Z3470,Z7514,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R (R Z7596 u30 30) u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z5045,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1947,Z6070,Z1947,Z1947⟩,⟨Z2706,(R Z6972 u30 30),Z2706,Z2706⟩⟩,⟨⟨(R u78 Z269 78),Z3745,Z7728,(R u78 Z269 78)⟩,⟨Z1189,Z5263,Z1189,Z1189⟩,⟨(R Z2079 u120 120),Z6406,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2846 117),(R Z7205 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4076,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1479,Z5540,Z1479,Z1479⟩,⟨(R (R Z2263 u42 42) u48 48),Z6642,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7312,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z748,Z4683,Z748,Z748⟩,⟨Z1765,Z5808,Z1765,Z1765⟩,⟨Z2445,Z6822,Z2445,Z2445⟩,⟨Z3260,(R Z7444 u30 30),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R Z7643 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5072 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1976,(R Z6196 u30 30),Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R Z6992 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z329,Z3799,(R Z7755 u30 30),Z329⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5300,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6478,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u57 Z2921 57),(R Z7238 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4164 u48 48) u86 86) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1562 32),(R Z5583 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2319,Z6716,Z2319,Z2319⟩,⟨Z3093,(R Z7358 u30 30),Z3093,Z3093⟩⟩,⟨⟨Z811,(R Z4916 u86 86),Z811,Z811⟩,⟨Z1818,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1818,Z1818⟩,⟨Z2560,Z6849,Z2560,Z2560⟩,⟨Z3341,(R Z7460 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,Z7663,(R u4 Z156 4)⟩,⟨Z1132,(R (R (R Z5141 u48 48) u86 86) u112 112),Z1132,Z1132⟩,⟨Z2007,Z6286,Z2007,Z2007⟩,⟨(R u117 Z2750 117),(R Z7021 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R Z7793 u64 64),(R u68 Z365 68)⟩,⟨(R u91 Z1373 91),(R Z5365 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2202,(R Z6532 u64 64),Z2202,Z2202⟩,⟨(R u121 Z2943 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z710,(R (R Z4393 u48 48) u112 112),Z710,Z710⟩,⟨(R Z1603 u96 96),Z5693,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6760,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7400,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z887,(R (R (R Z4945 u48 48) u90 90) u112 112),Z887,Z887⟩,⟨(R u68 Z1859 68),(R Z5871 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z6909,Z2634,Z2634⟩,⟨Z3388,Z7483,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3696,(R Z7689 u30 30),(R u65 Z206 65)⟩,⟨Z1166,(R (R Z5188 u86 86) u120 120),Z1166,Z1166⟩,⟨Z2027,Z6342,Z2027,Z2027⟩,⟨(R u117 Z2787 117),Z7185,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z3875,(R Z7829 u64 64),(R (R Z541 u73 73) u76 76)⟩,⟨Z1394,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1394,Z1394⟩,⟨Z2226,(R (R Z6565 u30 30) u64 64),Z2226,Z2226⟩,⟨Z2999,Z7287,Z2999,Z2999⟩⟩,⟨⟨Z732,(R (R Z4623 u48 48) u112 112),Z732,Z732⟩,⟨Z1715,(R (R Z5736 u48 48) u112 112),Z1715,Z1715⟩,⟨Z2415,Z6786,Z2415,Z2415⟩,⟨Z3209,Z7426,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z958 91),Z5004,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1909 117),Z6010,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,Z6933,Z2670,Z2670⟩,⟨Z3488,(R Z7522 u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R Z7626 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z5049,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨(R Z2715 u120 120),Z6978,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z302,Z3754,(R Z7733 u30 30),Z302⟩,⟨(R u32 Z1193 32),(R Z5281 u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z2878,Z7219,Z2878,Z2878⟩⟩,⟨⟨Z639,(R (R Z4095 u48 48) u112 112),Z639,Z639⟩,⟨Z1495,Z5557,Z1495,Z1495⟩,⟨(R Z2267 u48 48),Z6662,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3073 u64 64),Z7335,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z752,(R Z4696 u120 120),Z752,Z752⟩,⟨Z1789,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1789,Z1789⟩,⟨(R Z2449 u112 112),(R Z6828 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7448 u30 30),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3614,(R Z7648 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5084 u86 86) u90 90) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,Z6226,Z1982,Z1982⟩,⟨(R u117 Z2737 117),(R Z6997 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3805,(R Z7760 u30 30),Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5305,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2176 106),(R Z6490 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2928 57),Z7244,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R (R Z4227 u48 48) u112 112),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1569,(R (R Z5673 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2325,Z6725,Z2325,Z2325⟩,⟨Z3097,Z7367,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z843 65),Z4925,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z6859,Z2585,Z2585⟩,⟨Z3355,Z7465,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,Z7671,(R u68 Z162 68)⟩,⟨Z1146,(R (R Z5161 u86 86) u120 120),Z1146,Z1146⟩,⟨Z2011,Z6302,Z2011,Z2011⟩,⟨(R u53 Z2754 53),Z7031,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,(R Z7802 u64 64),(R u68 Z372 68)⟩,⟨(R u91 Z1378 91),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2209,(R Z6538 u30 30),Z2209,Z2209⟩,⟨(R u57 Z2947 57),Z7262,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z714,Z4416,Z714,Z714⟩,⟨(R u32 Z1623 32),Z5697,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6767,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3158,Z7404,Z3158,Z3158⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z4951 u90 90),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u68 Z1864 68),Z5966,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2647,Z6915,Z2647,Z2647⟩,⟨Z3427,(R Z7487 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3725,(R (R Z7696 u30 30) u64 64),(R u65 Z213 65)⟩,⟨Z1174,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1174,Z1174⟩,⟨Z2031,Z6354,Z2031,Z2031⟩,⟨(R u53 Z2808 53),Z7190,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3879,(R Z7839 u64 64),(R u4 Z563 4)⟩,⟨(R Z1418 u27 27),(R (R Z5408 u90 90) u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2233,Z6582,Z2233,Z2233⟩,⟨(R u57 Z3010 57),(R Z7292 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z736,(R (R Z4653 u48 48) u112 112),Z736,Z736⟩,⟨Z1735,(R Z5743 u120 120),Z1735,Z1735⟩,⟨Z2419,Z6791,Z2419,Z2419⟩,⟨(R Z3234 u64 64),Z7431,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z5023,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),(R Z6026 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2675,Z6937,Z2675,Z2675⟩,⟨Z3496,Z7531,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7555,(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1935,Z6046,Z1935,Z1935⟩,⟨Z2684,Z6944,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3733,(R Z7704 u64 64),Z228⟩,⟨Z1179,(R Z5231 u120 120),Z1179,Z1179⟩,⟨Z2046,Z6374,Z2046,Z2046⟩,⟨(R u53 Z2819 53),Z7195,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z618,Z3884,(R Z7851 u64 64),Z618⟩,⟨(R Z1469 u30 30),Z5526,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2238,Z6606,Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z7298,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z741,(R (R (R Z4660 u48 48) u112 112) u120 120),Z741,Z741⟩,⟨Z1741,(R (R Z5797 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2438,Z6800,Z2438,Z2438⟩,⟨Z3245,Z7436,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3568,Z7635,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1023,(R Z5061 u86 86),Z1023,Z1023⟩,⟨Z1966,Z6174,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z6983,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z309,Z3778,(R Z7742 u30 30),Z309⟩,⟨(R u32 Z1202 32),(R (R Z5293 u48 48) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6450,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2884 u64 64),Z7229,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4116,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u78 Z1536 78),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6686 u64 64),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3084,(R Z7342 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z757,(R (R Z4905 u86 86) u90 90),Z757,Z757⟩,⟨Z1805,Z5826,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6835,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,Z7453,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3632,Z7654,(R u4 Z149 4)⟩,⟨(R Z1097 u30 30),(R Z5114 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1995,Z6250,Z1995,Z1995⟩,⟨(R u117 Z2742 117),Z7003,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3826,Z7772,(R u4 Z345 4)⟩,⟨(R (R Z1311 u10 10) u30 30),(R (R (R Z5333 u48 48) u90 90) u112 112),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6506,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2934 121),(R Z7249 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4243,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1593,(R Z5683 u120 120),Z1593,Z1593⟩,⟨Z2345,Z6750,Z2345,Z2345⟩,⟨Z3102,Z7385,Z3102,Z3102⟩⟩,⟨⟨Z859,Z4931,Z859,Z859⟩,⟨(R u4 Z1837 4),(R (R Z5852 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2607,(R Z6883 u64 64),Z2607,Z2607⟩,⟨Z3375,(R Z7473 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3683,(R Z7677 u64 64),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1157,(R (R (R Z5173 u48 48) u86 86) u112 112),Z1157,Z1157⟩,⟨Z2018,Z6316,Z2018,Z2018⟩,⟨(R u53 Z2759 53),Z7176,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z384,Z3861,(R Z7814 u64 64),Z384⟩,⟨(R u91 Z1387 91),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2219,(R Z6549 u30 30),Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z7270,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z719,Z4524,Z719,Z719⟩,⟨(R u1 Z1663 1),(R Z5721 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6779,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3183 u30 30),(R Z7413 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z940,Z4976,Z940,Z940⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2661,Z6924,Z2661,Z2661⟩,⟨Z3445,Z7510,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R Z7577 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z5042,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z6061 u30 30),Z1942,Z1942⟩,⟨Z2695,Z6957,Z2695,Z2695⟩⟩,⟨⟨(R Z253 u14 14),Z3739,Z7719,(R Z253 u14 14)⟩,⟨Z1183,Z5255,Z1183,Z1183⟩,⟨Z2060,Z6394,Z2060,Z2060⟩,⟨(R u117 Z2843 117),Z7200,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z623 u14 14),Z4056,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1473,(R (R Z5535 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2242,(R Z6626 u64 64),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7304,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z745,(R (R Z4669 u48 48) u112 112),Z745,Z745⟩,⟨(R u106 Z1749 106),(R (R Z5801 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2442,(R Z6819 u30 30),Z2442,Z2442⟩,⟨Z3257,Z7441,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7640,Z88⟩,⟨(R u53 Z1033 53),(R (R Z5069 u86 86) u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1973,Z6190,Z1973,Z1973⟩,⟨(R u53 Z2726 53),Z6989,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z323,Z3787,(R Z7750 u30 30),Z323⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5297 u48 48) u112 112),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2126 121),Z6458,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z7235,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4128 u86 86) u90 90),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u32 Z1556 32),(R Z5573 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2310,(R Z6708 u64 64),Z2310,Z2310⟩,⟨Z3089,(R Z7352 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4912 u86 86),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1815,(R (R Z5840 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6843 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,Z7457,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R Z7659 u64 64),(R u4 Z153 4)⟩,⟨(R Z1101 u30 30),(R Z5135 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2003,Z6266,Z2003,Z2003⟩,⟨(R u117 Z2747 117),(R Z7008 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3830,Z7784,(R u4 Z352 4)⟩,⟨(R u91 Z1369 91),(R Z5357 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2194,Z6522,Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R Z7253 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z707,(R (R (R Z4287 u48 48) u90 90) u112 112),Z707,Z707⟩,⟨(R u91 Z1597 91),(R (R Z5690 u48 48) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2356,Z6755,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7396 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z879,(R Z4938 u90 90),Z879,Z879⟩,⟨(R u68 Z1853 68),(R Z5859 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2611,Z6906,Z2611,Z2611⟩,⟨Z3384,(R Z7478 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3690,Z7685,(R u1 Z182 1)⟩,⟨Z1163,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1163,Z1163⟩,⟨Z2024,Z6330,Z2024,Z2024⟩,⟨(R u53 Z2763 53),Z7180,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z515,Z3868,(R Z7822 u64 64),Z515⟩,⟨(R u91 Z1391 91),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2223,(R Z6557 u30 30),Z2223,Z2223⟩,⟨(R u121 Z2977 121),(R Z7277 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z723,Z4599,Z723,Z723⟩,⟨(R u65 Z1700 65),(R (R Z5733 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,(R Z6783 u30 30),Z2412,Z2412⟩,⟨Z3206,Z7423,Z3206,Z3206⟩⟩,⟨⟨(R u91 Z948 91),Z4996,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1903 117),Z5998,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,Z6930,Z2666,Z2666⟩,⟨Z3471,Z7516,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3536,Z7598,(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z5046,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1948,Z6074,Z1948,Z1948⟩,⟨Z2707,Z6973,Z2707,Z2707⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),Z3746,Z7730,(R (R Z277 u66 66) u86 86)⟩,⟨(R u32 Z1190 32),Z5266,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6409 u30 30),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u117 Z2847 117),Z7209,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4080,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1484,(R (R Z5552 u48 48) u112 112),Z1484,Z1484⟩,⟨(R (R Z2264 u42 42) u48 48),Z6646,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3052,Z7332,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4685,Z749,Z749⟩,⟨Z1782,Z5809,Z1782,Z1782⟩,⟨Z2446,Z6823,Z2446,Z2446⟩,⟨Z3261,(R Z7445 u30 30),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R Z7644 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5074 u86 86) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨(R u53 Z2732 53),(R Z6994 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,Z3800,(R Z7757 u30 30),Z330⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6482,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z2922 57),Z7239,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4165 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1563 32),Z5585,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2320,Z6719,Z2320,Z2320⟩,⟨Z3094,(R Z7360 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4917 u86 86) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R (R Z5844 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,Z7665,(R u4 Z157 4)⟩,⟨Z1134,(R (R Z5144 u86 86) u120 120),Z1134,Z1134⟩,⟨Z2008,(R Z6292 u64 64),Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z7024,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,(R Z7795 u64 64),(R u68 Z366 68)⟩,⟨(R u91 Z1374 91),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2204,(R Z6533 u30 30),Z2204,Z2204⟩,⟨(R u121 Z2944 121),Z7257,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z711,(R (R Z4395 u48 48) u112 112),Z711,Z711⟩,⟨(R u32 Z1611 32),(R Z5694 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6762,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7401 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z894,(R Z4946 u90 90),Z894,Z894⟩,⟨(R u68 Z1860 68),(R Z5914 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,Z6911,Z2635,Z2635⟩,⟨Z3422,Z7484,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3719,(R Z7691 u30 30),(R u65 Z207 65)⟩,⟨Z1167,(R (R Z5189 u86 86) u120 120),Z1167,Z1167⟩,⟨Z2028,(R Z6346 u64 64),Z2028,Z2028⟩,⟨(R (R Z2805 u86 86) u120 120),Z7186,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,(R Z7831 u64 64),(R u4 Z551 4)⟩,⟨(R u32 Z1405 32),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2228,(R (R Z6566 u30 30) u64 64),Z2228,Z2228⟩,⟨(R u57 Z3000 57),(R Z7289 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z733,(R (R Z4624 u48 48) u112 112),Z733,Z733⟩,⟨Z1718,(R (R Z5737 u48 48) u112 112),Z1718,Z1718⟩,⟨Z2416,Z6787,Z2416,Z2416⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z5005 u48 48) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1911 117),Z6014,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2671,Z6934,Z2671,Z2671⟩,⟨Z3489,(R Z7525 u30 30),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R Z7629 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5053 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,(R Z6097 u64 64),Z1961,Z1961⟩,⟨Z2716,Z6979,Z2716,Z2716⟩⟩,⟨⟨Z303,Z3756,(R Z7735 u30 30),Z303⟩,⟨Z1195,Z5283,Z1195,Z1195⟩,⟨(R u57 Z2095 57),Z6426,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),Z7220,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z640,(R (R Z4096 u48 48) u112 112),Z640,Z640⟩,⟨Z1496,(R (R Z5559 u48 48) u112 112),Z1496,Z1496⟩,⟨(R (R Z2268 u42 42) u48 48),Z6666,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3074 u64 64),Z7337,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z753,Z4704,Z753,Z753⟩,⟨Z1790,(R (R Z5820 u48 48) u112 112),Z1790,Z1790⟩,⟨(R Z2450 u112 112),Z6830,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7449 u30 30),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3615,(R Z7649 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5086 u86 86) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R Z6230 u64 64),Z1984,Z1984⟩,⟨(R u117 Z2738 117),(R Z6998 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3806,(R (R Z7762 u30 30) u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5308 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z6491 u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2929 57),Z7245,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4228 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1573,(R Z5676 u120 120),Z1573,Z1573⟩,⟨Z2334,Z6727,Z2334,Z2334⟩,⟨Z3098,Z7368,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z845 65),Z4926,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2598,(R Z6862 u64 64),Z2598,Z2598⟩,⟨Z3357,Z7466,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3675,(R Z7672 u64 64),(R u68 Z163 68)⟩,⟨Z1150,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1150,Z1150⟩,⟨Z2012,Z6306,Z2012,Z2012⟩,⟨(R u53 Z2755 53),(R Z7033 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,Z7806,(R u68 Z373 68)⟩,⟨(R u91 Z1379 91),(R Z5384 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2210,(R Z6541 u30 30),Z2210,Z2210⟩,⟨(R u57 Z2948 57),Z7263,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z715,Z4472,Z715,Z715⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5698 u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2382,Z6771,Z2382,Z2382⟩,⟨(R Z3179 u64 64),Z7405,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z4967,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z1871,Z5970,Z1871,Z1871⟩,⟨Z2649,(R Z6916 u64 64),Z2649,Z2649⟩,⟨Z3428,(R Z7488 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3726,Z7699,(R u65 Z214 65)⟩,⟨Z1175,(R Z5202 u90 90),Z1175,Z1175⟩,⟨Z2033,Z6358,Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z7191,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3880,(R Z7841 u64 64),(R u4 Z564 4)⟩,⟨(R u91 Z1429 91),(R Z5409 u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2234,Z6594,Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7293,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z737,(R (R Z4655 u48 48) u112 112),Z737,Z737⟩,⟨(R Z1736 u42 42),Z5746,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2420,(R Z6792 u64 64),Z2420,Z2420⟩,⟨(R Z3235 u64 64),Z7432,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z5024,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1919,(R Z6028 u64 64),Z1919,Z1919⟩,⟨Z2677,Z6938,Z2677,Z2677⟩,⟨Z3498,Z7540,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7562,(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R (R Z5039 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨Z2690,(R Z6945 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R Z249 u14 14),Z3735,Z7706,(R Z249 u14 14)⟩,⟨Z1180,Z5234,Z1180,Z1180⟩,⟨(R Z2052 u48 48),Z6378,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2820 53),Z7196,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3885,(R Z7852 u64 64),(R Z620 u14 14)⟩,⟨(R Z1470 u30 30),(R Z5528 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2239,Z6614,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7299,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z742,(R (R Z4664 u48 48) u112 112),Z742,Z742⟩,⟨(R u106 Z1743 106),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2439,Z6804,Z2439,Z2439⟩,⟨Z3246,Z7438,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,Z7637,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5064 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,Z6178,Z1968,Z1968⟩,⟨(R u53 Z2723 53),Z6984,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z310,Z3780,(R Z7746 u30 30),Z310⟩,⟨Z1205,(R (R (R Z5294 u48 48) u112 112) u120 120),Z1205,Z1205⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6453 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2885 u64 64),Z7230,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4124 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5569 u48 48) u112 112),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2295,Z6694,Z2295,Z2295⟩,⟨Z3085,Z7344,Z3085,Z3085⟩⟩,⟨⟨Z758,(R Z4907 u86 86),Z758,Z758⟩,⟨Z1808,Z5837,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6837,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3319,Z7454,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3633,Z7655,(R u4 Z150 4)⟩,⟨(R Z1098 u30 30),(R (R (R Z5131 u48 48) u86 86) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1998,(R Z6253 u30 30),Z1998,Z1998⟩,⟨(R u117 Z2743 117),Z7005,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3827,Z7776,(R u4 Z346 4)⟩,⟨(R (R Z1313 u10 10) u30 30),(R (R Z5336 u90 90) u120 120),(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨(R u106 Z2183 106),Z6510,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2935 121),(R Z7250 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4265 u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1594,(R (R Z5687 u48 48) u112 112),Z1594,Z1594⟩,⟨Z2346,Z6752,Z2346,Z2346⟩,⟨Z3103,(R Z7387 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z864,Z4932,Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z5853 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2608,Z6901,Z2608,Z2608⟩,⟨Z3376,Z7475,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z175,Z3684,(R Z7681 u64 64),Z175⟩,⟨Z1158,(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120),Z1158,Z1158⟩,⟨Z2020,Z6318,Z2020,Z2020⟩,⟨(R u53 Z2760 53),Z7177,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R Z7817 u64 64),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),(R (R Z5393 u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2220,(R Z6550 u30 30),Z2220,Z2220⟩,⟨(R u121 Z2973 121),Z7272,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z720,(R (R Z4528 u48 48) u112 112),Z720,Z720⟩,⟨(R u65 Z1689 65),(R (R Z5725 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6780,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3199,Z7414,Z3199,Z3199⟩⟩,⟨⟨(R Z941 u27 27),Z4978,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1888 53),(R Z5989 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2662,Z6926,Z2662,Z2662⟩,⟨Z3446,(R Z7511 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,Z7586,(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z5043 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1944,(R Z6062 u30 30),Z1944,Z1944⟩,⟨Z2696,(R Z6958 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R Z254 u14 14),Z3741,Z7721,(R Z254 u14 14)⟩,⟨(R u32 Z1184 32),Z5257,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6398 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u117 Z2844 117),(R Z7201 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4060 u90 90),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1474,Z5536,Z1474,Z1474⟩,⟨Z2250,Z6630,Z2250,Z2250⟩,⟨(R u121 Z3039 121),Z7305,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z746,(R (R Z4672 u48 48) u112 112),Z746,Z746⟩,⟨(R u106 Z1755 106),Z5802,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2443,Z6820,Z2443,Z2443⟩,⟨Z3258,Z7442,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,Z7641,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5070 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z6193 u30 30),Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z6990,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z327,Z3789,(R (R Z7753 u30 30) u64 64),Z327⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5298,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2164 106),Z6466,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2918 57),Z7236,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R Z4133 u86 86),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u32 Z1557 32),Z5574,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2316,(R Z6710 u64 64),Z2316,Z2316⟩,⟨Z3090,(R Z7353 u30 30),Z3090,Z3090⟩⟩,⟨⟨(R u78 Z786 78),(R Z4913 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1816,(R (R Z5841 u48 48) u112 112),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6844 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3337,Z7458,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,Z7660,(R u4 Z154 4)⟩,⟨(R Z1102 u30 30),(R Z5136 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2004,Z6274,Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R Z7015 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3831,Z7785,(R u4 Z353 4)⟩,⟨(R u91 Z1370 91),(R (R Z5359 u90 90) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2196,Z6526,Z2196,Z2196⟩,⟨(R u121 Z2939 121),(R Z7254 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z708,(R (R (R Z4288 u48 48) u90 90) u112 112),Z708,Z708⟩,⟨(R u91 Z1598 91),(R (R Z5691 u48 48) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6756,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7397 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z882,(R Z4940 u90 90),Z882,Z882⟩,⟨(R u68 Z1854 68),(R Z5864 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,(R Z6907 u30 30),Z2613,Z2613⟩,⟨Z3385,Z7481,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3691,(R Z7686 u64 64),(R u1 Z186 1)⟩,⟨Z1164,(R (R Z5179 u86 86) u120 120),Z1164,Z1164⟩,⟨Z2025,Z6334,Z2025,Z2025⟩,⟨(R u117 Z2784 117),Z7182,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3873,(R Z7826 u64 64),(R Z518 u27 27)⟩,⟨(R u91 Z1392 91),(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2224,(R Z6561 u30 30),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7280,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨Z1706,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1706,Z1706⟩,⟨Z2413,Z6784,Z2413,Z2413⟩,⟨Z3207,(R Z7424 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z952 91),Z4999,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1905 117),Z6002,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2667,(R Z6931 u64 64),Z2667,Z2667⟩,⟨Z3472,Z7518,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3538,Z7599,(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R Z5047 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,Z6078,Z1949,Z1949⟩,⟨(R Z2713 u120 120),Z6974,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z281,Z3749,(R Z7731 u64 64),Z281⟩,⟨(R u32 Z1191 32),(R (R Z5278 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6410 u30 30),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u117 Z2848 117),Z7213,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4092,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1485,(R Z5555 u120 120),Z1485,Z1485⟩,⟨(R (R Z2265 u42 42) u48 48),Z6654,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3060,(R Z7333 u30 30),Z3060,Z3060⟩⟩,⟨⟨Z750,Z4687,Z750,Z750⟩,⟨Z1787,(R (R Z5817 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2447,Z6825,Z2447,Z2447⟩,⟨Z3263,(R Z7446 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R Z7645 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5076 u86 86) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1979,Z6206,Z1979,Z1979⟩,⟨(R u53 Z2735 53),(R Z6995 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z332,Z3801,(R (R Z7758 u30 30) u64 64),Z332⟩,⟨(R u57 Z1242 57),(R Z5303 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2173 106),Z6486,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2926 57),Z7240,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z4172 u86 86),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1567,(R (R Z5656 u48 48) u112 112),Z1567,Z1567⟩,⟨Z2321,Z6720,Z2321,Z2321⟩,⟨Z3095,(R (R Z7361 u30 30) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z819 1),(R Z4920 u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1825 4),(R (R Z5845 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z6852,Z2581,Z2581⟩,⟨Z3352,Z7462,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,(R Z7666 u64 64),(R u4 Z158 4)⟩,⟨Z1135,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1135,Z1135⟩,⟨Z2009,Z6294,Z2009,Z2009⟩,⟨(R u117 Z2752 117),(R Z7026 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R Z7796 u64 64),(R u68 Z367 68)⟩,⟨(R u91 Z1375 91),(R (R Z5369 u90 90) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,(R Z6534 u30 30),Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7259,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z712,(R (R Z4396 u48 48) u112 112),Z712,Z712⟩,⟨(R u32 Z1612 32),Z5695,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u106 Z2379 106),(R Z6763 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7402,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z4947 u90 90),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u68 Z1862 68),Z5954,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z6913,Z2639,Z2639⟩,⟨Z3424,(R Z7485 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3721,(R Z7693 u30 30),(R u65 Z208 65)⟩,⟨Z1169,(R Z5192 u86 86),Z1169,Z1169⟩,⟨Z2029,(R Z6348 u64 64),Z2029,Z2029⟩,⟨Z2806,(R Z7187 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),Z3877,(R Z7832 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1406 32),(R Z5403 u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2230,(R (R Z6567 u30 30) u64 64),Z2230,Z2230⟩,⟨(R u57 Z3001 57),Z7290,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z734,(R (R Z4651 u48 48) u112 112),Z734,Z734⟩,⟨Z1724,(R Z5739 u120 120),Z1724,Z1724⟩,⟨Z2417,Z6789,Z2417,Z2417⟩,⟨(R Z3232 u64 64),Z7429,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z966,Z5009,Z966,Z966⟩,⟨(R u117 Z1913 117),Z6018,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,Z6935,Z2672,Z2672⟩,⟨Z3491,(R Z7528 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3563,(R Z7632 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z5055,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,(R Z6098 u64 64),Z1962,Z1962⟩,⟨(R Z2717 u120 120),Z6980,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z304,Z3763,(R Z7736 u30 30),Z304⟩,⟨(R u32 Z1196 32),(R (R Z5285 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2100 57),Z6430,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),(R Z7226 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z641,Z4104,Z641,Z641⟩,⟨Z1497,Z5564,Z1497,Z1497⟩,⟨(R u106 Z2270 106),(R Z6670 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3075 u64 64),Z7339,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z754,(R Z4716 u120 120),Z754,Z754⟩,⟨Z1796,(R (R Z5821 u48 48) u112 112),Z1796,Z1796⟩,⟨(R Z2451 u112 112),Z6831,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7450 u30 30),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3617,(R Z7650 u30 30),(R u4 Z145 4)⟩,⟨(R Z1070 u86 86),(R (R (R Z5108 u48 48) u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1985,Z6234,Z1985,Z1985⟩,⟨(R u117 Z2739 117),(R Z6999 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3808,(R (R Z7765 u30 30) u64 64),(R u4 Z339 4)⟩,⟨Z1290,(R Z5309 u120 120),Z1290,Z1290⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6492 u64 64),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2930 121),Z7246,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4229,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u91 Z1590 91),(R (R Z5680 u48 48) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2336,Z6728,Z2336,Z2336⟩,⟨Z3099,(R Z7369 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z849 65),Z4928,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2601,(R Z6873 u64 64),Z2601,Z2601⟩,⟨Z3359,Z7468,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3677,Z7674,(R u68 Z169 68)⟩,⟨Z1151,(R Z5167 u86 86),Z1151,Z1151⟩,⟨Z2013,(R Z6309 u30 30),Z2013,Z2013⟩,⟨(R u53 Z2756 53),(R Z7035 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3858,(R Z7807 u64 64),(R u68 Z377 68)⟩,⟨(R u91 Z1381 91),(R Z5385 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2212,(R Z6542 u30 30),Z2212,Z2212⟩,⟨(R u57 Z2950 57),(R Z7264 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z716,(R (R Z4488 u48 48) u112 112),Z716,Z716⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5699,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u78 Z2383 78),Z6772,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7407,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R (R Z4972 u48 48) u112 112),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R u53 Z1874 53),Z5974,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2658,Z6917,Z2658,Z2658⟩,⟨Z3430,Z7499,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3727,Z7700,(R u65 Z218 65)⟩,⟨Z1176,(R (R Z5204 u90 90) u120 120),Z1176,Z1176⟩,⟨Z2034,(R Z6361 u30 30),Z2034,Z2034⟩,⟨(R u53 Z2810 53),(R Z7192 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3881,(R Z7842 u64 64),(R u4 Z566 4)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5410 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2235,(R Z6597 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3013 57),Z7295,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z738,(R (R Z4656 u48 48) u112 112),Z738,Z738⟩,⟨(R Z1737 u42 42),(R Z5749 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2421,Z6794,Z2421,Z2421⟩,⟨Z3237,(R Z7433 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5029 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨Z2678,Z6940,Z2678,Z2678⟩,⟨Z3500,Z7544,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3527,Z7567,(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R Z5040 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨Z2692,Z6948,Z2692,Z2692⟩⟩,⟨⟨(R Z250 u14 14),Z3737,Z7708,(R Z250 u14 14)⟩,⟨Z1181,(R (R Z5251 u48 48) u112 112),Z1181,Z1181⟩,⟨(R Z2055 u48 48),Z6382,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2821 53),Z7198,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3886,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1471 u30 30),Z5531,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2240,Z6618,Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z7301,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z743,(R (R Z4665 u48 48) u112 112),Z743,Z743⟩,⟨Z1744,(R (R Z5799 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2440,(R Z6805 u64 64),Z2440,Z2440⟩,⟨Z3247,Z7439,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,Z7638,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1971,Z6182,Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z6986,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z321,Z3784,(R (R Z7747 u30 30) u64 64),Z321⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5295 u48 48) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2121 121),(R Z6454 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),Z7232,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4125 u86 86) u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1553,(R (R Z5570 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2299,(R Z6698 u64 64),Z2299,Z2299⟩,⟨Z3087,Z7345,Z3087,Z3087⟩⟩,⟨⟨(R u32 Z764 32),(R Z4909 u86 86),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1813,(R (R Z5838 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3321,Z7455,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3635,Z7656,(R u4 Z151 4)⟩,⟨Z1099,(R Z5132 u86 86),Z1099,Z1099⟩,⟨Z2000,(R Z6254 u30 30),Z2000,Z2000⟩,⟨(R u117 Z2744 117),Z7006,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3828,Z7779,(R u4 Z347 4)⟩,⟨(R (R Z1314 u10 10) u30 30),(R Z5339 u90 90),(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z7251 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z705,(R Z4267 u90 90),Z705,Z705⟩,⟨Z1595,(R (R Z5688 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2347,Z6753,Z2347,Z2347⟩,⟨Z3104,(R Z7394 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z869,(R Z4933 u120 120),Z869,Z869⟩,⟨(R u68 Z1848 68),Z5854,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2609,Z6902,Z2609,Z2609⟩,⟨Z3380,Z7476,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3686,Z7683,(R u1 Z176 1)⟩,⟨Z1160,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1160,Z1160⟩,⟨Z2021,Z6322,Z2021,Z2021⟩,⟨(R u53 Z2761 53),(R Z7178 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z493,Z3864,Z7820,Z493⟩,⟨(R u91 Z1389 91),(R Z5395 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2221,(R Z6553 u30 30),Z2221,Z2221⟩,⟨(R u121 Z2974 121),Z7274,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z721,(R (R Z4596 u48 48) u112 112),Z721,Z721⟩,⟨(R u65 Z1692 65),Z5730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2394 78),Z6781,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3200,Z7417,Z3200,Z3200⟩⟩,⟨⟨(R Z942 u27 27),Z4994,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1891 53),(R Z5990 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2663,Z6928,Z2663,Z2663⟩,⟨Z3469,(R Z7512 u30 30),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,(R Z7587 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z5044,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z6066,Z1945,Z1945⟩,⟨Z2701,(R Z6970 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u78 Z263 78),Z3743,(R Z7722 u64 64),(R u78 Z263 78)⟩,⟨Z1186,(R (R Z5261 u48 48) u112 112),Z1186,Z1186⟩,⟨(R Z2078 u112 112),Z6402,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2845 117),Z7204,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4068,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1476,(R Z5538 u120 120),Z1476,Z1476⟩,⟨Z2252,Z6634,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7306 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z747,Z4676,Z747,Z747⟩,⟨(R Z1761 u66 66),Z5804,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2444,Z6821,Z2444,Z2444⟩,⟨Z3259,(R Z7443 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R Z7642 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5071 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,(R Z6194 u30 30),Z1975,Z1975⟩,⟨(R u53 Z2729 53),(R Z6991 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z328,Z3791,(R Z7754 u30 30),Z328⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5299 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6470,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2920 57),(R Z7237 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1561 32),Z5576,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2318,Z6715,Z2318,Z2318⟩,⟨Z3091,(R Z7354 u30 30),Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z4914 u48 48) u86 86) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1817,(R (R Z5842 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3339,Z7459,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,Z7661,(R u4 Z155 4)⟩,⟨Z1129,(R Z5137 u86 86),Z1129,Z1129⟩,⟨Z2005,Z6278,Z2005,Z2005⟩,⟨(R u117 Z2749 117),Z7019,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3832,(R Z7786 u64 64),(R u68 Z361 68)⟩,⟨(R u91 Z1372 91),(R Z5362 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2198,(R Z6530 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R Z7255 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z709,(R (R Z4300 u90 90) u120 120),Z709,Z709⟩,⟨Z1599,(R (R Z5692 u48 48) u112 112),Z1599,Z1599⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6758,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7399,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z885,(R Z4941 u90 90),Z885,Z885⟩,⟨(R u68 Z1857 68),(R Z5865 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z6908,Z2623,Z2623⟩,⟨Z3386,(R Z7482 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3692,(R Z7687 u64 64),(R u65 Z202 65)⟩,⟨Z1165,(R (R Z5183 u86 86) u120 120),Z1165,Z1165⟩,⟨Z2026,Z6338,Z2026,Z2026⟩,⟨(R u117 Z2785 117),Z7184,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3874,Z7827,(R u91 Z538 91)⟩,⟨(R u91 Z1393 91),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2225,(R Z6562 u30 30),Z2225,Z2225⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7282 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z725,(R (R Z4621 u48 48) u112 112),Z725,Z725⟩,⟨Z1712,(R (R Z5735 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2414,Z6785,Z2414,Z2414⟩,⟨Z3208,Z7425,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z954 91),Z5000,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1907 117),Z6006,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2668,Z6932,Z2668,Z2668⟩,⟨Z3475,Z7520,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R Z7617 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5048,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1951,Z6082,Z1951,Z1951⟩,⟨(R Z2714 u120 120),Z6976,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z301,Z3750,(R Z7732 u64 64),Z301⟩,⟨Z1192,Z5280,Z1192,Z1192⟩,⟨(R (R Z2082 u112 112) u120 120),Z6418,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z2875,(R Z7217 u30 30),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4093 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1487,Z5556,Z1487,Z1487⟩,⟨(R Z2266 u42 42),Z6658,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3072,Z7334,Z3072,Z3072⟩⟩,⟨⟨Z751,Z4688,Z751,Z751⟩,⟨Z1788,(R (R Z5818 u48 48) u112 112),Z1788,Z1788⟩,⟨(R Z2448 u112 112),Z6827,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3291,(R Z7447 u30 30),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,(R Z7646 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1981,Z6214,Z1981,Z1981⟩,⟨(R u53 Z2736 53),(R Z6996 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z333,Z3803,(R Z7759 u30 30),Z333⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5304,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6489 u64 64),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 Z2927 57),Z7242,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4176 u86 86) u120 120),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1568,(R Z5659 u120 120),Z1568,Z1568⟩,⟨Z2322,Z6722,Z2322,Z2322⟩,⟨Z3096,Z7364,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z840 65),Z4923,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R (R Z5846 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,(R Z6855 u64 64),Z2582,Z2582⟩,⟨Z3353,Z7464,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,Z7667,(R u68 Z160 68)⟩,⟨Z1137,(R Z5160 u86 86),Z1137,Z1137⟩,⟨Z2010,Z6298,Z2010,Z2010⟩,⟨Z2753,(R Z7030 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3839,Z7801,(R u68 Z371 68)⟩,⟨(R u91 Z1377 91),(R Z5371 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2208,(R Z6537 u30 30),Z2208,Z2208⟩,⟨Z2946,Z7261,Z2946,Z2946⟩⟩,⟨⟨Z713,(R Z4408 u120 120),Z713,Z713⟩,⟨(R u32 Z1614 32),Z5696,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u106 Z2380 106),Z6764,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7403,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z4948 u90 90) u120 120),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u68 Z1863 68),Z5962,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,Z6914,Z2645,Z2645⟩,⟨Z3425,Z7486,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3722,(R Z7695 u30 30),(R u65 Z212 65)⟩,⟨Z1172,(R Z5196 u90 90),Z1172,Z1172⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z7188,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,Z7837,(R u4 Z555 4)⟩,⟨(R u32 Z1407 32),(R (R Z5404 u90 90) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2232,(R (R Z6568 u30 30) u64 64),Z2232,Z2232⟩,⟨(R u57 Z3002 57),(R Z7291 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z735,(R (R Z4652 u48 48) u112 112),Z735,Z735⟩,⟨(R Z1734 u42 42),Z5740,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2418,Z6790,Z2418,Z2418⟩,⟨(R Z3233 u64 64),Z7430,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,(R (R Z5022 u48 48) u112 112),Z970,Z970⟩,⟨(R u117 Z1914 117),Z6022,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2673,(R Z6936 u30 30),Z2673,Z2673⟩,⟨Z3495,(R (R Z7530 u30 30) u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7633 u30 30),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R Z5057 u86 86) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,(R Z6100 u64 64),Z1963,Z1963⟩,⟨(R Z2718 u120 120),(R Z6981 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z306,Z3775,(R Z7739 u30 30),Z306⟩,⟨(R u32 Z1197 32),Z5290,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2102 57),Z6442,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2882,Z7227,Z2882,Z2882⟩⟩,⟨⟨Z645,(R Z4108 u120 120),Z645,Z645⟩,⟨Z1498,(R (R Z5566 u48 48) u112 112),Z1498,Z1498⟩,⟨(R u106 Z2271 106),Z6674,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3078 u64 64),Z7340,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z755,Z4727,Z755,Z755⟩,⟨Z1802,(R (R Z5822 u48 48) u112 112),Z1802,Z1802⟩,⟨(R Z2452 u112 112),Z6832,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7451 u30 30),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3619,(R (R Z7651 u30 30) u64 64),(R u4 Z147 4)⟩,⟨Z1079,(R (R Z5111 u86 86) u120 120),Z1079,Z1079⟩,⟨Z1986,Z6238,Z1986,Z1986⟩,⟨(R u117 Z2740 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3809,(R (R Z7767 u30 30) u64 64),(R u4 Z340 4)⟩,⟨Z1303,(R Z5329 u90 90),Z1303,Z1303⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6493 u30 30),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 Z2932 121),(R Z7247 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z4231,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R u91 Z1591 91),Z5681,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2342,(R Z6730 u64 64),Z2342,Z2342⟩,⟨Z3100,Z7373,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z851 65),Z4929,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R (R Z5850 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,(R Z6877 u64 64),Z2602,Z2602⟩,⟨Z3372,Z7471,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3680,Z7675,(R u68 Z170 68)⟩,⟨Z1153,(R (R Z5168 u86 86) u120 120),Z1153,Z1153⟩,⟨Z2014,(R Z6310 u30 30),Z2014,Z2014⟩,⟨(R u53 Z2757 53),(R Z7036 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R Z7811 u64 64),(R u68 Z378 68)⟩,⟨(R u91 Z1384 91),(R (R Z5386 u90 90) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2215,(R Z6545 u30 30),Z2215,Z2215⟩,⟨(R u57 Z2951 57),Z7266,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,Z4491,Z717,Z717⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5704 u120 120),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u78 Z2384 78),Z6775,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7409,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z917,Z4973,Z917,Z917⟩,⟨(R u53 Z1877 53),Z5978,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2659,Z6920,Z2659,Z2659⟩,⟨Z3441,Z7501,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3729,Z7701,(R u65 Z219 65)⟩,⟨Z1177,Z5223,Z1177,Z1177⟩,⟨Z2040,(R Z6362 u30 30),Z2040,Z2040⟩,⟨(R u53 Z2817 53),Z7193,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z599,Z3882,(R Z7845 u64 64),Z599⟩,⟨Z1447,(R (R Z5414 u90 90) u120 120),Z1447,Z1447⟩,⟨Z2236,(R Z6598 u64 64),Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z7296,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z739,(R (R (R Z4657 u48 48) u112 112) u120 120),Z739,Z739⟩,⟨(R Z1738 u42 42),(R (R Z5789 u48 48) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2423 u48 48),Z6795,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3243,(R Z7434 u30 30),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5036 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,Z6038,Z1928,Z1928⟩,⟨Z2679,Z6942,Z2679,Z2679⟩,⟨Z3501,(R Z7551 u64 64),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37761 ok37761)
