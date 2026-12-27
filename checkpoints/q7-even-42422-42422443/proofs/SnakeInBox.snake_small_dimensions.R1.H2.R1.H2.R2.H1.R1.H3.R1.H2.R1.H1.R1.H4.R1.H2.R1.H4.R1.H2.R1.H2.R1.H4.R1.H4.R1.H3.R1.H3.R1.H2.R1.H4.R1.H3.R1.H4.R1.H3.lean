import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s41168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195139) (lf 1153011674895384602) (lf 90117)) (node (lf 1062946280492531852) (lf 1035940073541779532) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16040730767) (lf 9298194941127789690934) (lf 16040730767) (lf 16040730767)) (node (lf 62129454243881) (lf 138003473989664) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3408183) (lf 972891874627551264) (lf 1155085)) (node (lf 34638307581975) (lf 1144050653250650119) (lf 34638307581975) (lf 34638307581975)) (node (lf 2007237) (lf 9371927886321861476428) (lf 2007237) (lf 2007237)) (node (lf 8389501029) (lf 1130522266477199422) (lf 8389501029) (lf 8389501029))) (node (node (lf 1270064574753816586) (lf 3440993) (lf 999895880608219184) (lf 1270064574753816586)) (node (lf 12819325111) (lf 9371954891426951331886) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 9150666044325327929434) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056437) (lf 7231952416195958210572) (lf 2056437) (lf 2056437))) (node (node (lf 56628003266595) (lf 918829990555516974) (lf 8117540274411494113342) (lf 56628003266595)) (node (lf 7047028807) (lf 1135030259721961524) (lf 7047028807) (lf 7047028807)) (node (lf 53332555800657) (lf 1022408384407977998) (lf 53332555800657) (lf 53332555800657)) (node (lf 141303956185273) (lf 1153042460416114702) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597603) (lf 3195149) (lf 8560280126788628873242) (lf 1597603)) (node (lf 105015240155303) (lf 1117010364392734806) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 9371864826031473524794) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789404873) (lf 1022413883576811558) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387275) (lf 3178813) (lf 6789194542823244169252) (lf 96216999387275)) (node (lf 135802505322647) (lf 6863008546213539004462) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584210991) (lf 1022435875957178438) (lf 7584210991) (lf 7584210991))) (node (node (lf 14765211788) (lf 3309929) (lf 8560280138883256778800) (lf 14765211788)) (node (lf 17248542905) (lf 837769590141796404) (lf 17248542905) (lf 17248542905)) (node (lf 1567305453124927564) (lf 9298240000213807661152) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 8389599349) (lf 8191345237617185357836) (lf 8389599349) (lf 8389599349))) (node (node (lf 8486285992611741450374) (lf 119852807651333) (lf 8191327255104513048646) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1144052852273938484) (lf 15638143177) (lf 15638143177)) (node (lf 141302345441489) (lf 140754333843470) (lf 141302345441489) (lf 141302345441489)) (node (lf 2056379) (lf 8191093041535610290198) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335879) (lf 3244315) (lf 828759092217905184) (lf 335879)) (node (lf 1450159) (lf 1026943869403299936) (lf 1450159) (lf 1450159)) (node (lf 16174948497) (lf 8412724206189379584058) (lf 16174948497) (lf 16174948497)) (node (lf 9150666052578913616040) (lf 972874283179769904) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957261) (lf 3342663) (lf 1153049058962374692) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 8486340039101441851438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 9298167937122211463254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577312605488510992464) (lf 1130525566756962392) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 999903581216882830) (lf 3506547) (lf 8191327247407931654200) (lf 999903581216882830)) (node (lf 55530505183301) (lf 1080966172666970164) (lf 55530505183301) (lf 55530505183301)) (node (lf 2072797) (lf 9298240003512342544486) (lf 2072797) (lf 2072797)) (node (lf 8523800679) (lf 936826793187606542) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879653543) (lf 963870381587218437) (lf 8560280160873489334360) (lf 11879653543)) (node (lf 51132727140421) (lf 8855355989767643299894) (lf 51132727140421) (lf 51132727140421)) (node (lf 107598678076773038304280644) (lf 124804904779802) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14093884496544902529118) (lf 882787994900594710) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 109962438246534) (lf 3211559) (lf 122052099407904) (lf 109962438246534)) (node (lf 12550856883) (lf 1080990363466727526) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 9298239979323086733370) (lf 14698602707) (lf 14698602707)) (node (lf 1941707) (lf 124807320944700) (lf 1941707) (lf 1941707))) (node (node (lf 10256632912558071889926) (lf 3277145) (lf 1153030367398641702) (lf 10256632912558071889926)) (node (lf 94905178115550791936065562) (lf 8486466139891008454702) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272279) (lf 9372081014206750490710) (lf 15101272279) (lf 15101272279)) (node (lf 8892402629997261095088) (lf 8191029985643268849676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8338730055520019054755) (lf 3539325) (lf 140751447654460) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 1035945568885194804) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140202699612375) (lf 1022413881831981068) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372063017957162926262) (lf 936826793187835918) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1532075) (lf 1008908580172857402) (lf 1532075) (lf 1532075)) (node (lf 130306155323533) (lf 9150566945342316298294) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805324288199) (lf 101161713991712) (lf 135805324288199) (lf 135805324288199)) (node (lf 17249067261) (lf 8191291199919214952470) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 286727) (lf 3326211) (lf 7969822186842263846938) (lf 286727)) (node (lf 1433647) (lf 1135019264605519877) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 9372026953419035902006) (lf 16040845511) (lf 16040845511)) (node (lf 62129454227497) (lf 127558583386144) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1207006482650996740) (lf 3178809) (lf 140751447654432) (lf 1207006482650996740)) (node (lf 105015777091763) (lf 1144052852877934716) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106587207) (lf 9150593979034708475980) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980517101) (lf 1044959920871243838) (lf 16980517101) (lf 16980517101))) (node (node (lf 1532059) (lf 3375461) (lf 8191237171017337569328) (lf 1532059)) (node (lf 12819292335) (lf 9298185929530488422446) (lf 12819292335) (lf 12819292335)) (node (lf 104576584816600607743361050) (lf 9372063002007264231514) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056439) (lf 1153025967607234572) (lf 2056439) (lf 2056439))) (node (node (lf 88859811120682653817520134) (lf 981880385338818606) (lf 1153042463637340222) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1117018059967332404) (lf 5973352521) (lf 5973352521)) (node (lf 12986944728738600517712) (lf 124804099702798) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812360888) (lf 693636810013884438) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 565253) (lf 3211535) (lf 936838887815544864) (lf 565253)) (node (lf 8781505959783715651750) (lf 1144031961552699397) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632368042000) (lf 8486466146488078221370) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905372803301) (lf 1022421580158320678) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745239183) (lf 3547567) (lf 1153022670682914852) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 8264961095818015064110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653084887) (lf 9372062994310682837068) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194343) (lf 140754334302278) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819062927) (lf 3457387) (lf 1153049059767681072) (lf 12819062927)) (node (lf 140750240546992) (lf 1026920777309929524) (lf 140750240546992) (lf 140750240546992)) (node (lf 15101305051) (lf 9372081019704308629600) (lf 15101305051) (lf 15101305051)) (node (lf 8389566517) (lf 6124994650483552600078) (lf 8389566517) (lf 8389566517))) (node (node (lf 1384489) (lf 123154362794036) (lf 1153043563685855302) (lf 1384489)) (node (lf 5167996939) (lf 8264979114614571089974) (lf 5167996939) (lf 5167996939)) (node (lf 1153045214564909264) (lf 124804636573718) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14020088513050675347548) (lf 7674593214670058078230) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 335889) (lf 3244321) (lf 990888681219162144) (lf 335889)) (node (lf 16174686383) (lf 1135030259721961477) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 9298167921729048674362) (lf 132505178579089) (lf 132505178579089)) (node (lf 892971) (lf 140754334122032) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3490125) (lf 8560081975002093977638) (lf 9731956877)) (node (lf 11511308765289616048152) (lf 9371783754641110941742) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348809) (lf 9150611998930776129622) (lf 53332287348809) (lf 53332287348809)) (node (lf 13577312604388730732592) (lf 1130525567025397852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 158336117121040) (lf 3408249) (lf 1153042463234687032) (lf 158336117121040)) (node (lf 11953940561512599404548) (lf 963882476215304244) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69825498701915) (lf 9372081023002843512934) (lf 69825498701915) (lf 69825498701915)) (node (lf 7986798647) (lf 140747018076174) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416524453) (lf 1035927978913873974) (lf 1153049062452035672) (lf 12416524453)) (node (lf 51132458639373) (lf 8043744286519220420662) (lf 51132458639373) (lf 51132458639373)) (node (lf 134705812644005) (lf 84669039607834) (lf 134705812644005) (lf 134705812644005)) (node (lf 115457101795695841518534718) (lf 990874387568099350) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1812062219) (lf 3326247) (lf 990896377800671264) (lf 1812062219)) (node (lf 31339638579237) (lf 1144040758250029158) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777875) (lf 9372080998813587701818) (lf 1777875) (lf 1777875)) (node (lf 1958091) (lf 114355853721660) (lf 1958091) (lf 1958091))) (node (node (lf 14429905047) (lf 3391835) (lf 8117540261217354580006) (lf 14429905047)) (node (lf 1126004372998013082) (lf 9371909855430677545006) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136904298930391) (lf 9150593986731289870426) (lf 136904298930391) (lf 136904298930391)) (node (lf 974965) (lf 792710503452639244) (lf 974965) (lf 974965))) (node (node (lf 88255274414891845003001860) (lf 3441023) (lf 999920069864292412) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 1144031961552699444) (lf 14430052551) (lf 14430052551)) (node (lf 17114587355) (lf 1022424876948422668) (lf 17114587355) (lf 17114587355)) (node (lf 13872496543863466164280) (lf 1153025967741452302) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745452171) (lf 1035930177937129530) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 8486511180285328752694) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805189808295) (lf 104460248924192) (lf 135805189808295) (lf 135805189808295)) (node (lf 17249067233) (lf 8191327228716233981974) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 140747823611930) (lf 548875)) (node (lf 61027123601455) (lf 1144026463994478599) (lf 61027123601455) (lf 61027123601455)) (node (lf 1071978771065159878) (lf 7896125300132025040954) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 66528037642281) (lf 1022408385884373028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187981) (lf 3309881) (lf 140751984590880) (lf 1187981)) (node (lf 105015777091735) (lf 981880382318608430) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 8855464088253328293964) (lf 52232775720983) (lf 52232775720983)) (node (lf 15906676941) (lf 1022431477776384068) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698373275) (lf 3359079) (lf 7969930285327948841008) (lf 14698373275)) (node (lf 17114325167) (lf 9298194936729743179822) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 9150612004428334268512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056419) (lf 8560172032700990390284) (lf 2056419) (lf 2056419))) (node (node (lf 127004935774371) (lf 1116988374160179246) (lf 1153030369411907652) (lf 127004935774371)) (node (lf 14027399367) (lf 1117019159478976564) (lf 14027399367) (lf 14027399367)) (node (lf 123710025212113) (lf 1022435872199081998) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445854496202495295672) (lf 82467398877206) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 319495) (lf 3326223) (lf 140748494503968) (lf 319495)) (node (lf 8781505959233624260750) (lf 1026940570868416602) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 9371909862027747311674) (lf 14027432137) (lf 14027432137)) (node (lf 136904835899561) (lf 1130524463889874982) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1433743) (lf 3260741) (lf 1153029267752779812) (lf 1433743)) (node (lf 1515577) (lf 9150404811357684154414) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 8855419057754612645974) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114718439) (lf 1130524466708447312) (lf 17114718439) (lf 17114718439))) (node (node (lf 14966513807) (lf 3441009) (lf 7674701319752812838968) (lf 14966513807)) (node (lf 17181376688) (lf 1135007169977434164) (lf 17181376688) (lf 17181376688)) (node (lf 14832853197) (lf 9371981942711529554020) (lf 14832853197) (lf 14832853197)) (node (lf 16980549861) (lf 8191029986742780477454) (lf 16980549861) (lf 16980549861))) (node (node (lf 7046766631) (lf 138546787024901) (lf 1153040265822011472) (lf 7046766631)) (node (lf 13758980235) (lf 9150422830154240180278) (lf 13758980235) (lf 13758980235)) (node (lf 811075) (lf 1022431474689376278) (lf 811075) (lf 811075)) (node (lf 114852565098911132447113276) (lf 7969786155846221561878) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598057) (lf 3391779) (lf 972878680487821344) (lf 598057)) (node (lf 1974449) (lf 1035953267681312868) (lf 1974449) (lf 1974449)) (node (lf 1728595) (lf 9150611983537613340730) (lf 1728595) (lf 1728595)) (node (lf 909355) (lf 936849884207251512) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3260753) (lf 140748628918310) (lf 14026940557)) (node (lf 16711622825) (lf 8486421103894734667822) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 9150621006130030886998) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303419347177) (lf 1044959923018727518) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2617548835) (lf 3187075) (lf 140750239547452) (lf 2617548835)) (node (lf 15369543875) (lf 1035940071326974004) (lf 15369543875) (lf 15369543875)) (node (lf 123710025195735) (lf 9372081032898448162936) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712130775) (lf 1153012773601722382) (lf 16712130775) (lf 16712130775))) (node (node (lf 15637881001) (lf 1135007170716205110) (lf 1153049062854688862) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8707908163813707907236) (lf 990876587061379098) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358756543) (lf 7674701301061115166742) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10403029131) (lf 3211569) (lf 990899676335603744) (lf 10403029131)) (node (lf 93091568025198314593337380) (lf 1135039056553410672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836805) (lf 8855401037858544992332) (lf 14832836805) (lf 14832836805)) (node (lf 2056395) (lf 127550328954940) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 3539291) (lf 1153042462026727462) (lf 5972893719)) (node (lf 173726931304500) (lf 9150566940944269787182) (lf 173726931304500) (lf 173726931304500)) (node (lf 16711885001) (lf 8855464095949909688410) (lf 16711885001) (lf 16711885001)) (node (lf 974947) (lf 1044912086343483404) (lf 974947) (lf 974947))) (node (node (lf 15369281699) (lf 9060122629) (lf 140753058463804) (lf 15369281699)) (node (lf 15503777987) (lf 1080983764853276724) (lf 15503777987) (lf 15503777987)) (node (lf 2089183) (lf 1022438071088152588) (lf 2089183) (lf 2089183)) (node (lf 141303956299993) (lf 7969930266636251168782) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11879669901) (lf 1135009369000722437) (lf 11879669901) (lf 11879669901)) (node (lf 14027415751) (lf 9371954895824997842998) (lf 14027415751) (lf 14027415751)) (node (lf 9076843046387410583718) (lf 124807723647008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 17249050865) (lf 1153042460952985622) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 8117504225823265783834) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 1026938371845161046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065127054) (lf 8486421110491804434490) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132506789404901) (lf 1022435873675477028) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1215980696489771014) (lf 3440955) (lf 1044957166320730144) (lf 1215980696489771014)) (node (lf 135802102669463) (lf 1080959575597154350) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 8855473095452583051340) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941709) (lf 1022439174357893188) (lf 1941709) (lf 1941709))) (node (node (lf 1269901) (lf 3539303) (lf 8117540266714912718896) (lf 1269901)) (node (lf 17114325179) (lf 9372026949020989390894) (lf 17114325179) (lf 17114325179)) (node (lf 53332555817037) (lf 9150621011627589025888) (lf 53332555817037) (lf 53332555817037)) (node (lf 1859763) (lf 8117504218126684389388) (lf 1859763) (lf 1859763))) (node (node (lf 127005338427555) (lf 102263641554996) (lf 8560289157077627813956) (lf 127005338427555)) (node (lf 14564270277) (lf 1135039055815114804) (lf 14564270277) (lf 14564270277)) (node (lf 141302345490641) (lf 1044959917650018318) (lf 141302345490641) (lf 141302345490641)) (node (lf 1007675) (lf 999881586956828694) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3277079) (lf 972868784883023904) (lf 1368199)) (node (lf 1369121227842846736) (lf 1135026961187028997) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101206729) (lf 8855419042361449857082) (lf 15101206729) (lf 15101206729)) (node (lf 9150666052579048063144) (lf 96763667513392) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3288473615) (lf 3211591) (lf 8117540260117842952228) (lf 3288473615)) (node (lf 66524279136297) (lf 7896044228741662457902) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 8412724221582542372950) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718383) (lf 140752723771472) (lf 17114718383) (lf 17114718383))) (node (node (lf 122056126677134) (lf 3359091) (lf 1153030368606601272) (lf 122056126677134)) (node (lf 13356277955) (lf 981886979388424244) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 9298276031209849946212) (lf 1843421) (lf 1843421)) (node (lf 8523817079) (lf 738668406630514702) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825606697) (lf 139646432870407) (lf 8560289163674697580624) (lf 3825606697)) (node (lf 14698504387) (lf 8043699250522946633782) (lf 14698504387) (lf 14698504387)) (node (lf 1859779) (lf 1022439171270885398) (lf 1859779) (lf 1859779)) (node (lf 1153060609606910172) (lf 7969822184643240591382) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1646727) (lf 3260709) (lf 140749836845088) (lf 1646727)) (node (lf 1466419) (lf 1144039658134208517) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 9150620990736868098106) (lf 6107586579) (lf 6107586579)) (node (lf 109412288176133264657432618) (lf 999900278990553144) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3422740499) (lf 3490135) (lf 8191210143922015158310) (lf 3422740499)) (node (lf 33539064487963) (lf 9371864819434403758126) (lf 33539064487963) (lf 33539064487963)) (node (lf 12691900407449987498008) (lf 9298239994716249522262) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 132506789224625) (lf 639588115048153100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013838499) (lf 3416479) (lf 972891874627551292) (lf 12013838499)) (node (lf 1026932878649893058) (lf 1144026463994478644) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321431) (lf 1022401787203895308) (lf 15101321431) (lf 15101321431)) (node (lf 17114783927) (lf 8117360104038119899150) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959775267) (lf 918836587625283642) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301381) (lf 8265123229802647207990) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273252903) (lf 124805575901216) (lf 57731273252903) (lf 57731273252903)) (node (lf 9445881521099197104318) (lf 8191237156723686408214) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11476787339) (lf 3391797) (lf 990900775847247904) (lf 11476787339)) (node (lf 1499191) (lf 1135043453861691397) (lf 1499191) (lf 1499191)) (node (lf 1777861) (lf 8265123241897275113548) (lf 1777861) (lf 1777861)) (node (lf 1941613) (lf 17181925436) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3162463) (lf 8560118009296671146032) (lf 1269787)) (node (lf 34638576148527) (lf 8486511175887282241582) (lf 34638576148527) (lf 34638576148527)) (node (lf 52233044189267) (lf 8855473103149164445786) (lf 52233044189267) (lf 52233044189267)) (node (lf 811059) (lf 1153012773467504652) (lf 811059) (lf 811059))) (node (node (lf 30239724216359) (lf 95661001654277) (lf 8117504245614475083838) (lf 30239724216359)) (node (lf 1646665) (lf 1026943867054456884) (lf 1646665) (lf 1646665)) (node (lf 53332690051105) (lf 1022399588314824718) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956283625) (lf 8117540248023215046670) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15906250893) (lf 1144016568994218042) (lf 15906250893) (lf 15906250893)) (node (lf 16040730823) (lf 9298185933928534933558) (lf 16040730823) (lf 16040730823)) (node (lf 66527500755045) (lf 124809065988128) (lf 66527500755045) (lf 66527500755045)) (node (lf 17249018081) (lf 891797393312579610) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 1153012774407028762) (lf 155653)) (node (lf 129754184630412) (lf 1080976068271767559) (lf 129754184630412) (lf 129754184630412)) (node (lf 14966939847) (lf 9371981917422762115126) (lf 14966939847) (lf 14966939847)) (node (lf 66527500755017) (lf 122052435230752) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1206973497100812292) (lf 3424567) (lf 990906273405468704) (lf 1206973497100812292)) (node (lf 93696104730989123407855654) (lf 1144050653854679160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854691524) (lf 8412724216084984234060) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7315693645) (lf 990896378270679102) (lf 7315693645) (lf 7315693645))) (node (node (lf 1270064576834265106) (lf 3473761) (lf 140749300006960) (lf 1270064576834265106)) (node (lf 12819325103) (lf 8486529190285791756334) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961290) (lf 9298239996915272777818) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007267) (lf 1153022669072302092) (lf 2007267) (lf 2007267))) (node (node (lf 56628540203047) (lf 963865983540641797) (lf 8191327250706466537534) (lf 56628540203047)) (node (lf 5436416069) (lf 1144037459110920244) (lf 5436416069) (lf 5436416069)) (node (lf 53332555800609) (lf 1022413881966198798) (lf 53332555800609) (lf 53332555800609)) (node (lf 141303956054201) (lf 1153043559927758862) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 106663500660870) (lf 3244301) (lf 1153042461221421082) (lf 106663500660870)) (node (lf 97318524477583) (lf 1135024762163740677) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 8043744288718243676218) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789404841) (lf 1022418281623388198) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956875) (lf 3244349) (lf 8560081973902582349860) (lf 9731956875)) (node (lf 135801968320663) (lf 7527091332868290822190) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 9298239989218691383372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523735143) (lf 1022439174492110918) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111055) (lf 3342697) (lf 1153042462697816112) (lf 10403111055)) (node (lf 17248542897) (lf 918834384642424884) (lf 17248542897) (lf 17248542897)) (node (lf 1567320846489067596) (lf 9372026976508780085344) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 8121131109) (lf 1153042460281896972) (lf 8121131109) (lf 8121131109))) (node (node (lf 8486322021408760414342) (lf 119855827861556) (lf 1153040265150922822) (lf 8486322021408760414342)) (node (lf 8560262142083443769540) (lf 7527109351664846848054) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1013431976714764496) (lf 124804636344342) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2072701) (lf 1153011674626949142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598023) (lf 3277083) (lf 96761050169376) (lf 598023)) (node (lf 16174686383) (lf 1035951068658057312) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556937) (lf 8486511182484352008250) (lf 123709085556937) (lf 123709085556937)) (node (lf 909421) (lf 1130524464560963632) (lf 909421) (lf 909421))) (node (node (lf 3288604689) (lf 3375437) (lf 6789194543922755797030) (lf 3288604689)) (node (lf 11511308765289750364184) (lf 8855274920576303972398) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9076798002144061472918) (lf 9371954913417183887446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312605488510992432) (lf 1044959922616074328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 158331889188880) (lf 3539315) (lf 1153040264211398712) (lf 158331889188880)) (node (lf 11953832472922519257092) (lf 1116994970222805044) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980353229) (lf 9372026979807314968678) (lf 16980353229) (lf 16980353229)) (node (lf 8523800663) (lf 972855590743441422) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416524455) (lf 963870384875814966) (lf 1153042465382170712) (lf 12416524455)) (node (lf 44535388872717) (lf 9150503894947532996662) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076773038304280612) (lf 1022407285701640218) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14093884496544902529086) (lf 891795194289553430) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1138699) (lf 3227943) (lf 17180360736) (lf 1138699)) (node (lf 12282388643) (lf 1135033558995271782) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 9372026955618059157562) (lf 14430134467) (lf 14430134467)) (node (lf 1941675) (lf 107758783856700) (lf 1941675) (lf 1941675))) (node (node (lf 10256777027746147745798) (lf 3293529) (lf 7969930279830390702118) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 8855401021365870575662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 8412724223781565628506) (lf 14564384969) (lf 14564384969)) (node (lf 9445818464107209818288) (lf 8559964867118130970636) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1351717) (lf 3359103) (lf 990910671452045372) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1080981565829988404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967070935) (lf 76972458213388) (lf 14967070935) (lf 14967070935)) (node (lf 2039929) (lf 972855590743670798) (lf 2039929) (lf 2039929))) (node (node (lf 1400971) (lf 1026922978682372154) (lf 1400971) (lf 1400971)) (node (lf 121509793800333) (lf 9298140897932261146678) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805324288167) (lf 124806918242336) (lf 135805324288167) (lf 135805324288167)) (node (lf 141304358969585) (lf 8560226081394077073430) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 8117396139432208695322) (lf 548871)) (node (lf 34637904994343) (lf 1135019264605519879) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966907023) (lf 9298276005921082507318) (lf 14966907023) (lf 14966907023)) (node (lf 66527500738633) (lf 17180680224) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 3211577) (lf 990910671452045344) (lf 1155211)) (node (lf 101717107957927) (lf 837765192095268910) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 9298167931624653324364) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175177933) (lf 140750239850558) (lf 16175177933) (lf 16175177933))) (node (node (lf 1794203) (lf 3391845) (lf 1153029268558086192) (lf 1794203)) (node (lf 1564855) (lf 9371972905825460846638) (lf 1564855) (lf 1564855)) (node (lf 104576584825607806998102042) (lf 9372081016405773746266) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023651) (lf 7305793435686459179020) (lf 2023651) (lf 2023651))) (node (node (lf 88859811120685952352403462) (lf 1008901983103090734) (lf 1153043563148984382) (lf 88859811120685952352403462)) (node (lf 7047094345) (lf 1135032458745249844) (lf 7047094345) (lf 7047094345)) (node (lf 12986944728738600517664) (lf 1022424877082640398) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445854497302812229816) (lf 8117261029244364079126) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1105927) (lf 3244303) (lf 972867685371379744) (lf 1105927)) (node (lf 8781442908838841073806) (lf 1144031961552699399) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 8855401027962940342330) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506789388489) (lf 1022424878693253158) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222795) (lf 3178821) (lf 990882084149493796) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 8412535048407959912494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 9372081008709192351820) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114734831) (lf 1022435876628267088) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966546575) (lf 3285391) (lf 990893079265771576) (lf 14966546575)) (node (lf 17181425848) (lf 1035927976698888244) (lf 17181425848) (lf 17181425848)) (node (lf 14832853197) (lf 8855473108646722584676) (lf 14832853197) (lf 14832853197)) (node (lf 7852564533) (lf 675618013457858574) (lf 7852564533) (lf 7852564533))) (node (node (lf 2751782949) (lf 131950455947316) (lf 8117540284307098763344) (lf 2751782949)) (node (lf 1679563) (lf 8412553067204515938358) (lf 1679563) (lf 1679563)) (node (lf 1153045214430691536) (lf 137998776107030) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 14020088513050675347516) (lf 8191102048734865047574) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598033) (lf 3277089) (lf 999895880608120864) (lf 598033)) (node (lf 1450153) (lf 1135030259721961479) (lf 1450153) (lf 1450153)) (node (lf 132506252353737) (lf 9371954898024021098554) (lf 132506252353737) (lf 132506252353737)) (node (lf 909411) (lf 101161714024504) (lf 909411) (lf 909411))) (node (node (lf 11879456911) (lf 3178833) (lf 1153018272770555942) (lf 11879456911)) (node (lf 12416639145) (lf 7896125293534955274286) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769431) (lf 9298185951520720978006) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419363561) (lf 1044959922884509788) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1297089471455625232) (lf 3424633) (lf 1153043562746331192) (lf 1297089471455625232)) (node (lf 13490495683) (lf 981896874993221684) (lf 13490495683) (lf 13490495683)) (node (lf 69825498701911) (lf 9298276037806919712880) (lf 69825498701911) (lf 69825498701911)) (node (lf 7986667575) (lf 7969732108252646506510) (lf 7986667575) (lf 7986667575))) (node (node (lf 15637749925) (lf 1080963973643681799) (lf 8560289170271767347292) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 8265105215404137693238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474179749) (lf 124804905009178) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304358953183) (lf 999881586957058070) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2885902347) (lf 3457327) (lf 999903577189629984) (lf 2885902347)) (node (lf 33538930286629) (lf 1117024658043895920) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787653) (lf 8043744298613848326220) (lf 14832787653) (lf 14832787653)) (node (lf 1958059) (lf 118753900298300) (lf 1958059) (lf 1958059))) (node (node (lf 117659959222406) (lf 3440987) (lf 1153040263003439142) (lf 117659959222406)) (node (lf 1126002723126591642) (lf 8265123225404600696878) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043081) (lf 9298167939321234718810) (lf 136903762043081) (lf 136903762043081)) (node (lf 958563) (lf 936825693675978764) (lf 958563) (lf 958563))) (node (node (lf 10773348927598900822020) (lf 3473791) (lf 1044956066809086012) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 1008926169741606964) (lf 15503794375) (lf 15503794375)) (node (lf 17114587351) (lf 1022425976460066828) (lf 17114587351) (lf 17114587351)) (node (lf 13872496543863466033208) (lf 1153029266276384782) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550758563) (lf 1080966172666970119) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 8855446061760190873654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870068535266394310) (lf 124807320944672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751857) (lf 1153040261929697302) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 8117423161029972967450) (lf 286739)) (node (lf 34637770743847) (lf 1144026464598868044) (lf 34637770743847) (lf 34637770743847)) (node (lf 999913480043151502) (lf 8043699252721969889338) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 108807456308923179341512744) (lf 1022413883442593828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758505101) (lf 3326265) (lf 999920069864292384) (lf 13758505101)) (node (lf 135802505339063) (lf 1008901980485484590) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 9150611993433217990732) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941733) (lf 1022435875822960708) (lf 1941733) (lf 1941733))) (node (node (lf 12550627467) (lf 3408231) (lf 8117504237917893689392) (lf 12550627467)) (node (lf 2089151) (lf 9371981913024715604014) (lf 2089151) (lf 2089151)) (node (lf 9224362949183415074970) (lf 9298185957018279116896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403))) (node (node (lf 100617059377319) (lf 1135002772669693998) (lf 1153035866970128452) (lf 100617059377319)) (node (lf 14564270279) (lf 1135033558256894004) (lf 14564270279) (lf 14564270279)) (node (lf 141302345490653) (lf 1130522263255973902) (lf 141302345490653) (lf 141302345490653)) (node (lf 1024123) (lf 936831191234117654) (lf 1024123) (lf 1024123)))) (node (node (node (lf 581639) (lf 3162391) (lf 828753594659684384) (lf 581639)) (node (lf 1450033) (lf 1035947770123173978) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 8265123232001670463546) (lf 15101206733) (lf 15101206733)) (node (lf 136905372803273) (lf 1044959919260631078) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3293509) (lf 1153030367264423972) (lf 1187857)) (node (lf 31339772813353) (lf 9297978763947629002798) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958119) (lf 1130525566220091472) (lf 1958119) (lf 1958119))) (node (node (lf 14966841495) (lf 3457393) (lf 8117423177522647384120) (lf 14966841495)) (node (lf 1597507) (lf 1144014369366392884) (lf 1597507) (lf 1597507)) (node (lf 16980353243) (lf 9150666049822886068324) (lf 16980353243) (lf 16980353243)) (node (lf 2072821) (lf 1153003977508569102) (lf 2072821) (lf 2072821))) (node (node (lf 3288670245) (lf 138546787024903) (lf 8191345275000580702288) (lf 3288670245)) (node (lf 1663171) (lf 9297996782744185028662) (lf 1663171) (lf 1663171)) (node (lf 811043) (lf 1022435872735952918) (lf 811043) (lf 811043)) (node (lf 9445872513900345131228) (lf 8191147084731138834454) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79791760605869320014184452) (lf 3178789) (lf 990893079265738784) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 1080989262411497479) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 9298185936127558189114) (lf 6107619411) (lf 6107619411)) (node (lf 811083) (lf 1022435875017654328) (lf 811083) (lf 811083))) (node (node (lf 14027202705) (lf 3342673) (lf 7674701309857208188966) (lf 14027202705)) (node (lf 136351858475176) (lf 8855355985369596788782) (lf 136351858475176) (lf 136351858475176)) (node (lf 66526963769369) (lf 9298194958719975735382) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507057856721) (lf 140752387334238) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87650737709102135901454371) (lf 3219847) (lf 990899676335603772) (lf 87650737709102135901454371)) (node (lf 13758963909) (lf 1080976068271767604) (lf 13758963909) (lf 13758963909)) (node (lf 15101321435) (lf 16845135932) (lf 15101321435) (lf 15101321435)) (node (lf 16712130743) (lf 792711603769704462) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400875) (lf 1144014369970962486) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9150548930943806783542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9003056068993060733092) (lf 1044959918455324698) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 9445881521099734106334) (lf 8117423158830949711894) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11476770955) (lf 3244337) (lf 999906875724562464) (lf 11476770955)) (node (lf 11363716799950966136882) (lf 1144046255204073477) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482329) (lf 9150548943038434689100) (lf 16443482329) (lf 16443482329)) (node (lf 2056363) (lf 127558583386172) (lf 2056363) (lf 2056363))) (node (node (lf 3825475609) (lf 3195229) (lf 1153043561538371622) (lf 3825475609)) (node (lf 173731159187514) (lf 9298140893534214635566) (lf 173731159187514) (lf 173731159187514)) (node (lf 136904298930377) (lf 9150612001129799385178) (lf 136904298930377) (lf 136904298930377)) (node (lf 974931) (lf 140746883858444) (lf 974931) (lf 974931))) (node (node (lf 15369314469) (lf 112159246352389) (lf 8117459209618201296958) (lf 15369314469)) (node (lf 127008023044291) (lf 1117012562409111604) (lf 127008023044291) (lf 127008023044291)) (node (lf 1843297) (lf 1022439170599796748) (lf 1843297) (lf 1843297)) (node (lf 141303956299961) (lf 8117504219226196017166) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11476967565) (lf 1135009369000722439) (lf 11476967565) (lf 11476967565)) (node (lf 14966989003) (lf 8486529194683838267446) (lf 14966989003) (lf 14966989003)) (node (lf 9076870067985174806694) (lf 124807857881120) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 17249050849) (lf 8560289131788860375062) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1153035864151556122) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 1035945571099918422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770662473870) (lf 8855355991966666555450) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136904835916005) (lf 1044959919126413348) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9961448974183116652550) (lf 3473723) (lf 140752387293216) (lf 9961448974183116652550)) (node (lf 105015642841239) (lf 1116988373152989230) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317907479) (lf 9150621000632472748108) (lf 65427317907479) (lf 65427317907479)) (node (lf 1957999) (lf 1044959921273897028) (lf 1957999) (lf 1957999))) (node (node (lf 1810587) (lf 3211625) (lf 8191327243009885143088) (lf 1810587)) (node (lf 12819292335) (lf 9298276001523035996206) (lf 12819292335) (lf 12819292335)) (node (lf 68725987057755) (lf 9298194964217533874272) (lf 68725987057755) (lf 68725987057755)) (node (lf 1728691) (lf 8191291194421656813580) (lf 1728691) (lf 1728691))) (node (node (lf 127005875298467) (lf 112155286732805) (lf 1153049061109858372) (lf 127005875298467)) (node (lf 15638012101) (lf 1144046255204073524) (lf 15638012101) (lf 15638012101)) (node (lf 123709890961617) (lf 140747018625038) (lf 123709890961617) (lf 123709890961617)) (node (lf 2072827) (lf 1044917583901622294) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1630343) (lf 3293463) (lf 990883183660941344) (lf 1630343)) (node (lf 1369155862660497424) (lf 1135026961187028999) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16174948553) (lf 9150566947541339553850) (lf 16174948553) (lf 16174948553)) (node (lf 8855486620552901755048) (lf 124806381404208) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957263) (lf 3227975) (lf 8191327236412815376420) (lf 5435957263)) (node (lf 66524279136281) (lf 8043618181331607306286) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571270) (lf 8486511197877514797142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1958063) (lf 140754334384208) (lf 1958063) (lf 1958063))) (node (node (lf 122058542629014) (lf 3391859) (lf 7969930289725995352120) (lf 122058542629014)) (node (lf 14161600707) (lf 1008908577555300404) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 9372063007504822370404) (lf 15101305037) (lf 15101305037)) (node (lf 8121147495) (lf 792711602964267022) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046832169) (lf 139647037456436) (lf 1153043564356943952) (lf 7046832169)) (node (lf 14698504331) (lf 8265060179407863906358) (lf 14698504331) (lf 14698504331)) (node (lf 1859747) (lf 1130525562327777302) (lf 1859747) (lf 1859747)) (node (lf 1139548161054703836) (lf 8117396137233185439766) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384593) (lf 3309861) (lf 114354578489376) (lf 1384593)) (node (lf 3691421747) (lf 1144039658134208519) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 9298194943326812946490) (lf 1761491) (lf 1761491)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125))) (node (node (lf 5570256915) (lf 3178841) (lf 8560145025396877279270) (lf 5570256915)) (node (lf 33539064422427) (lf 8043744282121173909550) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691900403601495359512) (lf 9372026971011221946454) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303419117745) (lf 6493893502061884063756) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476983971) (lf 3441021) (lf 990906273405468732) (lf 11476983971)) (node (lf 1630279) (lf 981902372551442484) (lf 1630279) (lf 1630279)) (node (lf 1843423) (lf 124803965255692) (lf 1843423) (lf 1843423)) (node (lf 16577781975) (lf 1153018271159943182) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959775243) (lf 963872583899070522) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323589) (lf 8412697182392592056374) (lf 130306155323589) (lf 130306155323589)) (node (lf 108203214782563847118798918) (lf 124805710135328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9408965512754617893054) (lf 8191246163922941165590) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11476885643) (lf 3424565) (lf 999907975236206624) (lf 11476885643)) (node (lf 34638441930791) (lf 1135043453861691399) (lf 34638441930791) (lf 34638441930791)) (node (lf 2007257) (lf 8486484170782192386124) (lf 2007257) (lf 2007257)) (node (lf 7584194661) (lf 1022424880303865918) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707987) (lf 3318163) (lf 1153022671488221232) (lf 50031738707987)) (node (lf 69823216705591) (lf 8855446057362144362542) (lf 69823216705591) (lf 69823216705591)) (node (lf 52233044189211) (lf 9150621008329054142554) (lf 52233044189211) (lf 52233044189211)) (node (lf 679987) (lf 8117360102938608271372) (lf 679987) (lf 679987))) (node (node (lf 56628003282983) (lf 819750798753185838) (lf 8191291221909447508030) (lf 56628003282983)) (node (lf 4899528773) (lf 1035951066443415604) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018385) (lf 124804099473422) (lf 53332690018385) (lf 53332690018385)) (node (lf 136905641238713) (lf 1153040261392826382) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15906152589) (lf 963882479503720524) (lf 15906152589) (lf 15906152589)) (node (lf 14027382927) (lf 9371972910223507357750) (lf 14027382927) (lf 14027382927)) (node (lf 57731273498697) (lf 138003205521440) (lf 57731273498697) (lf 57731273498697)) (node (lf 17248952545) (lf 972862187813208090) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 7969786158045244817434) (lf 548869)) (node (lf 129753781928076) (lf 1080976069815566412) (lf 129753781928076) (lf 129753781928076)) (node (lf 13624729743) (lf 9150666024534118629430) (lf 13624729743) (lf 13624729743)) (node (lf 66527500754985) (lf 124809468690464) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887797105876965343236) (lf 3473719) (lf 999913472794427424) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 1144052852273938437) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8486511192379956658252) (lf 1761367) (lf 1761367)) (node (lf 8389501005) (lf 999903577525436478) (lf 8389501005) (lf 8389501005))) (node (node (lf 1270064576834265098) (lf 3490145) (lf 8117423173124600873008) (lf 1270064576834265098)) (node (lf 1564859) (lf 8855464071760653877294) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357961242) (lf 9372026973210245202010) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007251) (lf 140746884087820) (lf 2007251) (lf 2007251))) (node (node (lf 88858040197222780681601030) (lf 963865983540641799) (lf 1153040264614051902) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 1035953265466703924) (lf 5973286981) (lf 5973286981)) (node (lf 53332555735073) (lf 1022418280012775438) (lf 53332555735073) (lf 53332555735073)) (node (lf 136904835801273) (lf 1153049057485979662) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 106501) (lf 3326221) (lf 1153043560733065242) (lf 106501)) (node (lf 96218744414351) (lf 1135024762163740679) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 8265105217603160948794) (lf 62128917192777) (lf 62128917192777)) (node (lf 136904835915977) (lf 91266109374502) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745239183) (lf 3277117) (lf 1153018272636338212) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 7896026214343152943150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 9372026965513663807564) (lf 119311441748119) (lf 119311441748119)) (node (lf 7449927727) (lf 1044959921408114758) (lf 7449927727) (lf 7449927727))) (node (node (lf 12819062935) (lf 3359083) (lf 8560289146082511536176) (lf 12819062935)) (node (lf 17248493745) (lf 981884780365135924) (lf 17248493745) (lf 17248493745)) (node (lf 15101305051) (lf 9298276029010826690656) (lf 15101305051) (lf 15101305051)) (node (lf 8121131061) (lf 1153043559793541132) (lf 8121131061) (lf 8121131061))) (node (node (lf 8486322024707362447494) (lf 123151745187845) (lf 8191345269503022563398) (lf 8486322024707362447494)) (node (lf 1663051) (lf 7896044233139708969014) (lf 1663051) (lf 1663051)) (node (lf 1153045214564942040) (lf 1022418280549646358) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 68727329366109) (lf 747680005542428694) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 335877) (lf 3178785) (lf 936845484885409824) (lf 335877)) (node (lf 11879702697) (lf 1080987064931844192) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579145) (lf 8855446063959214129210) (lf 132505178579145) (lf 132505178579145)) (node (lf 893027) (lf 1044959919931719728) (lf 893027) (lf 893027))) (node (node (lf 5436088337) (lf 3391821) (lf 7969786164642314584102) (lf 5436088337)) (node (lf 94300641405253634983526424) (lf 9150422825756193669166) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798001593970114710) (lf 8486529212276024311894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312605488510795824) (lf 140752723837016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1297089471455625232) (lf 3252619) (lf 8191345261806441168952) (lf 1297089471455625232)) (node (lf 97926681079912863791333380) (lf 1135009369000722484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 9298276032309361573990) (lf 1826911) (lf 1826911)) (node (lf 8523800631) (lf 990869989521358862) (lf 8523800631) (lf 8523800631))) (node (node (lf 15637749927) (lf 981884783385329718) (lf 8560289168072744091736) (lf 15637749927)) (node (lf 51132727140365) (lf 9298077847537477845046) (lf 51132727140365) (lf 51132727140365)) (node (lf 107598678076771388835266596) (lf 828747000475746330) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 14093884496544902398014) (lf 936831191234347030) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006739467) (lf 3260711) (lf 936853181466918944) (lf 1006739467)) (node (lf 12550824099) (lf 1144040757645852677) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 9298276008120105762874) (lf 14698569923) (lf 14698569923)) (node (lf 1958115) (lf 124807723647036) (lf 1958115) (lf 1958115))) (node (node (lf 84023517546404981246148614) (lf 3342681) (lf 8117504232420335550502) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 9150548926545760272430) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885015) (lf 8486511200076538052698) (lf 16711885015) (lf 16711885015)) (node (lf 9445818464106941382832) (lf 1153003977374351372) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10773132748219717271556) (lf 3383707) (lf 999917870841004092) (lf 10773132748219717271556)) (node (lf 12027736550504451858438) (lf 1117010363385823284) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 17114587355) (lf 124803965485068) (lf 17114587355) (lf 17114587355)) (node (lf 66527500640313) (lf 140747018305550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745452195) (lf 1035930175722176517) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 9371927874227233570870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608413863) (lf 6644269088) (lf 128108608413863) (lf 128108608413863)) (node (lf 17249067257) (lf 1153035863883120662) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1153022670011826202) (lf 155659)) (node (lf 26941189316623) (lf 1135019265344110668) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040648847) (lf 9372062982216054931510) (lf 16040648847) (lf 16040648847)) (node (lf 66527500738601) (lf 17181728800) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758472331) (lf 3227961) (lf 999917870841004064) (lf 13758472331)) (node (lf 101717107957911) (lf 918829986595897390) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 9371954907919625748556) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974509) (lf 140752723623998) (lf 1974509) (lf 1974509))) (node (node (lf 12550627467) (lf 3424613) (lf 7674737344151785357360) (lf 12550627467)) (node (lf 17114325175) (lf 8855473078959908634670) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 8486529217773582450784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023635) (lf 7969876222341210996748) (lf 2023635) (lf 2023635))) (node (node (lf 96218610196643) (lf 1080959575597105159) (lf 1153049060707205182) (lf 96218610196643)) (node (lf 7047159881) (lf 1144039658134208564) (lf 7047159881) (lf 7047159881)) (node (lf 12986944728738600452128) (lf 1022425976594284558) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9187586568371679461560) (lf 1153006177068728342) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 122887) (lf 3260687) (lf 990882084149297184) (lf 122887)) (node (lf 8781505959783715651726) (lf 1144031962157006934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716473473078722576) (lf 9150548933142830039098) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132506789388457) (lf 1022435873809694758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171595) (lf 3195205) (lf 140748494700580) (lf 1171595)) (node (lf 9076653869361651826838) (lf 8486322024702932336686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 8412697199984778100822) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974511) (lf 1130522267685158992) (lf 1974511) (lf 1974511))) (node (node (lf 14966841499) (lf 3375473) (lf 999900278654730296) (lf 14966841499)) (node (lf 17181425840) (lf 1080963973643681844) (lf 17181425840) (lf 17181425840)) (node (lf 16980353243) (lf 9150621013826612281444) (lf 16980353243) (lf 16980353243)) (node (lf 16712114405) (lf 7305586271203111387150) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288670247) (lf 136347495333895) (lf 8191327260602071187536) (lf 3288670247)) (node (lf 13758980291) (lf 8486340043499488362550) (lf 13758980291) (lf 13758980291)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 14020088513050675216444) (lf 1153012774138593302) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 335897) (lf 3293473) (lf 140749299908640) (lf 335897)) (node (lf 16174686377) (lf 1135030260460388448) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 8486529196882861523002) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007727) (lf 124806918275128) (lf 1007727) (lf 1007727))) (node (node (lf 14026940559) (lf 3211601) (lf 7674674288259443916838) (lf 14026940559)) (node (lf 16711622839) (lf 8043699246124900122670) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348761) (lf 9371972927815693402198) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507192074449) (lf 140752723869788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1297089471455625232) (lf 3449251) (lf 990896377800671292) (lf 1297089471455625232)) (node (lf 13758931139) (lf 1008918473160097844) (lf 13758931139) (lf 13758931139)) (node (lf 69825364451415) (lf 9372063014101892137072) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114800375) (lf 1153011674090078222) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416589993) (lf 1080963975187660854) (lf 1153043565162250332) (lf 12416589993)) (node (lf 100344237589254090412032012) (lf 8412679167994082541622) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003074085041039229124) (lf 1022424877887946778) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358953151) (lf 1044917583901851670) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 5033385995) (lf 3522863) (lf 140750239547424) (lf 5033385995)) (node (lf 64325524332597) (lf 1135039055815114757) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810643) (lf 8265105227498765598796) (lf 1810643) (lf 1810643)) (node (lf 1859787) (lf 120952923586620) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 3473755) (lf 8191345251910836518950) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 8486484154289517969454) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 9371954915616207143002) (lf 15101272265) (lf 15101272265)) (node (lf 958547) (lf 990868890009731084) (lf 958547) (lf 958547))) (node (node (lf 10773348927599102173188) (lf 3506559) (lf 140752253059132) (lf 10773348927599102173188)) (node (lf 127008023060679) (lf 1026940568519524404) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827031) (lf 1022431474018287628) (lf 1827031) (lf 1827031)) (node (lf 13872496543862660726840) (lf 8117459183229922230286) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550758539) (lf 1080966174210916410) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 9150593966940080570422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870068535266394278) (lf 138001460477984) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 17249050873) (lf 8191345243114743496726) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 548899) (lf 3211529) (lf 8191237158922709663770) (lf 548899)) (node (lf 34637770711055) (lf 981902375571374166) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074081079438) (lf 8265060181606887161914) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 108807751456828358694338600) (lf 90166597746724) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1679501) (lf 3359035) (lf 1044956066809085984) (lf 1679501)) (node (lf 101717107859607) (lf 1026916379263402030) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470487) (lf 9298185946023162839116) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980484301) (lf 1022438074846249028) (lf 16980484301) (lf 16980484301))) (node (node (lf 14698111115) (lf 3424615) (lf 8560226095687728234544) (lf 14698111115)) (node (lf 12819325111) (lf 9150666020136072118318) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 9371972933313251541088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056371) (lf 8117459182130410602508) (lf 2056371) (lf 2056371))) (node (node (lf 127005875314855) (lf 1144009971924451374) (lf 8191345268403510935620) (lf 127005875314855)) (node (lf 15638012103) (lf 1144040757645852724) (lf 15638012103) (lf 15638012103)) (node (lf 123710025179345) (lf 1022438071222370318) (lf 123710025179345) (lf 123710025179345)) (node (lf 1040507) (lf 972859988789952534) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1171591) (lf 3211543) (lf 855775192826560544) (lf 1171591)) (node (lf 62125695688745) (lf 1080983766396960858) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948557) (lf 8412697184591615311930) (lf 16174948557) (lf 16174948557)) (node (lf 136905372803241) (lf 140752723427366) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140973581) (lf 3342661) (lf 7969930278730879074340) (lf 1140973581)) (node (lf 31339772813337) (lf 9371765740242601426990) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976533143) (lf 9298140915524447191126) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040911023) (lf 1044959922079203408) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966841487) (lf 3482023) (lf 8191237175415384080440) (lf 14966841487)) (node (lf 4765294659) (lf 918836583665713204) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 9298240002412830916708) (lf 15101305037) (lf 15101305037)) (node (lf 2007269) (lf 8117261024846317568014) (lf 2007269) (lf 2007269))) (node (node (lf 3825541157) (lf 138547525812276) (lf 8560280156475442823248) (lf 3825541157)) (node (lf 1794251) (lf 9371783759039157452854) (lf 1794251) (lf 1794251)) (node (lf 1876195) (lf 1022438071759241238) (lf 1876195) (lf 1876195)) (node (lf 1153060609606975724) (lf 1153018271696814102) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1187975) (lf 3195173) (lf 999900278654697504) (lf 1187975)) (node (lf 16174686377) (lf 1117018059967332359) (lf 16174686377) (lf 16174686377)) (node (lf 5839151171) (lf 9371972912422530613306) (lf 5839151171) (lf 5839151171)) (node (lf 811051) (lf 1022438074040942648) (lf 811051) (lf 811051))) (node (node (lf 936845489248256140) (lf 3408215) (lf 7969849215037097885734) (lf 936845489248256140)) (node (lf 1531963) (lf 9150503890549486485550) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498056) (lf 9371981935014948159574) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303419314385) (lf 140754334498910) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11208532131) (lf 3375485) (lf 140750642249788) (lf 11208532131)) (node (lf 15369576645) (lf 1117004865827602484) (lf 15369576645) (lf 15369576645)) (node (lf 15101321435) (lf 1022395190134030348) (lf 15101321435) (lf 15101321435)) (node (lf 17114783975) (lf 7674638246268285353998) (lf 17114783975) (lf 17114783975))) (node (node (lf 3154468899) (lf 918836583665713157) (lf 3154468899) (lf 3154468899)) (node (lf 100344827939109294114897932) (lf 9298122883533751631926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9003074083391570215076) (lf 140747823931418) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9445881521099734106302) (lf 8191210135125922136086) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13624254603) (lf 3260721) (lf 1044942872669356064) (lf 13624254603)) (node (lf 11363716797751741530148) (lf 1144046255204073479) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810649) (lf 9298122895628379537484) (lf 1810649) (lf 1810649)) (node (lf 1663147) (lf 17180680252) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3244381) (lf 1153049059096592422) (lf 5972959257)) (node (lf 173731159187508) (lf 9371927869829187059758) (lf 173731159187508) (lf 173731159187508)) (node (lf 1117015867454570696) (lf 9298185953719744233562) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974899) (lf 7231862344203410636812) (lf 974899) (lf 974899))) (node (node (lf 125355601207458) (lf 126452897726469) (lf 1153030369009254462) (lf 125355601207458)) (node (lf 15503909063) (lf 1135026961187029044) (lf 15503909063) (lf 15503909063)) (node (lf 53332690051161) (lf 1044959917515800588) (lf 53332690051161) (lf 53332690051161)) (node (lf 136905775456441) (lf 8560226076996030562318) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879620749) (lf 1135009369739460666) (lf 11879620749) (lf 11879620749)) (node (lf 14027415695) (lf 8855464076158700388406) (lf 14027415695) (lf 14027415695)) (node (lf 1908841) (lf 124808529051680) (lf 1908841) (lf 1908841)) (node (lf 141303956250849) (lf 1153043560464629782) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 8117540254620284813338) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 1080981565829988359) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 9150503897146556252218) (lf 1712209) (lf 1712209)) (node (lf 128108608659657) (lf 140752723410980) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1215997189231337478) (lf 3506491) (lf 140753058463776) (lf 1215997189231337478)) (node (lf 100617327796375) (lf 1135002771930906670) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 9298194953222417596492) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211047) (lf 140752723673156) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832328845) (lf 3228009) (lf 1153040263674527792) (lf 14832328845)) (node (lf 17114325175) (lf 9372062977818008420398) (lf 17114325175) (lf 17114325175)) (node (lf 68725718605901) (lf 9371981940512506298464) (lf 68725718605901) (lf 68725718605901)) (node (lf 9224480056518695862450) (lf 1153035863212032012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 127005875364007) (lf 112155286732807) (lf 8117504250012521594950) (lf 127005875364007)) (node (lf 14564335817) (lf 1135043453861691444) (lf 14564335817) (lf 14564335817)) (node (lf 141302345474265) (lf 140752723230734) (lf 141302345474265) (lf 141302345474265)) (node (lf 2089211) (lf 140747554947094) (lf 2089211) (lf 2089211)))) (node (node (node (lf 139271) (lf 3326231) (lf 1044926379994693664) (lf 139271)) (node (lf 11216124826914795094032) (lf 1135026961925505114) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16175079633) (lf 9298140900131284402234) (lf 16175079633) (lf 16175079633)) (node (lf 9150634525732254580904) (lf 855780692867924016) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731789) (lf 3260743) (lf 1153040262869221412) (lf 2214731789)) (node (lf 66524279119913) (lf 8264979110216524578862) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 8855446079352376918102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1974385) (lf 1022438076188426328) (lf 1974385) (lf 1974385))) (node (node (lf 122058542629006) (lf 3424627) (lf 1153035866164822072) (lf 122058542629006)) (node (lf 8338874188302428700867) (lf 1026922976333217844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980353229) (lf 9372081021903331885156) (lf 16980353229) (lf 16980353229)) (node (lf 8121147479) (lf 828740400520101902) (lf 8121147479) (lf 8121147479))) (node (node (lf 7046897705) (lf 837769595309211702) (lf 1153049061915164752) (lf 7046897705)) (node (lf 1679437) (lf 8412634131997808754742) (lf 1679437) (lf 1679437)) (node (lf 1876069) (lf 1044959918186889238) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 8191183113528157863958) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646737) (lf 3326245) (lf 118753161871392) (lf 1646737)) (node (lf 3959857203) (lf 1144039658738401380) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 9371981919621785370682) (lf 1794259) (lf 1794259)) (node (lf 1941731) (lf 140754334187576) (lf 1941731) (lf 1941731))) (node (node (lf 1237015) (lf 3211609) (lf 1153025969352065062) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 8265105211006091182126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 9298276023513268551766) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9445818464107210014928) (lf 1152999579327774732) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013854883) (lf 3473789) (lf 999913472794427452) (lf 12013854883)) (node (lf 56630687899719) (lf 1008923970718318644) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114603743) (lf 1022407284762116108) (lf 17114603743) (lf 17114603743)) (node (lf 16577781943) (lf 7969822180245194080270) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433771) (lf 981886982408585274) (lf 1433771) (lf 1433771)) (node (lf 114912724033677) (lf 8486484158687564480566) (lf 114912724033677) (lf 114912724033677)) (node (lf 108203214782563847118798886) (lf 124806381305888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002361) (lf 1153030366324899862) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13624369291) (lf 3522869) (lf 1044943972181000224) (lf 13624369291)) (node (lf 34638441930775) (lf 1135043454599921784) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810629) (lf 8855419052257054507084) (lf 1810629) (lf 1810629)) (node (lf 8389533805) (lf 1022431477373730878) (lf 8389533805) (lf 8389533805))) (node (node (lf 50031738707979) (lf 3375457) (lf 972874282441343024) (lf 50031738707979)) (node (lf 69823216705583) (lf 9150593962542034059310) (lf 69823216705583) (lf 69823216705583)) (node (lf 51133398278171) (lf 9298194960918998990938) (lf 51133398278171) (lf 51133398278171)) (node (lf 111830139851395718072385586) (lf 8191147079233580695564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 56628540153895) (lf 837765192095219717) (lf 8560226103384309628990) (lf 56628540153895)) (node (lf 5436416071) (lf 1080987063388209204) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018337) (lf 137998239006734) (lf 53332690018337) (lf 53332690018337)) (node (lf 136905641107641) (lf 8191345238716696985614) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 96768433094796) (lf 981896878013235276) (lf 96768433094796) (lf 96768433094796)) (node (lf 16040845521) (lf 8855473083357955145782) (lf 16040845521) (lf 16040845521)) (node (lf 66528037642343) (lf 120952923586592) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482770506747171700960) (lf 990876586591125530) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 1153018271965249562) (lf 90119)) (node (lf 129754184581260) (lf 1117004866834595916) (lf 129754184581260) (lf 129754184581260)) (node (lf 14966939791) (lf 9298239977124063477814) (lf 14966939791) (lf 14966939791)) (node (lf 66528037642341) (lf 138003608223776) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1207006482449645572) (lf 3522871) (lf 1044949469739221024) (lf 1207006482449645572)) (node (lf 93696104730988573316399126) (lf 1144052852273938439) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775721043) (lf 8855446073854818779212) (lf 52232775721043) (lf 52232775721043)) (node (lf 16175177957) (lf 1130525565012131902) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269899) (lf 3514795) (lf 1153025970023153712) (lf 1269899)) (node (lf 17114325179) (lf 9150611976940543574062) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 9298276025712291807322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007219) (lf 8117423153333391573004) (lf 2007219) (lf 2007219))) (node (node (lf 88859811084653856798556166) (lf 963865986829303854) (lf 8191345265104976052286) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1080989262411497524) (lf 7047028805) (lf 7047028805)) (node (lf 53332287299617) (lf 78071969841166) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445854497302812360920) (lf 693636808134836246) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 303109) (lf 3162383) (lf 792723697592205344) (lf 303109)) (node (lf 7010555477762724118670) (lf 1135024762902249558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192721) (lf 8412679170193105797178) (lf 62128917192721) (lf 62128917192721)) (node (lf 136904835915945) (lf 124805710315558) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187983) (lf 3350935) (lf 8560118002699601379364) (lf 1187983)) (node (lf 9076653869361651925158) (lf 8043600166933097791534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 9298276018015710412876) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523735087) (lf 140752723689542) (lf 8523735087) (lf 8523735087))) (node (node (lf 14966546583) (lf 3391851) (lf 1153043562209460272) (lf 14966546583)) (node (lf 12752191664) (lf 1008906378532012084) (lf 12752191664) (lf 12752191664)) (node (lf 123709890977997) (lf 9372063005305799114848) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389566565) (lf 1153049057351761932) (lf 8389566565) (lf 8389566565))) (node (node (lf 8486322024707295297670) (lf 123151745187847) (lf 1153042464174211142) (lf 8486322024707295297670)) (node (lf 6107537483) (lf 8043618185729653817398) (lf 6107537483) (lf 6107537483)) (node (lf 1153045214564942032) (lf 82470016352278) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 68726792364093) (lf 7305658333195195957270) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 204817) (lf 3211553) (lf 972874282441244704) (lf 204817)) (node (lf 11879702673) (lf 1117015861950873696) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353741) (lf 9150593969139103825978) (lf 132506252353741) (lf 132506252353741)) (node (lf 893003) (lf 140752723509296) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3457357) (lf 8117360117232259432486) (lf 5436219409)) (node (lf 11511308765289750265880) (lf 9297996778346138517550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777753) (lf 8855464093750886432854) (lf 1777753) (lf 1777753)) (node (lf 13577312605488242360368) (lf 140754334449752) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 158336117121048) (lf 3375481) (lf 8560280143281303289912) (lf 158336117121048)) (node (lf 11953940559313576148996) (lf 1144016568389681204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690034775) (lf 9372063008604333998182) (lf 53332690034775) (lf 53332690034775)) (node (lf 7986798679) (lf 1044913185855111182) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879653541) (lf 1008906381149601846) (lf 1153043564893814872) (lf 11879653541)) (node (lf 59929625468997) (lf 9371864823832450269238) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307766132933) (lf 1022418280818081818) (lf 130307766132933) (lf 130307766132933)) (node (lf 14093884496544365527102) (lf 972859988790181910) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1812045835) (lf 3309863) (lf 972881979022753824) (lf 1812045835)) (node (lf 102266796662946) (lf 1144040757645852679) (lf 102266796662946) (lf 102266796662946)) (node (lf 14564352197) (lf 9372062984415078187066) (lf 14564352197) (lf 14564352197)) (node (lf 2056431) (lf 108858295500860) (lf 2056431) (lf 2056431))) (node (node (lf 10256777044238889312262) (lf 3359067) (lf 8560226090190170095654) (lf 10256777044238889312262)) (node (lf 1126004372998078618) (lf 9298122879135705120814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709622509769) (lf 8855446081551400173658) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445818463007429755056) (lf 1153006176397639692) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10773348921001831055364) (lf 3408255) (lf 140751984590908) (lf 10773348921001831055364)) (node (lf 13490512067) (lf 1135024762163740724) (lf 13490512067) (lf 13490512067)) (node (lf 1827035) (lf 1022421578413490188) (lf 1827035) (lf 1827035)) (node (lf 13872496543863466164312) (lf 8117423154432903200782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550791339) (lf 1035930175722176519) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 8412724203990356328502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407143297191) (lf 15234203680) (lf 131407143297191) (lf 131407143297191)) (node (lf 17249067249) (lf 8117540252421261557782) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 990876586591354906) (lf 286731)) (node (lf 34637904994319) (lf 1144026463994478597) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845455) (lf 9372080996614564446262) (lf 16040845455) (lf 16040845455)) (node (lf 66528037642313) (lf 17181925408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758472331) (lf 3277113) (lf 1044953867785797664) (lf 13758472331)) (node (lf 105015777091751) (lf 963865983540690990) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317923927) (lf 8486529206778466173004) (lf 65427317923927) (lf 65427317923927)) (node (lf 16980484325) (lf 1022425980218163268) (lf 16980484325) (lf 16980484325))) (node (node (lf 14698111115) (lf 3457381) (lf 1153030368069730352) (lf 14698111115)) (node (lf 1564847) (lf 9150620984139798331438) (lf 1564847) (lf 1564847)) (node (lf 9224371956933029675162) (lf 8855464099248444571744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023603) (lf 8191237151226128269324) (lf 2023603) (lf 2023603))) (node (node (lf 100616656707747) (lf 1080959577141149742) (lf 8117459212916736180292) (lf 100616656707747)) (node (lf 13490512069) (lf 1080990361923141684) (lf 13490512069) (lf 13490512069)) (node (lf 123710025212121) (lf 1022431474152505358) (lf 123710025212121) (lf 123710025212121)) (node (lf 9445854497302006923448) (lf 828744798566613014) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 188423) (lf 3293455) (lf 999889283538255904) (lf 188423)) (node (lf 8781505959783715618958) (lf 1008926172358901850) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 9298122885732774887482) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136904835899593) (lf 1022438072832983078) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745222795) (lf 3227973) (lf 8117423166527531106340) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 8855256906177794457646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 8486484176279750525014) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194287) (lf 1022438075651555408) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819030159) (lf 3408241) (lf 140749836877880) (lf 12819030159)) (node (lf 140750240546992) (lf 1116992771199516724) (lf 140750240546992) (lf 140750240546992)) (node (lf 1810651) (lf 9298194966416557129828) (lf 1810651) (lf 1810651)) (node (lf 2040053) (lf 8117243010447808053262) (lf 2040053) (lf 2040053))) (node (node (lf 3825541159) (lf 136348502523956) (lf 8560262142076933308496) (lf 3825541159)) (node (lf 14698520779) (lf 8855274924974350483510) (lf 14698520779) (lf 14698520779)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 14020088513050138345532) (lf 792716001816215574) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 598041) (lf 3326241) (lf 936849882931986464) (lf 598041)) (node (lf 1450129) (lf 1144037459715145824) (lf 1450129) (lf 1450129)) (node (lf 8855446076609772716176) (lf 8855464078357723643962) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 909387) (lf 1022424879901212728) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3244369) (lf 8560118003799113007142) (lf 11879456909)) (node (lf 136901614297257) (lf 8265060175009817395246) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526426882073) (lf 8855473100950141190230) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303419363537) (lf 140754334482524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1335331) (lf 3473785) (lf 999903577189630012) (lf 1335331)) (node (lf 125907840311491) (lf 1026932871938015284) (lf 125907840311491) (lf 125907840311491)) (node (lf 1576329145255452758) (lf 9372081028500401651824) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 16712130791) (lf 8117315068041846112270) (lf 16712130791) (lf 16712130791))) (node (node (lf 15637815465) (lf 1135007169977434119) (lf 1153049062720471132) (lf 15637815465)) (node (lf 100344827885064449117683724) (lf 8486466144289054965814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9003074085041039229092) (lf 1022431474957811738) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358887647) (lf 140747555176470) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9597722763) (lf 3178801) (lf 936856480001851424) (lf 9597722763)) (node (lf 64325255864357) (lf 1135039055815114759) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728709) (lf 8486466156383682871372) (lf 1728709) (lf 1728709)) (node (lf 1859755) (lf 122052435230780) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3490139) (lf 8560280133385698639910) (lf 3825410071)) (node (lf 68723570860085) (lf 8855419035764380090414) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711950553) (lf 8486529214475047567450) (lf 16711950553) (lf 16711950553)) (node (lf 958515) (lf 999876089398689804) (lf 958515) (lf 958515))) (node (node (lf 11342749859) (lf 3539327) (lf 140752387293244) (lf 11342749859)) (node (lf 14430036163) (lf 1035947767908483124) (lf 14430036163) (lf 14430036163)) (node (lf 17114587351) (lf 1022435872064864268) (lf 17114587351) (lf 17114587351)) (node (lf 13872496542763149099064) (lf 1153030365788028942) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11879669925) (lf 1116994971229945914) (lf 11879669925) (lf 11879669925)) (node (lf 8707854109071898083468) (lf 9298167919530025418806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8781695141208057757862) (lf 107758783856672) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 141304224686305) (lf 8560280124589605617686) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 8117459189826991996954) (lf 77978150488493595035746308)) (node (lf 61027123585039) (lf 1008923973335646294) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071978771065159822) (lf 8412634134196832010298) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 108807751488355205353373736) (lf 1022424878559035428) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3391803) (lf 140752253059104) (lf 1171471)) (node (lf 135802102669479) (lf 1035923578652360750) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 9371972922318135263308) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072813) (lf 999906876060319812) (lf 2072813) (lf 2072813))) (node (node (lf 14698373275) (lf 3457383) (lf 1153035865627951152) (lf 14698373275)) (node (lf 12819325103) (lf 9298239972726016966702) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 8855473106447699329120) (lf 1810525) (lf 1810525)) (node (lf 1859795) (lf 1153030365653811212) (lf 1859795) (lf 1859795))) (node (node (lf 100617059360931) (lf 100064618266676) (lf 1153042464039993412) (lf 100617059360931)) (node (lf 14027399365) (lf 1117024657037197364) (lf 14027399365) (lf 14027399365)) (node (lf 141302345490649) (lf 1130524462279262222) (lf 141302345490649) (lf 141302345490649)) (node (lf 1007707) (lf 990874387567869974) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1237127) (lf 3227927) (lf 936839987327189024) (lf 1237127)) (node (lf 62125695688721) (lf 1117012563415990362) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432081) (lf 8486484160886587736122) (lf 14027432081) (lf 14027432081)) (node (lf 9150666052579048063176) (lf 140754334040102) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214731791) (lf 3162439) (lf 1153035864822644772) (lf 2214731791)) (node (lf 66524279136309) (lf 7527109347266800336942) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 9371927891819419615318) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089199) (lf 140751447810128) (lf 2089199) (lf 2089199))) (node (node (lf 104463940632718) (lf 3539313) (lf 1153029269094957112) (lf 104463940632718)) (node (lf 5570650179) (lf 963872580610506804) (lf 5570650179) (lf 5570650179)) (node (lf 16980386013) (lf 9372026978707803340900) (lf 16980386013) (lf 16980386013)) (node (lf 2023543) (lf 1153006176531857422) (lf 2023543) (lf 2023543))) (node (node (lf 7046766629) (lf 139646432870405) (lf 1153042464845299792) (lf 7046766629)) (node (lf 1663115) (lf 7896125297933001785398) (lf 1663115) (lf 1663115)) (node (lf 1892579) (lf 1130524462816133142) (lf 1892579) (lf 1892579)) (node (lf 1153060609606975708) (lf 7674674279463350894614) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1384583) (lf 3227941) (lf 1044936275599491104) (lf 1384583)) (node (lf 16174686353) (lf 1135032459483644004) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 8855473085556978401338) (lf 6107586627) (lf 6107586627)) (node (lf 614443) (lf 1130524465097834552) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 3424599) (lf 8117423167627042734118) (lf 1812127763)) (node (lf 34638710399003) (lf 9298077843139431333934) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210438467608) (lf 9150666042126304673878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303419314353) (lf 140753059471464) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11476967587) (lf 3391869) (lf 140750776483900) (lf 11476967587)) (node (lf 15369609413) (lf 1135019264605519924) (lf 15369609413) (lf 15369609413)) (node (lf 15101321431) (lf 1022399588180606988) (lf 15101321431) (lf 15101321431)) (node (lf 17114783959) (lf 7969786151448175050766) (lf 17114783959) (lf 17114783959))) (node (node (lf 3959808043) (lf 918836583665713159) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 9371909859828724056118) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892455) (lf 90166597550112) (lf 1892455) (lf 1892455)) (node (lf 9445881521099733975230) (lf 1153025968278323222) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10403045515) (lf 3309873) (lf 936857579513495584) (lf 10403045515)) (node (lf 11363716799950764785700) (lf 1144046255808168048) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16443449541) (lf 9371909871923351961676) (lf 16443449541) (lf 16443449541)) (node (lf 9224444023323630321834) (lf 17181728828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3277149) (lf 8191183127821809025072) (lf 5973155865)) (node (lf 1564735) (lf 8412724199592309817390) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 9371972930014716657754) (lf 1794139) (lf 1794139)) (node (lf 811091) (lf 1153011673955860492) (lf 811091) (lf 811091))) (node (node (lf 1368103) (lf 139647037456389) (lf 7969930293024530235454) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1144034160575987764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690051153) (lf 140752723214348) (lf 53332690051153) (lf 53332690051153)) (node (lf 136905775325369) (lf 1153035863346249742) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15906250917) (lf 1144016568389681157) (lf 15906250917) (lf 15906250917)) (node (lf 14966988999) (lf 9150611981338590085174) (lf 14966988999) (lf 14966988999)) (node (lf 62129454243941) (lf 138002668584992) (lf 62129454243941) (lf 62129454243941)) (node (lf 17249018097) (lf 1153049058022850582) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 8191345245313766752282) (lf 1335435)) (node (lf 97318524510375) (lf 1080981567373705302) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 9298077849736501100602) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905372803303) (lf 140754334023716) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1215997189164187654) (lf 3522875) (lf 1153012775078117412) (lf 1215997189164187654)) (node (lf 105015642742935) (lf 1144009971319865390) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 9371981929517390020684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523751535) (lf 1022431477910601798) (lf 8523751535) (lf 8523751535))) (node (node (lf 1810573) (lf 3260777) (lf 8191345257408394657840) (lf 1810573)) (node (lf 12819308721) (lf 9372080992216517935150) (lf 12819308721) (lf 12819308721)) (node (lf 68725987057741) (lf 9150666047623862812768) (lf 68725987057741) (lf 68725987057741)) (node (lf 2007157) (lf 1153040261258608652) (lf 2007157) (lf 2007157))) (node (node (lf 6715398561535624495238) (lf 112159246352436) (lf 1153035867104346182) (lf 6715398561535624495238)) (node (lf 15638077641) (lf 1144050653250650164) (lf 15638077641) (lf 15638077641)) (node (lf 141302345474257) (lf 140747018821646) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056411) (lf 738672806287671318) (lf 2056411) (lf 2056411)))) (node (node (node (lf 204807) (lf 3162395) (lf 140748628738080) (lf 204807)) (node (lf 1369155862660448272) (lf 1144034161180262490) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15101206673) (lf 9371927876426256826426) (lf 15101206673) (lf 15101206673)) (node (lf 9150666052579047833768) (lf 1022424879364341808) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473613) (lf 3293511) (lf 1153043561404153892) (lf 3288473613)) (node (lf 66524279119897) (lf 8412553062806469427246) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129454063665) (lf 1022439175700070488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122058542596238) (lf 3473779) (lf 8117540271112959230008) (lf 122058542596238)) (node (lf 1613893) (lf 1035930175722176564) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 9150666050922397696102) (lf 1810637) (lf 1810637)) (node (lf 8121147447) (lf 78069352366094) (lf 8121147447) (lf 8121147447))) (node (node (lf 11342766245) (lf 918834388602028086) (lf 8191345279398627213400) (lf 11342766245)) (node (lf 51132727140427) (lf 8486421108292781178934) (lf 51132727140427) (lf 51132727140427)) (node (lf 57731139018789) (lf 140754333909014) (lf 57731139018789) (lf 57731139018789)) (node (lf 69826438225983) (lf 1153022669743390742) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1646761) (lf 3162407) (lf 120952453562400) (lf 1646761)) (node (lf 3959873587) (lf 1080990361923141639) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 9150666026733141884986) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 104460248924220) (lf 2056429) (lf 2056429))) (node (node (lf 47832447000599) (lf 3227993) (lf 1153029267886997542) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 8412679163596036030510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900407449987383320) (lf 9372062999808240975958) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445818464107210014896) (lf 675616913946230796) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013887651) (lf 3506557) (lf 1044949469739221052) (lf 12013887651)) (node (lf 12027664485213765386246) (lf 1026938369496236084) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 14967070935) (lf 1022408384273760268) (lf 14967070935) (lf 14967070935)) (node (lf 16577650871) (lf 1153022669206519822) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400995) (lf 1008908577555300357) (lf 1400995) (lf 1400995)) (node (lf 121510062301325) (lf 8855419040162426601526) (lf 121510062301325) (lf 121510062301325)) (node (lf 108203214782563297027211302) (lf 138000520839200) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304359002353) (lf 8117504223624242528278) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 7453250302387237781643) (lf 3359031) (lf 140750776483872) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 1144050653250650117) (lf 31339772698647) (lf 31339772698647)) (node (lf 2007261) (lf 9298140910026889052236) (lf 2007261) (lf 2007261)) (node (lf 7584194637) (lf 1022435875420307518) (lf 7584194637) (lf 7584194637))) (node (node (lf 1270046982567772170) (lf 3408225) (lf 990888681219260464) (lf 1270046982567772170)) (node (lf 69823216672815) (lf 9298167915131978907694) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909905947) (lf 9371981937213971415130) (lf 52232909905947) (lf 52232909905947)) (node (lf 2023669) (lf 1153018271025725452) (lf 2023669) (lf 2023669))) (node (node (lf 30239724199971) (lf 837765197262700590) (lf 1153035866567475262) (lf 30239724199971)) (node (lf 5973286983) (lf 1117015860944044084) (lf 5973286983) (lf 5973286983)) (node (lf 53332689952801) (lf 1022407284896333838) (lf 53332689952801) (lf 53332689952801)) (node (lf 141303956185305) (lf 8560280120191559106574) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 129754184630436) (lf 1008918475777507404) (lf 129754184630436) (lf 129754184630436)) (node (lf 14966988943) (lf 9150620988537844842550) (lf 14966988943) (lf 14966988943)) (node (lf 62129454243913) (lf 124809334456352) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162371) (lf 140747823382554) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p41168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6432f865b06264c345b2856f0eae1f6a986c4530a8e140a985c7e916fe146c28c8b9d0d2a2d522a9c51f0a3a2dfc2a98b72a6131d0435187c0a60f19b438b8512a60b0ed433b529f91d24a7a981c34d00454c0634487f10f694bfe1ab83eca5fb10d420a52fb87560f928edc39b00c147661d7845d0a56144a175c7a123b20bac8ed8265254d20fe4a8883ea5f305141bf92f790964bd640c8052a3b31e8433a81eb03da4762979c849111b251444652f1839618fa977c10905d1238e471889191f62242976c45309414bae27085a4a5d3056c33b52e78d3e4b62972c69f0f8124a635786e28cb324a432c528d8d561f4a4abc7570fa5202e405895690231e5c1d3868525190c0e40889550f550ba63d081e706060ba2971c0b1082d4b663cb88e925b24a7a970c10905cd4b7e21985a2a5b71a6496d52dd83c24b6e04a8202a5b3239c3e088110dd225543d452d792ca239a94fc7970a0e1414327929ea5ab1e543e352d386ea4752968c6ad0db948263999208a59f1aac3ec49058e8a1f12474c79312c6259c408880b12aa23a4967480d901a2412967c5070a0a191c37687a8a4ef1e841309276a59b0ac4119832685cf1e84130831505cd4b2e22f8022a5931e8417552c78fd22dfa261c75f01d20aba25ec4c30e1a12f2962c6a70f2a1d1417f87c2a5871e8417452c18d5a19da95fc7950f524a0495ec7950e821a8c3e145df8b5e177a95dc5b70d660dd43ad85f2a57313842d152b787564a4295ac7df0fa94ace0e281bf0b9d4ac62db85bb03414abe8f587c0924b20444928658a55b19644aa8965124923be40688eea557256447452a9876e0ecc01152a787760ee401152a587620eb4011521fa43e23a2951c5f70bb94a8648a8968a53f1bcc3e0529d8b7216ec011529b92ba231e49a88c6a533156c09e52978d864a564ab8959125d4a4e8f0892ca5231a64927528f874e1e54946c967101623a44b1881112aa14743d486ed0a054a2e34f92898f2a1f0a943c0b103ce0c5c11652858b6a1a4c92752838ebe03a41545281a4ca258a436c71b0989203e407886ca4ff1d043a28b91032a2cba48ac94d122949f60eb8218924f249c32c527b883a1b1293cc7c924c2086293bc31505c949d604a8204a4e7097c16e527183ae097c17147c18f2a1f02937c41d0d8149b629b926b8e661eca934c50307a2239c4b288c2a4cf239c932c96512a921ae49a886aa4c71e540eb82fd043a1f24930c86b126a25aa92fc753059a1e3292ec2c700a6223c40cc92b1031496e0df815502e9496601c81c10442067a082c953108d040e082800d0205495e05e8142808b01240228067010547563ae91d4a4ab1c3c38d84baa49317941ca9248a4a700e40ee81df034149460e081bf03fd493e3d081e10ced493635983ab0ced492601c9248a497254c4385249834600841bb524780760e540305245873e1e0436a863e90ab254c42a524380720182920c1bf007205540d1523f8072070c030523d807207040d248b792a222da91dc79d0e9a1ae418887d4a4731e6c34787310f6948de1688060a46b0e7c03052338dfa0b7449e894d113148561829214a46313bc2d2522f88ba149629292038f3e154c901522d8d76106a915c115004548a64b28894a44f1e5412f874505c647ec3e15225832609141175223a40e1622910c96511f9487e4058966a3af475c28a521d86de008a90ac7a123dd47b6058822c9a571a5c1014a6181d212fa3dfcd430f2a47b490b8d411a562554408889511ce258c8ee8cf90f7e1bcc53051dd8f3e14bc90a4a61a3ba298290dc79f0a624852695d2171a82350c3ca8b8f0e52486c3d68d2b0a3633e290dc2ef18ae48663d08109060a47ba90bc7330d2e47d28f6c54523d9484e299810b0f36484a90ac10b2427159c1da8510a41b16d42e6520b8ebe1c72530d20b23da1e54530920d199e1d0c3e087bf0d361a9c67c8b0d0f3e0ed40588515082e106c232839106ed48369059213241a33e2909d20b23da1e5428d87bf0de61d142818bfd0c9e03a43e382f7027547b62a4854b19f2333c3cf810b23d94846074813aa3bb03e40858cf90a3614123dfc7950f82193c3e282f70a36140c8ee845318ae1efc667520b8f2a15142b38cf90a3615b4667874308a6482a907c0b1027948363cf91eca4171f043278502a41315043db5207a3c223f2902c79f08c2157c901c3b50a1948063cf84610abe0ed428a51ff8b6a0d5c2ea4d2b8f5a1eac28b851f0cf21a0464c8d2b012a0d5c1d783eca3fb1e543e287c70dd2190c3d551fb92ce225e4ac8896a3f3097416e51f78a821eca8fac79b0a821eea8f9c39b0c7d47c63ca88e711d22044405895512ce1ea432187c0a3df078417451dd8f421e543e091dd0c9e1a9c2838b0d01f2079c17651ed876a118428a51eb8cb2259c493c959124d47a639086850f55479e3ce87e923cb0c4c3ec51e384c209940d147bf8df615b43538b0d0162194432687bf05c603e4187813c8f7f11442b686a7161a02c4327864d05ee1efc17d8bfd01d21d7c25f814109c203e468b851b0a0d47864b28962a3bf1ccc3dd51dd84c22ff43a2826514c21f143e082f705fe1a6c58681e7016208c411681c10345476e289871b05d5476628991d788ca008a8eac5b70d6a06742f951d38eb21f6a31cc52d0a1918de31b805f0c71) (ReplayFast.packedGroup 6 0x4f3e83191610b0e459a9e6c66f0cda01fc94e53cb8d4617729e4c7030e161e1a9e3c035007208aa9e2c7970f3230f29e1c6290f0d4f063cb87951a154c663a886ad0b6e187c98c53bf807612f29dec5bb0cde05d410053bb84a64cd29dcc7410e86334a8cdc55914c13da67b4820d21b9437e86f919aa76f1d4439784e50f151e4635386a316211e3e3c786ff0f214ed61db80ad00fd4ece2798060a7631cbc22e871c859f0b3c03053af80ae006c0ba53ad806e00e415753ab8d5a10d437153a98e5e13c43c353358d5a4cd2181c79306054e9e2d786a50e924e9a9d1c1d727454e1e3a99386a7470bf49d153a7830617729d2c251040d4e8e35391918f2646429d0c705094a1e2a9cfc7270d021eae3c987aaa73716dc9cd539d8d5a10f420c47ad8f261eb28fcc1d723f14e6e30f874f27014e66356843d0dc54c5e30f86a90dbd4996229854d0a0946463d59265262d22562a687c086070c0c44a50dfa1be17648c853978cea0fb29cac2670e394e4e3cc81d705f20b729c8c66b0dc54e3e2ab85a8a71b06ac719537180a64dc4044538b859a0c0415353898d561f529c3c2cd06160a9a9c2c2cd06160cba9c1c6ad0dbd4e0635485ec91cf239c4b288fd0b114dfe35782490dbd4df616687530f1117362da872d0c5217329bdc4e50975243e49a890ea6f3156c2d44827805a25444138098a6ef212c0a553498d46176a99ec84f0859205e4a2881700a5213e4698145114e213a99cc42d265f4cbc0294ec7a6724cf431a86671d8e1b8c9a4825700c14dd6486894d12b54da611081a0a6a3236c419c951106524ee4ac893b0df93b1e99e933908821c2438093690f161b646df92369d53051471bd351106d36fe7638e490e261c243398667006e00d401c803b1b7e368471b822b1d5213041068493130d492e28e8c8c90432084925823ea6e70e1426f5371a68e205246fc8df128a4dbe424814ca6d311049b4536d90ee23ec41753698f0a1b6431a936900c14dae28e851b13fd4da633380350ce600e411580370e121c541558e5d1c9236fc6d08e3704fe08344bd53679a5233ac2a68cc0a6cb050c082c10510414d8e2268060a6c30bfc563534197664d04607535f8e821d24607535d84ba097c598535b92d2220e4a68882a6b31cac49ec94d127a1bf243cc95910f14d5e4a288dea6ab21149a9c951104d4d464a28848a69f1d0435184c1097e15141ad87c92542176a9a6d31f11354d2e17c8c0ea69319c4333933ea68f254c4105345819601829a1c2fb26830bf4559533f806a00ec20a533d8cce4cee12886dea6731c2433387010c661b741ce8786a66f20844a98834995b1524656533588821b8a518ca3100c12066029881911c14cbe9978816a6670e2407a858709be10bc998c8df265f2514467532d9056215e4a28856a6570334030532788820182992c249065d4c7612b825500c14c6e357822ca62303bc07b84a0a58f1e6c2a091dea55f078c0ef8022a4ff0cec19c8482a3df04248f7526d913e22a4478526b8f3a1d5435887d4a4431e6417d8904a3ef163491088e68a5b1e7c296926aa3cb1e6c93649638f361ccc8fb45518aa2245e90c8b4291af253446b463988ba18e22a8c55126351f1e34f854d0e864aba3e1c0d300c1154e454889e8aa31f0c2a88571173d15463e185450d322d543468b970d3e15443e0896312ca25542a993108aa31a345cb869f0f86151434c8b550f3219e43a18b65122e1f1c4b1928f12ca2dcc4aa85512622147c5bf49178e822e443a28b2f0cc6196c98e47c38d322d548f28b9f258e4c444ae8955126a259448b89630f861bd493f531d85ee0bf454d819d2627090411447c38d1a2e5c34f8693171216b43cc86630cb61f0c17b82fb05fa2cbc54d8241262608a2963c51d263a11745b9527fa58e47945cf932b264e2d94992874117221cdc32e865b06ea4cb493f85f2a65b1a3434986610cba196c1ba84110bd60e7c32053258d1a2e5c8f28b9f0d3e1e6499287c2a6570bdc17e8a9b2653090419653278d1a2e5c8f28b9f0d3e1e64331865b0e864c943e182f705fa2a6c058824104594c963498b890e4e16b434c8b550f32258c4b48965129a255449e93110dfa114498e51e5a58e197c32d91e4a647221498fc935122d4c76330865f0a2e14742868b72a3cf15748f352738f320bec939531382ee06749518b90a58f4b1c3468b96a58f4c7c963896312ca25549898b7324322d0c34b8b9d0a3a4c42963d2c7173e4c742a2931316e615345b2854916fe4c8c34f87950cc2196c3e192bd0e8a2e44597837501d210442d084bca64748645a182f705f60bf45978a9b01d24c86058813ea63b4b1c5cf869f24322d0c3ca86630cb64c743e087c726121cdc3a2874305ee0bf45c88b2f16ca2a6c0ce80e904520c94156531da63a4c7e34c8b54a63b4b1c5cf931316e619e4947931b8d2e2e7298cc3750bd54c5e4b18895262b1e543e186f505b94c4e22e86610cbe159c98952c7a58e2dcc2b292c716e6198432f845d262714bc286530fa4522552985c6c3046608a2963d2c724322d0c98587e1173a4c444ad894d127a4c3c5aa8691171216b439383130ae21e6432f865b0fb6474c39b8757165e2d9412f84530df94c3e90c8b4326161f845ce931112aa259447383a7261d4c463cc86790f521c9c3498b88a61f)) (q (ReplayFast.packedGroup 6 0x141aa3dc34d090551e622e9472a8ef1adc3ed547586e2008aa39c3b50a1951c618887daa8df1a4c2ea546d875e5182997c1e105c910ae997842aa8d723bc4b687c4a8d31ce4390945ea8cf259c40587a8a8cb1a0439387a88a87150c3dd54638eb60dd422d84e1097551363a7944ca7430dd420846398c364e82296c6390cc214b2a30c699012a0faaa2fd1f10a06191c32787a925021f02a2ec8ff11fa202c8f0945b8f52190c3e05459a3c2140c32787c0a8af0d6c2f5544d8c365132a06c3af0d220d5ca06859507c951560b88022a89b17ac2f8865b0d6a4acca26819ea8a7131c3b35451a5021eaa175c11105d5513e066822ca89b05542e7544ba81a4e84a24c3a109e94f869f0895ea88f0714320544588b6120a050c1e9014208b2a21c8b9115a0d12a20c1c5033d50fe4af87a8a87b4aac281543b8686229c02954398e461702a1bc767286b24444a354338a7e0f92a18d09120fe124c7ce542f9276259aa16c1e7046150ae4778850a80b1a3ca0254298e5e13c43c5542790162522a12d41f0f0d508e1778baea84310fc2d4541f83a218eaa0ec7230bf21da2a0dc22d045e07940d1541990ee2052a0bc1e705c94e8634893a0a82b4274848876520b1504e93387b0a8230ed422e852f0a19503e0de81af12a5503622e852b06ae120aa05c0e5281320cc40454078e6a4832a02c7312419500e277878ea803091c1228060a7ff0ed431c53fd8a320e9c49953fb8a3e14bc8e653f98a564fde22e850ca7eb14649ed53f386221ae43ec53f184ba0b8a9f7c51f27db1a143d453a58d224e929f5c72127d31a1428e93dd27cf499c3d453e58a861a543dc53e3894e13d29f0c80d0b114f7e34a85430f654f76229851d27b70e9c28153d98eae15ac3e953cb839e18ea9dec24f049601829d8c3a70a0d4e9639a93a186ae48329c5c81510ee08fa9b8c6850a3e4afa9b4c4cb0ecd4d8e0eb82e2a69f073c31f53498e9a1f4a999c8d7093d104e3348412a34743ac2ec91a2a61b0ce41bb47d38d6e1f4a95ac92712254a3e2fc8766a4f303cc92e52758f2a4d3a938c02526e11f1e3ca87c6a4d31e5493c52658f2e49a2931c5b52779489e2259362a3af1e7c8eb51f9818a4cca8cdc67d251d2596353926292b30bec91349538b5e4f2a4a8c75f2335253638693a092971e7c9d849458f3247e24a1c5af2691250634693a4927f00e49b4493984c24e2a49ac79524c924ce3cb930c92571a6493a491f8f3a4ad248ec2f924e124163ca89048b8316b42e045db8b5e176a0b5c02702d5059e013816682d3009c0b44165804e05921a4c02906910d160148344868700a41a1434780520d1a043c025010d020e0128082810b00940424089804a0222072c02f01c9038e01780e281cf00bc07340e1805e038204dc02d013502660168098813f00b404f409d805a02720c3c031030d06260188188830b00c40c2418b8062062a0b6c02702d90d86019836086c700cc1b1435f80660d7a1b2c03306c91f163ca87c48bbb16bc2ee415392b2054a462c9591189242e4ac890a9037259440d491192ca244243fc96510fd20164958804916324ac45848659256219242cc92b10b1241e495891e90eb24ac43a482d925620b2468c92b11a122f649588bc9007251440148bb928a2472457c945115d218e4a28862906f251441b48a9928a22ea443c8a9110d21f6454887c91b3241c46c48c9920e232232cc9350cb1248e49a8932921b25344a5487b929a21ea45ac94d1219229e45388b49243229c49148e5914e2392469c8a711a5230645388c091f723ec490487791f621da433c8fb10cd216e47d885a9003254c40048f392a623ca456c95311591ffe4a887fe91f3254447c485f92a2217a37ec9430df921464a086fc903b24fc37e481b92721bf20a9c85102a5014e40e8052902b206c0294813902a014a404c81300a5005e4048016900b201400b4807900e005a401c803002d20064008016a7af058c2e2489f913e22a44b787c8a5471a742d792a285bb1e6416e42e38f320b8a16fc79905bd0b863cc82e08f531e4c3d447b18f261ec23d7c7930f5d47a63c991e8a44b0c2491247c98f2a1f22283c7970a0d142e3cb850a8a071e5c28145058f2e1412284c7970a11170e2d685c28b8b16b42e253bb8d1a4eea9c4c79d27114e062db9380a7571a2c9d552dd8d324b728f7c7a123dd4b3e3ce92cea6031e6c980528d8f3a4a324abc79d12ad477e3cd91dea4131e6c90452b38b6a4aca943c6bb250d49260e29248a48b0744922419f8072067a0d0c0390341068e01c81a2834f00e40d3437780760dda3ebc79d0fad1f563ce87d48fb31e743ec47d38f3a1f4a3edc79d0fb5474e3ce91d2834b00e40d251e38072478a288c79f0a21143e3cf850e85db1e8417645158f3e1452286c79f0a19144e3cf85128c731e7c31c47b78f361eda0b0c5bb02c10cf62dc833c8be716dc2f940eb806e03aa2e7c5b50b9d174e2da85d28be316dc2f845ef8b6e17ba2f6c5b70bd917ae2db85ea85cb1e8417245d18b6a17422eac5b50ba91eee3cd87ba8f731e6c3dc47b58f361ed23d9c79b0f654f163c993c4a7831e4c9e051d98f3e47622e6c6870b994c1e3cf9306a56300e4958523b8fca48ea9eac891058d1ffe3ff801686770ddc2dc833b0e394f4e33781ed03d61c749e8c4630045) (q (ReplayFast.packedGroup 6 0x496cb14c693241929567c28f6b1e9a174c52a5627872a18f2b12c7350e5e29542408f6aac4712b4075561dac3a3d22b10c0331ede00fc0218485095a136c7bd4a558eca16fc52a48b191622382259c4b309721c72b0fc1c3034558760198f6f007a00fc02180eb090a12d425681431f063dec424857d2c374d5c26b552388a6548ab0cc7290e4e2a52b0bc26503d60b92a20c5f3288217aab0ac5d503964832ad8c7232b611de63a787790e39584e069832cac230cac36d83268a4f0ebc2938510ac1f114c285560da46e018431a878eac171d1494455a1ab42251a416c82d108558263a982a8ac0f1d0c22986e6a8274f7428e9412ac0b51443e046e78a36517a372c6e70cb61b92b01d2670a1158063f287d4abff1cf428d84cb2bfb1ea4a138766abf7176c3b3835b098e12eaafcc5610fb55746ae886c0abef0d6c20e8410abeb24444aa55f392ba248c36055f186ae1a4497d55ef86ea1d6c25d48958e8622529b7c81726dd537e3a994deabdb17d436055eb8c0e1d9aaf4c26b0b85579e29e91dea49b16dc92655e5867e17029efc72f0fda4f7aa6fc7a129bd578e4b4890d0ecd57868f09308abbf154c4b79288abbb1fec19751ff8e6a47faaedc56d01d212f2438c0bf0472020c9a38870abb356bc3b355d7a86a176aaead2890ca20b72ae9c7692ba3243449855cf8d56255a40ec65910395736a839288ab97096c40d55c987360d62ae3c61b0f195716477895f0f5d570e34f867f08421b02ae0c549261156fe11986c2ab7b0d5c2e655bb8bea4e923e3c3a70f8d56e60aa819eab2f1a7c39c86072b2e4a2297dc43325f5569ead3896aab6f242c4975529aa5225a2adac5c32b6756bc3b455b18c0e1702ad7c90b1291536648794d8ab5b4784944519b8d3e15248cd87c0ab57025409055a98bee1702ad3c9230d85569624195a38e1a1e32ad0d1e10f81567e39482ef0f55567623c920cab374a4c3e053d7867e4f5aaccc5d9239d565e94986c08f7f1efc68b5595a74e060c443c919110e0a1aac9c63500c1564622780cd0835563e10a8184ab1b02dc0a1558b81d604943ae826303360a9aac4c7850eee17b4ac3c29501d520c64608830ab0b07940cc83ef8d6a08a21f3c3ef0cc20f9a427c0c5109e10a2ac1c26503d64b22ac0c1712aff1a4c2e7557d800e0212abdc1c3052a0b4a2e3c83301c10f6e2e383db06b155e6331867507d555de36986cd0ced237e46f84d6aaeb1e14ab095738d0e18f2ab8c8c11079106619a83428827104c20c4fdb806600bc7ed556f8d621f6aab6c587238d55ae4538824aad3034c22751a3a3464722ab3c3df089d55960708013030951b6298946ca7f30ebc9fc55638cb619a41f555618f0a18faaafc069104d557608f8204a52f19f494b555b8702205a436c75f01d221b426155598eba1ad40ce85ec88ef198433a81fe855b06d4013802f01de4bd2152c2ad0e1e0a92233c46708ee1c72aabc3ab07d5555698f881caaa705640ba55518106209c40f554f8b9205d2aa6c299051a1c72aa5c8571046020aaa4c4fb1081551e0068084aa8b09fc0a88188aa7f0194a9f4829a68e20a2aa1c6930cee07cc2e7554180ca026aa9fc0992a7e20a2420c0d70202038c41b8840aa7f4d1c042553d80ce020c080883f103d4c568f09229262954ee38c870b055554e637886f92a6f4a24a9ad1fb05b954ce1da85670a2954c69e8921d097554be0e38174a52f4a5c3d454ffa55253faa4cc51b0a925262a96c0ed2a26035c415883701c554ae1d5853b28c154a64868768aa4f1534a3455258a922b6aa91c73d0996151c24f5521a2ca45642bf905caa3f152c2a68ce2aa3b190c944551b9036251aa8cd3750b811bd637a82dcaa2f035c0705515817202dc822551380d20262a88c0c501763ceaa87c83701c154361c48eb4885706ac2154617902a23ec30b550ba09244642c39112aa131d0495e92a112854c361c7930caa0f24344b44cb982a20592656cccd195a32e2a82c727257d481e903858caa074a043d755018d66066c2f954ff8d6619daa7ec6a70f9153ee43d8272a9f3096ca4d54f7836e4bd2a7ac7210f5953c697a94f0a9e71ce43e254f191c2136a9e9d3d305c953be3a187c4a9db1a143d754eb8de653a63278502a9cf096c14254e592da257ca71d2d50f8a190ca70c6e90f51537e130871ca9bb1ce4a5954db8d2e1ed2934c6a724d153660b185c2a9af1acc3ad83750bd553561d08640a9a7096c49e54d18cae0b8aa67c2ef1289533635392d48ef31de42f554bd8ea652f2a65c2cd0655532639d893ca98f098c0d054c583ba080aa61c1dd0459530605e8088a9131d641869488a97f1d64a4454bd8e5e0b343c554bb883a1052a5cd21f0a0d52de35b87d8a96b4aa433b54b38f524a043e253a18d664e82a26c72d289952c63298502a95f1a1464354ad8fca1d343eb54ab80de008aa54c74f0be5529e3538b0ca94b0cfc1e954a38e8a1cfc6a6548584be5212a09c685282547c68f8929ea9434a849d3549f8eb617b2a4ec74903064e9c991d3230505526e2d787491279526647487c4a92f07b496154958e521eb2a49c90d0ed5524604a8699291f07741208202a91b206c4aa548b8dee196297bd2f70285522635b87d4a90f1c849f7548584b62d02a41c675040552060e181a4a8ff192c3e0547da4ce) (ReplayFast.packedGroup 6 0x3e7e19c837906b216f439a95431f8e0e347e683db07f254fc7cf8dab1b524ba438e815f07e219da974c14f07f236ac6d4932d07e24ba47d243d786f20ce4aa18da91b5611e47e3838d1f9a0f6c1fc803b07ae19dc03d802302be0d5c240846f0e3a1784b5084350c6d4cb6025805106f21784b50973107f63ebc795820d02ce4cb4aa057318db24d3ab97c77f1f9d54fea9f9543ae623f12a9fd5431dbe012c1fd8f2b2e5e54faaa1c33906f236ac6d497311f8a0f741ac96970e6a0fe41f89542ae630e24b95572f877a0ce41bc96972e5b3f341c6972b88f23f1a413c82702895ca634283a70a3a0f2ab75c38307825bac1a1528d8fc64a32b93c10d25395c9694a86c4929b12f43a8894d0975479634491e4ae474d4c41980992e430034070422f80ba13d2113c22f0cd6089a10dc6a1043536763478d9cae3f25bc96a571d82e20582b8dd29d0e5e0ce438e971984ca008ab8bc3af19155c564ae890f0b8956a633d95a88ac311842b0850cae271c1c15457118cfa567ab87c7212c095c360eb8958ae171aa42f556b987065ae2466c8cd2d514e263f3938889bb238426e57098d0e173ab1cd6390c295c1e03a8376ae0b0f14b80c0652e015c0e3b284daa3ff1a448ff5701816a0212b7fc1f30ced5bf60a88184adf700a41c192f4adf30514b7bd55f10895bd6b288084ade70e4c03056a581da5a92103c8c100a507f60fe8663040d5bc62de834681cb0394ab88362addf20e445e835eaddb161c0a556eb9162135ab74c78505a55b9e1b19683ad060d1ab72c5e503455b8e19a835eadc30e541bb56df8e6a05d2b6ed62902e9171e2e38142adb720fc080568f81825a3ab6cc06701095ab63ab856b28ed233646788cd11524d1cb5696d786fa0d7ab6ac0ed1d52038ab69c1d100c15b4629796cf88ba144ab66c89110755b2e05a953ead93198420d56c780ca02d404c56c58c525b0e34386dead7b0e0cb5796bcad83050c97982c6ad7f0a6c150871cad7b211c0a656bb87820d0ab5cc33509320d7a149c29305121c72413c82710895ade1c183c1109d5abe9a388ad2d5d1f5e3ac87d6ad6b117428756b3aa9a03aab58c82b2a255abe1e483432d5b0044042555b8066556ab55c15904cd5aa61be8428ad4f0f2404256a5805e4bdab51c93b1226177ab50c7510e9e0ddab4fc033066a50eab4ec1d10c795a6e6418ce30a3a344ab4cd30d00eb1acc2f6407380e601d433b48e391c60b22b4bc5cb06b15a5610a809aad2721240a15691853e49621b0c3350bb20d82b47c3c30109094e3468252ad1b14dcb45c7330f6d5a2622d84c4ad0f0fd42008676ad0b0dec19a835f06865a0e45688b8ad031c843d5567f880a103433b567d8926038ab3dc02106e20682b3cc58311bd17262e4925aacef205444882c0aceb219c0c454f7804e03c4017838d29ed59ce07680d71d5203820b4c1ab02a205a2b38c1d10392173a002c8bd25ea00141af40d981ae0364a158508acdf034c91a566d80520e1497a566b80d2026a73fc5c31216244a73ece7f0b0e39f2768cec30afa3b4203bc077253954b605b952cacc719bcb315669806e00e4a9d5667806e5996083929c9b1f02dc6c75663840a54bc101565d8d7e37d28fac6970e0647d264dc5f719355966b2c8e9b07063ad29c6d65d271a386a36bc6d70c6d598605e965f80ce020aa97c5b50b7654bab2ec1b703623842b2dc029004e385ab2cc38b070e3a426b6c0bd018a35b2b2bc6650cda1042b1bc3932c6d595636c941eab2f19ecacb535181c64d4426b5653817a019c0419651820a05122e3c5c71089593e2da85bb1d7d5936b258d0d0c0e345ab25c5f90bfa343ab24c5bf1be1591e07680e2ac8b00cc0178daeac871c2c38b84c107ee12fab20c0a7082d3af6b2085870b0a3af2b20ceaf0b063aaab1fc6570a1158f62da85bb039605d2b1dc54708a61412129c2530dc5498e02d80d101a6498ab1cc8fb102958de2db85b9094e0ddab1ad34701053b167628eb90b0e3832b19c3d92c630e5c1ac424d849a074436f562f88a6526ab16c27f1b45589e1cb80d107ba113ab10c5b50b6e290c52085f71489559e0689566a833506411c5589a4b608a2a14c3930f0d045608a929c9d7f07240ba4ea39d463afc2498db880e301c494e4d9d8e621eea52ac6b70ae2474a4d6c69f0e724a22449c54d0a92309240ccc230a9630ca01fc02f007e3cca2f3c81909ad12ce32d86630459010e45e88e0807f00cc0188f6f1ea212cc2f285e70bd2295401f87870f1212b4ac4403f9b3a36840188f5100663dbc25985e914aa17944d6803f1ef6588c14e84672c5100fe4d685bd00623d44abd8f5f00663dbc25985e51f0a175c01f804300821d9430a8921120e224c470962101d609e416349ad80623d44abd8f5f00663dbc25985e51f0a496c7a694291ef61d944d6962584d63d92b0ec15d04cd50a60188f511b3a36840198f6f096617a452a9623053a11a438e4a5580663dbc0188f51096617947c2872f0e6a55ec92d8f5f2c4e3d32259c0311ea200cc7b780371b423674b0e82a3053a0a547af8a55095a12cc9db8f7b0e6a496ca148f4d2c4a3e1252acf5f00623d440198f6f14aa1cbc39a925b1e9a50a47c29627ac4a11ec7bd5429838a589a52ac0331ede4c347af80311ea2368419d8393072a50a47bd8a552c57)))) (q (q (ReplayFast.packedGroup 6 0x5f6620e85a2903f1ffc40f57d787164dbaad1c7052b455f561c58816afa71aec20b57d18bea0cfc906578988665e22be7c74f0bd55f36383870f0f195f2e3488fc290cb219442557c9807200ec2f957c7830a219441c57978d3a5e5abe2c16302c15f0e4ad87acaf830e9c1e857bf82aa0682bdec69d0bfa1cec2ee57bb883a51829aad35502895ee603396f5817a5bd2bdbc5fd0e761da2bdacab929ae2b02bd4c5af2f514e560109394af6707a40f28022af630ed497157af8e76176aabcc0952af24b6abd6c80510715eae3ae85f0a60b1aec9824555ab6e1b02293c5550216149abd4c74712795e9e06e84c4af4b14ecad557a390b6201abd0c6b10eaa17b2bcfc08b02415e76330867504095e6e33f867b1929534e39f94d2af331d6c9c0577783065ddabcbc5fd0d855e566a58d350bf23502bc9c6071a895e460b18274af1f1d4425f487f90fe251abc6d5b70d855e2e40d8908af130eac97157878cb619a41f257858c365e0e3a785ecaf0317d40b185ce86e700ec1b98022abaf575c3b4577f8bee3522488c91112590fbe0ce83eeaefb17f4698577b806e00d409f5779ac2a18fc90657778e761a742fe85dd286a1da2bbad2b32ee7173c8f985d4aee3156c907576f84c20c5417652e38d764b8a0f3c1e7062e0bb2a1ec89508a61534a1e8966a9b3181c391867b2b4e26b4119896b29b207fabb6c2512ed71a34371576983ae097c0c18283043221ac4425767814e104a288c6512511119634087270b850eee232922b0a220eec011576583360582232c46507721432bb1c3af012a5d8634c83eca8fb0e9c28e947d28c954061ba93a12a024aa2bafc67b0c0e243c49195b107821b02036c25f03ae259c036889705c55d76303975baa5226b248fc689123e1bfc3da55a78d3e19ec4d686072b4d4c8e0c193232eb317e49d3530b8d6a55640ce85f526155d5e35781dd04861a34114925b03fd5cde4aa86512e6d5d560ee868d0ced54ae219952aaea71cac30397448f6f1ee43db865b0dfe1f52ae9d5d30d8539fe3039750866f19ec2fb8e7f066d5d4617f97452e9f541c4d6574da8a24a22ba5c67d0e521ce44d6860712d625a44b3890f121a202c2e1876904d61eaaba4c74903064c8c19b5747ab3e4c3ca6743378bee4e9a036c96b12d21964441893d00da0a0c06d8501066e05fc402884302015d1615b873f0ed15a8e2d796a2ac1b1fdcb0640d988b20362ac9c6332b2553fe2db94feaa6315b4a9853d38f424f4a93ac5af24e947ae3ca91eaa8cf19f4a33573b8cfa5ceab3cc0f52cf1233606088ccad3f0decb4f47798b6e1de2002c03300090cee01d833aa4cb0e9c93255df8e8a577a26dc37f09b54cb607b932c9f130e347c455438722550ab6ac0d72da95c3e39c970ead5f02f4b57489381da051240cc89310315d0e079958cab2b1d24aca55398c9654e2a06c5352819512e39a944aac171a7cb05553f86fe54fa76fc38d1dbd5d0605d9512ae7f02ec04c4361870e0d82b3ec0f12cf90936346824caaeb0e84aba556183a25582b98c55b2841507639d941c82a716cc0a94f9183963e421edc39f07b55ba61cf9730aa9f072caa756e583a25ba2b4bc39b2d2d598e0e296e4997306ac65c52638cba498aad8c67b2b61550632e9662aa031d74a805515816a5502a88c0bb2a29503e0639510a3cb1d04a0746398e5a18e24a9c74112a5250e3a08942927f070449f49398ea624e248fc6ab123d24763cc891c8fdf1fbc8f255b9837e56e201fc02d007d295618e8a54aadf1d54ab755e78d2a579a763c65f1d8d5cf635d9312abbf0becaef9272a3d716bc8f592bca8cf519cb05573ba8a2582aa62c24329895ce62a989610f594a363a6928cae6f48a416e57358a663672b99c5072e5f487c3e4572da63e1772b95c6430c9254dab75c6290fee1cb49be566f8eba17cab28cc0718c20be458b556b839a0182458c39f0db2073c32044db81e20cd424983471162136a257c4af01d5129614a84a501d513662c096ea89ab135402784d889031cd42e9446f88de120438e40438086135aa9fc48d06bd4cb63b282c6a5d31d6c2f84fcd805e03c440b4fc7836216fc7e2c15102cd3f0e39685ce9f8315b425e434580a20124044956b06893ebe27484bc9f4b1aec20a4f918b9605d27c4c1bd01ee205a795c68d0dc13b7e07b876509bd002e01488af102e002c1a14dab8cd619d420d4829820a495a039c0731f820e147e383831f8a36ac9968f8900e63f041bd8fc300760e147e383871f9a0e0c7e2804b06f24ba4a9f8edf02363f2427a83c92a863ebc7c88061038a0fec7d28f2b041a0194b80882901353e460398fc106f63f0c1c28fc725d20de427a84a71f9654fc76f932d1f12046c7e483c907063f14027804b019a3e4479585792ca25c02aa1c3752e6154fe99681191f114cb60398fc107063f141bd8fc307ee03e41fd8138a5d301cc7e083871f9a0e14b978fc69f3f196c33581fe9b5716847e7407380e63f0c1bf972a87af08fc03dc875109501ceb96807306f20ce4aa183db07f236ac6d483f103be19da039c3790672550c1ed83f9007636ac6d4807b1dbe01cc011407b80f63e24033954300960fecaa88f2a80fb073cb37407baa860ce401d83791b5636a408c8edf08f23f1c1c68fcd07f20f6c1eb846f1f3e008c03e807b0ced) (q (ReplayFast.packedGroup 6 0x628a525c73f310e25a448688832e1a03ec07e8a4b14920bec12f87990b5a1c8c49e845708a65eb415b8b80b0f70bec91092bd0a9a61ec68d58f98e6a59c6b3882d2b1071fec3b1827904a2620c19858f7927a1404c775717a42e1cfcc7c8ceb0f3e1174128852f2e2e16d4c7b97550a26075c57f58f7949a63d623b8171254d5c5e90b98f919d614bc39f82fb0d1a63d44b5890f04a211743cf8d132e2e2bfc0ee949103fe322c0b198dd0bf263dc68d57178b5a075cc7985130d065c5ac7ac79f257a621c68d98f515fd63e63fd98ff0d0e63e2a06d40d27f163fe3fd921705f61cfc12f879931fe25a4441890d245e33d42d6872304a224f419882b105060a14a0e876b0ed205dc67e848b0bea5e6465a59018a5e631ac7fc5390ff648842a2843d0b4d63f69178b74b1f71a1428858f984a24e62288c51d29664fb4a9c84ff12aa47849148510b16b1fecc5a58f78b6e4c12c7ac5b7303d63ce0eb98ef31e30e9428958ef8f321a9c0eb8658b12b625444c58ed8ada57bac75c7252e895eb639f8283050a1dac0bf80f12f5963a615d82b925ed57ae39195eaad1b1fccb4658e7887a156c2d358e5872e120ac71d7a302cd5cce17186510cae5ccac70c4ed0b5555d60e89574a5d714e497558df8c160d0ac6ec7230d06170ac6dc5450f9163663999300b1af07740ff58d581620c3c12086bb298563160a898c4b1a7132c2c458d1871a205ac3dc30f30f63302c67c249061e5772121c1dd0d5e090c114489d8aa625bc44e88ef08a615343e4864f0a15633639f8721314d632e2a493f4b153116c27098a8b193116caf758c788ba0ed428958c590ce216c0c3941d02cd630e43d82b704e563061ba84c4b14f097c17d972b0f56629cba658bf80b60b4ac5ec75b06da12eac5dc1ef03ee19da288c51105c562e61989259065562d612898b4b16f1aa42f758b58d1a4e62aaac5af2aaa4e9a273c5590b52139c98e453b8c421d6c354836d0bd5111e29d84470b4d62ce07c970cb1370ac4c4d570d8d4e5c32bb8c0f92ee162c608380ab02795f663b386c1098e5f62c57c08d07620faac56c673045962ae1879770b1531d6c25f58298d3a60a2294c5292409539e15b94e6ae9b5cacba658a792aa19449149272b14b075cc3558a3ae8a5e0413a58a1908a051ac4fc2ef1525627634686deb0d70b7498787b0b0a31aa4c2853d98fce4f62705d8711c1554e6c3586450c9654e43d4589b82ee0a0ac4cc5b50d264c12b9dc69f2e75625e0ef8f90b12b21ec138589386e617cac48c7310a85623e33e87a88a871a542a1548d8b5a5234a32588d86de0cf2c45c037006a04dac44d4fb12b5621e17f98008f6f1f843db58858b6637a4c38c0fb01fa0522289c2fb04be1434289854501f261c43e245338a6657e2194c32931070b4c126c1c91f3e0932c40c1831132220c141587f92d21f22c3dc56d016261ea052c05b014a506a0a4c8051096051e0a38047029161f60859532b0f71aeca6b8375245a36ac20983ab045a0e7c1249568a69b17f448e934d274d61e6357937f044e0714a0d45318a625fc2c28c68730a1519e34f9466b0ef042c9005875af52256ab1fd63f05c561ce91094b112d2192c49e55d98c0e5764ad85871a3f60b8ac37c1832f7961b615b9148b0d71e4c49d893d12ce256ca8e58698bfa176ac33c73925c9619649a921fa43e2252c31c69f112952c63cb87c112d252c44b358618b6e18dc76b57db8eba5f6ac2fc2fd135924a61248928b0bb097439c953785fa1a9c0eb953684d3170c13487688a0b487c282585b81f20482c2cc30b2505615e49e88eb0a05615605886bb25c619d411658538ada04eaafcc6890fe21ee22b0d5f90cd21582c28c6190dbd613e128832cb09b042cc25c567241d612612482269c6f38dc0735333a66625a2c23c805109561163358202b0871a1c9065841832e0a9aa8ed51d0f51604e0859812b07f0d3c19e583d92aa478491495d4b07717e44a958398ac648460859210b06f1a3410158358a2e4812c19c6a30bbd48969128060a7af0fb49eb8940b0630bf4c00411182220b9ac17c25d305b075c170582b8c0e3432c14c5fd2f6e4b34361573985de5ce2c13c25d291a567a1f7c1dd04820fbac12c67b0cb1608e0528226b0430c34b5653898eb20c349c4581f83ba4c12c0ec75f08c203a42b184beb037056438e581984c6008ac0bd16722e21d9489758158eae1c72c09c3b52d9d60460889200abf31d5cafc544186ea1d6c3599440a3d71a8c8f5580f92be4fb2c06c61929ad602e0588226b0130c6cbab57c3927a5f0ac03c1830bbd52c649e92ab2961601635684350dc11bf63ca86fca8d71534a358934b0074d4c04e58018d4e4a22bffd1e113595ff63ae9380ab5b1a7c33e974caa7356b44aa46fdaa721bf449e855312d25752a9cc6552a715fee04b821ca86b17e4a0e943512a55ce6b9c8944aeab1abcbaa57f98c321b82bfbc56927f15fd612197f383ba4b6abf8c4352fdf0eaca3051118b0a4442a04d40901c55fb62b89476afd75e741f655cb8e7e572abf4c41d08255eb6bd680e2a8e31d5c35c9470afcf15c4ab754718ade51c218cc31923dd5f96a0e8c9eafc7231c1e557e18eba0a9abefc6192ab153262d794c890fb21f44b057dd8e16098418a976f02264eb494e57898ab65e22bedc6b30bd5) (ReplayFast.packedGroup 6 0x5eb415d82b90ada447c84997d1818608fcbd1c07b0285514e39a93a506ae17d4a298482ab5756ac5a9945515194e5e16f8613319a0bbc390816b05f61cfc47b869316e22d2c128809506ae4e5c96d54a581025292b9dc6ad29695156128830f0486626c19342df8c266334177872102d61cfc16f535192aa15148f092292512621c328920305c603e46f7c3b50a290b7e17d825f05be16b434088f71bde147c9f794b312aa15148f092292512621c32882e301f2480c982c52f2d69480ec6a8a909bdf37bc29f852f169537be6f78b531696267c22e9203151a621cc79896aa4071a3412881dd319137be6f7970d01f24764bf88b709bdf524454c8a9104a211741d792db03a6144a47bc5490a3652ca16fc2fb04be37bc5b6852f05be1a1428f94b30a8a51e216fc2df316623da6f7d49931f603e45a78a4b8a7e56aa309c73f05f605ac390946706ce26b44b388970a3e146c28b98cd05de184c07c82db11ee292cc638b4a94971a4c04a835723fe47641f6817113464a9247bcb4f23b22db2309c2fb04be5c3417182df03a616d4349861316962a34400c79f2609184ea4883572ec62a421b3c9ad12d22434acb85812bd50b7e5a79491152905ae90b82fb04be184c4d6896912ce21ec486880b02d60b7c15b87252ea65d142fa97111496344a16fd21702d62e0417d86130e425cec0b582df28ce145c1b382db0e7e631c5b5436785f6184c12f873f135a25a444183bf02d60b7c47b8967112e5c3417181d316d62de4549879f31310b7e12f873f05f61c84c7d816b169a5244c84416b86ce0bec30989ad12d6485c3b1827902d60b7c37587230e4a200433f83a731de2e2c54e869331f2375e1208349861e0c9a16fc36705be03ec07e825f0e7e0bec30989ad12d2220c1df890d10f61e641a482b72ea65d14142876b0c22183c4bc845329a616c42d98275004e638a4bcc0f126a10d260b5836705be03ec07e825f0e7e0bec30989ad12d2220c1df92170f32200433f83490dfa5e8c49e480182d60b7c07c92170a72048404a8b5686930d9c16f84fd0a02115c37b816b01f603f412f873f05f6184c4d6896911060efc4b5869f242e1e6432c81d905b614e482f81471362611a0b5c36705be03ec07e80f904be1cfc17d8613135a25a444183bf12ce202c3cc87210cfa519cacf98fb0a2e13f4090893d012a022c2d985b10b5a2d3c4cf899b100e20043ff885b108e22ac0b581470692375ca2a8dee85bf485cb86897905be1c94c6a8a9c85bf25e412f82fb0c2626b44b3889705c607640ed865505be5c341b3873f12d2220c1df890d242e1e6449e845908ae114c90182b72e8a5edc14282830ed6184430780f1030e135c472886892f30d9c3cc825f05f6184c4d6896912ce225c17186550e7e1c8449e845308ae1164c7d86491016567c0ec81db2e1a5f444bc949113355f4612f873f05f626b44b48883077e620c40088dd2fa217d42fe98a32a562d3ac51d3a516a2535c5a457d1935a25a4486896b12461a7c39f86c10ece5d6c1c482bb09ad5e8e2d985b124070bd445189b110050f3e01397a302d10efe018802f050d0d9e17d8613135a259c405853931461c8433e94672b3e63f41b380f9024202541df920316950efe349853901f2048404580810e6a0bec4d6896b12461a7c91789a3079e0efc36085f5241a173ca2ac35128a90f3e39a82fb135a25a4486896b1246231c34f873f079e10742ad87352fb2168c2fa959c879f1b04be883ce86cf63f430998a30cfa0bec4d689671016567c390889712d21cfc12f87992e1a0b8c0e98655127a1144349922f13462a4412081ff040605c40b9809101160184954802306aa0d9c19e58fd8c26628c33e82fb135a259c405959f0e42519c29c896b0d3e643407c8121012a63f2c86c613314619f417d89ad12ce202cacf889704be5c3417181d3321a524434c94d9152964363909467135a25ac34f98fdb1fa23dcbaf899cb1fb48bc5b658a38c2664343498735242e0bec4d68969121a21ec12f98fd056e1c94c51590d8a720bec4d68969121a485cc7e975319ea480e22e920291ef1c84a3389ad12d224344b5890f0d3e1cfcad3975d2b2e56c4af5975f018e0aec15c966d11ee1482c41c2fb135a25a4486896b121e1cfc12f87990b5a1c8cad3975d2b2e56c4af5893d018e0aec15c838508a6179a525c7350d265e442e746138c2663341778a4b16fa292c30998cd05de1c8417d873f04be14e4c4198fb16a6524404a8a99321762cc0905883b19a0bbc9178b70949763543098a4b3106097c39f82fb0e4263ecc6682ef32132a4c5a69907ae1a641629f9903812a616ac7fc5f51e5563de12f8799310e5c344b598f712d15346a68850a9497184cc6682ef316a2dacc5a82510d1a292c35781dd278e6326101808b0f3e4a749824a4b8c266334177852f0e7e2a4c48dc1d7318d184e90b8a4b1a4248bc68185390c26635458b461385f61cfc12f98872e1a25ac4b480f910f6220c48681211732025415b87252e8a09d465182830ed606c41c68151074e060cc3d861302ce215448d587b8b5a1a0cc77571789c21564c644a4ba42e0bec39f825f2e2e620c5258aff30f625a44418b81056e0a0c0bb830f0485292e90b98832e2e097c5258d1331fe1c945c058ff8e7e621c4b4890d10f61a3439a8b81056e))) (q (ReplayFast.packedGroup 6 0x1a9c62e856f0fce255ac66c69b13d248762b680b104920c3c116822702b607a490e8daab19302c420a421f8382056c10f819eb18f535c5d25565906e218cab258c5875610d41f252b5a56a4e9a421c79727fa114ca154805900a210c07f58c192b61eaac59c69903c224ac04a835702e24a941f6580f91de603a9bac46526ea5192c30c3a70cb1581e2da9860a65b06f4996544b8a92581aa06d40d28954b3e3f392cea6a31a1c9a8540d8e6a50321f7c30907dd60ce3a09832afbb0c1499757b18cde5f72bcdc67d2f355d962b397b0aac3098cbb2491f8fbe247a75fc3a12ac105660ac8ebeae3700ecb8d58a38ab24baac4dc24131ad626602d8640b10f0e9c28c83d0914317e4450941cb1071a5c8ef58818c324e92c39c5f91a6d611e12f988127254b3e1898569259d607e47588f1127a154c32a82e0849b094412657f98d6e479aa39c56528e55eb63f392ceaf4b17f42fc8b86af334aac49955cf8fce573abb1c0b124595d660b88476ae8b23fc2c457338d3a1b02b6dc2f9153d57960348840ab5f5194afa9758ab570cfc2fa9404aa3b0c4cb56551b89ce1b929c9c25f27254b7e2ab92dea9a316b4a8d95eaa8ab042c09c539783ae0b72907c0f92f4928ee3ad98c090ff21fc1414a39871a179a48dcd210a92340a450d5af31b9201e9ba87a89007077c0cf465786720d622e2c89725565342289c7352c5113f605380d487531ab420a4367816204da16fc6f727e905fe187856d241d05ae210867f0d89059e34f86c081b702f497b406d85be485c06d87230e4a2e2c39f921705be01b406d87252b560d9a06dc06d05be05ac90b873f31aa0ea406d817f0e7e485c16f852f08ba059c1d7851303ae2a720b3c73f0a5e117427e817f242e05ac16f83a902ce25aa27ec65731e105fe90b82df0e7e05ac1d48969121a5d142fa888305f6097c15b828302ee1dac265817f03ae64020bfc2b716122b9cba9941d02fd0ea691098870a9661dc57340db80da635434980db05be485c39f83678a5e246c54e40db92d2243412f836680db0b7c0b5921700da1bb43928b750a9248844b392ab27ea036c54e990716ad054e29f985a81b752445ab406d85be05ac90b82fb0e7e097cc6a951d12d2220c486806d15e62dd415b974505061dac2fa8183099613f467e406d8e7e485c0b582df31aa54744b3889712d22434441887b01b616f403682fb04be1e642a4973330e603f407d845708a628e412f873f05f60efc16f9217153a26c40eb95372f5a0bd415c88a310ae200c0b6815281b701b49cb82df02d6485c17d873f04be1e644038cf518fe16b434198d52a3a2bcc4b589692a6e5c34c77931f1106243449e80db07525d6467e85c505ea5b6c450480785be05ac2b9921705f61ef439f825f0f321524910987312d625a44b3845708b2114c43d8883121a225cb9980fd0a02201c51c816682ff2c5cbcc8b1082a705fc0a94a398e7e0efc15b9745050a0a0c3b580f101c606c441d8275004e5eb4c62480784821cfc3b1830f28aa1ff419645c58e7e0adcba282850ed617d424584fda9ae32d20b3cb8b153a61ec5ab406da72e0b7c0b592170e7e097c036869302ce6354a8e896916ea24341b3c735056e5d142fa85cf03b3058c43d827482cf16f416f816b242e1cfc12f87990a9214649108a0b141225a443d890d03b22b5cb8680fd01f613f449e85b10b66201c42d8b57056e5d1413a81b702cd076634981dd048207fc5ab8163056e09d2036d217272e05ac16f82fb0e7e1e640ec8a39147633d463f85ad0d060d9ca8e8af30d4e2dd415b806c86cf0b7c90b873f05f605ac67a83671a060c3cbab41d9a42e4e5c0b582df05f61cfc12f87990a9214649108c95141628244b5896912ce16b41b3890f121a225c49e8ca309fa115c22c82510d1a0b8c0e9864903b607640ff801716ae058c453974531be17129cbc53f272e1cfc90b816b05be5244a8e8967112e0254af2990b15e5579612f873f05f605ac2a4985b2e654e5e04a8517272e54e634c835727af0eac1f653978a2e1cfc90b816b05be5244a8e8967112e25a417d825f0f324e5c324864505c624f427e8cf506ce5fc468153978a2e1cfc90b816b05be5244a8e896b121e1a6404a82fb272e33d457985ad06ce63bc68183a527ad547691098870a922bca9cbc517012a5244bf8851705be05ac90b82fb0e7e4e5c2d6836731ee2c5a9cbd90b16114d4635497f88a231cfc3b385110ed51e9e37083e50bea5792288c7650b161624062838b31d10b7ec6682ef0e4205ac17d873f04be1e9c28b953908a20b7c342851127de4d44a5942df8f4e14bc16f46139292251c40591e12a390b7e12f82fb0e7e1e9c16f8613319a0bbc0b5853f16962d4c2a4922112d625a498f888328aa2a349cb85f50c324e9c5a853978d261cd423e920c8f4f6334177872102d60bec39f825f0f4e1a14288851f27de54e4a59895508a215148f092292512621c32882e301f2143c90147a78f4e0b7c30998cd05de1cfc9cb845d16a6267c12895ab151a075cc7a8512ab571a4c3cf85b5303d4e5e1ab97628f4f0b7cc6682ef0e420bec39f825f272e192432187a7251254e44b48451121a514c5a5825f05f61cfc390953908ae05ac2a4960712b203f4944896911060efc48680db01f2184cc6682ef2b562d245a9899b04a2) (q (ReplayFast.packedGroup 6 0x10440569474a9cb1d14c5354bd872a072c320549986de1312a3bd31f0bb551b63708661082150fe39d867d0bfa57f29f3c67d2f7a57d43d449358a9a5cbc49a52d18e7254a4c33528386d617aa933d2670a1531762fe85f71a71316e2778c598e5e1e2a62bd867189b10849114c438d6e104261bc39306ed30a63a8878c98331074a364bad867e120a59fc25125b52b06128983693d31a1428c86f30dd24f9c9fa49e78fda48224f2c7eb25051f7e28c881129ca1f1447786f331951f5e26591c28fa723a494f949925aa23bc3748643287d14461cf96d2822b144408a968d188515be34f943c822b0454614856f0fa61ab43eb85450ae2159c62e8c370e86114c9fe83a70a3250f447588ef25ae1a9c46b896d11fa2b043e280b105ee1f7c24f858906b61074c648675049208b23efc11518521f4c288868909961f7c62c47d78fa6144434487d70fbf1fac4b147dd8b120d6cbf447d78a221f5c08a8c290fba31742a58c590e7a132c2b793fd074e146447588ef287a235c4b686a725da1f1456080dd05ee4c823eec7d30a221a243ef89628fa715bc288811518521f4c47f92ab27fa1f5a3e9cc570a221f4c3ebd213186d1f4e2b784210a220454614854727fa1464477858912da1a5462e85710fa6132c62c47d38e9a1f743e946958a961a463a192e48adf144460c856f18ba1f849f2456f8ade47842888c190d2a0454614854b0e861f0497286a718ae10d456087f1125115be60c8511022a30a44a393e527be1f843f88c59167e317462b8739099657ac3928c4d2b761d9a288cc5b0a2215bc621851f0a36306490d8c368a23316c2b78c430a22317408a8c290e86152c4f389e50fae131c26584c9099a3164348947713d2315c972896b12ce25b4491880b101a5194968858c93d3316c2b78c430a22317408a8c290e86152c4f487f7297a2eb4ade8c4d0e4e1a04a5982f705fe2b043578249014a0cbc21d9236ab7b1fdca5e8bad0c5256f43438c1926fe1a145608b3f05fe1ca4a59547798b21a4462d856f1886144462e81151852152c4f389e513d251dc47e892d12aa1634a328c4d25a2315c3fb85cd0c521b941aa931ca5a31a7c33e86c50d8206ec06196388d23316c2b78c43083a51dc4aa9465189a4b443488c568faf316c2b78c430a22317408a8c290e86152c3eb8c5725ca259c4b6880b101a51942c48c4d083a1a462108c190d220d5c1d594328faf316c2b78c430a22317408a8c290e86152c4f389e50fae16242c5841d018a51dc4a3895528ca31349688c590e421d9c3b5838b037a03cc97b52d18d0e10743fb862925a151de62d856f1886144462e811518521d0c2a592d723c21f0432786a712662b04bb28c368faf23f4a2e91e10e421c9c3e08c59189a1a6c35387f72d8a0924560451198b615bc621811518521f5ca568c5909960c4c28886470cfa315c35587e7259e5db43ec8c37083a151447389328a230c4ca568c590e420454614856f18861f5c3d485110a8a151c61b94770e1a61f2288d4ad18b2045461487210ade310c265895b121a257c4068a55175a1f5c4f389e50a211f5e2b78c430a3e146c3eb8c18a95b0c4c90ec57129591f5ebfb8c368adf15bcbfc8c5c863b0c743eb45cf89de16aa2b7c56f2a5630622b7c56f0b9e31343938115185221b62a693e88b9f14e408a8c290e86156c9178c370a9a57c460c88110a3a4b948e68c570fea4fac62c456fa45e30da292c53f28a504562b789e90ada21b45d6845b242e316c90e8c572a3a149462e8c430e8a173c62c875109ca12fc25d836f2b9e30648cd8c37240248acc668115129604944aa815f02ba4784b9e92c515816336c7893eeab9f15b4436921718b6487462b951d18ba14946218bad0e8a19f49fc8c370a3615249728967101663c43d445cf975a1d1433e87210b9e30649fc98cd186e25542a491e125c9173e390867d175a1084a43851f12ba519c49182f705fe1b143608ac1046617d430380b1044e12cc62692410e6a173a90ec56d243a573c62e521d90da2eb435689e931f6259c962921d15814f0e39a875109ca1fdc9e158fba42e316cc3b8c3731f6145c28d8c4331fb1fecc7358fb9016519462698f9183263c49f658f98d0e0eac1ab8435286563de28d9464a5071a244b1486d861621b2292cc570a4a316a436c0e90ada27a4941886d098663ce1b7826331ed4a0e074875f0ada27a4c7981c3031e4a0c38d84c506de63de01198f5815a041c0a058f381d21d7c2b6968901d227a42b68369027e63a60538060b1bf03a42b680b1063604fa292c67d0ab2547462e8c5718b6637c5608951175a4b143a292eb0a4a1fe462c58df861e316cc6f8ac131d248bc61b851d2f123062c74d8e931e31ca459f58e9aa3a31742ac87950ade27a43d4895525ae48bc61b80b10d765e24c558c1901f20e9c28486f7124a074c11694010872638e1b48412b1bf315ca8e8c5d18b615642b798df18b21fe427485a5167e16a428b8729083a1ea44ae89551246478436292c504664e145d658df98ae547462e87390a4a4b145d6895189c2116c4a845258e4215642b7896b12d2259c491890d10161ea428b97d90bea181c626845b274a306428e8525186d635e1899476b19b1ea428d93f9186d255e22d84e5097d15be2b78c570d3e1a8462e9471158115be34d98cd1582) (ReplayFast.packedGroup 6 0xfcc36e4d1987260e742084d01a5c633a4bb14cd78c3e5f3a43ed3fd18721a5461f427790fa09da650cca10a9615346734ca1997a15246584c5f806e00ec2624c058e82060c96282ff12d625a498f88832be260ca5cbd7850d26186cadc8fc2962b15ec832494b8ea6252a535c48d09263fd2413c065104d221e255846908f65aca328c03b2de50d361d5834d31190d3e1a78d0130ee19441a785671a0119463288d4d23da335c2a5834f1a0215cc9fc8ca1110e352c3fe93fa910f0d3c9ff8d008ca30d3c68086510aca0d3c9828d008ca30d3c0858d00869f485c8f6834f0a92151c6a6951d19ad0d3e8f68d4b0a3615cc5cb834f1a9a1ff43288c5f05de489417b82fd162919468f6851b14d6346432889671022202c65094651a6614fcc59434f8e5247b428d8c0505de317c0f0830705ca4b0c38c80f9110e141c477895f060e078496182e5021a29acb0b80230e361c1c8f6851b0f52519469386791a663284a7f834f012a4a9419e83e907225de2602c72923da146c68f895b0f2e0c4c2b8956f1a7e5ab452a8cd7180a49ce12d84532f5148966a686512502347a58ad3291629221e1d283a719421adc94845df910e177a8f6c32923da5fe46a651eda3da0ca28c8c6a7232122763a1889ca3db2e5cb468d4b245e34048f6851d2a5632828f6d21918be5a346a5872931aa2c5417e97389a4f14749f64d1f9a3e1eb2692c6b70835347e3948b969a334bbc58a82ff25c23012328d2d5120a1f1495e86a7180a1d0c69f8b1525a6335a2e2c54d08a622742e282e312ce19443e44d1187565f4a674c39106ed32fe188932499131d043e44c47833659ba5f6c749308d2dfe187932895fb16dc3ad83750d6628ec38e85f301d25872523c3b7015a106a194c329242e349234bc5ad3049145604683ec87ab16b434092ad273d0ca634b83130a2a0ca2181c9550f5d0b8618182e0879b0f5432383cc92df16dc2da863c92c31a1428e97c08d2f1a5c3408d110d0a322433c93a31a3e349c90c8c4716fe1ca4bfa8b3f012a2bf433a82fd2e72145c97f4697a432311cc6d86968dfb64544aa4697a746347c6939219188e1a5c17e82fb15fa2fb41f78d192a661d043519219188e0bf457e86af04920bdc4ae895523c21f042a286fd03a647b237ec6a30b5e486462382fd15fa1abc17d8bed0f32291c32c83a525c602c421d844124491a5e9d18d1f1a4e486462394bf0ca21a8cba68d190d2e2fb412f874524e61bf42a9872712c225bc68887af23fa603428b8cbf0a9a604c67446979a4e52fc3518d190d4e2bf49d18d1f2fbe55649698d11197e1c9ca28854d0d2d52fe6939219188e46440eb8afd2a6a25548f09289257a52faa9ad219188e54ceacf8b7ea3234644a9986ef2a6954ce94486e923214e8e693867d2432311c5bf82ef0e524e8cc9854db85f6582aa5fc7451a320fbc5f652a38fc2482291cc67d0f55436e3a295d4923f0974aea47d98d061c9c3eac51d0f611ede28b98128d731174a994697aeca33a228ac2f70d6e15c43ec956f0fce347c17b8d1916fe15c435b87d90fc2349433e9219188e474c5f6825f0fb61c2cb568cbf0e8e1e64c9782ef0e5225744ad85152c5e4c7c0e981d719d22bf440086b90d2605dc9518d10865352fc1948d250f6e1f8448f923924d6347c68886371a3217dc86d925b0d2e536c37f87d50cd65572194d219188e0ca468f867d16fe5d1cc98d8d515f952fe5bf9219188e05dc1948d1f0d722bf4a5f87e11a4a19f4ba354bf82ee1ae457e926b1a32060ca5f8becb12b0974a6782ef0e52625235cc1dd0d710ca612887e727120ca2c97d219188e1f84b888d24b25b074416942ed84ca07ac176592b869e0fb2a28d45125aa1f1498489050d4e1d0c68c8bed15fa4b4c65f545f88a615343a1945e8d731ae498954ff860e585c34981e10f4253fab17c7570eaa32fcb178d18aa0b1a04a82592786ea59ba44fc6fb0de60bf444f9362ae9b1bec37686510c860c0c16e5737ae565d34b9b87aab1b70bbc5bf586ba3aa067420582268a2b1d1c2d7825f325611442298ce9076a145469382fb24e61a8cc3585530a2e25bcc6d850c8a2b0ed42b294730a2a145c07c99270f6164ae12f8793103625543d553f38ae24fcabb2c75d0d665f240ce831b01625d9403e8226b25310dcb2054bd8be652f42f65927a61e0b82c92c57f22ed648e9879396afd71a64bf555298cb254a2c90d30f273d4da639e9368a98b1a34a6255fb8e7657eac8fc68d2675647688585bf2149546e3fd951ab23709e4adc55eb8e7257aac88d911022964662fc8942a4df49bc971583b92ba256c98f890d307609eca0e574f987a01b45f155ebae9e57aac8bd8ef12d5183630682c0b22b478496254938562524a306c60d036a1192c89c2ff176564460368c00a8b34b5ca2c590f980e01b4630526985fa49a299ec0f5018a4cf2c86c36f0821642e079814d25e60b02c84c5570975641e1d2987aa4d3075c93459018e72619ca8395eab1f7535c08a58f195ce55645ea58cd8d4e1f02c53d28125a960de17e92d4abbb0c2caee57f795620bec56246f5a5aa1f1432886f4af4f19d42028230ae5f08cc11656398e8a1f22afac55b0825216642c888eabe30a1c1ad97a6ab9f08dc21186c4ab7b1a7c96a55bb8bee5ccaa94c95d28c951d6359819b082e))))) (q (q (q (ReplayFast.packedGroup 6 0x71495891db0906046c08f80af27994f7e94e866d0e2e19bc38c8703270e041c0e292b123b602ac241811f00fd352e2db85b50c6e1c646a59386993f59a494e87a3193e396c9ef93490ae614e470480f327ca3ad4b0353e580c60ef404696f51ae93ad607985730b6a16ec2dc93e506b2017c1bc838f072e05d47528eb51c3600cc06293fb804e06d49b753e58cca19b438b85b70b721c0c24184e109da16842cb837708214f7eb34929d0e06497c905847508f24a84765932524974f7c28d924aa7bf33b428f8c80a64b19b432e8514993f59a494e87271a4a19b432e85b7251e4c942fb920b08ea11e42728d1d2542335467f854727d2145464f52a18b7616e495053a38d421a74589539d971a17dc5ca4807900e17029cdcb0b2e8e31529a4c7fd2c0d4c9669287030bea497c9474bad925e202c49888b50e2e1c0c39394650b82145c5d6530784ba0bbc13852ff838a4ac297ec5b50b6e017402d863aa55b581c947c5b7251d4a869159306a523151c67b528fa51e181c2fb8d46a51f16d42db977d1a75482e385870309de1e328efce092cba3772692c5b504f219bc32e85bb24ee318c90591df1a4a48961658e3b82ea07fa692c5b51a6e29cc53a85b71a8634947268de71c7639cc0de80f3018617e42fd925ca3bf482c2da8d370b6e350c38587030482489418f832323bd4a362fc9606a44b482c337927718c616d469b85b71a861c2c38c91f50496353c95882a7059a2e6c1a782ef0bf239ca905c70b0e3216d42db8637059a482c1538327038a0904958520b8b6e16d431b82cd24161fe46918d370cde47d46a787270bea197419181ff02c6119445a895b27de4b6c652520b8b6e16d431b870b0e060cc48f6c78b07424f2a8efc789069e17e476b4d4d8e761c8c2fc94370bb9352e38585b50b6e1c0c31b81c50f160e8431d4d25a3ea353c62bc2ef1735313635999269477096c14149ef83da044cbb744bf897e13042a2835b1379278e1ce932a937b4c2495098329207425c8db857f23991fae84b91c30b0e46da3d9c5850b0646c23b8d8890f6117c627287868a7b6064905453788a6549a295c6850e4217f4af993ec88c31bfc3828c5e875f14ac23089e1075e00ec01a85370e66104c2d087b30cb65b22295c46113c20ebc01d80350a5610cc209452b93ea11844f083af007600d44ec852b13f2104c2d0859b0a7a473428e91dd13b914f623089e1245e27742a684e113b514ae4fa8d33022a14ac4f689d908c227841d7803b006a131c20989030b4227749a4851d13de14b6390943e8a5700d401d83af08c24e744f044618ae60ebc01d803508c227e42958c4d0ae6015401d803500b21dc2230c46113ea15cc1d78059098e14f44ed84f50be227643f5854b007600dc7fa91a90a5a125c4ee93f50a324b5c47e89bc8fd715cc1d78055007600d402c87eb0ee3113c20945f18ae6016429e84f513b611844fa83af007600e401a93e50fd61dc43bf89ed274a17c434f869513c604544b585f70cf6248cbf486c08a7b11844fa95e708c227d41d789d90a7a14649ff89dc8a7b276423089f5075e00dc263853d13ba15244de88ff11fa4aac8f093f52612114451d8114937b00ec01a97e90b1114f61d793fe88c30ebc01d8039006a00dc263853d13ba315c4fc8d2508c213143ad87510ebe04544f789bd0e424fe44ec851f26e250fc17b82ff13da61244bf4d258a7a277462b89f90ae60ebc02c84c713b613d43a1854b27f20ed46a54c57875e00ec01a8903876a349229ec3af007600d429e89d9120615244fc8c4d8d6e0eac20d49038a7a276428d83af007600d426384130756107420d85890d6e1acc47e8c5713f114ae02c928d0a5613d229ec3af007600d420983af098e107425485470a92276c4fc852b8eae116c62f44a98a36157cba243af898e15142ad89e10a7a27d41d789dd0a3614ac4ec89e909521adc62689f88953131c2ad89e10a7a27d41d789dd0a56276428d8545007600e400c801b006a20442af88ff0b121074210841513da240c4aa92d727ba276c2b584a9312627e468fd3090229240e28d948728ca27bc4f186290fee347a2afd2ab10164fd43768d268a57146c2a2803b006a0eac34789ed0cfa14ac20a841d0b12240c47f89232556202c3d486ed29d23532295c3ab0a36151432d86b70d660ff44fc81152612259c405946513c60d5ca1943af8a7a27d42ad89e10a8a0164263855f076a15944ed84f513f21d0c6a5852b0d1e27b433e92e50d3e25ac4b389231a9a196c35983fd07ca04541ab89e30bee0eba6a6c68f13da00ec01c8035082a107436085f5274a17bc69f89e29a97278402a803b007200d402c89d90a3e313420a841d089e16249cd88fd18af578408a4c4d8d361ab43e08c4d13d914f62ad8055007600d402c98d90a7a27742af83b518ae113c20a865b258d14f6c6c89ed0ab627842a284c70a7a276c62b89d90842146447393fc98af156c02c93df09e914f6c6c89ed0a7a278c2a284c70ad627e4c8084e513dd1a3e356803b006a0eac97e453d8a8214f434787310fda1eca29ec68f0ab627842a28059098e27bc27a856b13f2352c4f691df0a2e14f462b89d89a971cc4980490b8e764a3a1d7c6810e4e242c40585c128ca0cfc28b851b07ca0ebc4ee4d3f8bee0452699c6b10eaa5f2268fc6ad0cc2) (q (ReplayFast.packedGroup 6 0x389c18781a69503095472682b504fe36a4092812f1b96379c6c480b72cd629fe9a98a67908a050a532c5b50cba29949d789bb258e2a24177926313f1299612b80af0cca19bc32e85b70b7616e48fa954114ca09040ff9241295608aa532c66f0e322c7c54f82ef15924f949644a5b9d120c8c97e45fba3ea16d42db8233048209445858b1f163254ec34093a30bf52966b168dda8bf75e3423242578b6e16ec0578209034e17ec71a82570b6e02bc10494bf2559095e2fd82570b6e16ec0578209034e34fc71a45fb84ae16dc2dd80af0412069c2da91f50bf61a940c18e290646376c52c8c5518d24bf43938163066e318c3fb87fb18ce312cad785831a99296638c866f259219743dac119040517ee12b85b714d24ab408a42e58cde1c6419182e484af095c8fa87b484af17ec12b81d704be16dc2dd80af0412069c12a86a503064e9c7118e29122624641918897101e38846ed82e3043a030c49cd6f72e851ed612f85b70b6a34c46a4893932424e5a3c5c7890f160e842db85b504a24f2a2fdc65d0b6e1c0c2fd81830f6a39dc6a489398b6e55723f6c255066117ee2db85bb015e08240d38e3484af1c2c38182550bea095c3c495350cba199499d4257841216d42db85fb0ec61fb43fb95d51272060c12b8d30927316dc2dd80af034e09547118e29037a0c8c7108ddb1c4e030c07982ef05924bcc0a145fb8b6e16ec0578209034e09542da9535251e1fc449c8e231c5206f41918e211bb6030c0798a6514b229fc69d8a810bf64e2a52cc5f90c06296452d938a94cb4a3c2da85b714ca299c6988d471a87182c9c549398b6a16dc0c18d311a92095e34097471729095605794e904aa0c847628d4304ae0be449c8e2884af095c3328255064a19bc05794e9064208a42da85b72a762c4c58587f70bf22c726a1c2570e320954337832105ca16d42db8c55022a17e42fb8c670fee318a49ccec50e320954337832105ca199419280af29d208a42db8dbd1c7639846de8ec5030616dc3328255064a19bc05794e9064208a438c82e51a7e095caf095351a861fb4a1f82ef1271578612a83210b6e1994192866f015e53a4114871905ca36f476281831a7e1c0c9808d492abb0bbc5ca4ec584ae095405785b50b6e2fec60185f90bee30343fb8c089c770be469f4dbd84ae199412a83250cde02bca748321045216d42db953b16262c2c3fb85f92ab934fe08a81831591095e38c82550cde0c841728665064a02bca7482291d8a38cc7398e451d12082c5648ab505ae0a046e996671b7909567628ed70cde197412a964f03fd095612a8d3f056202bc33787190b6e08cc18f82e504a2350c6048c630e921a9417c976884ab34fc71d81cd015e0b4c12a82411631095632e82551d8a199436e937f04ae0e744ca92369c77197476286650cde16d42dd86df2a6a0b4471d4e8d848207fa69fd28f127216ec2da82d102ea1c0c32e87b5287e19bc38c85b725fa0c7c1728e7705de34fc62a4e479c6a391c74655d5a87e353aa9dc5b50b6e2c4c58c85f716150956762870b0e061e1c12a953aaabb351c606818316390956762865d0cca1b7c12a87030e161e1c05782d2aa7754d476b5527aa4e37caa9ad28f0b6a16dc1a798731a855436a86838d07163aaaa86d50d1d8554ce2da85b92c65549e6ed85d91c113a9e7538ed6a9ff1a04393971528c953a62db85bb2c3d3a9e71a85d91d4d52fe4e98a6903062652a1fc5b50b6e33da70eced71d3a16fc70e541f9d6a3822931c66f0e321974964811904093b16a1f87810f0a16d42db9263283e0e7c9bc8ec4a55b19bc38c92aca67f5b6c5a35313981e2ccc1778bb4a4c750fc9899263267e514612b9592a67f1994336933ea62750fc76287810cba4e62762d4511d892eb633d8bad0d853b163328ec50cde16dc05785bb03a2068c98952638b6a16dc1cf96549d8b50fc3c087850b6e02bc2dd81d1034616d4a2894bf1d8a0e7ca0f94e924c63a342da85b7073e507c36c87811c8f082c72354e98b6e50fc3c080af0b7607440d18e34a97f02bc38c85b71a3a2c045f881831c520be49978c4aa8a319bc32e831f2c7a07fa762d43f0f021e147625263932a498cb06543f815e64b2a1bc3a1039e25ba912cd69078a3a42057d225015d50ce337865d04094ffe9258d28a7cb2654b9353df838a0682057c0af04a24e761858326a73706e4061823ea6fb0f741ac53498b6e16e42568376a64b1a1428f87aea5fb197433781fea44b4bf42da865d0cde16ec91252fd84a202ba956d7272591482e38587190b6e16ec154893f2a753ad6b248dd89a971d1c4214d258a32342a67bd77f1a7902be0579669193f16ec2dc95410116008a057c5b70b6a0b3431b8d25251e593c057866f24ee39cc337865d23ea07fc1028a8918d20c7c0388e8905ae374a057cd25015e0b34947964f0cde1974b03832503fd24e62da85b7273917763a385dc815f349438180af12724df49564939815e59a494e8c9f0b6a2e343d18d2512724a3c9a48d3b1cb615cc29c82bf1c124f9475a49398b6a2e343949669253a1c0c92f920b08ea11e42728d1525424c946668cf7192e151c9f440af993e16d45c696691a4a19f438587190b6e18dc6a5877f015e0a9c49c82f706124e6a64fd6690b6a16dc64f863725fa352c3bf93de815f4bf494e87170e06) (ReplayFast.packedGroup 6 0x37c40fa81209be3199432e91df0dc20d3a6d6d64f1bc611e40434bad817e49c2043c5b50b720e5c1ac83bd100e356ca998dff1bf238846e08067010e208c9ab8edf0aea0ffc70248cb80c616d42dc8bad1be60e3c1ac83bd1196201cb658d5a919716d42dc838f06b20ef401d80970cca19b46fa84172c6e37e41c48dad07c637fc0388581119637026d6c66d0cba11f41f54bad80c62eb46d64dcd90ce20ba420c4fb093221026d7c209041a4bfc6af4d8b8b6a16dc6c54dad8b6a16e46fa8397100e0d646ad83bd2d95362e36c93ca9ad30a54a744bad86b6025c332866d2975232e05d84292abe232a469c00d2cf9201e2da85b9072e4df22fdc7270d02201a286cea30a1a12342488dae8a1b3a8424c8db285cb0194aa84063975a0b942868bad05ca362c031866d0cca105a031c2e5175a018c74c850d8b2e3a72031ce171d2238440318dad0bf600d403b8dcd05ca15ccb6a8df080c7385c7488035175a143474a82e50ae64a74031806f1ad248940608085104a234cb548e8f1c570e4c9a44e17975a0b946c5c5a11d392eb62868dca92eb124cb6a450d85ca37c428680f51d26167474e450d9be2047c6b4811b1c763732172c50d175a0b944ba8d8b1c2e046c08f81312799385e1728dca9b170b9470b4d83817a5b524bac70b0e2e20d601b803b09810b965d684850a1a16dcb1b84ab1d1e59146d68835006a00e46c58e2b1be203b405b8d831d360e042ec81b112ea202417288331b9a035c0714d83906a015c02c85b50b6e18f43bf8e9c906b37c494e8063175a14342558dad1b063a5424280ed020e373406b884101c620d49a38e4f1ad202f404285192da9393e5d6850d095636b4242929d020e3734037952d1b15391e71483289c7f0b3427a4e179b5a360c6e5c7170e06120a6c1c11b1b9a38fc6f84bad8a1a19b43378bad006e049c098929d011601fa5d6cdad05ca2eb46e642e58a1a1c2c38c8e21020e04b494e8d8b1cf600e49d68dcb1c560b94140897a975b14342dd85b91be203b471f8e951c8e39945d68d831d2216140a2884526a65d046c580352955360e2e382791c7e3a54076850d07ee3a3c73081452daa2124249888d1d2638d43b18d831c9e593ca7487852cb64e34aad8e9a9b0709e407685b704fe360c71582c9248209ac70b4e618b6e14341fb8e8f04f203b401785831d263a7471a877f0f063a6c7278381037a09fc71592f72482596a2e3c0ed01ae171a726c83314cd2eb606280b7175a3a42723cdf130b638fe076811f1ad238ee05e93652cc138d61ce84f49c5316d42db964c9c4f04c4260450d9d32389c74a8e291b9a13ec33687170a1a19bc38c865d0e0637c473292c90f7615e46198ceb05de2daa714ce29023235a2714ce211b16389c74a8e991be215e4b6393533141224e2bc88929c4f11d47138e991d2615f46f84e2788ea3a4c08d811f1b9a37c46b480f52ca5388601a807699d316dc2dc8ce89c2303146f84deb8382088c9584dbd80ce02fc0414d838b6a16dc0d481bd03723a6c71f86d9073e18ea69fc9490ecd2eb61ff8d8a94cb01940414859878a022236bc0c5028917ee24285b70b72124424c8e93186e3a3a19bc2c510b20592172c5b70b76082410a81a71c55095e05b80c31b0509562fc85f7069d02be172825705ee095405787190b6e16ec9978dbd034e4cfc36b8d3f1c4617ec19b8e1104d6389a36bc5b504ae0b9417b8719265e36f46f585b70b7602bc0d391f504aa0be458f8a650dae3884119825116324f2c9d183a11759388612b82e51b7a02bc12a82f914ca16dc2dd81a71c521b5a532cdbd0b6e2c4c2da825705ca0bdc38c932f1bd6199432e85f52a7617e41288a649bd7315417c8b0a9b7b095c17b80af1b7a19bc32e8e8c9b9719943378035007208c26dec6650cde16dc920952f045117ee12b82f704aa0c9a19bc16323ea0b9412b85b50b6e09442fd82f918d2045462a8c630e4e0cda532c6df0fee2c7252dc6c3252a48e236bce5b04f638ca172d1f50dae36f405786d705ca094460442e58dae0b9405785b71806296c55a86a50b6a2fec6078681046617dc361892f10164c4c9cf4a5b84821b5e36b80af0b6e300c2da8bfb14ca30243fb8c0d0bf2296c6e54a65815e16dc60185b517f617dc5328dcb9c52391412b82f7015e199433782291c66082c55a4a65815e16dc52dd24125f91fb62da85b70ff21fec31b46d7815e095c17b85b70b761b5c0d38e4715691b5e12a825705ee02bc38586650cde1974381822914ca1e2436f8dca84af02bc2db82571806274c2da8bfb0fda47d460786d70ff21fdc5f88c090bee37ac52d816326ea145c28d92a117c937ae05782570fda1b5c3fc8bf113a61dfc714832300fa39f46f546d7815e16d412b87ed0b6e303471086d71c5358f497e4e21815e16dc12b8c030e7616d45fd85f923ea303c39387ed13a609547448e5b0646296c7398e451c12058c0dc80c308ca4dd4487894f0ece4ab42c18bb505de642a3f6c7ed04ae36f605789d304aa1c2c3818e210f1251446de4e2184a2372e05785b7180616d45fd928d181936f638585b50b6e1c0c8f687889b5316dc2dd81c10345296652c8de290e3019c4384a81861e0cba532c5b70b7607140d1425784ae29945408e609b1302dc53f809a95032a041878a9e950302bc2db85bb1502))) (q (ReplayFast.packedGroup 6 0x1eee0fb85bb9f963e841e7c26b02c90396234847b0e3901de3a495548093181c34f86810e724b944b5970f25a2243caf4404780e2368c0248071008e37d405d8076808f01c402480e503ea376408c8dc101ae1c6433792c91bce1974381811f0f7637fc01e8063067e16dc6b7941f00de35ec03480471be60cd42dd8e0d1172376ca938151022a0bbc1e745bb8b6a16dc2dd8d2f026e24fca93404780e2011c67483f7090a552470248b99b520c9490540e5809201c46ee80b900ef01bc6bd404980e201dc05f8ddd1aaa22e4b218ce900e2018c19f85b50b6e35bc52c804904f236a46d18df91c12549c6f98493198a593c75a404980ee02d403880491bd635ea024cd551ade22e4b218ce900e2011c025804900c6355c6fc8ddb2a4e37cc19a849306c6039445f80132ce9355e0388da294b335546b788b92c8633a4038920b1b52296438587030f1a378c2db8df91c12549c3b28bfe94b3482c6d48a589aab355403b48b980ee22e46aac0c100e237d245cc077017e02d40388d7b1bba0ffc1fd80711ade37aca938e091be600d46d18063067e1c2c38b85b50b6e38142628499198a3ad40e389e284af018c19f8dca80ef356c038c04b00c602f405b825700e235b46aa8d6f1bd635d46af83fb1ad60cd42ec80771aae38846ac80d711720d8cab8964691730fec6b5849907fe35ca03bc0bd00e202dc6aa803500ee01c405e8257016e35546f58d5f1ada35bc6ba83fb1ad6176433787190b6e35646b292c9022a0b5c0978d6680e301c40378d8e82d30544025804910ce216c47d818902d20adc30a407180c602dc03780711b1a0cd412b8d6f1b3207d46bf85bf009602cc6b8803711720e740308347038222ac6c088b706c122e6037825703ea02dc6bf80711ae200dc6c68d6f1b32012c05988b91ad236046bcc1c100c135a603183350b7e5a0c1b048b980de095c0fa80b71afe01c46b88d8d00c635bc6cc8439087635e46b48d8106c222e46c2c8551f8d35e605b806f1b22095c6b78d990e161c0c3c68e470b06047c6ca4d71816e363403182571ade36642df870b0e2e16d42db85bb1af235c402c839d1b2213042498cc50bb2360449f9665026d35c605b82571ade366405b8d7900c616fc12b8049016616d42db8d711b020d842ec88bf14a2219cab595451b0935c601c8da92ad6482a6b0c04700963582038c06f07220fdc08f803b00c60cfc38b870300e24d24241407180e204e26b7c39f1b153586b7780e2975b5f1c070425784ae36cc037c03500de4a724bcc0c30299021e9b2970080c7018c23c808692eb0df497a480787024bd2043c06308fa021a215c1d123b50fae332866f0b6e16ec0e181a1034648fc14780d3289d08e624984d681130e24214933109ad021e04380630b6a16dc2dc8bad07360d641de963d0112201c08c80931d7a39844bc896f0c76491c01b8035005600e43b186bd1b5a363c11c8eab1c323a84716837d004e10aa11cd1f91b9e3a7c4ba8db08113370c0318bad073616d42dc83590cba19b41f58239010e362c6d983bd1b5a20a40444d5d8b06053211cc087175a018c1cd865d0b6a16e41ac866d07d635bc6b8858300c60e6c6c58d612c7a35740d9808701ea36cc70b8dc71aaa36bc0a6807b0471371e04380f500c60e6c6c58db307f635ac01992f89b8716e42dd80370046599c05693cc975b018c5d688072a8136ce06180bd1ac136b607a80ed1b652eb604380631d7a54347308e531b5a363c6e98dc31b2235fc5d68e3a9b87021c0318dad0cca19b46e180f501da36cc01b8e4e9b87374c0438e290b56018c7308e531b5a363c6e3950d1d7a38446e181b703760c947094dc380c639847298dc3005a021c75e936e9b87009c70b81191b85374e0438dad1b1e018c7308e532a1a3af46cc8ec31c3600b407a8027028a21144249353102e374c104809c9c53021c6d68d8f00c63984729950d1d7a38a47328d991d86386c722802d01ea009c0d9936e9ccb199432e8e290dc2018c6d680871d7a19b4b108e4f9c9e25e271dc0f5004e38ea714cdc7010e3af4332865d064a4f2419486dd1c523b5a6e3c0631cc2394c6d68dc69cc3017c02b89789ca716d42dd81749b8f021c6c78e532a1a3af40318dc71b3236146bf81bd004e4dbc5d6c03300562eb46c64dc7810e371c729c0f501e6394a6e3c0871b1e543475e80630cca19b42da865d0b7238446e3811907d60d64727c38f082938ee0db936e9c2f009c0128d5c9c235be40434dd383524ac49c64dc7805a374c6e38dc3037a009c9b74df1a6aa59aa6c7c0c51b1d36b671080350b7616e4011806f024125e62da865d0b7225e25d6c5b50cba16e41c7897986b262bc94e48cb81ae25e2043ce0d1196018c6bd85b50b72021c1cd8359006a19b432e85bb08fa2eb4a5583ea975b16e42da808708f237e41cd8359077a16dc40386d507f649146c58d5b0c7637cc6f18ddd035200cc1bf80f71759021e01a8df1072e03346d6956b08f238240438de29b5b201c337865d1b5a08026f8cdad006a19bc32e8df1253a01bc1004df19bea00d42dd85b91be20304a558d5a9be336b46f58ddb006211e46fc8e091bea0e2c6ec81b7004e37c497a88e1064a378c23e8edf0b0237fa6f8c4791bf203dc1928de29b5b11f4b278de31c1236b4385870308f238846fc878d0eca) (q (ReplayFast.packedGroup 6 0x88c0588e9f00fa105a8f6cb1331be33528efc6b723a5178e2f19240830b3a546e68184a33b4c3420a51918f2e6182786c0952f3a5182780c27f0b8d277e01280291e223c043b28f0c934b269417789dea31b19f4a8186949f5700940148faaa1af0e9ca1e4ff38a3a53b27e5c6851f953f8622685aa9fb7096ca4e4fd98e5a1fe427487510f0e18bc3188fd92842491a7ecc4e91f5e5cc46d645a98ff20b343c7938500fa16a27ead237276d3f2e0128029074e14741e94c5b8ff20b343a98c5a9f670bdc1964fab88420f327d0c51f29fd3d3e1078e949e63030c2e34f15a33a0f0c78a49358d4e24d2793d7f705fe0bf45d84e7fb1d639fc4a34ee18d021c8ca32983b257d3b7e3ce98149d8b0694a4081c50f1d3b0e2d6872b04b624ea75ed8a724711f0e1ce87c29d6b03bc0704eab87124cf24bac03312e938b61408e2c9bd737acb3f4d8b84ba362a449c0bd11250f563c983d48b8b1d0c2e249358e8624d23efc5490fbd3a4e3938e92833315b40cc4dc38a32370a751c729260d227e353889e9d430eacc944e9f8d765e9a74ec72127cd2fb617c8bec9cef1c8c73b4e9b86f65b8a74cc1ab2df93a5605b966a88c7118cc46434d88c60d3201ec02f0079064e18482450326089a3d3c68b0f4d3a4e3c9948c9d231c94ba84e8f8e924c8a06cc79701b13a3639195d89d131ca4b9c4e7f8e4a572a73ec72529a539ee39c975a9cef1ce4bae4dcf8e4a39fa6cac0292d3d1b9e2a486e693df5cfc2bf9354800f0f0c0058823010a001c0088d94867717242f2833a92eb03144ba46498786373a16ec80b112e0974acf864905b91bf637e93ec8a2b0d5c96592a50a290bb639797b113de0424a6f82ed259539ce3ad97c89ccb00d401d8e4f258d398601d80370ea21394729c45b0981393e32d86610829391e07a80f30ed5391601c8035006e0c241528325044d38ee2c090849c5b082c0d6956481ff03cc03480b72e860b5c42292f7107e000c07f4d5d81ea3572714d8190985388624c96d49be302dc6f84e1b9e063c9c3b28f1e9c3319ec33e8bf89c2f0cd41bd83469c27070c0ae826705d2067a708c3830052031407988129c0b0cd4b5d4df9817a031478e4df38ea61e326f3c45b0ea24dea6eec05d00b618fa6e9c2a5298e0aa218bc0b10d760c5ca1641998d761d6c1ba85f32ec606649544cfb8e721d0467d4dcf817a5b62163c1af04fe0b1cb6680e69b97083c10690d69b8f3d647a7820b1ecd17c63a8872f0be1370e21093fd0a8e4b5c47e98d2840303c4077913e811f1a640f1808f04013706387871b18be62340114dbb81e2038a6dcc1fd0406055e0ab81749b670c849974db180c255ac0e787889b5f034c03e956b0f11027e10a958f001e027a6d6c03700c136a605d809c9b33188436e4d9580520f0c1c1943a9b23196c33582049b1f4e4c98791e89b1b463410a90f49b171ca417798a487d319d41f44d818e52623a6bfc67d1af70be4ba3474d8e9a58026bac4530a1135cea1398ea9ae31cf44214d6f84ba54da6b6c2ef1acf0bf46b34d658e8635926b5c7390ed535a63a1854b2c09335e3548cd69acf075c8c84d658a961f026afc25b127d356e9728d59a502623a6abc0e9054935564b5892302cd297e34f86c294b31c9c9f74a538d3e19f4b024a1d874e1474a1e4a03856e096c13849eb805e502a4e5c6f325c926f621095f2931b1524c33493f8b5a4d6245cc4cb0e7a1daa3ddd1f727f9195e33e87ae8bd31cb4a3745bf816236acb9e45bb8e4257fa180c7f90b49088e05886bb063608b41138675033a34020d3c67d257d02a601c80350cea19a411840798ebe5a2201ec1a71dc201e40188fab1fb61a643468693044a3fcc054839104463f8401e8a02815301e43498699005a3cc47ed86571fb202a47ed80311f5601e43468693044a3fcc34c81a71dc200f41e18a02834f01e40168f3100623eac7ed83fb1fc21a640fd868d0d263e841128ff3007a069c5294225838a0e542f2863a84470e441c78fe107863f620d3c5bf1fb206861c7865681530fec7f04079805a3cc403c80a9005a3cc403c80c90196016c0188fab0342067cadc815b040106860168f311fb636ec6dc967f005a3cc403c80cb00623eac0d380cd1fc2016c7ed866b02b606842f28ff30dc200f44c68301061a27ac53a837512ca1d0c50e41a7834e00b47988fdb1b7636e4b3f41a7805a3cc403c80cb1faa03347f0805b00623eac7ed8db90cd619d40ad91d3034217947f986e1007a263453a82fd249e27aa03ccfdb005a3cc46dd80311f5601e46dc967f02b6069c111802b00c100f601e86bf1f65069e7ed80311f56069c2f28ff31b7600b4798807906ea17a46dc967f03a610341fd8fe1038206547d986e10d7e263450e89cb0e960894c6b8a74844b00b401882ff0d4e087493087c8834f3f6c0188fab00f236ec0168f311b7259fc0ad840d07f63f8401981a1034e07040e28a551f661b847f986bf14be26f453a422380be0dac0d04079805a3cc40188fab1fb636ec6dc82252cfd00f60168f3100623eac7ed8dbb1b72070401e967f24a600c47d581c1005a3cc41118db91b763f6c01e967f043e01e401585e92cf60c2c7fa832500836064154403d807a3ef41928ff4807b07e4770802d1e62001c01e80412a963f6c0048dbb1b721eecb3f81ef0b75) (ReplayFast.packedGroup 6 0x5b4aa69c0f511bd532e2e5815908b61c72460c0cd006a1442412c8c1104953263c99826a80b1aecc644a81a8022a020d1c6bb280905760ae81a2a98f3d0481b820d208952ee12e825f166552ae02f844ea94f2b742a68aeaa91b1d143a08743179d5146591825f1669507e12e941ea89f0be417e8bc6a87f30c42a38c3ea85b0e2426f5429867e57240319394a84b0eac3598414a84300dc01c82a49fb3155c7ec541f84b62ea2a0dc25b0e8a52c2a05c039038a0182a02c0b128354f9e0748dd2a7cb488cade53cd825a0caa1b4c75106ea0da4a1253c982520cb29dac43f087201829d6c6610cb600d401d841aa7474e8c2a4854b16b54e8e5b5854d16b94e865c18b770a8e2da29c6d56d23754e2e5a082fb1659255e3a88956a70302c425951b18afe15f48d84ef58052009c0128ef4a6fb4df46258bf105f22c029bed37d157a0bfc5d4537d85fa0bec554537b834a48fc3a78625285217aa9b2c74505054d665d1825b16694d2659c825b174d4cfe5da825b168d141e1d385190a0d4cf61d3987aa677114c49d47a58c8e1bb43d28502a40f108490353318d1223bcc65532f8e520bbca72532b8ff2532a991c2fd1d114c1e08596ce822f045c35c52ff839a0b4a97cc3a70a154b7e27092dea5e71c74241833f00c54b4e39e8915121a53242ed84890ecd4b263529806a58f0adc39f876aa57f1a844924d2b810208cc69552b3a566067a958ce4f0dc54ab639393e88993030c26684c925ed4a8633f84212e650c5634295c527f90bb618a82eca51f0e141a34d0185f2362a0cbcd01063619d495481972e7935666ac8694a51b097449f52818a96152465a526381ea4bda930c6193085494e2a5854d19d5493e076814284630674118524589ca138419452358d461a7ca53522583be5c72905c75f0eba4c328fcd33f05f60bfc5454fc383ba200a716c1cd039207f26cece2d2d2508e6078837f0471322639c85490f810b7617782dc975b193c32598568203035c0804a2b8a921a243e292d511de53aa514c6931f85003e0d695651056026c006800f1759241606b849101c508c6359966f06e202c418d97b304611ee617e94fc8d1315244b687c50a9225b496a89050ae615244b6881f2b7a1ef43dc86890f7e53cc1a7874f0d365f243a1874514564b4c66c854912da56f43dc868929e6279c1a749058ae615244b6881f2b7a1ef43dc86890f7e1a9c3a1874515c62abc462c56d082d1ee64b6895f0a92146ca71468992da152496a88c50f721a244b685490f8a24143a18d9c918b2314344854912da207c4828c00918b231451482790f721a244b685491912187ca7798f0991328a4344854912da4ee43e24a298f721a242a4896d103e4c6446298df162123162a4896d29991ee6344854912da53cc3dc881f1a8a482c8fc92d50d4e23123dcc54912da53cc4af851b19111a263f8868914521ee271ec74f0c4a4ea2514c541145132263e28743191128a62a4896d29de15244b694f31452145c4af8c89903e1f1496a89050dd2190c35387a9191128a628b854912da56f44af8e3d23f2482c3e292d50dd2190c35387a91452367466c92d3180d482e2a4896d29dd47e62a4896d12093a7e3a78cd70c3e0d6c3c384c7093d38f62a4896d120a15244b694ef0a9225b496a851712da257c2a486431c7a53843e24e3d8a9225b440f8cd30a9225b440f879131be30026cec6a70c3e4c64c784c89918a3512623c30b065528ae0cc8bd094532b9c98c8b16918b337458d92d31815207e3518c888e6347540ce8249061224a41fd8226898b03dcb3b446b874e349c28e9602811f1514047830d23bd023e2a485470a8a023c66a8a6901d20c2c111846b059601841b484e32bb511ae18580e90ebe29a4c2c871b31e61312111c0a7027d02be0df97be811f1d7411185490a8e15143598417188e0dac1b88e9f19b61a840478c77084219fc9708c3103ae02bc670846b0bda17d45b486c1252a567a235c75d0d665f24185819b032a0184053813d054f041c01140af8a8e15249708c310eba1accbe4854506d64ef41858c770cfe10841d38519145228ac057857309ee1e6c4f38cdf054e207c49786c10bea181c2f68cad032a1cc4a028d9d00c2029c235813f2a9a0c9a40fc3a70a321e5c95588c5124e621c37b85b10b6614240338dbd01f6207a153c7970d8a24bc95589270dee38f471c82d70a11023e2a28c4706e20dac3598ea10eba5f241858061059606542f682a7039e072c04798189d3f311c1b5875d0d665f248fa8e9f1d42018274fd1f5188e0dac3ae86b32f923a7c03091f7888259028fac1950c465ff28f6c1e30116041c9da4e9f8eba1accbe48e9f2702066c9544e9f8eba1accbe48c4706e20edcc0c83f10cea198420b8c770a320dac2fa85e50c32333498e86e30fe2338495497c526e9311e3ae86b32f925f6c623966f038a3a7c31092a931d2106a74fd7db0d6659bc0e2875d2f923a7c1d58ea1246a104274fc5732fb61acc623875d2f924aa4208839f2b2131361cf844e882f1d7435997c9189a0dd4a6b819b038a105c9e883b72742106c1cf932a882f535c62681c503360dd43ae86b32f92540425d92a913c6106a111c5490a8e15148f6875d0d665f241118ae9189a0dd4074819b148e4f4426242238eba1accbe4955923aa067496983710636)))) (q (q (ReplayFast.packedGroup 6 0x525a7c9c215218d3cee0ef91d6801f09fc0074ed9805e3b6278dd0a3214e42840db90f89e33572c8414f1180be13d2785c1cf1e75372e6e58dc69dd70eacbb0415d8382057276fc1f103f219da6cac313027519be32e866f040534fe3309482991f1c9449d8d3e8edf181c2fe8c8e8edb1db4374876e9b2316b42d78d309a5f1cd4abf4d2d96ae2d2c28d8b4c98bb2a8c2108aa883f707ecb7f48cd8d7a5e943038b8490b30bbc08a484f845a19d420a47cd82c21f2e01192cb067903fe0da80fe8eb35b7cb6e400786265ab40038a5501d51d5e9de8326894f19f4af984a68cb73174bc98d2e894f1ca491c430781e65b02003c6bd0fca3ea46c8800703920b4c3ac87e9061a0c1c3e78479094d0c1e0e482d3061a0c948e9800b8cb66112003cd910f3a1af400385970fa21f2c23c847b08d2485c19381c72abe093ca0740078fd20c1c19383070f9a11d4234847b08f2364435e87e52ade1f6cae482a502c63ea43ce84c70466071caaf95e12dba1cdc3ab9617242e08bc27a865106f209047d38007109e576413d88591dbe002c01280bd206521667d28b2717522fbc177915e909f0f9cbcd8859009a182476f884f219a0f041e28f1090b3031442c857f084216148d291951fda03b46ca4859818a051c7d2884710964d1c4688859085203b4a5a8f0b2332126400240079a5a001c842906f21063bac7c9907707925522003d057119a109c210800701de3e5c2bb8f98919b3e9484a907d21323bc47cd83c51199002e78c85791e35001e00385771dde002c83950cd8652213c86686a10d8624c445a890d31ba1d9c5bc87291a25433657b937515fd1f3635e87e508f23644183956f0f9a1f6e1d092f08f9b1cd4906865b0cc21f6c3ab8d1909e90c1e6c88fa908f611a43e6879d061a0c1caa0943a9b2315c46c84ed980663b626c8c7e51b2243343f491dea19b0c846c848cd89322332851d0a721453646189832706263ea46c84fd18bee181c5ff4d91aef63644bce8d1927793b7e76f91b90af246d276fc57f0b0a472a253c4a702b2496c15744a783920b4cb2787350a265124253845b05163b7a7dbc39327c53afe1d58414894f3afca2484a70be53ea62b8934484fb114c78a427b84f644c47e8827f21a509ee13e8fb704f63ea213ec27d05024332a37c1f528dd4d1608c87e90fca552c19091dfa3be0b4c02f9344aa97552c191813aabc35ab471a50578d7a18dc82a905720a615dc7d255d981da03cc7db55d580d229fa9cac5b9272952d6062802f01da5bec9bb41f383f607cc0b794b4ab97412435f9094ab93144c92d4f29805e3ca2ae2c0c52fad3e9e0178fa69eab030c7aa4a81818a2a027a0cf411ea955b672696469c6f03b471b8142a8775aac38e4f41818e3d02005c00b2ada50ea853c1bb036606e4ab290a6ab575b7401081552e0d495e92b957dac6a211aa1dc029102e208c1e496a7002250eaab6c8232af9428e8519565ac56430a851c1b5037a428a7d3c03300623e9a794c031005a3ca2641c3c11905557ea9781c730365b72003ceed000e41c279ccf3904d63cfa6bcc0391af1557624895558926449caa8c40b221d552e1898326a71b019453f51b1a3624e32a81d5030981503e1d0877f26fe1ff29a2d6ad09e948b601496a4818303040628ef29f4b4a6c19440a981523e9288ac0652e7d40f6062940ea067182497b4d2da06640f2304c6110c1218046964f3b806a4d12324d0071dfe192488542c584fe0b12774d2a924593b6e76d8f3b016a3ba2886c4fb0a41201e88a88072219552624c9684aa2300d40648060a81f02dc7bb4f55aa22503c7aa529b8bfa60aa888d29b2222446294dc5870b06444a76dc0bd016e3b6a364d29b2e511b1e36486430d8d54662c2911694b719f43908a5aa7af4f5c22753a3a73e1c9ca8c4f4181723d029bfc63f1a6601828e0c3dd2d2d3b8e01d838f00c1216677188591fdd46be2c3942c9e5b3cb42c2858723813cb68da8583235d3b660168f2c9d9302e405f8ed89d67600c4224a7f94fe0262403c033100d3ac60668f609d5b03442274e018d1663126fdc6930e5a4832259d37f049212ca6fbcdf71bf615f42bf8eb108ea3ab26fdcdf71d66161c2c28ec108ea3b226fbcdf71c0e37ec2bb84751c014e869d193a0aa770e4c25684f49d6315fc2bc8eb0aa6b0b5c08a553385f60bf455344af854212ba6fdce070af637ea867d74110623a6a864c80926a65b1a861d0c9218606ec0d690cea187432486181b121f143260d781bd03724322819c1b1037a40ca81ed03d035e415a92cc15524b154b614880eaa7f703cc9fd550d837a5f52a81c1270975067e0e0819ea9732cdc5b482fd151d525ea4b8022a3271d6c260518f8a9252e46444f1d856e060c9b24f158b5e17f473f400f841a003a163c0ef058d3c2e20e8f0b1e2a463a785c3c507823c2a789cf1d23263c8c1e08f12a3270f0c1e291969e3b464c78e83c9236d4afe0eb92be9ec30e5c2274a81816e3d82279c4f315014e3e274938ea9fb19fc49188c7079656ac36054ef83ba16d43498676a1b748a48f0825f05f6436aa50d4a125890b7e3cb8421074e1b1449792ab05be249a4f1c03513c553b622d953102be1c72a75c3972ad153a61c488caa9cb1c1c38d8482a9c7199c3388414a9c300bcb91809900022022a6fc03b072a) (q (ReplayFast.packedGroup 6 0x43be0778f949fdf52343e24f7fb17e52ac1694f5da242451c8778f7f001e3fba7a5cf4b04d63d72b6cc4931c6d5b36220843b0fee5b328bbd6a922ee161483356cda46e1e3cb64c6d50db20cc206ac09101a95b061658060accb25ac4b3890f10164fbc90f966508c95aee39295a0ad67307c653806d17895aa68c091790b0e41a2a6ec72129b9580e0f29602ab431ce4ad08768ad3f319458d970d18155996b2e82ef022a17e460e565d96aa17e45a8521f969e0bbc60b42f385e64fc417a51ab8d3e487c2854e3b9c7646aab2acf9720f2124c845528d8f324a32b26c69f30c945668ac965c88931124b325187a0d6460c2c191869d7b1ca475e47ebac9a45b23d9c7b30fd53df6b2a96a884033df41008f96accb458c82f857d22d159768b1905f0b0e456ab2dc7050e1a1e1a8d5d65b2d6615f42bf91aaacb7422c849857b210538eeb4f8e3a88935994b2d4445889211140305159acba160c2c29158ad6746cc2c391bead53425c8e1857d2399599e8c2858320d940a6b338581209e46b48145667a0a240ac8d6c26b066d1ece3d990910b02422271dd1ad1c764232b2ad6552ccd5a7e2ba85790aee42028d6c5830b0a46b2b41d1c320463e04b3dc0f52bab02dcaea5675a03240747bc82671fcd59ae0768a7ea03303d42c390192baa3dcab34c51f0a362d2ab33d09b0b06471a940d3fd11de1a226a3d2811a8e3382b32c5750af24172b2ed05d0b02416ab2dd0610b0645926a3c5471a8d59562ba8579212159368b3858320c559269298d28abff206462555639b6e31229cdc6851ad94b0634692c0a69732a45cf8b1d18ce558c6a851f78cc219a43714e57963e4d2c6344e438ada4aa48fb407ba736030c03d4e319a2a31040368be69b6f57fc6944d979cae390c7188d97001e36dab21cd23188a01b45f5564195b2513c610563d860a04eab1bcd2119ce457e28e8c869fef457c60a45d99fba3fdc2ec8faca3a346a48e885d921e558d6609851f1879429e8538acd0a362b5ab19c0f32f464e6ab17c3a1073a1b82b15d62b1946146c63e562d9e6608347d6562b8a32147c6814efd8d5a106a77dc0c3017a3bf2776cefb209202fc7764efb818602f477d561f8a32147cb0bcd072e9e342ab02c3a1073a1b92b01c18d0455434e1cc90d2a32f465cb4291a6ac03018c1c3837b1d4957fe0368bee939317644e455f18aa65c7a209c0350076104aaf4c19b004556668d3959921e14c6698c8114abc330e4577939317bd1e963d787a50f5951b6356946ca85f1e543a0942f261157663428d66ab972044984559b98922bfcb868bee8d171a2cc02556fa3ee198499a556da8b223f2ab2c61b1bf5558e3428d8aaabf097c12e8b24aa9747ec3dc554998720bec5ef55478a92146c2c4554598c20bec603551f988a0bf457d4ea798c20bf458b4a519d4e2942a68c67b2ba5032e01a80caa96b02dc2e34903920652d48448579237552d62bb858521354b9e33e92e68caf19f4b9286569ed33da4105820f1ea1525e0368aa88147028c06a548386e65a22a1dc0cd1b95503e2bf8144a7c75b1c7ad53a3908a211c41993472a8e038a9c6c0ed01ae55b29a2c0d72c8d310e1d58c42a67f06a403052f1816e0512953c721252d27be06289ee9d7b1a7c75e4eab8b0e3aaa952c681274546be07a91aea52752ec99f51f78d5a47da482c0f512094a461bd8e049f8b06acaa24daf83563f12514c3ad307d18c63188a2888c70ecc2314afd873a36ba306c56d15f90b0e30682c2a4731c8ca6844e78ff6139a024c72500910cde0da83368ee31ca43b8452b8d3a14aa3d0c7a12e35483608a85f718a5477e019802d1ed9444e06180c5222544362bc910c8ce3199c338841aa3a71c8491c4f599d923bec7ac938d20913c6eab28f1aa37315b420951b58006591a080c06902010c1e0dc83068daf161436b4d47a502342a427c6bb109d34ee05b80c31eb115562aa85c29a633c9c6988c6705f23032698cf27163932b632d8c5198a2181c2fb85511a8e2c3c6b6811498a331442fe88cd160604546b68d3098a3154469d8c511ada2c1a649ccad2a3e4a4468a476f8ede324a8cec06d17b5297e945929314bd46666468c790a9a31b203dc07b02953ef607980ed1f7941d6c0c97e09f7705cc6974f7d81e603b47dd4f219d923df47909145212603cc9c6426781da57520afd6ab04ce057c0ff4c9ba84a326a7a3d2a72d9d3bc67788f4720ea5b2a62ed37d0842317456c82fb156d28a60b98a28a2bf30cc28e8c48a2631a7ca469105ab361b1264dc3ab2ac646741f34c939936324a83ad09520ea0f24778431d863a03aa87cc1710ba9021605e8084800f001c2b88313296d3b6e0da81af213d3b267648edaa1a70e741f350cd8396554a863c0b7017a3b72853c51f0a322bca851caff15d6147456750a182265c6284cd0591f3a09fc81f5077a0ee44a2764c0c31d91421634c8202a0fb03b40798fbea0ef432c2ec910e9eab024c0904f419eaa3d02839cf812d963c8a837d057141a146451e505793fe293428e8a2e9b63033c6d8503380b213d27d4c1b925ed3e9e8db91230d7e473a7c9d91d2251372e1ce844e8197032c6d846278c4e01826e3cdcb1b8e3e4c88243158a360c521f4c0ef001d0ec633183e880ff0ec403f43e58cba19b41f24fa5a54a4c0c3e54f9bac2e) (ReplayFast.packedGroup 6 0x48416393bd03e207e41cb86770e021c4c24142c781a20cc4288989d1d5a589c1a58f7e84cf035409080d130260ff41f983f7061e0c2c09a830505ee1514190832304ce08044698ead0ffa313402f876304f6568cbe688730ef23e5c8299655034a0b1c81d48d3840210743fb86d510e63ff4845858d1f2e414c7a29655212a2034af287650d12337a439ced91a76050c422884926a620cc4378a7f2a260004805901d1f124082437cf351ef23cbc7b6884d81ae59f2133c12101a2099cb1387fd189a20de39795a484cf034435e843b0fee0184b0f81a91a5a099c426904320ba20dc79f484d8b063d5c87e8f63109a08fa133c2671a8e35544378837817220dc11f486f9bbe41040fd826b204d20de439886f106e4d4ca8980991f0e234c7fc4d559eae3fec823823f26da544a6a3cd7d1e7a07ec79c42678b063d5c6a3884d047e40141338fb0909b21bc43b9353109a544c0a180f32011351e6c981fb1e9532b67b985871e89317640c943e98a30b340754a67a236160c82548a59d82160c7034829816e5c8c53345ed8b0a160c85a4465a23e44642be904883cb079435d822c87db06849a8930c86971cbc77a93a885e703d40768fe6854f20a4a60427b8e021c243c642299a8e22949d082ef287d056621d932681ab604c17981592fde1ecc3fe82290f020a9c71d812b0f6608a419280d50ffa0b4403082cd0f021dcc096906531aa04242a2915901f209ec98996411cae47e41778c5528fa30fa13dcf2d208a41943978e3b0a8a03e408c8d3f001607f40ab84152b725aac32f867906d64bcc91a8451195a1afc6c88ea6845338ec096906531aa049c08387b30ffa1cbc084854522b203e4193824f04961d5c11485f523b618bc31294e50906374c0d284512596077c0b0816306964c4cb208e5704f6147c21093751a6d0d2e91a908f12d6259c48792ab1aaa3b2423283ec84530c9c125823320ca38ecc6a87b30ffa1cbc2a291591e5a5f34ad1878d1be6120c3a7833f06aa0d2c0d2802303be05840b18229262659048438fa0845348d4847896704523b24a7f83ed91d254cc61a4229a46a423c4b392ab2a8a3554bcd9131241a227c62e4159823205641a4843127790566179811907da38b4c098c510e5e0b347788f7d064a0c843b987811a7e002c0fe82291b664a140ac42298aea07f4005844901d603e40ab96ab0cbe198c34992f324b6114411485ed1dda4c4cb208e5723f21ca4177846b187d3bb622488a5291a48d43e0896725563554764911f1fda424c87691bf1dda03c46ce4d559aaa0bf4c894ef1825a3bc43c0961318993bc6c6a83fd025a0fdc1ff81090a8a1cbc08c841d1de2584c3c38f611deb1c342414ef1859a1cbc71682b101f20c943b981fd0bd64904b5581570cbe19e434992f308a232b49498ef12496371c57a961915d24fa456c4ef19a9e303c58f8d491cae33dca4e4cada91a48d43e0896b12ce248c9558897101632b46c88ec9311e371cb0c4ec98a3659a4b1a953305b93646b158dc725b22bba656ccad1aaa059c906935d1a85355657998cb15ad350e17e9362995b58ac6e38b1682af07f410182a702ad314617983ed0232604c3fe8f7f1efa4b841ff83f7025a049c1f983fd020e635401f9613065a31347b0844f2fb6539428987cb06f2077c6a1867903ee3bd46aa8cad18a25e526aad1871de1314633c87fd18a258ac1a787bf1e46425c8e18605017a498a6a1c2050cee5724649c709055d0fb6179811907da1ff43978c93069201f49de95a331c90d2634c8d3f06924b6a649c2f330260fb43fe81191a860c9c084812d08920bdc0fe8163001634fc3978763083a04a4764841b072249fcb50844f06ee1e3402d861b0bca17d40ba81df2b16080c33c8d551b22351c649924b26e936466c8924b1e4136466858cab0a323c826aac8a51aaa58ac8a2911f1fda424c876827f060d350e39794eb0e3f01f4ad243eda79a3df2179c25105e638ec096812b0d5a0c9c06a8f2b13be18ac1f642f38e3e0bca4efc1190f6b09443468941040638b40ab471f887611041f6c1191c5a0182179c3ed04a20cc43fb82f287db09443468095167e34fc1a4c1e303be4c0c1f642f3b026094434682f303c21ed2179d611025a094417b96c90d1a1af41538107069204a4185812505e64a4c08c89411a7e080c764925b03be430c0118efd067249fc1b8871f1b223fbc9258201269643dc7948f591eba277c6a18c92a1ef45148e58765237d3fbe6858d5119c235c465542f3ad920a9cb08812d08920bcc452c8191a8e0bbc9d042a78a2634bc1a88171054d0bce1289611020e0d24094830b05e6046469f42f388920944b0882f72d921a3435e80f9023225041018ec902c6496c0e981df2186008c77e927f06e21c7c7f789672cca225cb4f82f3114a21d411f90f722361d9489251c9886e10c491b5187a39e160c8e445758aea461a8bbc15f0e394446b339188a08b4444a8591772089531e35d94ee9ee3531c888858321c608347b851778b02411a6aacd552b79017602e9898a11f52343e05087884209ea6e9c7531ba541968bb96a90b02160c8324fa19a9e32947d08d369e5b3cb484390950b02423aa55c43100c1451eaf387fc9eaf451c06180b71ead451e82380b91e85448605b8a7e8aeb44842be857520d144868c0857920cd))) (q (ReplayFast.packedGroup 6 0x55c09881cb0fd608f41929683212d08f6090809506161fac9de884d06f207d411992e1188e08f43fe872f05e637cc2fa839523be24e420782a9080e48d438a42a99a521e44154440fa0be44ac54093fb2155101e38987150e4e4a5ca8f42a999d6330469490d71915072e12888d3064e0ca414a8dc716022b7457f853715d5055e090808b01220c2c09b83ff081e101c205815706161fac1548edf064a3b3a0abc251309e072c19340d5824e04ac18598d502ae1fac125811901aa0b346e982f3859a4ef439786251be503563fe8f231fe2425c7c090c701a9055e18586ad04a21a3419382cb05e634fc3da815702b2105439a935124fe5b82179c30b04a20c9c356809105e621bc795862b13bd324e1568ffc94cf1ff48b64939a30241a48998f67215e45e405b838927f522960368bd890df0c2cb6083268e3f1c7c90a871f0a8a003c4378567024221ce04a809131aa4ffc7fb85ed26fa428c35381d7114a0ca4469963725aa25ac4b382dd19d6322c1d3867f10e647ac3188d1b00c21acc30d874f2505234e35687f72d9a5db2452d41f2ac61ce4177953690ef1a4c87c48739892322c57f987b1a2521be38f85450ace003c224c30b02420254c6a93ff1fee428c35382fd0bda11243f59637046607c40fc93bd109a5a6cbcd94d906520b343a9872f0f1a17d431297472772297a426c73506aa51ba224c09527fe1124128868d0d5a1c043708327065217d415896ba906f0e7c756482f982a32340368bba8fd70c9c19682cd0ff91f3617e98948e3f046408480f90a8a003c085812d31aa1c7a2e2cc49170234a412e82fd0b891c7e38f8251277a1dcc3bcc3531dd51dce9ff8ff70bda428cb1b825d05fa17141778ebc8e3f07f41a4832702c64ffc7fb85ed21460ac412e82fd312a171238acc4b05de2e0a389cc4105de2de2380c2510fee0cb22e2cceb0b8a33022f6cb8116d6147469645eb8e5209741704449ad9a10d4b08832927fe3fdc179806d1b6e2f6428e8bba87af25e406183d684cf03c41334003ae465384404882b0006543a1fec00125ed0d2e0de955a801f485c0074229855a08a2133c0f71f1d07ce7ab90471e8641447ca83e9207103fe07980ed1f710356032966a801f035400780ff1efa38ec0f98323064a08f6090823d01d507ce07f8f7d1c76003c06a812101d6034418583272d820b3421d87fc81ff07cc007813302620354075826707fa1ecc12887fd0ec61ecc192844920ca456413c8121019e092c045875703ea0de4397925f06964b2c0a780ff2116414c81680f7235903fe01680b7203244fc80e80ff21710ff607582e7024204cc1fb807d047a5f6c19282952b3244443f595352045099e06a9813001e03ac0f9812104ce02541fe4465816e24e21fec7b3064a456413c8121019e092c045825103ea1ff4b1587630e5e497c1a592cb029e0ff423285eb0b021084828902b04d634b22f5d04f01ee4202232d02907fb16142c185ed227609ac079833684cf033c075813307ee0fcc11e956b051a0a541cb808b03ea07c43e6423dac22099c62341f3b026003c06a8133064e0cb4098812101d60b3414a87fd044e1af417990451e820ff40f98dc708920274417935310ee211411e804d035a050c81d4449995a3de20f9c1f3214d0ff67aa83fc85e7034421d96c0858f3e0481195d5212d0ab617982c684f7470c7f88493234d08a67fe908b1f2e595483c907101ae3a6cab88dba801f0354090800f1efa38ec11486db064a099eb1387fd0e5e1c7a114c0d5001e04ec0078f7d064203541338e3b07f658f413d8465001e3df4190820101aa58f42249813055a08a484942ad8186050c42288330452407c8df8fed109a469213dc267001e38ec1fa840107f60354090809501aa04840078e3b01a211247be98130452229453381fb055a09ec36a8c4c855b11248468f9920aa41ec817849304d659a45b3427b9f7a160c061814322823fa48e291a12176212c1c082ac84cf035409c800f81aa0484007813707fe0324207840704f6099a1d1c0c50b8d09ee3d983250496094476f87fd0e021c4c13d834ba3b6120a154cedf0e121c541544267b0260354007813706ce0ffc056840b081e101c1a58327208a41948ac87b30242032490a883704ce1ff43b987810bd652041d187791ffa595478c82d718550e8e845886f0745099e13387b28ef3444c3bc486f9fce0a048744837864e072c3d947798b0e03d47ef8d9d21c90e8e7f38f3120390d2e19387b3024203241a583fd0ffa1e0491b835307450ff6700842b0d150d2e193904520ca1ecc09080c9214e082c0e582670ffa58ac3b987810bd63cb4a4086bf21c6160c81b42678fee64b479541cbad820b343fe8f2b0d1a10ac31594e50f96077c0ff92c124b6324a007c0d5024204d4185830f04ce1ecc1908323208a3d0400780950395003e10096751ffa420c8458f9720a63d141c481b9001e544c81d882b2b723f34013902c83971ecc06a81213026429c0f995b903963e7c9248f2b1a5e1ff40d08836839707cc72781cb1f8607fa0f9d0451ee216142c08f43041a40e20e5ce4f208a07cc33586ad1f3e4944b1581cb1ee21afc79641f3a9c610540f9847684cf0354090809504cd0b1e69d8143108a4d4c419886f14fe544c006901d202e59f47c5426781aa0c2c1f983fd04ce) (q (ReplayFast.packedGroup 6 0x42849e94f8980464f44a4c4e278e822ffa25dce2709753e1e0178845109220cc8da88169eff03a4185813e84cf03d41334f798eb6520a313c1b103764312275c4eb00c1189631286269ee70ca45c18b2700da2cea3d0c58729d1044e272845b0ea2540c08987a0960717f43038b029ee30e242f34f678afa15ec82d4f6396e2151c5b14f5d9c5a36e634c8db88f77151c21087ba9eb3152c90386949eaf45742c390609eab4da42dd89490c8e5e627a5c2fd2be24e5a7a2cc3b24e62ec27a1c4cb0a593cfe2fe92a09e7b1c949634f3b8e721c846ad4d718e4635c279cc35b2fb537ee24985888e5b1cb43178dfb07321e322aac67b0aa93cd631783551bf53bf601a803b1df93cc622991aa9e5b4c246374f298b5e1a948c84f2380420dda762c18305fe1a8c2d7825b0e863b1449d96a3110212641434f218e8e1d2c6014db78e8636da122c305250e0c5c12291e3282d3c66390872916c93c1e3a58d5e9de31cbc3c64eed996e2b6c9628bc89db31d74bed807506e257a2764c721311d3b1635382ff04b6526cc3f4ec18d6a5f3a6dbc7451b6d3af63908b9f0e523542755c3ef0229393e9d28c269c0f16bca174a818dd62a02700d3431cad37ce359836b0c4a5f3a6f7c0eb027d377e91591d69ba703e46a147798c421de26e3c7210ecd355617e8d549b6f1ce45e94db38e7616fe34e85fd2f7a176c0bb835b0b7d36768ce8cf295031bdc37886f91502142228ad1ff28a605c428a4d97966201b45ce4d93956601b458d4d9182e25c226bec7393001323e12e8c8e9aab0bec5574d4798e601b45db45158d321452134c90d0e4a19ec3038269127d34ee2d6882099d30c4cbd64cad8e6a610a649c127055d11562d884551279244648886c098a31accbc14b5d88be51ea53fd1671f9e12448b74231861629fa0cbc231032d2a063cc981e94ff159c4174a678162277e9c09878890f1c2c24349458e6a0d4419e984306b617d44a149398d521d743108f2b07225c2a469c6af04922132439c5f502c65c22426c7f72d8920be12480b130aa064c0ac482db1aa4df2410c72929911f369158dee8ef71ca43938b788ef30dacbed474f8e9e1cb4ae347758e96097c49e477385fa552c4a2471f8f721c668fd8d428e2b566c69443e981720fa2389c66519d2106a382c6610cd21b720c6c18d044d17b6382870d0f11171695487ca89bf4df48a8422984524c6a020d4210081123e86380b51e91121e38187190e2e4bca224c1a11f763b8a204c6db1ec104060808408881f53bc0ee9588820346c40804409a36242421ebc0bf03720f5a203c62d0c560182201c06700d23b721ebc8211b790bce33086690dc101fe0f4807e858f098cb0442ad886a1ab4b619630844b0a941128df2855319f4a57425781a61b64626423d8ef61dd438e423b80163caa114c6630cd61b82100c1fd0d264332080d09b0af6422206ac101105a544a03dc79f076a3cec960400f84ae620c0074073821201ea007c00f01aa01cc03dc2e701d658f2039c109001f0354039800f00f608ec10081212d6a4f04aff93672742097439480b1045208f48b1905f1cda403c0a38845106624147e4812f229a0bf4661848f090e5f0a11ed5ff27424d9c04a98d523324ffc9cd8228840301cc00780d500f65ad4100423b827a04e418580ea80f701cc06a823b2126003c0a3884926ae46fc07a81210122025411e876300f650b426f91b306f2113a11ec0f5047a1af41288eab223e46cc1eb843b267d08ee00780d500e65ad4090844910e508a6a538b0084034e84aff82ad045101ee8df909301ea1af4128868d0e021fdc88f830b061e4c5c1eb8ec5035a43b2039c073012a0d243bc93bc80e7080407c80d5001e0aa416395ff23324e84c6a82f322c6417c07a814710924d5c03d8a670ec6135426f9373235e12448a9915b00e653ac0928c51064d01ee82f8147109621d407a98d50d7a094475590ff22b6030c03d83d7047610ec22081b30b8a21bc9be989485e74ffc85195d90b890b1e8b4916520c24ffc7fb85ed01ea0b1cc6a8772858f051c42588750d7a094488080c300f60f5c11d81b30f9a1712154c229055257fc9d082ad85de5922154c2a9212646fc07a814710924d5c156823d0ec6137c9b9838d06fe46548e591a50342186c98642ad828e212c43a884926ae03d435e8251223e030c03d83d7047601440dd85c509be1c8438a86a72b410aa67fb85ed05de1714c6a90a2847b1ff48e64229998230941778b5c84030354a3c41cbaabe4d2206ad88301a9058639186070d3e619c968896b0562248cadf832682af114c97c40d58e3e003cc6a80d502ae4854075937d02c20ffc09a840b22f2404c8c08fd322e6124ca744161801e1c7c06a98d502ae03ac09b8161063e0c8c10082c682c3159c007871f31aa03540ab80eb026e151490a8121012a4df40e588d3012208a47a0823d080610240b082d10642537c7718dfb1f4e343c65e8ce71a424ab464341618242022c04a80eb04020aa4397927f02c2008a154d5b91b2e07ea0b0c1df0e5e07fc34981a129ca120c0b092492b4508f664982ad2106422c7cb965529d108a6b1383f70451072e194882f2ac61c8434294dd198633b438a941282af0424096812b26fa46048348f6701ea02dc53f806502323c1a06ac56731aa1c7c007830b01aa) (ReplayFast.packedGroup 6 0x530c00782cb2c5e544272dc30b13f620bc1f785451e590c4663a83131d4a2d2490c8c112b3e256c4868a5506262d243948bb71cb62b2c91d8c73056e63ac2fa831118e25edcbf38c6e862348ec18987e719d212cc1ff83109d4b19f463887e7309d396e6368d7b05f23a2433e851b18e24b3c6354e558bea17f4aac8c6e9a8f2edc6a389e718ea39469978b4886075cac86d83029c874c243df4e338ea21cbc717c45b0e390e8e477880d11b258ec2c5858907464bb2715c2a31fcd373612e87291a330bbcc44971084ef1ca4177971104ba09da583cdcd2a292c163a188950a9a114c99940758eba01d2581cb0304aa2c343038b0e96072c1c5818b04858b5b04185819505890ddebf396ad06ed32fe39095fc8e0b0e843828d188d570bf4a6e4311997e0c4412486aa9c474aa4c8680229bc33944ae28de09c271cfca73494da71e155c21f843906ea48dc4a64929b19e384c4944e1d8bea17f4c7d4d839b063bfa0cbc55b0766065a709c44d08965b02706cbd3185a2b946bf8b649c135ffc4964d9d9b3a30d26ffc5f1276e07447d84df58b5e075c95a4047808e3f7a6f1c0472aed376e023917680f7011c03d423d808e08f26ecc0472d7d36d60238ede9b4b011c96041fb808e07ea6d1c047299535de02394ec993f011cc5d4c91808e5532072c04701c9221e02388869297011c4a5453d808e14f262fc047256d20060238800986f011cbaa446f808e11ba5eec0472cfd2f0602396868527011c1494467808e119a33bc0470ced1c76023871c975b17f40b34a518cfa059a4b7c1d727e1241e15b8fda919f08cc52f47838f060d3a26ec90709b91fb635185f92bf51f363948727169d1eee5e0806d18351e0e6828bdf00da30e2388d9111a91108e390988f12b624344ae89230cfa14b474e852b2f2e5edc01881ad08461c423b7c3a70cfa1e4cc47846b2916257238bc73b0dbd1c4eaf78bdc8e2303dc7b846df8d3a61a236ed559022919b639c87688ccb5234944465d8a321eea326c54d1e6117ae17785ea8c131a9c7a545b98ace1f32156c2ad0dc916de02a8e428823096c208440981a61022172c0b505c9018e07780628b6b1ce47b3450d8e863c8207fc0f501fd0a2e1458e1289e7147440892e50dd20e9c379980f0a05121e0e1937a85bf19fc16f4419807251d21f2c3e52961104617f8f1c87d71fe427943e58c9a2eb219dc39506750c1e0618306858b508483a4071a14e428a031c1af0589011e64f804700c614347fc8711090e01be2b6903280c701c40318ffb0cca00ec33680350b2a106a031c41100e23fec1f280630b42197433286df073a4c72031cff900c60cfc32e92fb0b421654336806309c20fac1e48d7700de1c4a1f5c04707d6581a208c071008e16dc2da86370cba3fec2d0943727310f967fd80710b421c5a038cffb0b6e16e403884e1186d01c63c186091ff2018c19f83e51ff61994336865d00e238246fa83c107d61b742cb841087d7011c2db85b50ede324412a8c9880e3595c03887830c12018c7fd859707d615cc332865d0dba018c19f96591ff20f9402385b50b6e3b5c75c876f008e018c2da85b707821fb46488c99119e095445784191d491e0e7fd8047286e1e0a304cff91ff615cc2db85b91bfe3abc038896f1d962944b2b8c371c5612146da80ed028a03b4031838300e2011c2da85b710963e1c4688609085929467fc85971d9925be0318ff91d5e0e0c0388573008e00a42da85b70c6e0e8435e969d12de39540d481c501e638bc01893388fdb0f0421747179ff23b32385c53f1fdd14360238ddb007600e401b870b0e2e16d42db8c5f206614345108a171432286c2fc8ed12a4d1e2e069839d2ad51e0e02386650b6a19742db86370fda1b8a381d05720de4dac28f89fc8cdf1fdc7f743eb87823ae2023c66f07d63fec381877f0f1600e43c1803b006e3694a9780472c021e0c6d28de31b463762023c03b2c02018c014802b006e011c97b478b8cde3fec27893bc8f071e0c0de81b11c451e0e72d81af1c651c0e337870b0e061e2c1f5c66f1ff61c2c38187830f0a0734b278e0d073a034c1f58afd0ca2018c19f85b50b6e38745284e0da00a3fec3c287832016403c70686650cba1b7476b8eb91d9a1614b10500f9ff61c2c3c187030cde13c4b278db12865402eb27811f286540261ce859b2ad119be2da92fd275e19bc045929ca00b13bc7fd4ffd8a7e113a7fdc711090e3fe608f95409c034d0470093609fdf016402a844e9bb7016402b896e9b47376c6d1804700c600a4b22881510ce549c7e24da59b4a378c0778da29b4b03b40798da49fdb45fc2c391849fd303bc0798f9c80bb18dc02e8641248e0e7ca124fe7896e03aa7e6cab1154a132c55446ab8dca07449c486ab24d63f4c7e64fdf803e00640f1973a9fa7017c1694803838a200a7e6c6e52ae61b8a7e4d6b31955099e13380ff21de41427e1cf1105a53ef60fe989704053ee633982029f63255c2f88de7072a36b27d3c7392b9a1daa569cc1b194a0bf45694f678e7e3d9a7d0c1b5037a43027ccc94d248e1e3a247d0c7091e3bca7cbd117221e3d6c88590cf200d198e3319390898313040d084829de31d442728ef09f2b17949ef4a398b0628e26c9cb1f1b262b1a713c7390e8a389a7c7c71b09813d9e39d8c029eaf54847b38f569f17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc14595871c6655ea026d04d1d2a01347da80ed26a62114ac6404d809a413474a9353108a03e472481850266449c64190fb051611ec88e80f5096111ee23d84a5095e1c72641d353108a5d0c82644b18afa4bc20c2c04d209a3a549a9884501f202dc04b813d030a38ac07c904d1c920a2cac384ab0962447438e8d5d08fe448a412c37f29a51b5e13f85d2809b413474a9353108a1b5c82680b71d2a013413c9353108a413403382d3028603b407a8fb5223a139407546d7ae8643ea0c2d0fb01e6050a026d0cb209a3a549a98845016e050c8268e951056218c74c90a5115e019c026804f01ea061488e814f002a11e40ba96f12215174e076951687c70e547ca85e51e450f861ce839907263e5a1b0c4910af653a2167d5d52099019e03382b106610ab6019802906f64dba033c1a900b6017c87d923f039207448659129209a209415683e1059e443c36b83bd00ce0f8c8858f9306c1019e83b9117018a429401390cb0062019c891951926de03d488e847908f63e4cbc385d30bde343236bd117018a074415681c9214a009c02d805f247e432c01881a900ce047c891951926de03d488e847908f6442c7c985d319050b3e87d904d07c2445c06281d1104a0ab40e490a5004e016c02f923f219600c40d482cf25ea212c08f86d722450b3e02d805700be019c07680f51f6a4474a9d82cf2c450f8687d81c903a220941ac8f9322160ab4894805b00be48fc8658067049a113c1de83e1221e0d8619a944306c10f8687d81d1104a0d640e4805f00b6019c826824d089e0f842e8956722463e4c1fb91270af24fe467184fb07170464803435980ce589c3568358855b44a4033838b070e0e0488b910b221e589c19c82ac904b43ec82681c9214a009c02d805f247e432c01881d122523bfc6a388251b0a449c09a8f5b1c420e2c1c08daf222d388605e81a92191361687d904d1dfe02f40e490a5004e016c02f923f219600c40e891290352361488e8e21070e3b5a710c1a921f6074402d805f247e432c01881c9214a009c8268eff017a351c97b8825a09a013c07680f51f6a44740928291200e03acb118485221e41dc768882506c9351e8268eff017a0724852802700b6017c91f90cb02a200c40e891290352441c7108f5b1a8e3ed40988123224e401c6c2911d08f2442c768882310ae3f1a6c2c0f5071a15f49b74d478352016c02f923f03a2072485290cb02a2009c8268eff220e38847ad80bd225203b41408d85223a53dc41c80e71a8e1244803812b224d36160768eff017a0744894805b00be48fc86581c903524294013803108f2442c1c38d8510253b5e23c910a9da3598477f4e21817a432c018912900ca0854b4a882b10c6563c0c38279050241dc7da9623223a03d4c6845919d36443a207c1fd001634fc20740678b22019c88e80f52099019e2708591209a03cc87d80671f6a39240758d83851a0a64072459180ce3ed42c89007108304941964591a09a15cc2c88f5b00ce3ed42cdc12f0659164605b96f8878b0e7ca054067878a019c88b859b223a16448938491209a15cc08d811f1b06401a033c3c5023e3bfc82680c501da0f142b98145108e4d1c033968f08fa442a033c3c500ce046c80343c5a09a21041e285951dbe44721e2c3c50b5521068269123224e16942d3884108f2442c08c8eff11260f24423934729810dceac2837288535b1c77f43c5a09a03b489191170b4e1b5c42393471c42401c1e28f5b2e0a3b5a1e2ced101da448c36b884b11a203142b98429078a3b5a710d04d01da448c88b86d7109623442d380c50ae638847ad8ed1085211e41e0910a9c43031407696f70dad2106826900722461654893857309f6210471080d5221e0fec7ad484181ae03b405b8f5b07f6443c24c88410022358276fd1230b063b7c77f8119200e0fdc887837f0926232a76fc0f52246160c05e8145108a4d4c1ff93e29db300847c84ed782323bfa768c37d2aa136be1fb910e986f2e2c5b6851d169d0d661ee989d06b20eccb4b847686b330dc1ee839706b20074068989d0a225b2261bce49072e36940ef81fb214a30dcc4e85bd30a218b49ef90cb1b5e214c9a995111eb604648269007016e544a766c57925e13b2e29c98e127793ae67c08f6b25223dda752c73923e1317e7528c5e87cf0d4c1f34ea58cd23a94757c53f28c13a9696e80d303c224ac0e394aa9cb73c94779857d1e3d244635085fd122261ba72ac53f277a0d22129c44d04a5394642284d7009605126a3c0d70502038263bc20f1b1131d67a8827f1e6531ce69084cb069d31c629c85a498df00dc9df4c6d818e0afc7b84c6ba48a30461ab853f28892d266eb824103ba1a4c15881ff02c63a8a565d7db00763b624fdc311094e31d43f984a7241231d2357c4a7254631d2253c3110ab60c44c5a83110d5e0c2c253932b18e5129e5a48c7106225fe40398c110d5e129c63b867d13f635b4565819725c52ede29c85a2894f0c44bfc8c770d3e19f420e8b4905de35b42538e5515951abe18897f918ee2edc0398e5118210c4690b8c6d18ea2d2490c8c11062231dc3578c710cfa5c446b68955159647846a391dd07de31acae08c6e8d5f4864608831118ee351c1858c7516920bbc12e872913f61c0463987392a6e2b2c35782491cb6259c405959f0f5a19e428b8dd7298a) (q (ReplayFast.packedGroup 6 0x3d1428d895b1b0112be81a90d90afa4352252c79306522b745498af915d62aa43909272893b151c9f5407b94aa301a023c68d0f3e011c03d43f38a7e5fc21f0c0950a7e54e21a2c153173a0d142a8896285cf0774400415382a647745b942ab84be1d1438f415382a62e7c1558a9b068a4fca155c153173e0aacbfc832885570aac0a983e1173d0aae1738b4302a62e7c1a2831305562cbc17c857123150aae0a98a55173d054e1738b4305560ca42a4851b07e62d5424e8a9b05fa28ac04a815311d112761f9949116a90fce1738b4305560ca42a483450aa21f7c279881105f60bf41a79309165e2a6c3988b9085570b9c5a183450a720fcc54d82ab165e0beca488b550a3a0c3c8c442ab87e62a6c1a28551135e25444948b65069e153427982aa87e70d144d786a707e62d5450e98a316c90fce29a8095069239542218eca85cf04241a289af05ce0c14195832d1fa662fcab54345922e0cde8ee8b73066e2e741f9834516aa146424e43f3866e2e741f9849d8fe60ca21f9d1dd16e60d145aa83a7066e2e743f087f1173e0d3c210869f092e53f41f98b88892f1524476896b1396140a1f9c337173a1f845cf87f1069e1a7c210867f23ba2dcc1d38797118e248c34b98870d8a074c6954345866e579c5ce4337866e47745b9851b0a3a0ca4a958b54866f0d1410491dd16e60cdc5cf87e906520f8418987e70aa254742b88a552fda5f9c5b28b2f0dfe1cdc5c8845304be0be4749818317124364057977487c3151ca8e8b64866f47745b983e131aa2a6c17e81d7066e15242a6832916ca54ac5aa83a70d0a47acb8b8b90866f47745b9833725aa03e447443e18d4e0d16c6a8a9a866f47745b992d51022292c5aa42abaf122d52152c1b9037a1b0a137c75f106a14f2130cfed20d9095e22d84c08357648c3d5408d8d4a37d203fc08d00fd05461d3864c800700bc05d800280c71bfc77a40459e92018c7a681ab1dba431c01293af0b7a00dc79980ed00763dbc01c8f51007e01147b585cb08fa11e47c28f811ef606c42498a38808b00ec7b78151004a00fc19a8e17115a22bc4098823008a0d1479b83c902363e020d5c0631e9a00ec7b780391ea200dc79981f5009a06b4061825702a248b47b5406380c63dac0d5825780763dbc01b8f33023e04640a884791f023cdc7bd84930b06232a0d5c0631ed600e47a881ab004e00dc79980ed00763dbc01f90c708fa054423c8f811ef6124c2c185e680c700e47a881ab004e00dc79980ed00763dbc01f837b00c63b74863927110260f249a38f812cc2046c79b4063823200ec7b7837b006e00e47a881ab004e018c7af8f332d4a030c026831f311505461bd837f04ae3daa031c03700720ac463a8063132e0c2c1524063856258947a6806303ea0cc2031cf4900c600e401b8c751e66431c71b4063806e3ccc01d8f6f09263dec031815108f211d413096251e99098624280371e6600ec7b784931ef612647c185951c6a016402a801b00ae4ebc3ac85cd0d260f8441b93d682a33ddc01b8f3300763dbc2498f7b00723d440d7803f08f211d41558f6a80c700dc799803b1ede12647c184931ef61214137815104c23dac01b8f3300763dbc24c8f8309263dec24280391ea206bc02c803f1eee018c27a858f05573ae47a488ad1c2109be01c803718ea265a0a8c5951c6a1d8c0a84261806e3ccc01d8f6f0926095e23c8f7a80c700ec7b7803700723ccc7a881af01de1d8c031888f12e225d47a44151806e3ccc01d8f6f09263dec15880390ea60aac13083af0e0e1e2412c82a505ee12647c18497093a31d40778f5100aa36846cd8d9f0b2a0f841f98dcb04ae378c36696c503a64ebc7a68151066e09bc135923287c300ec7b780371e66124c7bd848509323e0c2ca8e350ec600e47a883bd07c23d7c07781af18ea11e47b5837b066a0d0c9ea88b288f72154214c88b05810f8624284931ef61e1471a4361835e09fc4f5435988fe0482033c83d10662394728404d809a3d6c1b0911707f6019c88e83e11f6a01347ad8429200e04ac8938491209a15f41ac8eff017a20948874429809a3d6c1b09117209a0d6477f80bd00ce44741f08fb501da035c1fd910f1c9a59f21b0c067223a0f847da804d1eb6413421490070f420d84aaa442980ce44741c4904d0b0e0d6477f80bd07c23ed40268f5b0256449c1c5c49129a50d6623d8067223a41341f08fb501da0e2c4198845085201347ad838b107222f41ac83fb0b22442a1c5c3e11f6a41349a2838a88f70f847da8067223a0134aae8f5a8853445c06296ec80cf4134033911707c23ed40768429108e03140a144298852413403395192246047c9a3804d1eb610a48268067222e15fc893812b08f21922033c04d1eb6019c4f14429809a3d6c033842913c6445a214c04d1eb610a48938135065910a60268f5b08524f248034429a09a0f847da80ed08523bfcbdc83c31dad10a61f08fb5009a3d6c8268067019254443288399221e442c24c96b92ae24d121f0c04d0b363d6a167c48d29a501360269007023601348038119209a0134803832d025a449c0928fb501da448c766884526a610a2026d04d009a3ed40c2c0ed2ba9013602680f9012e41340338037059e03d4079911d21f60a44a96848507c2018427298be809b013407c80971c92441c09b82152196) (ReplayFast.packedGroup 6 0x259c9558655141a19c629f97ee8cab39845138a4d27fa477451e464d8bfe104c2a2803b006a1fc453e8a4d0fc6335c5448a632612259c9558e61144e1a3c50693fd147a0ed41d44649807600e453486b32951180e3f98a888bff156c20945e78212622a2efc03b006e29a4516845b2325176e4e88e451325173630185ff069d16fe01a803728a9058633d81608b7313846374591807600e42bfc6a92cdd1546185988a8a6b08f4c96452da7c21eba21bc74925910ede39c95e313590eceb8b94d707424aec0e2875b0d665f24030976708b6535c272875b0d665f241d092bb038a0184220843713c65354ac886710e6a0ecc1db871d0046099430644c1a9ae4aec0e28c6f276a540224ecabd15722aec24e8ab68963329c66e93fd1a0d12be265854727fa146447592d711ae23f43ee9522894b4a8c03d433786ea379a0a0c6a502810c6633f81d2862b1c943918b8a84fb02547754191a8824aec6f98191248505f61ba944c82831d240c185de80f70c642b88a550d6e33a418991e72a3a1d34bf697e70e1a1cdc03d832930fa4f140be83150282309408a8b3b175209f4619431599822fbc68d8b8104fa33aa0a0c67d02822f2c5ec8b2717d2114c2d78820828319f40a08ce516f632ec2298d7b10422be432a80b10bd603e409e41418cfa0ca40a081d3094a2a4c4ad971082fb4f146228d2119ce345c65e8beb04be1c8422985af1276526c4a4895b1a4e321c29f94532c9639fc5be407b8ae20c4cbf687370e1a5f9c35b874d2a3a479c674831914aa05f41a78315043601eca428337095e2c5cb288b9919b235046398183056e21fc79e44afb0fa12bc5868b8f19f20be428d8e88895f0d3c2578a9916c63d8c17c8183099643648c18f11034912be1a782b705de2fb47ab8ae315de3f0c2a3912c866f5214630811518562d043c987210b5e132c258407b82fa15c4674831914aa01ec5d74315862a0c4c35b874d0ae233a40be834f2fda1cdc38697e72a3a0c6452a83370e4212bc3c9811518562ebc5a085af09965214258d87d1e7a30e499d8948895f05f418a833706261adc3a6857119d20d3cbf3951d00f612bc5718ccf16c60adc1778bec866f0c4cbf38a5509820cda257c3130d6e1d342b88ce902fa0d3c265807b04be1e64bf687370e1a5f9c39084af121a12c479e85af171d12be18986b70e9a15c4674817d069e1c842658315083a5fb4386831914aa226425785170a3651cc5b882ef2bc112be4ad89010b121eb42a382ef095d12c6486893d1e7a114c257d87d16e101ee3cc83130d6e1d342b88ce902fa0d3cbf687370e1a5f9ca8e8a5500f62f445fe8b2d0e42132c2d7825d30fa2f7c28d854708a60e8c428433786261adc3a6857119d25f9ca8e91e70632295458b965100f633646a0818318e638d486a4315862615c4a8e8a55043505f618985712a3a29540be821b816237ba0e9c5bf122a24c4058821b2f2e074cb97421b8b5e1a742fe85bf122624544938931074a49ba0bed51d06265fb438697e70d6e1d348f3831914aa086c257817d158e2b9c5888b1b0f322a7478a987d08a62bca0bed51d06265f9c35b874d0cfa05f4587811515c2132c54b959f284e3cf20bec67d0ae20c4ca5b97ed0e6e1c3437f97e70d6e1d34a8e8ce902fa2b14572833712ba4c7c49183150d3a176c95086c106b615fc56a4315932217d458196292afe4e941a2835102e22b5417785b9062a2bc20bec69d0cfa17f439084b109a6132c2688983130a14b474e92970f5205f44ae94191246031c360452d8a2e146ca398ada896317f42968dc70a2e146c4a4947310162aecb888a90895f001c5598aad15623f3429a852c84375474003857106265fb439b870d0dfe5f9c35b874d23ce33a418c8a55043612bc2588bff18022f3c33e87210a6a132c3d48cbf12b617d47e8890d17e61dacb1482b116564e9419382ef29d63d5a258ca550632547418986b70e9a5f9cbf6870d095e075c3cc86a10ae252dc39b86ff0f3a16bc2588c0b0cfa0cdc4ae895b0cb2154443d83a50bea3f445fb957f068a058c64f8ea30b1f0ac41934337ae220cda2a8d31f1246176c95086c106b615fc5e144b194aa0c64a8e83130d6e1d34bf397ed0e1a12bc35080070ae21c3c2fe855117aa27442658591129e4c7c491858f2f7a5ebc9508e1902ee0d6c5e292251886291c51483ab083a377c3638be3041612c22c8d3690e4a2cc22c7c5fd263e248cbd792a10d820d6c5e2857f883a310a2a8c5fd0d42001c33e87210a6a3a74c4792a70a5a00c4105817b12b608dc26584d11b1624344e084c52f6d14d638686ff0d6e1e7428b851b0a3e51cc5dc89c507561a645ae92af0ced12be08a8ba517662ec42fe84cb0cfa14b42dd851728e62e9a10dc3132fda1cdcbf38319095e086c08a85fd30de060c98f894f31d62d1433e8e9d1b8e1604488421b895e5474003857106265fb439b870d2fce075c17c825f028261f42ba85170a6a1c84c47895d12b6255443588832452247407c8d95027a037404b8285259a086a29accd319fa132c258c5472305050612f82f903ae1a849a685fd30de060c07c95951232037440797fb028112bea8e80070ae20c4cbf6870d2fce1adc3a6831914aa61f49e284b118ca351417c8183095e1306a40923d064d12c633e83451c1a1ca46bd81151876))) (q (ReplayFast.packedGroup 6 0x1adc13789d3137614d4c36401b9cc200ec00c801b006a00dc02b80590a8a5a247bc875f0c7e5ba43568dab278e52fa05dc51b007612a45098357232d02d600191dd147e4824544805d0152293c28d803b234e00dc7f8841d0a8e124c25483e1142502a6527851b0076469c01b8ff1083a2974a32895f101a02a47308a2d0a8e37ea054ca4f00b22a0c0548a2d09ea1f5a054c05700b201bc320863d0d9a39ca037c03b00724ba4acc8a6880bb26ec001805500b23ff49048a890e5201748ee8a3f149e01bc001841d0a7e32b4509833f0d924fba037d1dd147e4824544872900ba01bc5348a4f0a36000c00c801d0bea1b643148a830e7614fc236873514261a149f785bb197e256c51684c7121a36fc13798eb13a501be01d803900de1864c5b406f8e16000a02eca4f23ba28fc9048a890a36000c20e803b007200d402b8a5d0d0251944ae892300de284c3478a772b7629a432486b300ba17ba037ca89149e28fc28d8a5d28ca255496b895b121a257446385ad12ee00d4022841d007600e401b805700b20e9cb94896127fa0d0405a8a2d1cc24aec5418a690c7a1cec2fc87690bb2036487a80ef06c1000e01d80352bea173c20a800300de02a490484130a8a29c45228a7700761644c45856513da03e451a851b11d24c2451592210f7e0bf44e691d5131d02a620a85cf0006104c2a28a7705ee1644187830b13da263c4e686a70e8a01b43e4834f12ce279c53882dd1355000e0378035006e011400180a91f3a3f9481e8da926a621140a1814701ea16147f584751fe102a6054800305ee01bc2e784130a8a00acade896d101a00d4022803b006e016405d907f2bea159c8dc830f1312261c4c594310cba124c27a89810b16579c28d8654817740f4759924e80570c3c4ca4003815201bc2098035008a00e405d8003025a40fc0c29002800702ec0378035008a00ec01c8037041a013418f802b20fe422484c905906fa06bc0778002805701bc01a8045007600ac81e80ed0286448442280012e4605e413f92f722720df489e40bb80de00d4022803b007200ac01b8fe51f5a3f74b1680bb06fa013418f8f9d1f7e41f40d783fd224102a60378035008a00e401b80a90bb6076c7eb82151f5902a6054806f0b9e104c2a28035008a00ec01c89950b2257d42b386a11ed227e45278a3f03ae0b7cb658a13012a3c2410a8ef883b7176c34f806f006a011401d80370b2257d4c4580f90bbe0bfc0ed906d075e3fb44f045df80de00d401c85db065600ec8dc95f50b22011402c85df075e13d43c282fd059a31446c69175139243722efc06f006a011401d80390bbe085417e90e121d6124c4ed45df80de00ec01a906d22ea461481e96d88bb71a7c054806f082600d4022803b006e01642c895f50ace46e44bf898b311626244c380f92c9a076c28b897b0f6638fca1041db85f625647eb906d03b603b489045cf8ae2104a054c03b006a02a2253c2fd0b2227d220ac06f006a00ec356825125610a0629c85ce81ff1bcc22987c510220c42037c4130ae2104c2b384a7082617fc140841500de03fc2c889f90f461ff43c98a3f1cc228b44dd84530e525c4412e98750c91129e2ff82810f4610543fe841300de03fc253803b006a14fc7308095193515aeb8889a2894f159c25345658216622a253c5450d3e39842b289670d221f0450b84a713d228522b2c7a30e064aac405988f1b021bb44d4899f27ea268a20ac06f050217fc20985450fce1fdc5418415065115461778344882b00ec01a868f0752281c1da8a37102227a43ef87c105ee1a9c0f9899081ff00ec01a834f148a1f9453b8567237228d450f851b28be1ca44d5406f850217fc209806f0f461d8c3fe87cf0e42151401d80350aca15ac20a83ab0e0603fcc47895f101a15444ff8a2f27d6285a2a8cd330aa228047a186ae8aa3108429598d3143503fe5028a3527d6287a037c2810bfe104c037868f01fd08fe4ee89c52e1a262207fc1f30fce00d401b8137021203fa0f9c039006a612207fc7210f46151401a8037026e03e4085870303e603fc4fc8ea513b907ce3908a131d4a27f207fc7a3006e00d409b810b0e0603e439085450d0a4fb44aa92d701fe075c35585eb137503fe4ca929f131101be3f382810bfe104c2a282f7060a0c2c096830f00de048404a80ff13f226544e98a131b1e0bbc4dd40ff8e421ce43e28967101603fc03689c727de26fa07fc9e127de2762037c4130bfe0c3c185830506420c8c17b87e700de1a3c28b82810e4217fc209854501fe07cc39c94b30d0a276403689be83e7293c4fc89951426132c0eb94870d0a14bc2ef895d1e5228fa07fc0351e821af414084130a8a00e401b81f301fe050c424884b047e274c39f86ad31fe154211fc8750e4200ec01c802b0e7252cc30985510d0a1dac2fa8627047e25cca86880680df1d8c03745518e42371c65f86130d0a284a140c5ff0826193473282810aa2164618285e6850329343b18055007200d401b805700b229c43fe8d330fa21f3c9bf8a630e1a17f47ba90e71fc645f414082150bb515464fa87e70a8a2a2403689d10b22391453189932612259c44b81d705fa01b44e889b527e203e42a846b7807600dc3878f8e8c9b39943268a7d0fca1ada386c03b006a108475f8a0c8d6f17fc5388655951229347308a270d2a) (q (ReplayFast.packedGroup 6 0x101e001840682b3000c0ac453d8006472229ac0032d99003e001800e888b000c222451180065b02284c00310dd0d26001834889cf000c7a344cd800636c225ec0031f3512a600187ca894f000c7d2446180061d5a215c0031dd10fae00183ea882b000c9da4413800635da1fec00308550eee00185a8875f000c71442ed80060bb21bec0030f850666001819886c3000c57e4357800614421a0c0032da50c46001959285d7000c29e42df8006546a13ec00309cd09ee001981884df000c1dd423f8006489a0f9c0032ad5076e00182ea830b000c915407d800601f20bcc0032c19055e00191da8177000ca9840a980064f42037c0032801018600193bc80b3000c9d9405780064c7202ac0032551011600192ca8047000c011403b8006018201cc003246d00de06e8e12806b00d48c1858722f500d62be9924803b1a742fe86df2bee1b0200dd5f32d01006634f91048007000c00d830f0ab65dea001c01b003200d401b85910ab616fc09c977b01f20c2c11f801b0ab65dec18582f7006a00dc09c80f90b22000c21980390032227400e898113b224744df401d8036156cbbd82f7006a00dc09c80f90076000c21e8039003a0064279851d126a263a01dc01b000610cc00c80390e8600ec00e8035006e264c50686a7094e1f244b392ab0ab616fc09c8a3d01f2055a01dd68d003500e600d855b02f216444ed801d003202ecbbd80f906160c3c4e182ab130d00760bc80190a8a00742a680bb01f20424bbd89db06160c3c4e1970d130d00762a28019006a00dc0f9859102725dec07c830b061e08fa00dc179003207cc13d806f05be006c00c874304fa0b5413d81f3003a279c0018039083a015401a805700b228f451986a32612259c4b6880b101a15ac51a87f70d1e01144fe870314b202a42c68a31099a5754b7588d3047d006e00c82df0e8609f4229801b00761a3c00c874304f600744f380390f2a03fc4b489b504ba24fc137403b84fa09ec00e89e70032000c7f78a0d27ea23bc4b686890f720bdc0ed401b85be114c00c874304f6000c20e851b030a516426688c311fa163400d853f003209ec28d8003003a00e420e80351fde1fdc02291212baa0194c3289610d46280200dc27b0a36000c20e801908a61d0ca2c88fd0b1a061426684c7003a00e401d8035006e006c3fb80ff11d257547b684931e5d0b7e13d81f3003a279c01c81790032286c5138a15261220444b38311101663dc1f08a1884fb05e413e859113b509f62c8801904f607cc00e89e713ba27d4a258729133109ee13d859113c109ee13d89c702f2285c00c81f3145e1534229801d0072290c2d7874313ce29343ca82fb04be207c4b48967127a4aac39393dd14820f844ff427b803a0b34185942083e700d401b810b0ace04e207fc54b0f7a1a5472140d98cf656ea00ed1dd003205e400e8a210e7203645138721142e00d401b8a150a92146c3738f3b23e2287c07c81370d1e0bdc07f401d81b2006400e8a4d06524774517854d0a6e1c0c4d480d9149a00643478a4500920f84520401da3ba07cc06c8a7d00321d0c0bc801d146e1b9c394815283e7477426580190a961d0c001841d04f6162405488ff11fa193c353869f2556478449987c5131228d417b81f284f7000c28b827b2bce57e47f7427b84f6132c00c854b00aa015c02c87030d1e28d4c8083e1146109ee001851b242e1c0c21a84cb0032152c538990104df0f8452b422b8a920616ab6858882f33984115818501b200ec01b856d00325a243af859102f108ae0c2803b006e15b400c80351f5e5a342c88f7f02f1076e0f98992830b15b42dc856d282200ec01b856d097a006401a81850b223dfc09c977b075e271c07c830f2e1a262a0c2c56d003200d401b85911efe04e4bbd80f905ee0c3c11f85490a361f4a06cc00300aa016406c417993a227d40368a7c81b31ccc9808543089d02ee01a8037027102d68e38a6b235102a691187c080df152c2a48a1480731acc01d8039295100ae3a1946a8033000c01d8035006e006403780a90b32168425e8a2d0176284c05a85bf2ef604e451f80f902120e9c229850913f223c42a9802b061624744e940bb815210cc00140b580de00640548a13016a28fc28e8602816b48bc054c0d9000602d421a80a8816b00ec05a80351b564eb403780d91506293c00c8003007200dc7f78a130db61b3c36a80bb1dfa08ac53483b5132a28fc35284af145a31bc23084c72d121d7ca5f8d4d2b3a297206cc019000619bc03780030c9210d406c40b5803202d43fb800300de02d4324805500b2113c06cc0d913ce2a2206cc06f14ee175c001841d0cfa03649d28a5d0e4e56ec2fb8931125e22d440585c128ca0cfc28b827c81b3015c02c83e10c7502ee01d80390daa62da05ac06f1506151452780190006107401d803701521fc454487210d1e284c9f7851f12be20342c484c709963f0451640a980de0064001805500b2451c227406f80321f8403d4019894a006202ed0d104fe44ba00eca3708a6288200cc0190ab6006429c801d000600d401b92eb0b4a28b42778a830b7e04e43908a3f01f2114c2358433142500769048a888033129400c401b807600dc13d4019949e477451f92091512146c01c805d21e23b3c001841d003200740548735016a28b4730845b00de2a0c00d80bb098e) (ReplayFast.packedGroup 6 0x5341cc818b1ce2073c78581571b0e033c6b180eb0b6212142568e67222a20c4b6b418b818a05340de82071c2a071c01d80cf1ac600940c54207837a0534013818b840e03aa0b4c0270b5e16b42ae820702d222fa0c4c39701a636b20a6c1891cc6053414c828d1aa611ba0c4c14d0522397c14e8e250a0a39ac13c85b30b6216bc2d683850e1606c40d68e711c720d1c45988ab10ce22dc0c582151b0e3c2c1ca8e6706c612340988e6e829b14147358e4b04f216cc2d7829d1c4a06bc0c4886912421854738885f108a1c2c731847d1cda3794027858312f2053471c80b3039e055a385c2790b6616bc14e8e25031221844568505067739ac2d885ad251d0a762828e6b1aa616c42d785ad052a0a741518e4b08de398c1c28347116622ac45688fb116e211c30a8e710e16172438e845b08da0cec7368e6706c6123473781311bca361c05b8d5c8e17141473582951c9616b42d8829d0546354c2378e63070a0d1c45988fb0c2a39c44568847009e38540da8de50e1602cc0a1470b838a491c1e28e671cd200cc70846158b5e16b43b281bd071a1852381c0c5281d081e2568e670066013c2ae8381040d070606280c31cd238e40e0837c8dff0c9473a455d8b6216bc24284ad1cce0e041b145058a0a1bfc6f245058aba392c6a981af0a0a389237fc279009e354c2d985b10b5e16b423c8e630a0a38940c4886110be22b442283470096050a2aecd531b05013e6a98de501ea03cc0768e6b1c96369c6c18de501da369c07a8e6b009e16c42d785ad01d6588c24284791cce5b9c7314505853a0a8c07243eb8b3a227c2824007800e15721ddc2cd07d60eea36fd36f01ea03b497646db8d3a574a35bc0c5000915763f4855d18e114ce07498528a632e0c2108b58893b15242108018821b07b408692c282a71ca4390815280f71b7c2988ac9151601ec55c86b70a4a2af4265873d09ee4a8c56385df093a17d429993a5157d14ce28d854708a663dc749895f04b60e8a298c6b715161c9403d8ab90a4a2af4265854b0a622aeca258ac731b22b0c6e19901156e624455f45318d6e149455e8a8b0e4a01ec55c84cb0dfe2b0c2998ac70db604542988aa11e7a2524405948724362ada36dc6ff158614cc5638525157a01ec55c854b0d6e1d8c984862512ce17e440586db157d1bfe2928abd00f62ae42a586b709961d8c34a990112ce2afc4059735158e1b6ea43940d156d14c62998ac70a4a2af403d8ab90d6e2a2c39283b52da2043c56585f526d2252440585308c1b146c3d2454189da00ea292c6b715161c9403d8ab90a4a1fa43fd87f315922b1c9178abb0a9a4fa42a08ab68a4b01ec55c8525245e2aec2a684a5159114969048525158d150656186b70e4a01ec55c873d0a6e619c024851712d22afc48685148a4b48bc55d85252a562ada292c07b15724fac35b407b8a4a2b2403d92a3158d149603d8ac70a4a57e403d8541158d1496292807b2d1a2b1a292cac30a4a2af403d8ac70d6e18344b5898d24262aea306c07b158e1adc2fe8abd1246570caf38ab68a4b01ec563879b022a116c399860c80f71b6c55e8525158619f435b87210f4661dc55d851b0f5225548f0898d00f62b2236dc6db0a522aea36dc5730d6e1494561848512fa54ac55b851d0d9f108cb8b81148d9314e495c45258a4a2af42ab8525157a14ee3fd92ea8a4b14949ec8ac88a4b1adc390873930ee2aec2a486e708a214ec55f86c912d220444868525156d14ee35b87390e4261dc55d851b0a92121434098f729ba256c4aa82f7121a478498481152f6a14ec2fa876905621182364d80d1a3d14c635b94870a622ada35bc6ff15721adc56286ff15721b2456189e5158e1c0c4aa91e10d9e1b6c55e47038d922b0c37f8ab9158a1c0c9e18abe8e071b3c55e86ff157263dca32983515751b6ea568ac90a924c2498c46c98dfe2ae435b8a8b0d921b6c56346c98d9e2af456294ad1592152436486ff15721ca46ad856d0e8a1d0408a841715411b2656286ff15721b3c55e8517240a2aec28d86c88dff1b3c55e8ac5295a2b2436d8ac715161ca4a2586dfa3ba2aea36dc9e715891b3e2ad8ac50d9b1fe429c92308d93279c56346b7b0ee2aea357c4530a9a381a355c4532519063e0b892252ac2063cbb946918e321672347c6ff2e2519be5f398cb17b5197620e95788cab1bcc28142058ada08121e6d53d079919360e88dac83ab647c1cf976c80d701ac0eb81d51009081695d94d7082e06640c895b91006024410246498ae63284682854719b518fe074830b30a505ee3a082fd300225ac491931f0cfa35b439085fd00da1c5cbde9797076e39ec0bd823706fe131231dc88326c918a6354844b1b31065ec6f819725c5189e19c80228b6f1ab42b68a470b7616dc21d803a8c4b152c9b495072611184e20e95568983155c26086038aae0eca073c0ed1d52039a1d9c3750765167e77d904b017e3bba2cec6a7306d164e2c9859f0b3a2eda2ffc3510045179e62d944c8bbf146c3908f548bb716b43409528808f075c2f540038006011a28ac0030a2917660018c5e8b9f000c72a45c5800625322dfc003255d0b1600182c4832f000c0cb45bb8006388a2dcc0031fa916a6001878a8b23000c312456b80063e2a275c00309d515960018f888463000c1184553800617122a1c003105d)))) (q (q (ReplayFast.packedGroup 6 0x160b49161090a055c8b3837f20c603d4034916f0afa135c46d88b706be0ccc74d915506ca23840c380e70009061e0d48605031245c40269697036642b20b4c48502ae459c1bf906301ea01a48b7857d09ae236c45b83650bae3a6c8aa88e111a20d6c92a8e79018a1adc21681a90c021af48b88e3323e5055e2569157090a418c034916f08ea11e48b691550af23a6c45b98a0829b11e48aa414b80d24baa073c0c3017a02dc8818f0501ce3d92098cc911bb20caa093c3fb1ec9034e1fd915680d3418c069814b0262459c9e78157024e04cc808915107fe03d47b280691b1208540a6415782660caa0a6d58721a1052e0a58131824e404473c81311eca221c8318465225d052e069906300b6459c07a813301d6049c098915104f240440a28f65108a21246f89353111a083c10a9741220643448b0829500fa44bc996917081a7053425b906300b612142559167096a455c1bf8157029603d40938133026203a4a69901122a23d949e78583080645b463b847f220601f406981f30f0e3f4a0a6d06300b612142559167096a455c1bf814c82b7160c08f916c829b047c0a641578052455423e814dacf245b20a5d12f0956459c25a915706fe00cc83180f5090a534c7d493cf220601f497b81bd22e1048e0618fa8823b3d94831912f00ca013407980c324ad0326073804d080239e41fa81fb215a06cc1fd915707fe45bc83180c3024603248aa811d0ae60ab4076859b1f9d0476a1d811d22cd048e02690630186100435e989d118258cc897411d8afa0dfc16740c981920ffc7b0853908f21692073ce79013707c40fc8bc0813304748b6405b818a02dc8b083ff1ec9013e14b85e280970cd41bd834280870f6429c9568805b482cb4c400180b6398c23c8e6b013200b402d8e630002369c0278d530b5e11f4736804b1ac637942c180bd0086534c07381451cce0e3413c884510924e8c19c8e710296217c9ab83bd2d2e389426a8e151f8a1d8cc968e4a8097016c731847d1cda02640008da7023237246f285832daa012c465404386fe010c0914099805a00046d38491092639bc1fb8e66805b016c731802d1bca39a4263809b176e161c062838900b6398c0008da708fa39b4a6984931cce102c6c3809926a621146ae4099aa265b1c04c8dc8824716c42d7849306c5026e2c380c50712026c263805b1cc611f4a698485018f15c4007409b8b0e03141c480011b4e0e2c737405b80b60cec02d85b10b5a026c7388387068d026e02d85b10b5a0d1c028838306f639a4733816900fa38e41d080011b4e026c1a0940b1c960fa4712409b8b6616bc0688d63013638941068b07030d026e2f284411bba1dfc73a405b9bca22ac41980011b4e016c73580c7018603140e0809b1c7239a47128dc90b521b5c72540c79bca22b44238001249e369a04dc0bd013304646b1405b805222ac6f2805b1b92379445788f5115a237442380011b4e013c32986450dee046c08c8e6d1ac6160c1e488930a4614849b992672d01016e41980011b4e00bc2d985b1268a035c48284930ffe39bc73380690816361a000c0011cc605342d885af0b5a03ac242805b1cde12ac25a8e6b1cce0e14b73405b80b637942be85791cd611d4736405b8002398c02d8e6b070a05342d885af0b5a03ac24280992dce399a04cc14d01d6379404c80c3018a38e47348391031502660a680eb090a0004731805b1cd60e140e7405b829a03ac0008e630b6216bc2d68485095a399c1bd96e68003055c71c80011cd2031c027847900b6048c09281271bca361c72f8f57041e4d546d4405b88f239ac0ab8e39000239a4063804f1b92016c7378131026637946c38e5f0b0e4d547a7405b9b92016c73380011cd211e4735857b0a8a0e240ab8e39018e05340278bb7013604bc6c38069013203ac41584852c35026e19c838f1cbe12f4c2a837726f9016e0008e6908f239ac2bd8389009e16c4a9f848d00850006000802d88f239aa000c39700b600040128d6301a200ea000c0011ce20e340ab8e390376379406182071cce0fdc737857d009e0fec6c3802d26dd00066f281571c7205346a9809b000238940a58e6702b6081c0dc81b31c9638540aa954f0bc6368c075415b804e056c76c8e14840f00cc061814d009e16c42d78809116e0d8c24280ea82b7009c0128e152382358a0a5c33907f20f6c0ad4001835a000204dc1571c723794061814d009e354c028837f1cce0ce41fb83f907b639bc2be815b1c4a026c0a5415bacc6056c1f88676829716cc2d7829c80b7055c71c8de50186013c2d985af00b606a41038e71078a3894000837f1cce0fdc737857d0296211442f829d830e082c1068e5f025e361a103c1a90186013c1c680011c4a070c725861511765a4a000c0c3009e16cc2d780011b0e04c40978e6f1cbe15f41058187013721940a54001806216cc2d7820d030e217c43188091056000404d41579bca05340ab80ea82d30fec6c3415782ae0a44725839702d239ac10385730b0639b473a83d9081105a6069837d00fa35e40d481c71ce238940b48e14852307340c4420782ae0e5c0c5c48501a6013c0f9807d007635e47258e710352071c7128e1502d239ac3b2838d09ba18520abc157031612146f28e691cd6161c1c480c51cd6073e6f2804f11bd062e0a680ea82af379437f8e4b1cd2) (q (ReplayFast.packedGroup 6 0xbec12f87450605061e3a1845328b225543d786430c8e50f20b4c37507663f020adc2ef0009055e3fb825127090556b67812d27ed05367008e5682971e643ba41458f324afa098c73518d502be04a80ae810b1cd4042405b80be016a029c1bf00a504ae3928a02824f1c8c485411d8ca62a02081c3b32bdd039e45a826881c31e6464740d38d1e0892067c6730825032e2758f9881931e5476240c788be2512057c53f0691027e02a8dc0813b0c3c2a1409998ea3d7a044c4f10075021e5ab8c1f0ee62b5a042c355080e610a034c45b09c60db48c9405d8e22351202dc73506aa5b742404053815e496c0aa83550c3a1d62028c6a10d3a2c42027c09503fa3c34bf5839700c1012e04a85ce8053238c26a4011915a012a002c0050ada01a2002c06920c600448b3847908ea45548b6804f0b0a4584002837b011100160089167010a418c23a916d009e16148b080d1073a00ec0d4847922aa00a4034805b000a3f3c076802f102e014c41588a700a20ef4025808880a300448b3906308ea45b4027858522c201a402d8085019204647b295132021013e008916708ea45b423c915520c601a402d8085000a3f3c07681450232211c4259011115a234402781a900a201748ab8e0522c203441ce803a80bb01440d480051f9e03b41c986512a22033c0688f65009a45846f883c1046a10ba027d063000a3f3c076806900b605144228833010a046480885d30022459c23c9155005200bc156936f00ba455a008c0690022131c027915508fa031a027c4c720c601a402d8085000a3f3c076833f070a013c88180cf010e0274897809f29be0d5c8ab9161279e124c19a88cb09b20264808409fa2e206dc0d890ad2b92434204ec085036a07d4856404fa0c6030c04381b9009e44ba043c08520c6056c0028fcf20c603b4017966d26ed013e0428e79037606cc0d69171215a434408c85c9009e0554145871d01160112042c08708ea027c9e7916700d200147e7809d1e0a032c808808520c5032e08d8086813f021c08d808708fa4554782809f0786458423a9167070a01a40028fcf20220274465409f810e3c140028fcf20c603b408d97b92021021e8318f05017a01a48b6808722ce160c090812b0195021e034847922aa027c831916d0b0a458478283c920c602f40028fcf01da0ffc0438f64813f3c148b6847922aa0f2483180bd00d200147e780ed02420514423812b268e5c047b2401180d200147e7906301da15cc008853922da027c78280d308f216548aa96bd22c1034e83180110ae616ac1ff80cb800a3f3c83180ed104e3d9204fd0630ae600147e780ed22da027c8b085ab08f25adc8aa409fa0c600442b980051f9e027cb6a80d2813f01a42ca9167000a3f3c04ec49301130fdc8ab4085817a00149c68fce80d3418c8b7808900d211e48aa84752d1611a4042916f20c600147e7809d090a126424d849522ae032c06280b7013d032e8b680051f9e03b40a28845108e20cc9a380cb02323c14b5796a700ba5c82065c84711e6211441f916d22de0004808850f09f644345b58ceb02060f1c410409da0c600147e780cb2daa0274069c1192021032e06280bd016e45847828f6501920ef41fd968522ad027e0939160813b45b40028fcf20c603b4782889307924e8a042d063002201a40028fcf01da0514422884710664d1c04e9673010a038204ec069013a12148b780051f9e12648ab809f20c603b40088145108e00bc02e936f0352194423c847522aa45b42d396af01a23c1204fc0290299017613c80051f9e11e48aa838722e24924b72805c813b00147e7906301da00440a28847268e211441980692daa591c042d011001a046c08c916d1e0a5a9c0a64069800a29fc8b3906322de00147e780ed00ce36ec9a2800d2022046c08c916d1e0a224c05e957c800b39e40348005010a0c74075809d001e11fc2368130813b02140348c70810b0014075809d000a418c03482790196021427a801101ce0a84151829922a2434489781af01e6051c422935310be027c23c84751eca45542d382ad01a5039e6238e7901cd021604e90631cf20de41cc8393073a0e848aa915722c245c40148033018a02149b780f31b0644ba065c4f10ea639e406580e7851a0392065c7530ec609e4831912f01e60c1c881872f20c601a48b78361019613348b08f651e0a01944f7409da0c601a48b780898af245b42be847522cd02160de81b1225e0a548684011818a039c8b0400580224554002916100d245bc831815722ce15f40628485070a534a002c15722ce418c07a848500d245bc2be801122aa0e1426b9357109200148ab83fb25e23d92008c00522ae12e4034916f20c6055c8b3857d0296121400883bd010a45841ee83d91e0a048404482911081022662c8329302e01f41fd811c810b03d406280888023418c0ab916701ea01a48b7857d090a00448b0838909ae4d5c424906301ea01a4381916e802300148ab833903421cd4831815722ce03d4034916f0afa0fec7b28011108a4bc2008c069029645bc831815722ce15f40748f65016e00148ab84b9090a4d4c47c9513013a153c80882090f7a04942b584de800b418c0ab916701ea01a48b7857d029612141ad837f09ae236c46e88b7268e3a6c1af9155002205a48b08085000a379c1944085a0c60ef41ee80851e09) (ReplayFast.packedGroup 6 0x30841c4895b05d10e2615b825b0a821ca443d890d04ea63acba981630bea34bc62a42e985d21502134c2b70a8219f439f8729012a3bac1f0833f04d10ba69f78d27189648bc61f426984d2315211ec3a1007508b6413909723860e243b18485028e21249ab84d4844f0ba4037822d044e587411e43899fe2209c8e1838923120494097909720463e0405b80f52df10e2617b91c3104e03a4242909701ea051c424935709ae0e241c6837f236e473c8d39543065e074441248278ada3df2412c2d3065d208ea32988f198d15a62b48563001d0d9690b8364836f485c0db405da42e0172028d21700a1021e90b8086862b485c18a44b1a42e12c2404d21718e5201e90b8c36900b485cc874803a42e3af2388d2170e21200690b8fc88ffb485cb0b47f3a42e364a38ad2170e291fc690b8d968fdf485c67b414da42e05323f5d2172ac51f9e90b87ea8fc7485c7fb47e1a42e3a9a3eed2172a8901c690b8070839f485c0e7465ba42e196a3ebd2171a591f4e90b92528fa3485c98947cfa42e246a3e5d2172f351f0e90b969a8f5f485c9dc4791a42e1e423d2d21727811e8e90b935e8f43485c53c479da42e29ea3cdd21713611e3e90b89b28f17485c3fe4789a42e344a3c2d217150d1dfe90b8a6c8eeb485c69e4773a42e2a123add217139d1d6690b8a0a8eaf485c5d9474da42e2f8a3a4d21717a91cde90b8af28e67485c5884731a42e2a7238cd21715cd1c3690b8a248e17485c51146ffa42e34e236ed217194d1b6e90b8cdc8da3485c63246cba42e348235bd21719d51a3e90b8a488cef485c617466fa42e2d1232fd21713e5185690b89f08c0b485c6834603a42e30f22f4d2171969178e90b8cfc8ba7485c5cc45cfa42e2fba2e4d2171701169e90b8d1a8b4b485c694459ba42e303a2ccd2171891165690b8cc08b0f485c6a24585a42e302a2c1d217163515ee90b8d508ae3485c645456ba42e2bfa2aed217163d153e90b8cd28a87485c6704541a42e31a229dd2171a91148e90b8cd88a43485c603450fa42e34d2282d217162d137e90b8caa89bb485c6a744d9a42e3182267d2171a15133690b8d028973485c6a044b7a42e29ba25ad217174112b690b8b668957485c5ba44a3a42e2e4a24dd2171945125690b8ad6891b485c63f446fa42e2f12234d21716ad119690b8c1e88bf485c64e444da42e2822225d21719e9111e90b8b08885f485c64a442da42e2e2a215d2171995104e90b8c528813159c204440fa65e3092204c32102160b3409d920101d5100e08784e687f336dc94543f189da01821f5c5a506fa169a1d1c73d09960e8a1f4c10302290f962d68d7087bb235446b92ab12d224cc3278d64806700cc01784a287b717d4bed40578d5200ec311805684c714bc4a5826309cd06c63a081b087b316bc6a543c982165b421e3c0e912ad0f162d786a3232108fe33f823e87871e548f0947f10350e563af8e2e87171cec1c543938d3e3824360438b8bfa1b6a1c2c33f083a56c4adb86c6815717d42fe838480ff041c055807e870b1b74292412b921a21ecc75978102550c46486876b099e1da43ca85730a9a114c73e8e590b32378215ece772b4e565caf582bd18d906fe27781bf1fc20c421c1c91d24da583a1bdc30926510dde2318022831f077c0c743758e6a008c0228351090658542a0418f84c6063a1b2d90f1a9d0d8e31b875529790d8612e8725127909a6303826886bf041cbcf43018d42573a00dc67d003508960f881f903ea1b641cf8ead2c4e4934112405980b20c021abc0f72e05070e0e182d2869301b415143478dee1be41f24343a7fa151c473434186524a2cade8a2b0d2a1d1467d85451966105c5f0433b815a159219ad0a9217a1d94860422d8cce62b20f4c6bb085608b425684b903d202ea199c4e308b662f2167c07b292e2c02151c2a306662fe2151c307179a0b3c5fa84a517f60a8c5f385590a750c1e1998bf9060e12941518bfa86670b3cc6c8bf4860f2f9c2ad8be7060e48bc5ed430797ce0b3c5fa87fb18e20c1c2778bf6860f2f9c1678bf519d22fec2a687fb060e2fe49f5844717790c1e16787ef17e90b3e16784a517f50b3e90b921917562ca45fc971112aa47841518be7059e2f6cc318bcd0ab20c1c5fb831d89d20832183cbf924322eac70c82a317ce2ca4b88895523c20b3c5ed9863179a15646b68aab061e257498f81991b662fca167c529059d0c0e17b91ee859f2f3434a922f17cd0a8e1518bab060a0a8c8f78baa85470b3c5de82a30e522ca2167d21b17b6152428d853f31aa025455582ad824203e41f542a3a7de25548f092d70ae647745ed866f289615242288bcd261215b40818bf2853b155c3018bb685331b2c3688676852f511400741c18382152ca9242918c0e5342146c3110dc906b60dd81ad21e90a2e2b68de684d356cca1c423f874e146421097e3092d08d64ad896928b506fe3fa81bf0f1d08969a785e9279508561319840841f0774101865f081d08363fc8c70840f046c00741fb96ee2f9415b8d08839f4ffc9258d25195500d601a9067162a41aa0e0caf50a8e2ba20dfc7f5037e4de20dec1bd09de145c3fa85ab037f11342258038837b1fd4a018635047e1fd4140405780ae62720dbc7fd000906c62fb8a5e8353256c486895f0a8e1cf42658f3d0745062e2b681688313))) (q (ReplayFast.packedGroup 6 0x1c5d180491836055c60e8739060e1f044b4890d06161c8402c84cb0ed60ac4128832680b301640de4307837a1294610854505be27ec2a5805885bf001c5d1830b242206f213ec0071746129461086a70d463aac03d41bd894a30842328c1304fa3074390804918360b7c0de89fa85bf304c0038ba3094a308418382df0a92254460a43079826012460d84650a36110a16fc465094a3084609827d183a1ce43908235121a21ec8f894690a02115c22c86fb068e0b7c59a84a51842119439087390092306c3c989d513ae0bdc1838c172eae1a04a32807b12aa1a9c0358924860f094439a832705621da4439827485bf012460d8465182609f460e84a5184253743408c17000e2e8c39a87390e4208d4486845b0ebe0b7c18385f50c3218ac3168dc7022a131c93a8dd9007619cc1d0c09115810c1e39a87390e4247c407c98431b220d4423e979f00450b7e39a82510d1a0c9c15886ad0ed217d46c8805b0dc21104288427d8092306c0038157174501260038ba30092098c609827d053b05a44fd42638216098a13ec4a51842119459a87290092001c5d1944b18b630520b4c56d078d012623284a51842307439c872102d2304c2b78c150d3e19f40038ba312a227eca2f854d30c6145c4b589691246243459a8049182e156cbec85f504930e8421f824f038b024427e416988ca307439084a5184261dc4fd850b00b348bc60a400788ca12946108745000e305c39381690a2a1294610846502d21a7c0038c170d021c9c2d6874504f21e4c02c81150bee09242428529182607149ac827d0b8224248f0881b09f24b9213ec465094a30843a28007182e05a434f8059022a17dca50807b049212140e2851709c21a0419f9685288a5424397848b18390716a3285fb12ba5a14a3b405982d21af400382490aae535c95d829d073e0714a238539087e0162124c9fb09aa1294610846502d2001c60b87450f26114cc3189691abe2cd20b4c16923ba304a0b4c16913f6129461084651836001c60b8727037b512ca2f8c150a2e63f20b4c1bd183a306c0038c17094a3084232856d30ee304c1248c15087a1fec16f85f502d1092639387450a361b9c770845107d105a60de8c1d1836001c60b84a5184211940b494d7022a3b8428b842331ce30520b4c56d094a308460d816904921b6413e807b182a528408083b3022905a62b682792ade0c1c03d94a1022a18840b4864d06610c1e18780b10332277a0decc1b04f2129461081bd258a01ec12887f7061e02c4533861f096506f60038c1708ca259c40594650a2e06f460a98f73026304a003c307183a001c60d86ad0b470944426400788ca2cd43948307183a12946108745000e145660a856f0a2a304a2b7c5490a36356a28ac5150a4b61dc4fd4515982a12946108465166a1ca4285c7b71ab1001e2328fd9000e27ec22984d5a45e304a245c6bb094a308423287450f260bdc2ad81d28847145c2328721094a3084312851b13f6481460943e7861e068a183c4a518421194390874504f21e4c59a82b70846305426a8c1b0d3e0f9c9448fa71cf625a470e888313f6384c917848b0922304c73e83070ab63b4a1f3c4a518420bfc1f344d58846110ec5a8c1488472cd42218c1b084625a448698eb1e7a387426589fa88872cd42528c21084625a4441890d1e7a132c4fd980d022a10441f34423894a308496283e7b1aa01ea1e9c5593151001e1e9800718410f4e277872f0d7a1fe41e989fb08b64edc3a88fd906d264221e9c743245e304cc31896918b62e8c27787f90f2614e459a85ab18e21ca46af94f907ee305c2f381148743144c7dd83550075028e3fd87e918c61364051922f1871028e2c987f90ff61a1428e83a701460d3c39085371a4e30ac4ae84e12e2e155c463811512a2168c5d7841d1dc20f2c627833f0e6a5112051c3a70a3a164c3fc86850ae61a7c279856f0a8a0e841e987390e42349c4ae895b118e248c4868fcb08460454bec85f50c0e254461380750336028a1d0c4f30a8a0e9c28e856f0d3e164c3fc86850fd20f9c39c87211a4e25744ad8923121a5f6470e83a087cf13cc2a283a70a3a15bc6168bb109c2168c21c83e705ee34c40c6c0b126421054037818d03d10f9e28e815328cd0f4e4a88c2c85d30f9c3fc87fb0fd2319c2a08c6304d22d1c4018c210f2648bc1748c3f12b6255428e83a725ae110c39e84531aea039c07c8c550e6a164c3fc87fb02421a4c0c783d288871fa42a0922f187e14744fb85730d9e30c21e9c69306eb022c048837481470e9c28e85131f76016c19f83512e520f4c20e808100760184051802287cf164c188c0950096110c1f34307b0c625a448684530e421ce43ca859306222c845d180e70a2a0c1a188d86312ce4aac4b4896b0a9a114c18887390f2a164c26a80e71cfa305c329920f0a1513564918b35167a058430383230cba2942188d86312d2243439087390b260c4428a8b3486231cd439c84530a9a618c4b488d70066243439087f9056e63ac2fa8611274a275418886932ce10e861d0851d174a27ecbc48b370a4a3a446e785f51c9d0e863908537174a156ca3382f705fe086c03d426998ce318c1348bb4871b02044b0438989de1cbc2ac94451bce3b8c31881a081a303441ce803884d32d1c2a0872904d2145cc47838912b509a62a0872904d2) (q (ReplayFast.packedGroup 6 0x4c04d826b025203cc0fc81f1026a4c1400a87091d763b541fd968927420fc4638401597ba2f048cf91bb1fca406c24c80d701c6358441d801510b6059204dce1f016e031405e809a816f3e8c09490011c3e03cc0a183df1e0221144238279213e20cc9a3821f268a597c09a8ef7217e07e424c8deb2165004e0148067005e03cc127824b06460014072827900263d3409680b70232050c082840c802700fc079802704d606d41608889111622444198855007605941bc8013102a02dc75a8f3281cb0c8c01f802900ce00bc0798005063e039476d819f004e09ac2028099016e4bdc1bc8060833f03cc7d1909f1e9a09fc41440e5848200a4017824b00ce0c8c002819f034a053c0728845108e21249a9934710aa4d5c0b28f4d016e103411281190259059613581b502c908960148067005e03cc127824b06460014189831f0232047c01d80691c7a089414d82b305720d1214dc3cf1e9a4004ba090b6844b00141cf837d072e3e840078573079e0cd485e93732161039603380f304a2093c12583130646050c0a390c7207a15cc04a811f089e0df4034800e8053019c19180050496093c017831301ca09e4092812f02660a6c135802704a20a8476d803f01e603ac01d848508b6138c1bc8c71317a4bdc05b90c7207a3e0c6d08f7b03f208941cb857d0ba23e14014929b2c850a6e079829a854304cc097812501e65a440a7829b01e6001413581b502ca215498288470286051c05b90c7207a15cc7c1811f06fa209c9d040e580ce00bc0798323000a0394b48814f054209ac0da847b02c90a8607982a081cb019c1918edb005e03cc127824b000a00ec1bc80e505430494097829ba00257547a640e581e6009c13582c1111621540b28cb9001259dc05b812f1ea100be0338323000a383c818826b036a00bc178827905360a7c150903f01ca32e4848885501ee10a2178c06706460014135824f0482092c092812f02663ffc7a482f1207e32e4429885d01d64d4c472803b090a37fc22d84e32e820de4c5e909121125ba41ab909c85e306940758333007500be0338323206206d4002826b004e0944127824104960c4c18f82f704663e7401780ef083209e484c827f043e62e40a7892b02ca215442b888b11460b2417a82f100da2e6c54f8b590d4219f401d927d06f2203c40989370601106603383231f3a03bc81881b5000a09ac1608889111620cc42a816500263ad2206cf4d14ca3bda202c2c11112222c419885502ca32e40098eb51f59026e77b809b216d0f7e7d185c7200104b68188fa31e9a52d48004067863e0c8c0968f0302320c2c191831f20b240340338fbf025e3d7c05b83df2a2620ac07588a92c46121489c8e9b08f244da1efc31f064640340338fbf025e3d7c82c967b2285019e18f8323201a41640768067026a57547af406786460c7c82c80ed01ba40340968f031cba452c09c806707be21144199345093244e420684051b690f7e18f8323025a3c0c82c81470e0615e489e914907be09448044067a29641640769143120a15f42488066825b0c7c1919059017a04b420c8146825b0c8c18f9059025a452c2bc857d229211d48a1412d826a04b40998f5f201a41f4aea4419908e4d1cb2f8083201a01940948f5e841b156c106440b8b7e42121b5c6bd0f150b1635295d680eb01d41b8836b058a491a0cac19503362b2c01d8055073e1062132c3050e0107b608483052fba12f496186750e3607b4b1e8137081611f419e41ed82120c14bee870f04ca12f496181ed01d602ec23884628dcf11a425585190b911b6e90c874904aa19dc03686d9894a150a367cd8b160106beade94f3069d036e3af93e6804b386c0129414806343cc018914b213643cc79280f3035e009601280da8cbb1ab421d87050201194e7be837d120518de2cc85a505f6173a30fc5c927422df45c18b6b09e62d32275c4eb05a518361a7948706c90c462bd87fb069e19f4211921918ce0d14b8882ef12ba635458e81d70d420c44917800119524644684437584820774349989b040605c429c83748bf3144419745e7882a4de22e0c52f001d080639784830e3a047c1008dda8b571f94a444593b1de25ac3dc43eb8a8a0faa1bbc87706ed158e2ac813a8a531f5c28e851f16d510c62188d108a2b06a4a7a450b8d662e5a0c3c54d030d0f761ee952289f31c8c2fc862489ab0bdc259c2b10655007639d801c891726f49f7446585ba259c17786f5261e47f221ec5490a9617a20f5d27703da07ac25344238b261e2a1f4c329245e30ea12ac4a519be108c90c8c2d0db60d1478c932f17a610f41a7867d2e22359c4ae895b15ca243c491887b07d20fbca48878b13f6164c5a48cd1069e108c664863704aa56a406c83c122d510f690c8c2d094a337c36d8345265e2f4c78c8423087a33243408d6730122b9221ed219185a129466f86db084610f44fd86851ace567c572844392b621ec5a4443d894a337c90c8c2d087a0bf4a488ae4887b486461684a519be1b6c12e84232e6e1d04c408cd08847486461685510db50fa690c8c2d0db6056c1a243b383ae0bf43539314860f4aac405860c85bf01bc197427d8a3e146c5dc41bd8bfa19f4c37891103064c7c74e894f0b02371a02cc5f725424a5452c4049830a139a003c1bd000e27ec2b182de800f09f42528c2108ca) (ReplayFast.packedGroup 6 0x637c57740b7861660e2032cbd107de2b8a018c33100120caa016caef24763412014c02905ee486426c806523ba13340168313061e0c2c26e85050a420d94353834f2c7225ac272872f016e143c99e849b0a7e511405b921900520c4c1858365069e1cbc01684e50ea2137426c852100ca0c3c28282ab01f2002401886cb0242589cabc8e3b0266095a05bd21900520c4c1858365069e1cbc01684e509ba148403282f7061e1414353963912d6136415580f900621b2c8ee84cd0d1223bc0eb80091822126cc6586f7232219e479a8631006e11f401d80978122048201bc72f09ca116c3a894451bb6047c7dc4029805200dc1a79219005a5ab41b24029812e00b4b56802d006e486401886cb09ba1e2c3f387e10496093c014803b2bb60e441304097806e0d3c90c8031005a51c41b2878b06f500de016921d09ba486401b87dd31be1f8201bc02d09ca00b403280370ada453a01bd21d09ba00c436591dd099a1a24477921909b2019401b85170a7e28ac24d896b12d2141cc65887b05b21bb48ee84cd0a7e126c1d3921d09ba486426c811f0ba6025c79a850f30f61414120820e812f118403082b12f2207f201bc02d00621b2c2b685748063025c3f484dd0ff20d3c01b8031100900de04b87e909ba01943fc80b7035e25a4441834f005a4b84182810930a6174c01b8520816f025c3f484dd25c24bbc29082ff0a09025e0168557016d01968ee80970f9e019204bc545012d02de975802c812f00b418e834f2ff213740188521100a518c25c82450a0a174c962935b082100c64a8802c805f156c09d402d816e1b2c29184a509ba1d0cc6a8505005e148401892e109b21f843dc8967112e00b407c896f0ba500b629180b70d9600bc290830b094a13743a1803131aa1414016817725c213644b28097253102de29184a509ba1d0c016817731aa141401785210ae6152c05b84cd02221364934823306161f9a05bc57331aa141425284dd0d4e148c3a1802d02ee00bc2908453016e131c4048753059a1cbc3c685f507c635944b5896912ce4c7c95585dd27fa12e424d86390a1e07ac2e9928d09b102de2918453094a1374c6a85050d4e1d0c01785210ba602dc1a78c890e4a2c144b4896706b62434955876727fa17d424d81eb274a1364946850e816f129426e85230a961d0c016817731aa14140178521059a02dc26c9269017b08cc9ce40838e4a114c3cb873d1276038446a85f528ae548a016c0650a4600b42a580310d9500b601685d70a461d0c3de879531aa141401785210ba6020c05b84d90fc21ee412e896b12d21c7c98f80f90d261cd4185809b00be0d5479a97730a260d3c3ed85f50e4a250c31297a909121b2c2ad9182816f00bc97085208107174cc6a8505005e1484291850f01064b8426c40838e861ee412e896b12d21c7c94680f908a613348ec96d1320e126a016c5230e861ef4c6a8505005e148425c85d325c213643dc825d12d21c7c07c80830e0e026c016850f251a114c35c84cc805b1874bd5802d2c51026e1858099059a14440308091065a108c09040998616118202dc61d00b5020e291874331aa1414017852109721d7418592e109b2174c12e871f01f21ee44b488d712ce1f843ca877f096e0abc9c380dd069e1c9422a86b9099a114c97680fd01f624ec26585b3029237a2033d1e107de03fa032c4a509b900be90c8523094a137426c82fb005e126c03286cb25024774266406584f212941b2834f007f13bc10640318a9a48bc266402f894a137429180310d961d2c26c8527099a153401787b92f121412018c4a509ba148c3a5854b09b20bec3e2802f92ce00bc1f0850e805f13643cc874b243613342298ec30ba500a62718060804b1ce43a18254802b12d43f8866e8027032408a400d85de1692004c30b001a04cc004801303ea049418f832301d601841bc8031038e093c065812f024214e427180150652396c1728f490afa3dea00ac00d02660c14092800903ea03ac0308313064600140e3831f049e032c271812108da62f423e853906b20944097803f061e019c17b82330b6a00543e891ed31c648d41bb88b125120a8ca0a8e1b12ce569c07982a7101618345f5401586f20aec15c82b7004a3dcc1cf81008027088414f95b8801b005400481f504820c8c0338fe9063e004c247800d1de60b947a4400d83ea493c422800d1dba5c8c13c827f2b723be2006c847268e21144198083001a019475a82792b720262009c015001207d412081c700ce0c8c0948013005202f46fc8ee7061604d4adc8ef90dae20cc422837d1cb6051a014c323001207d400980c103de07dc7078bc12111004e0948015001207d4120806706460c7c01480131de63ffc06b965f266e3ad2014c0291dce3c042e3991b1df100a69278847268e211441980832cc2003475a830b04fe56e48014015801207d419180671fd23e7477280bd0286211c9a380832cc201947c681291e65004e13c92592131002618282510496019c1918005063e00bc07980290026026c013826b036a00541858143108e212442a888d02ca05b465c82c9029e00242de87633172205c1bc860b0c8243d200ac0130052019c01780f304960c8c05e80151bf20fec7728f1702523b9c06b81351e4a1264071883d06fa239478f8e5b0471005601780c500ce0c8c00283130052))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab401441e78d5200a20e8c68d0051071e3438028837f18d401441b18c6600a20d7c6bd089d06962208028834310ec014419f886a00a20c8c7fb0051063e3718028831b1b84014417f8dca00a20b7c02306e2129a0b6c7250e421cc20b2c51b145505763578718829f19ec0d841498de20d1a099c7f5037d04be2b98c5c825b1a4c0c741298cfe1272032c7f900c902363cc808c824b487c217411d8a521b9a089c67f0601041612895dc81cb1c8418a40cf934a1a3a065c559063903260e8823c81471c8c3f640738a3a1dba033c1990321019627485c4808719fc3e340298052010c016c55b060a0424bee813d0e0e1c3c96180ad00e613840674029808600b401498a30a724b7c05140298052010c0168559063a0d3c390895101960324604806700ca2e6ca5d80e1856e6222064c043005a00a42ac831d069e1c844a880cb01ca13845db806d01922cb421c825d30ba5cdc55782f7031900b601480e1069e1c8402180cb005a04146318c2b10da0446a958006820b010c01480e1069e1c84065810519b61cf4a95802d019629d453980430a7215cc0148ca51736147434284530f26097417787b112b6115449e85b31bfa61c408e4105805200b4082811113f614745b1932331aa2b8a088c0cb01c200a41a781050e4200b42a6886d0f762d4c12e84650d5e2b4c1f78c98820b54ac02140e1807e010a065d7f90085024e01c803080cf315c0144065805a00a49cf8ff300cd010e021951d00c9010e032802900860d3c3c580cb01ca024c5cd921902b6318a049c0290e42116c01680e1020a349c088851b0a9263dca7a91f105de03e490a80928223590c2ec8c86820b25548f081052c862fac08492c501fe2bec18b81e702ba4a1a082c02d0a920412070c02d16fa1524070895523c2041698487bf01ff15b408140e1805a00a4c7b948701c1032e02180650196041407f8b9a820b00a4032804301964b8407f8c6305de06da07fc02d00520d3c390851b0e7215248f880f381f218fa065d2e10052032c6918b7d188a35b4c6f8afa81cb0d3c39c94a3181102862b6875f14c1010e03284e50e5e00a402194450a2e02840728b9b0e521ea44ae931f0236139422d828b31da05a41ad87bf181210dc0bf8b1881cb1394397944508b600b401480f316fa152429f98ed01ca2d4a079c4e50e5e511428b80a1005a00a422d87290f5225548f080ff265e03cc0b48bea81ff00a4394851701fe486462240ff80521ea44aa91e1005a03ce2a480fe8143145c01680290c86191c34286810196038403380a105de486429f800681431524079404380ca00b401480430222028432186470d0a1a0406580e100ce146c2a4809305de03cea4a830712aa259c96b86550f810286272872f185217d4088833f005a00a40508d2318c62e6c28d959f05de17ec4ae8067118e5ca420e856d1ead028627281110ea2116c014810501f2540c0838339004602845be8c4501e64cbc187821517d5028601680290a36152496c86a301410416272872f185217d4088833f08b600b4014810516fa2d0428d85fb01c205a40bf8d550fbd041601680290e52044c28d85490209044e0148c451ada05fc57d404380ca010c088c113242904163d4895523c203fe98480a1b1da1efa021c06500860a2a049cc4f07c2001a021c06505a23b8c02185f1064a02840d080931b7103ce0148afb16fa011c62240a180ca010c2f8832506420b4477184e50e5e1d440e283f707f604f408395810175010e1c782cd0142139439787810ada0da44ab83e10b960374079851701fe0404ab3804303f903fe01480cb15f62fac5be8d01188903ce01680291efa457c11640a189ca116c16682d101420f9c192824707fa17c2050c30f05a20b343a880a12a063b0425d839b044d028635a830f06da3b8c03780a106e50396ae587be80cb129403240e38a360bbc28a4067994a0f8469b406580ce00b427b86490052146c0328cdb01c632941f0853f1a6e63dc4aa92d7320658ea071c02d00524fa43948b9a80cb019c01684f70c9200a428d80e328be03944f488110f824c2435387bf15c60194977922118550396016802900ce146c071945f09ee19244fd83e11046255496b9905253d038e033802d09ee192401487290e4e0384374802d00521ca440887df26121f043df86a715320fbc977938a80cf00b427b8029197a114c0338c870a3a1294691854d27b623bc4af93ed0e52187a033c4a5197a1764691874300520f8468785ad005a114c0658c4510422df2016d1dd00ce1294016827924321e0a060c10b245e14bc98296d10ad204841af86610cea0ee4278809100c207fc011816f011100b68ee8029005a486461c82ef16e100b60169219187100b601694ad1a0a030401f8ce6805b0b5403382792a920be401640c180ce097c0608cb10e9660f407140c1a4325474c3b8c3930ee34140338029265e2dc2033c06730ee019c5ef80e501824b8461c40c19a0a00a45b882ef12a2339c071895507660302072c06730422f7a033d1dd17be4b84252802916e230e41778cb100ce0d3c39e8d051ade6354577406796e232c40148c5b0b56339c682874305da30e41778d6f01c62bbc033895481c700a49cf932519e20f8463e40e196a60f845c340cb80521a0415483e11a1d028e0518006819300a4a118b2c8183) (q (ReplayFast.packedGroup 6 0x61dc3de82570b810a5e14b826309190a5e397825724be0bb414b89fa85db497c166875308b60c2c07495db1aae05dc2f284bf08bd0a5e17685710d2a25a42298743059a11a4003928d085e0c2c317846084af131c27884e504ae09b6166809884af15c44fd869512d21a7c12b845f04da0304246426d88d211bc12d85710d2a25a444187430a961abc90c808788d2096c00382fb31aa1254043818304da4d9212bc46f13f611a43ca80c1091a114c5828f0706b65134217423d98a2117a10cc41713f5081e95d845e83f315f474341f7914a33b20c6c251031907266188bd705f22ba20e1c32d08120c9a0d6d42b2c1d044642c871081df007423440519a6204442bd87fd00ba1e842c280510b061b443ce87a32c1652840c1970d03ae097c4b589690c020fb407d95df10d6220c10c828726ca0d1411b80ef04da1abca044111835a19f46988153068a06f47139467265e30ec47b851d02220ca20decb1d2e8e319a0d6c67d181a2ec45588d6d068904e60a987ac823307e40fb803a81e3001c12e945081cb06dc12840d99c5a00ea068c1530f51007600e80b5816a487400480ae816b54ac397853f009613c41a98296803b0f8400e952b24362db405a80cd894a0daa05ac34507c20074a488a95016a23342fa952b16f219c4216853f012a0ef428d907307f60ffca6b80312fb63f0c7be40b58d420f8400e80cd171a10b433e834501ca14fca9580b516f20a8c1868671083a1b04498892f121a202c9b487a916be146c2b08b6c819b0f8400e842d0cfa176459e834501ca1ce4a48952b152a2de417e88f7072630645b6401d87c20d14072853f0bb216b4303867b019a03440b185c31212243c8f0894f292254ac1b580d9168e2a7c00e81450aaa0e94bdd40d9935a135433640d1868a0f84072853f012a1a640668613068a181c33d81630b8622d4498925b0aaa0364363869b0d4208cc1b197f32f422a5a066c607012a07f4bf58f0d04660e1205ad52b29220d1439f83e10a7e2a545bc81bd170a1ac43aa804f24b60ff200ec6a104ad0036187830b060a113c252800906420ac417b8005001a10e421f843318e248bc01c84c72dca0b4c0e198a3003a001c03d82690d4202d47d380c38e421c9433740b584aa1b4461d815310d900760e484a5056210747168d2f08ee3e7c05a80c30f96200400e8550818719fc00e834504aa0bbc06187f2803b039400e40b58bde0fec08c8138803b16d43b5894f128e4c7c49191e1003a0fe405a8b128187075c350867f0a1a02d4944896b0186054c1778fa70689030e3fe83c500b902d63e88d2f016a0bbc02e87ef120e15ea05ac34512222e52006c32105ee113c182830b061e00240068fd3317e06bc16981c9005714fc027400d809a129429e9411005600344ab93a1001e10348e3909b1fea03c40618143108e4d1c08d811f204a36f472d402b8a7a0b44b7287770efa0e7418980d112ae11e40058d3f03fa56ac20d400da82214f44ab84a5001a081c09c400d801e1cbc28b8763000a013415883fb08020fd40668379047a0bd42438df3023e00aca0f8f3503fa058c05a86a1035a19940068c4a835b25a44b3887b101609d46c0872b0f1102d656e8b01294e02d2015c1ad088a396c23882ef08c6157438c873710e200aa238c115025e4742231c25d05de11c48e88463087a1f42238c53b08be178c940854e88c75d240c190df2346136c870444f864206840f581a5061600e4c968372888b3e747fa857d1fd50f9e23e855280af07441f380568883375c546443b8a96582c4b4888312d64c7c3a294a1030610dc35f828709264f92140c7f9050110d6128832688530904193442381160baa20cc0450bfe120a160c1772482254c2fa82c0833f067c219836a88231a143ea409b8d7a026a014c65d005109961328028881b1af430f425184a200a2134c6bd04d108a6114802887430e8401444078afe00a202bc057005110169c18028820b041401443638d7a0d8a099c13300510a6614c802887fb1af4a5e428d851a00a20dbc6bd036d0fcec5a802887db1af42e6415782ae00a2042c08500510f9e314802883ab075401443e38b6e00a2096c6bd0259000e001802887bf0fcc014425384a600a21e7ccad00510ece331802887531de401440c7818e00a2118c23100510e7e49c8028813b0274014439b8b4600a21c7c40700510df61d4802886f31af475840d38d7a034a1b9d91f005108ee11d802885e70bcc014436d87da00a21b4d1f7005105660ac802886cb5b240144359958200a21abcda500510d3e3da8028868f14d40144339888a00a219ac6bd0fcd0cceab78028866358bc0144325ac0a00a2191d76b00510c7ea368028862f1a2c01443138d7a50ea180c6bd1b950bd635e8c4c85e33a7c01442e5a3ea00a216cd26100510b26bfe802885835c2401442bb8d7a21f215cd8f900510ace9e18028855f2cfc01442a9aeae00a2153d80d00510a86c738028853f1e9c014429bb16e00a2126c24d0051090e121802884ff613c0144261b01200a212bd7f10051091ebb68028848b3cac014417982f200a211ec6bd2b2108e69dd8028845b4cd40144227928200a2112d3ab005108867638028843f186401442158c5a00a2106c62b005107e6311802883ef188401441f58fee00a20f8c6d5005107be369802883d7) (ReplayFast.packedGroup 6 0x19454682ef009202cc4b39309118a2b42059cacf060e61dc5664049810e0124008800702a60bf44fd874301720ac4063854b01e22a3456a82ef1172294c4a391e1016503c602487bd00ca03c41b5837a81e3021c4fd8049000e054c06380b9056202cc4b4887b121a22e41a282ef04ba09ca063c743010e0124032801105ee001c0a982fd169a2b3c177825d018e294c1288231013a61ac63c86af1909031e2a6984d18f102e63de801105ee0124195836b086902ce4fd854b010e0124032801105ee001c0a9944b05fa4c2405991dd159902ce1288231034231ea045c33b027d0126032800700220bf4043804901160a72024c2cd0091022e3a1806504c6021c04587d70e52055c34f867d14a635a42a68c7881170194043818718f246340ab4049800e0bbc220401180ca004405c829c8023021c0038065018e119413c80f1169a0d145a894f312d625a4487931f1246243402484d3021e02cc0458b4f0d025974c8c941d058650e4008888a816719f45d6408b800e019404380c708ca0d14a7980f116a22d340a9896b263e248c4b4890d0092043c059851306a2049413d85bf01150496043800700ca031c23280f116a202e44fd834529e61cd41288b4d02a625ac98f892312d22434024810f0166144c1aa83950ce60e8428440b389a21ce44cd899d00ca09e404385f50ed229448f28215041a00ec05984c4821f021c0038065018e11941a28b4d0092131c05c89fb08b603c45a894f312ce202c3af841d0b023b24a828b4f04a2043c2fa80e924e9043e39a845b0a26043c11d83510cce108a024c0b913f6116c043800700ca031c23280f116a20d14a79896d101a25a4486873902a62d340938767169e17d42fe87352b02144c1a88049083a043c333866b05d6022e04583588093021caa385891696145c024410f84a20912078c0b913f615b403280b90431031e03280b913f6001c2a280c701e2105c64240f1810e4af44b382dd1699031e2a280b913f6001c0438549018e03c495e896705ba61dc5a540f1b0ee31ea063c41700c902e605c85450a9a152ca088c78817302e40328087018e1f3406fcf3504d9031e043800700ca119405c8b4d2896098c5a540b980ca021c00384650e861f145a68969121a25ac98f834502a64da4a2585f516960ed435c810f159659745a88b4f0bfa031c39a95810309024e12881eb064608e40ea837300720d92032c007010e0194997809323ba2d2a05bd22f1695024e003808700ca4cbc0368345012615142a6854913f62d342748539176e10fc1c44093800e0194043932f00da0d1401f8065000e48844b3880b010e03c427b932f169a14a418398f7024a021c9978693169a01b41a2899b133a6354546809313f602dc2858b50816f48844b4888312d64c7c03682fb0e8a52840c18437050e259493482830702037c05c81b90876185a049c56d0ea2116c1028c0516a101960788007010e2c8c177872900ca2eec049827d17725254991945f0a92255455189fb23c206649848bbe812701945dd80930a961492049c08702160bbc232860905ee612c551406580ca48bc5dc40658f7a0194a2798d515450196043872905de1194b9b854d0e721d044fd8bc300ca2efa043c0870126637c05b8967112e4b84003849505fa11a44b780f90c7e024e05b8969121a11a409981570dba1c9439c80930ae209444fd84cb040f1dac158939c816f02dc09981570dba1ce412892e1000e1f142ce930905ee125422f81a1b0d6027205bc0930ae2152c05b89fa826711a404982970dba1c9439c87bd06d615c406589fb016e4b944b4890d06160cac15892d12f6e17d4a6b845e816f024c2b88549016e1232065c73909961a544b4890d04021daa049c13308d2088436e87250342001c12e809308de081c18d81dd019627ec917848d08a615343a187950d3e619c1e18e0712d224b422f83610c8a4c2a110c09308de07bc103c495019627ec3a1922f091a15340d080070f72259c44b896905fa024c23785730eb211343ca830b26561b74234845304ba1c941b0896f08aa62120f7c55b0775068604992e108dd032e049846f25c2001c0d0849505fa11a4099809308de03a4065830b0dba158cc2f80f912ce225c4b741a18126637c2374133812611bc128819106160cb2049c279010f11bc0d080870ae2024c09987f90d3e081cb1c8969110607bc5bf8494840f024c04385710a8a48bc18e848d0a9a27ea0f7c46f010e15c404987f903de00c416896e50bcd0806158803083df11a43fc81a10e8a00c41588a3b02ee060c11e40938f7a024a043c7bd010e024e90c8800810f15cc099809304ae486404341b18f0e0c843c6408788de0684234848d0e5e1d14945896712d2220c4b5931f04b6152434f8573010e06c406e8287050a05dc1588c291bae17d424a93a7040d021e234846f0e8a1ef43ca89fb001e114c28b8ec3283610bc04398d50a16117a0d8c45b0ada5e3a099c1330ae206c423441338a7204ca0d8c57301261234132846f0e5e07d41108251036227ec3a885f109ca0acc22d9429040106c60d0872f0d1223642a4825b03ea1d143ca845305e2117c2d7881f12d2220c043893c83430c0c17d800681270bb40fa82510f3e024c1d9836906ad024e0fa8251034206c40f7822d012506860fa81a5034200e42f6987c85db))) (q (ReplayFast.packedGroup 6 0x48643f5418587c2001a085c5950a8a50443e940038216159c001415b8d0a1a0400383e10545054615b873f030628ea0a0c6850281051e28f852c8283147c65f413d8f26176a09dc0b5000d04e61778b6e824f627c03d412386064df2086c71902a21cda084c789245e112a083c603112a19da081caed1ace045207dd21900f503de0f181df0cea1cd42df835105b258a4254853b0bea0d6c39d82c4818b094406280f181da06940e240ed810a1442063c30903ba090c1d08085247d0316128939c81730ae400340838a8615ec39e8083098e150400387750b5a1c8c8ee84cf0a8e4ff4229884311d6097c46b890d0b36127c9b4812701e1020e06385410a8601d404f8007099e4ff496b88fd11d6235c22985470ae6073c2bd84cb0e7a02e42c584a1083e0314076890d0f321dcc3c2825125ee020c72083610969020e0dd81230ed901d603a808281e314ec1ad83da818f15cc2e0407580b612942a09877018e15ec00384cf074e19fc22d80ff0a7601d479f40c78e5e15b44ab8007094a016c0639877099e0e9c2a080e90b36097c06e856d0ea219fc22d828b02060d6c29d869d00ea4a840b585f504661e340d882d1034605340a0855c80eb16bc496814500e9031e04184e500b615cc0038421094a15ec1b580c7006262fcb7282d3060246f47dd86070ee9031e02d8573094a020c1b580c701e20c04185961281e31d7c2b9836b000e108475d845b09c614440308091065a0a24149846708e63c4a063c05b0ae612941b58030817315cc00384cf039e0d0a05bc6931e6a018401b4083894a150c8ee800700b615cc2528541099e073c04181d700e9020e33f83a708424ff447688c707960cfc6e1857b0a821e6404191910d2e16bc3ba95650a75020e3508075b1aa157202dc4a50b4a016c350855d3156129402d86a10aba1a7429d83ef094a169402d869d0a765c5c041405b894a169402d8075094a001c01f857b096a1c942cd82b70cfe156c04194630d9214ec20e85fd2ba25eda041c55b094a001c07c803f096a15ec91784cf074e150c041830f0435020e2a0859b04be05342ae838326c62264441890d1c26124479e4075894a169401f84a50a82016c2cd85a500ea037425a8539245e133c3b98785000e19fc2bd98ab029a157470981d7110a22048c88897016602e448e40758b4a001c01f857b096a1c9415b873f0b4a14e412f922f099e0e9c3cc87730f0a19fcc55802f0aba075cbbb853b07a6150c229881d016e02cc05c83211b89016e25285a512a212942a080830aba075c00385a5245e133c1d387990cfe150c2298075020e12d412e8c5b0af61c9439e881d0b5a16bc3ba853b0e6a1c9462d853906161a4c09680230832016c1a8810f08c217544a482b102c621e413a4075894a150c0418541000e15740eb85a5096a316c12e830b0b4a48bc2678453074e1e6433f857b0e4a1cf440e85af0a761d742ad86b3027a029c056819500ea17ca05cc5b30b62169491784cf0ee61e1407e80fb09f61ffc42281470ab6380a05bc5b30b62382c6ea40b38b6616c46e898711bf9020e25285a50636129400381ef0af65dc418d922f099e0e9c2a087990cfe020c4a885430e7a583c2a283ef0d76074c29d4083861212d4475890d11da248c99483ef18b60c4429d87253051004612e8082800f004400384a509bd001e2529219000e02e433e801116b202dc00882f7061e02ca05bc0b72432001c0088b5905de02e40db80c70a2e073c90281c3001e13c403040c7816e4864003801116b20bbc05c81b70ec619f46468a0f142209dc6e682b1036a375c1938ad904661a846bd8657084a109c92e927901ee417c23a905c817302e490c80068173004405c825d16b102e60088b590022056c0fa80b9178e07440638c970d0235ec56c80e1861e0aa2063c011178e32a41778735025622649c98ad92ce2375a05cc01102b607d4654872905de094405b830b064e02e4063895b0272145c0e7835f260e0ee4bac8022818f0c2c1288327056207440088c8d10f6243413888b902c627ec1138f9f012214441c7833109021124aed40b9856209440088c97069e4e7c048895b0a2224341cf97e4816f0fccbfc802d000e02dc0088b5905de1fe400240b7aff2031c05c80112ff200b400380b72e22256c12e82ef19521c849178c810f26114c39e80011279031e0088ca90e4200b40038bc704be2d6417780e12e2102de0088b5881675d1c56c409f83ea024a043c1eb0735019608492e12fba0c14b1e9583021a4b0c09e80eb013e19ac1bc85ba80234864008806518b600440598007010e054c06380b705de0974232860905ee2b5439c8a53032209fa05bc011016e031c1a280f113f6001c0598a8d0b3a25a448680870e72054c008806509ee517c29c830b06be043c1f98133868a058440381258e6a04b420c41058e720ac43b28105273a19f4467410f898e0fc410340f1800e02cc5468087133626740088065098203c2063c08701660044003922f018e2d2c1a28a8d133a266c2a689fb2e2e03c61f9817b16a1031e008922f01660194003808705de00140c8867d2e22359c4aa8acd23c2618c05cc95113f502ce03280110162156c0cb804983261052008c0650092637c03280070022012407482fd05ee2b3c05985450a9204ec0858acc8167021c003801105fa) (q (ReplayFast.packedGroup 6 0x1abcc6f85948147129400985bd014603940678b27061203c2072c4a51705033e00991dd019e001c5b58a930a520e9c35381d70279033e00e83de8147004c34082ef019e039405198d51ace2aa2051c0a30612045a051c2ef00264e7c4ad890d12ba4c7c3408d6715ba116c3af81690ada03fc19480a315f1045e25280130b7a03c612083350551039625280cf05de004c34091dd0b5a330c5f88ced01e2055c166872f016a13946148007273e03942fa83a712aa4a940a2833f16025114120811f041d03c62528bf119860bbc00986810b7a06dc07282a9160203cc02340e5894a0bbc12e80130d021c9c17b830903562c02067c4a5019e2fc425291dd19da114c17780130d0216b4072873d0e8e0ca468e8157016a0fbc0038b01074e1f640a2895481cb004c3408d3a819f0bbc12e80130d0247742d687432a6e208422998d515d5026e1d283c8813309441e48669006f0cc427a4013802600dc06f80990136004c01b8157019e19f416692e1188235b46eb8af68133004c01b8753059a2de4396809881b715b420b80da819f12940098037059a033c58083090851033e252801325c2312c04d8d15170600dc3a982cd0e5a055c33e974705ee118201bc4a5002600dc68a80cf02162c02067c4a500264b8401b8c4b01362e0c1778d1507c203940db80070d0a5d1c17b80f1064d00de01b873506521ce404d872100264b8408b83e1000e1a14067807b0d4e04c409585170a5e1ea461989550a6e478461287c10ebe151407491ed0ac904c6349812d02e2077c12881fe8257004c9708117019e01ec35380370652026c1f080070e721c840938c330fc614dc6938c2512aa1d7c8f087c10a8a0d7c0748564824f129439c826f0296151426387c112d224340988d6b06d60802067c09b006e004c9708329022e0f8400386850e6a1ce4390812b05de033c09389a7306225a44b3890d112e202c0688517023a1e7c22e813102f604b45bd875d0e3a139c12c8dd282631e7c39a8251026200c40ad95812eb2077c14c415b8296131c3b385f508f20f3a0a5c73508061062098c735056203b43b583a1098e077c0f184188257129404d803700260ca408b83e1000e1a1439c81b723d2359c4ad8955152621ec8f09229123e0bdc21a82b101da3a8c0488163044d045e01b8013021712941848241066a065201bc4a506521ce404d872100264b846208b7905de0974c2e973715ee0bdc0db82a8802712940098329006e48647184037894a026c00983290e4200dc5f88b832432312c17783e1000e1a14c60808784b6630a01bc4a5006e48647b94037894a0ca4390803705aa01b4177985d02b60b3c22187aa806f00dc1949219094a1c845d483e1000e61dc3f186fd31aa0b3a01bc4a506521c8401b92191ee6021c17783e118963094003886d186614bc0078f11045e0216042803a810f129490c8f73006e071c39a8329010e042c5d4812b12b647a40c2410b894a1c840368bcb05724774003886d03ed021e252832924323dcc5f88c4b006e071c39a872123ba07dc15c8007082204ac4ad4037894a00dc5c19219094a2fc412d8329056e1c8468c8c4a806f12941b5832924323dcc0db84a50e420bbc5d48c25056e045c619852f006e0bdc994937c806f129434f8fa7098e003a009c09b0216486404380370ec6004c0be814b30ee1ca433e8131030e4cbc6b698d51551061e2528ba90fc620b4a33414b964e2cec5bd82fb0296519c28b9205016a14a20a5d4db12ce225c955896b05f6097c33e86ed003a001cc3b8b6b0a520f140c482db2c7d004e2528087002600748ee840c802700dc009840f1795004e2528729010e00dc3a1811731aa048c00995ad030e0bbc6194013894a00dc3a18729010e048c28595ad05de049c0098ba8822f21b40c24037894a2fc45c18729006e330c08b8ced08a6486462582ef0002052cc6a88990246533c5804117894a1e7c5f88b83010e0ed4a638b011afe045c6254037806e1a4c0439811094a2e0c5f88c4b306a129433e8d0105ce2c0201bc4a517061ca45f88693010e19f43b18ced0326065c00383a72432312c1778d010f622c044ae8241291e231ca528036832f12945c185d92922312c09186ce8327129409881ce830f1144c3e410b8546027c252810b1a2a2de404d877b28ce4cbc28b8c410bb2076c3e1410b894a345418182fb1881026e3c484a50136061c252810b0562172404d85cf04b6064c2d2921931aa166431b856b0a16536c2d38969030618ea085c4a50b92026c2e7825b0b4a064c34f868f2432375c2cc86370ad61c54a6d81d712d625a4435931f1106142c2d38183294210dc93e9365043a08dc15a834b2d61026e04d830902160b34214410b894a026c18481930b9216941b583290e4a0cac158819725a2637c08541978bea17f4aac85a6813715ac18584a50b4a4b842cc81970652026c3a187410b2a169c30d94d6813712949708599032e0ca43a982cd0b4a0bf42e4825d03264a2c4b388970e5a350c07c809a832f12940eb85a505fa172412e81930d3e1d8c4d6836b12d6259c745889707c2350c00380f90cfe1ae48c886b6832712942e485a50326055c97083290b321ce439281970ad60c2c0ccc2fd04ba10d415880ed0122600411381d912d1065e0c981958612031c21a4193894a07ac1cd81878652) (ReplayFast.packedGroup 6 0x4e419682f7135a3e9c4b384c71016003c28b8ec882730144066805f00620ac406780130e42032c39c869f243219f411982912ba617d408084c7045e07cc6b58fa70732252410c85131016567c613410180a2017c39c869f019a004c390867d001e145c7648d5b12ba1514491927b0201033e02f80cd0026014401880691292251c40591e11d9226b4c33851705ee1514481832d0b523df2034c0cd006206dc009805f00a21c8439c856f243219b46b597b7098e033c185825b059603a4c0e824f007601a409c8114819f0144009805f0e421ce42b792191c3a01b417798771649017e90c80cd00620ac4009805100be045c131830b04b60dec07d86a1019e521c6c080f3803e001a067c67d0e4208cc1c5811512ba256c491890d0d8622e42fa94d703a5017e0668031056206dc00980510e420bbc00e8243000e147c9f6805f12b6243445c80cf037101461a280512432068c17780f304ae0012079c051243203cc0d140518cfa01440ba83451ada4cbc0de825512a2635455841bd8cfa01441a2959f12aa47846b68175245e618cc6a8af082eb01441a280f385de06da028c1bd243219f40a980d112aa478402880131ab209540ba80072436524461d83410a923c9c07992e682eb06f40a980510026356412a80cd0cfa03444ae892324321a7cae1816b0bea08cca6b832d022a0bdc9b84051837a054c90c922f1876517c12a855931aa54aca31800702ea01420ded219003e001c28f851d07d1043634f82a50c2239ea013c02704e9025e0de8344810f0d2420940718e4a021a02fc3450a560472010c3e10e6a017c003813100e214e49178021029e09b41f884e109da043428480f9012d09b639a827080431cd40988071245e14e402f83e1000e054c1368021030e349c4ad890d04de09c61af841884df13840e1873d021d09b60da8af102eb054c436895104a900860a9807107c2001c33f92e100be01ec39a8131004205d4548886d12a22a3a0bac7390a721cd4acf895b121a0d7c093c10f083101c6970805f00f60f840038013036e01c41778197068a1ce4010919b152101c60db801307c2001c33f92e100be01ec0a785830d3e00840b680710e6e0e9c2a4918f092e052416d919080bf0dd40854053b22e617a010c3e1000e19fc39a813125c21a7c297826f0a8a48bcc3380130216049c4b584210dd6030c0b689230d8a63bc119825b074a055200fc01f00be012a00fd52b29221a6404a851704da094400483e1016a0334027804b0062014c010817521a60b4c00f83af001d008601083ad325605d2136c699012a145c69f840b325636e2134c25102ae07d40bf96e50f6503de25280f6810712940414111894a04420dec4a50379072625281c880a312940284265894a0aea131c4a504d1067e252819e836f12940db425b894a0cd212bc4a506210056252801483f712940fd41c1894a0702097c4a5025d0176252805c84871294298423d894a200a11bc4a50e2108c625287fc845b12942da4227894a1fca110c4a51dd90536252814c801f1294007421b894a34c210cc4a52971085625293a084271294949420f894a1f42106c4a51371081e25289b6840b12943ba4201894a1d820fbc4a5166507be2528ab483b7129460141d9894a2c4a0e9c4a51861073e2528cd48387129457441b9894a2da20dac4a51639068e2528c66834312946844197894a2a7a0cac4a51769064e2528c3e831312945bb4187894a2bd20c2c4a5196d05f62528cfe82f712945f24169894a166a0adc4a50af5053e252855c829712942a0413d894a14ea095c4a5099d048e25284b4823b12945ca4117894a2d1a078c4a518a903962528ccc81c3129458540a3894a2e32044c4a506120cd2009c0e5013e039404480130b7a028c90c80e100f5028e1949219094a082408b812305ee022462586a701e2039412880a323ba004c2de832705620d3c04880950a12001c3f1839f074e045409e82132869045e25280891896004c078872701ca09440518d7d12ce202c69380af815e001a078c08924321662072c4a501124864625859900262cec07880e5094a002411980892432312c34f80130b321c9c194836b0e7212cc14840f181ca0ca41b58fb32e9503962528013011248642cc87271896028c8ee80b5000e13cc2a28819078e061a051d1dd011248646194089894a477404480a30d6e33b49978b6a8147129405180e529222c0416a808904f24df405a83290b4a00ac0b18b83056e6252072c4a50026028c2d28681011247740e78b831a02635458040cf88b603fa03fc07f0d7602c42b6834d1d4210c4011803b00de580a051c0a3019e004c393808900da0ca417d80b5000e1474a338092819f004c393808900da0ca417d91dd03ea4cbca3380b50239028e044806d0652004c06781f529b625ac05a8007267a028a067c4a5011201b419480b5000e0e9c00985c90e561d1417d825f23ba1e942d680930cf61a7cc6a856b03ae4cf42c9881d113613fc17140a3b1aa15aa044c4a523ba028c2d285cf0d6e033c2b582fd0616039407884a5059a055c39785a500260c9c119824b049e053c04485a70b22497a078c4a5002616f4194836b0e720944c18832712d60d3c99e8095000d039617e801306560ac416683291cee09fa067c4a50b920974009872b23ba1adc2d283ef0b4e)))) (q (q (ReplayFast.packedGroup 6 0x1e54c3184530d5e25a412e890d01ce00ba028c01b00420c2c13c8739003248bc000878f0f3612ac2a6986308a6156c4b58969263e248c46b87171b664794988835d0e6259dc08980ee804f25442a74021b1aa006c00c802d245e15cc000802100be016c01386030a720bf42558e7706be1c9408480511cf5017e4a8801880b7008400c802d0036000433b853905fa617c2568e7712d21c94215890d06be19b4028c5f50201009e010801b30c625a4486854d0616058401781d705fa114c39c88d70066259c955887b12d6248c00c922f0ae614e4a95835f000e19fc02193db02261bac37c8de925a2043c086860f0266009c36f402f80361ce400c802d0002104c29c873501860d7c09681268043006c00c922f00021cdc4a8816d0e32153496886070042111a015d84d31be17a200cc0cd2432004c00d800100321b44015853f243618142a48b7f003e025415685828057033490c800100321b44009801b0d3e001c210803116fe00ac2c182330012093c17e816b005e14448bf892f23ba16a41c892ab2bb612c2027c6eb029100ae0098007084219fc066921900020064368801b0d3e1e540188b7f065a160c18581d71fa662fc2c281af29b63adc4b591910cb2026c3024019819a4864009801b000200c40db82b100320bdc18589ad002a25a4392890d019639ecbdb86db0bea535c0884019819a00c4009832d04660734127802f0a220064003853f07c200ac04a83530ca6554c92d812121a6018c6494019819a2dfc00d87392432004c34f80010cfe1084094816b003224b42a291e1282226b4301804785fa1cda017c0cd065a4bfc018401b800200bc36c921900ea0f8400d402f800200bc2b9802d2a56016a017c45b0002033401780ff027900be000815b024600bc0b482b70e4a5ddc5bf814e805f0004970807507c200049708075061614fc00d86d912a2033419582cb009e554c92d84c28037000403a815b02961e64091825d040a486c095873d08a648e4265952b00250006023805100be48bc0168069003600bc4ad830b00022544a958021000e01dcc6a81c3032e038439e86aa80031a84023805100be48bc0168069003600bc4aa830b0e4219f429c89512a56001c28e83a7000201dc0eb814500e60b5c74140778a720ba40e98031065a4fac16583ea80030014000814505d1011e028805f245e00b4034801b005e2574491872112b62434185867d305221ec0c9817d03120fbc177825d030e011c07c8533030a1cf413982b1064e156c0ba810f00fa2eda017c67d1d92007c003851d0326567c0c4401bb1aa01a4028867d011a17d4055801b03de065c6b9959e803701a402f802d042602ac04685f50ab60144390867d0d42075c03b820f0356006c170802f083a1b2203bc0ab03ae1a8433e805f245e01a4067802d042614e42b980510e421e4c39f8d7b00ee047410682072e2e06e4a958453000e11ac28e83a701f202cc40e40cf82f6061c6bd81888157017c034802d04c5023602f8069005a098c02f8069245e014433e80ab04be02340c3952b032e001c17782b70a3a1dc2046c0510156097c39f806900be48bc33e8d7b00ee0474b8b81b90312114c29c952b23da001c080851d1d26028a03bc67d04be0144390806900be48bc3c985fd00ee4d3404697770a0207ea055c06900a219f40f781d70156535c0ed822d03ee17acba385fd0d420b5c8e98a5b12ba082cb9640ab80d207bc0eb867d03ee17acba3802f81f2017c17b80eb005d01a602f802d00a201a44aa91e1135a033c2fa85fd0262618c05598d5037a03ec0368139154906f617e92c5318e045209cc5fd0bea3874a6b806d30be2ab2055c06912aa4784098986300a2033c2fe86070bea256c43d805f005a04e410495590156637c6628b4916c104e6028806912aa478409c985f0262618c067860700be25440108ade8273014406785fd0bea017c0168175022904c6098813900a2033c2fe85f500be00b4917867d037a05d408141bd8262014406785fd0c0e17d4034895b10f6017c016922f041255640558b6f169233ba098c05f0a72017c9178051019e181c0168d9d0bea04c209cc051019e181c2fa805f005a48bc09c82491b3904e602f867d00d2256c48680510e422574491922f12aa47844d682f7305200b409c81150bea05d68f68aca82730bbcc2f8b6f07de2a42082cc2305de2d6a067c05100d225548f098670a8a256c486895d12461ce434f805f0e4219f429c97d880d3017c028872123a63b2403482ef019e17d430381050a2e48bc5b6813186be0402067c0511d921c8406781059a4e03ca067c05123a601a4177806d00be48bc59280cf05fa480a067c05f00a21c8473d8105076d01a60288ec90a2e1ce402f802d245e01a4003851d16720d7cc6a855b01f6033c20e83c1176e131c1f884ed1d1a30d408085f51d222e9c0e28508819f01448e9805f005a3b2403480070a3a48bcc6a80fb0a2e0d7c59c87390d3e1c8433e80cf186a1cd408085f50d823a444988ba7121a04c409341018e6a1a4ca03958108f21062067c69f0c0e5d7c2aa894f04d619b2034c051003e3b2202fc0510e42004c066805f00620ac4067830f065a08cc09c8d6b00d2131c08041398d3e19f44a78949128e248c40591e10d8a3b242bb9866819f0144066805f00620ac434f8721019e) (q (ReplayFast.packedGroup 6 0x34040ed401d8372074c0e181c91b150016002800b804e010a002d8d5000a19f400d80130f5225548f092d700020304004801d25c20b3405a80070842002c9fe8265030e0bbc35080bd0cad0076002867d0f5225548f092d72432006c0098001018219f400480b5000e4ff40678264802f033c0c9400b8002004c06093fd0015001600080090e5200140608188800b000439380090e52028c00e80070dda19f41d3801700261fe429c9219050213bc3668375000a425c8e18117083a15140cb80f524ca594c62d8383041d005e39387290012007400380a30d261bb433e85470abe10849fe892f24ca23b404088c7291e5ca40cb833f0d4257b4289400b8312002634f800b0086005c8ee8027007e00243a186950a9635644b5896912da1bb449188d7101a00cc00e89a1000e10847ac95c302d616240dd84c8801300fc8ee800900162d6a01fc043002e009c8ee80090cfa15cc00587291ab200fc1818c231ada4cbc56d8bc90482022201fc0170e52010c0138d5923ba002433e800b28ce069c5e48caf25c20fbc6118d6d15b5009e28f80f28013005c021802705ee00fcb05896b1246002400087510cfa1cbc27281b10bea570c0b38007083a14fcabc403fb0ee009c182830b061e005c33e800b154e2e9c6b68b24804f61dcc6a800b004e00fc1819533174e0bfc07d403fb1aa61dc013845b00021394005803f2b7a582c95e85450e2500fec6a9877007e009c02180070842005c28f800b000225ac4b48967118e248c44188971016570c9f78a591b0217d437486ef16da2a445928ef123de044c1588b39050a02dc9b180d7067e0f3201fc0010e5e139422d853f09060d4c025402b83ca07a200bd1dd007e6354017800b0e6e1d34021802b0bd21a544b4888312d6248c3a1843d00024864301825f0556005c00395c30226014c2fa85e318a205dc0288964807f0004166830b0086002c01585e90d2a25ac49180490d3e037c193844b046619ec362402b80161a7c0008751007e4b8418582cd01d261646ab8603058e09640bb802b0e6e016c2a2808a80b7075c17e859d0d2225ac07c886b2ff604da015c03f0616002c242802a807f002c3a680010ea2010c2b9869f0ada00fc00380650c06536c4b589232b8605ac2fa823329ae178c0298737061e02c435d98b130aa079405283010175014ea6d8967112e25a4441896b124621ac12f82fb0e8a002c34f8113123a075c0c1821d00a30354143403f8ada002c3a680010ea201fc01f87370bc652842fa85f708965f2c0b8921923da02a40e58c048093010c21080070756107475740438036004a016c519000d009e000872f0ea60b3418580e909ca355c6148e53058e034c3a793de8017002cc6a8027005e00b201fc56d0d663a84033402f86060532016c01b00261524013800b0d3e00043b186892b7a2034464896b12d2248c4418017000e19fc94084210a3208fc99898871f5605acae1858d27ca0e1c37986fb017e06ec07a94f1077e1d6a013c01b002615242798017000d006e01f800080331d2417d8676801700041668dd700020b34185800b1be61182005c30b00020b34193824b01b608cc00580130a92005c00384f30f5e04a200bc0b50001002e62d80018002006c00c922f005a005c3688605004e002c2c2830b31aa160c17e81d70ab654ac00383a723d6161c26082550a9a3a14021400b803600640168001002e1b44a6d8967112e25ac4918027245e181429c952b06be001c1d3800b005e1bfc1ba81010b0617d4c77891d02ce13ec2ad841d07822edc23c8e96805f006400080172a56001c00d802d0da2536c4b5922f0c0a4cf4c6a8582801700649178001002e1814a958007074e14e41af8923118e009c2b9801b0d3e50f412a92450ab21b2420e83d10d8a1b041e58081046617d419f800b03fa040403195c907fa196a013c0190cfe54ac0034017802e006c39c8019005a1a7c00080150e4a14e4a9580070cfe00bcc33896b12d2248c48680270ab65f62013c01b004e01b400c80170a720d7c2fa860702020a8a017c01b004e01b400c802d000248bc00b82312a56001c1d3867f0a8a15343a4946331aa08dc11385af00a5009e00d8001003200b400b80150eae009c74898d5044d009e00c853906be00b400085f50c0e0404209402187de153a00bc017004e00841858001094600bc023c3ef0e6100be0008019005a19bc0eb801b05fa00bc2a6855b1d0a010c077402f803248bc00084aa8043009c02f8019005a48bc00d869f000200bc0108969135a618c023810680431c9401082b100361ce400c890d0ab60c2c0878327176e10e4030402f803200bc2ad80b100922eda017c02105620c2c00c84ed05be01bc2cb85a130a9009e00b805f003200040138001095a1c9400c85390e1a1c2c016867700361ce42b983ef0e320bf4c2f82bd12d210ac486810f23da049200bc05f00420c2c00d8739003200b43ca8001005e19dc25682bf0ab6005cc2f952b0e32001c35d8318802f00642ad872500021c34385802d0cee48bc2f485fd0b5e006c39c85730f2a25ac4b48967263e24341b088972f7a1c5c6d9876708ae116438c837f09ae0bf44b7818111ca03f400b402f80a21c942fe80210562006c00c802d245e1a7c3ca8001005e180c12e92d312d2617c6eb8736805f0144392801b0e72) (ReplayFast.packedGroup 6 0x412882af012a08ec7de83b08017000400681f50026002c0219219003600fc0a682270046014c019801f005900ce000800500261524a66896b0d1223bc90c804f00964ec4019404b800a03e452580072662115c0029331267a116432f804a80a7001404386fe809700143538683267a464430a806a80470004002800d002615240fa9219003600fc0a68227299a25ac98f80010e6a00340fa9219000a0944011805d058247b4000873503a2057c1bb92250bfd010e000800b001a07d490c801b0461002e00082510086006c025800b24320f7c0038685002d012e00d8043000200340fa92190026146c22d8153009603fcc6a83df000e1a149f7809712ba256c441805500ae065408b815100a5015e3428e8903ae3ca408e405583de01ec0cb82ef00e1012e000825105ee0c9c158800d03ea054c90c845b002607ac07f98d507be086c0039487045a25744ad88c7121a1da42fa8245009610741c6834e80a703fc08a405180020c2c1288327018e0982026c00104a214fc19c95788087000402182f704a20c9c0268007012a0f847ae404d800200340fa815300860bdc12883270562004c01381d10606116c9f7895d12b6231c48681eb01fe635400d821b0cda17d40c6841d00960d3c04089612a66367407d8ba72b5e0452025c00123da34bc7dd81710e6a58a431383e280870004128800b08b6010c4b3880b000209440578001001a07d4009851f008b1a140684043800200340fa801302ca4af407f8cfb30022bb2020c4ab250212b201cc74d25021d22018c603250219da014c2ef2432068a006c00103d607540008041006209441968029044a001c34280130a3e00e4021841d034a054c288800d001e14bc022830f27da25744aa88c723c2036404083d112c2193c1108d65002d0036000803100860944196804b0ada0032025c0010062010c0d281eb0c9a0dca021c00103d6091a020c0010062094419681eb00720c9427a804102fe063c064957525760a3cc5f40418002094401c8325006213d40d28511049a13aa01fc00104a2002a01cc001008200fc1288325002600c413481a50071010623a803f800200fc1288041023e13f4146404180020d1a01fc00100261cbc3d9803f0906596c0df8158807f004c3d98397000206940bc4029a3ba00a40008045007e0104118403f8002024a014c00104a208940038045000a004c2a4803f0ada002c199802900a21a2499888ef08a21bb437986fb0a0e03fc07c87910096010c31f8c89002a08dc4b58969009a426c98f887b121a391cbe891e5036609d2028c00104a20bdc2fc802e80970004128800b000a1524112800703d61a2499888ef08a21bcc28380ff01f21e443e4896b263e010c2c185870c7e16149d385f506e5010e00082510ada00a419985b8807f010c01f404984aa1b442c282fb2501010e00080050e72004c1288225000e14642a4804309964a041ee845321ae08ac17b835b28b21a9c20e832f128e0da4a0282b102da22e2021c043008b000412883050659010e00080050cee01b43a48041861609fa01fc00123ba00fc0498604807f00041288225000e004c002803f25020bdc13f403f8002024c12a403baab2178a015c00103d5008e00082a6800b00040158005038e09440ff83a102e60212002c00100560014339866b03c2078c0ef87350076011401f839b04024e54011403f800200ec36c80050056071c0ef81dd0e6a4acc1f080070a16087c16c815b053609441f9836d07ee0fec0099411095e04aa01dc001000a05a40ee814f0056048c159815b0e4a0adc07b402b8002081401580070d0600fc0fa815b0e4600140b4873f007609440e88123056e01040ff816324b6228409e81e7293e17d4ada4041800200140b4803f03ea48640a5825f02b600ec10281dd03be053c0178e8f288204f201fc03b000200c4126825103a207ac04984050472075431e8dad031500ee00080030256027c00083f3002600140b492190296097c36c820502b60f94019400580020314000803b0322048c002815b0e4a006c36c873d23ba04ac22992e102961e6412e82050b5a214413c80130a8e020c00f83a28077000401d815702b500ee00081230e4a006c36c91dd02564b840a5825d007604f4015800707b2004c29c82a080770004091872500361b6439e91dd0256114c970814b04ba1e640f3803b0592101c10f835b040a16b442888d92a46004c1298056807747b40cd80010046048c392801b0db21cf48ee812b08a64b840a5825d0f3205bc02a8acb06e2001c2fa821f0952081419f85ad0d065e2ca1c402b80020f7a00dc01b09c600aa019c3df000d00ae3af80e90ada0c2c111807931ea14441b780408037116c050400980020982002c1570003000405a80050012486403a400b861e02c42b6802b027d00160058001000a090462d8088800b00040058c5b0026009c16692e1000a0024185939d0466092c06d81d3008606e41778657084204ea005d8d50036486400580050cfa0024019801d00023cd43498631243202dc1a88061007602442df82028067028c15180f11a02038200dc0010276006c009800500b200fc021921900160004c6a856d066e00ca021c6a1001263540e1403f8036004c02c87272432002c002867d0012122c2fa98d50066535c00e40338cfa002408a81d9023a))) (q (ReplayFast.packedGroup 6 0x4b8400780190cde002c00681f5004a4c24c188047094500660008003001a07d40a9800900260044265830b001600941288027064e524c11a40118002003c001830b001600340fa802500124b841288013095a2cdc0118a8f0f72259c4058327290e0b2c0268006801f000c02880010022007c4a3802b003a003c12e80090e4a000c185800b001a07d4012825100521c642a7869105ca03e49ce8199073e04dca88834e802300048ee802b003e251c016800b001a07d401280110f82259c95580090e4a094400c8012805b0004004872500060c2c0058251002617a4010c58f11710046000801f128e00ac00e800f04ba4774004872500060c2c005800d03ea00943ca80130c9e192c34d86a70d4600441b380f900424da401685f500750086001800b004100b622981ac803f0004015800f04ba477400487250006002c00681f5004a47841e193090f8260c437b801f0d360fbc008402b80020034007800905de097439280030616002c0fa802504a2004c0138327046a0ac4a7d401d801e0024009801d12ce202c01582ef004e53d2015c001003a25a448680090e4a000c1858251004600a419380010012000c005801305620a5433688b90bea0b242a740298002003c12e91dd00121c94001830b001600340fa802504a2004c014939d056222e4a0e8199085500a6005815d0e6d008e0288002803b0004001800f23ba002c00681f5004a4c243e098310c961a6c00e805100230024001800b00261ccc39b87190eba132c008401f8bc6114c2a7401d8002000c1858251003a0a54193401d8002003c006800b03ea00943e086432b3e256c4af880d121a0bbc34d98312612000c8ee830b04a20074c05800100121c94001830b04a2007c2fa858f0cd9007e000800900064b840058013031a0b2420e8ae10206132caa3401d80020742007c00103a20004005800d03ea0944007802b006d003e00091dd00121c94001830b001600340fa802525c2094400793090f82007408a86a7059201ecc118118803b0004005800d03ea009400192e126121f0408a86a7033a01ea00cd36927fa005e2fa8317000d003e0008969121a002400192e100160944009939d001e0ac429f88b9000e19dc4088c228013000400192e1001600340fa8013068a095400b80250a960064368825d03a200242c187b90d22259c07c92ab149612c42978099001d0066000801902c6007400b8013001a07d40a9800b04aa512c2a5802504a2007a00cc01d0031007e0e88027313611dc068895523c20f243e086a715e100760008017002600340fa815300160954a2586850d02001c000800d03ea486c1f08cf280330004001800d03ea054c00582550026005c2a58025068a4b841288027001208d4068887b12aa47849ce87c105621a9c751807a802f0004001830b001a07d41a2800500524b840d1823d001609541288013004e014419387ad036a0ac4165895b12aa013443d92d72452001c751982f27fa058c07c81a108ee5b4200ac0010026000c00681f525c2002c0128215025e35bc0e040038002000c17b800b001a07d400980150a8a006400e853f0a5e001c182830f002e00943e289672556202c00f8039006201b4258401f800200340fa8044803b00540018001001a002c00781f504a23edc71a813528920bcc1be401980020034001800b0a2e003c0fa825100260c1400d8e352892001c179851f0a320554118401580025044001830f060a003419082f7001607d4128801301d6006c00380150a2e11d4236811b08fe11f408f8033002e099c2cf803d004a1f144b6880d003210740f885890b1a3c6c0a1884b2cda40548848f0f07ae44d200cc001001a002c0fa8251002637dc0e8823b1bb634fc1ac82010bc20cf42df40158002003400581f504a2003c1178f111c6a1944a24831e80070004005800d03ea004c0178fc3001e14fc297800703da005400c8003046200d4265867700da1d22001c001001600340fa8019004a00bc7e1800f004607b429f80070a2e0ac42a281530d0a000ca594019800200340fa802f00163f0c00780230a5e07b429f80070a2e1514c6a801780020014342800d03ea08f4005801727d2007200ac001001a07d4017800b1f86003c011852f03da14fc00382b10a8a004c00a8005047a4fbc342895b121a0064c6a8017012e27a43b54019800200b200ac001001a07d4017800b1f86003c011852f03da14fc0038517056215141288013004a00540a9945d27de1a142c494b3083a007c058980b109e492411440158002002c00681f5004a004c00a8231074e00d43928d6b1292251c95591e1126600643e240358002002c00681f50092004a017c0010869008e0008023005b094490c83270562002c00681f51f86003c28b80038002002c00681f50026000cc6a802f0436054c00d800727da256c00f890d025e070445c82fd0391006e00081d1001a07d400d401f800200340fa802f02a6086c005801312b6255448691e1117208640e48025319a007a011c00104a20c9c0058def03a200340fa801300463f0c01a80ad07f600b45e081df07cd00ce0058013025e070410a8e89087a0012016ce8103f237b2011c00104a20c9c005800d03ea3f0c007401f8002002c00681f5002601ec1138465265e054ca99944b1549002ec3b800a8013042c004401b833e) (q (ReplayFast.packedGroup 4 0x4b84005801303a60614177851b292a25744aa890f25ae003428186f7001e002c01180190385003600081eb001a07d40078005047a002c1288647074a0e9c003853f0572067c14f80e480330004007800500064b8400581d305de52544ae825103ae3a2400c86a5042e08440e78f530002000c1d48251014e142200cc001001e00143c9800b0cb20f5434280b901c90056000800f000a1e4c004800325c2002c00985452822027410a812f038209741778015030a146c04794950b5e1cec4ad895506c248a427f982c802b005400d8006802b000400780130012000c002830b001a07d411e8251290e256c48680208023003c002800900064b84009851b0bbe038c0d485f531ee4e94078400f8002000c970800b0026003c2a2854b0a9250442f48105013a0052007c00300124b840058013001e004400c866f003a25a448680230e620bf400f84a309f210b401293690bea4e9400391dd0081009600080030032003c00880090026007c25184f9085a4b8433780230e6200744b488d709960c2c005800d03ea009412886ed0dde128434880dd01f24e7409b80a701d9007e000801d12d2235c00c800900260044265800b001a07d40128003003e1bb418a849f043e3ce200fc001000600744b4890d0012004c008830b04a2008200ec0010006) (ReplayFast.packedGroup 2 0x600041f94003a3ba000400a800f000a002400582510026000c0dc818927d6005c2ef4003800200540f58003001e001400492e104a2004c00684cb0e7a00440c982ef0036001c3428141028e17d420e824480230054007800500124fac0088006801b005400780050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41168 : (runProg 6 (evenMask 217) (s41168,get4 s41168 0) p41168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h74 h78 h79 h86 h96 h103 h106
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s41168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R Z7319 u64 64),(R u1 Z4 1)⟩,⟨(R u86 Z1125 86),Z4496,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2013 103),Z5501,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2673,(R Z6336 u80 80),Z2673,Z2673⟩⟩,⟨⟨Z228,Z3574,(R Z7474 u80 80),Z228⟩,⟨Z1358,Z4727,Z1358,Z1358⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5686,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u53 Z2758 53),Z6584,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3760,(R Z7649 u94 94),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1580 96),Z5297,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2313,Z5832,Z2313,Z2313⟩,⟨(R u121 Z2931 121),Z6831,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z930,Z4208,Z7787,Z930⟩,⟨(R u4 Z1828 4),(R Z5401 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2465,Z6050,Z2465,Z2465⟩,⟨Z3096,(R Z7033 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,Z7393,(R u65 Z33 65)⟩,⟨Z1160,Z4612,Z1160,Z1160⟩,⟨Z2044,Z5531,Z2044,Z2044⟩,⟨Z2698,Z6402,Z2698,Z2698⟩⟩,⟨⟨Z310,Z3598,Z7501,Z310⟩,⟨Z1386,Z5208,Z1386,Z1386⟩,⟨Z2212,Z5702,Z2212,Z2212⟩,⟨(R u53 Z2810 53),Z6634,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z3799,Z7683,(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u96 Z1639 96),(R Z5313 u90 90),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5848,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z966,(R Z4281 u90 90),Z7824,Z966⟩,⟨(R u68 Z1864 68),(R Z5417 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2497,(R Z6100 u64 64),Z2497,Z2497⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7212,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3445,(R Z7423 u80 80),(R u4 Z146 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4652,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u103 Z2066 103),Z5566,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2718,Z6473,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z347 4),Z3651,(R Z7566 u64 64),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),Z5230,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,Z5800,Z2239,Z2239⟩,⟨(R Z2880 u64 64),Z6680,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z3840,Z7724,(R u79 Z757 79)⟩,⟨Z1724,(R Z5336 u90 90),Z1724,Z1724⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5864,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u57 Z3010 57),(R Z6940 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z1002 68),Z4333,Z7844,(R u68 Z1002 68)⟩,⟨Z1935,Z5450,Z1935,Z1935⟩,⟨Z2581,(R Z6234 u80 80),Z2581,Z2581⟩,⟨(R Z3232 u64 64),(R Z7249 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3500,(R (R Z7450 u80 80) u94 94),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u121 Z1274 121),Z4696,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z5582,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2740 117),(R Z6534 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3729,(R Z7617 u64 64),(R Z514 u15 15)⟩,⟨Z1472,Z5280,Z1472,Z1472⟩,⟨(R u106 Z2269 106),Z5816,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2908,Z6761,Z2908,Z2908⟩⟩,⟨⟨Z859,Z3879,(R (R Z7758 u64 64) u94 94),Z859⟩,⟨(R Z1788 u39 39),(R Z5385 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2439,Z5982,Z2439,Z2439⟩,⟨Z3050,(R Z6995 u94 94),Z3050,Z3050⟩⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z4396,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1966,Z5485,Z1966,Z1966⟩,⟨Z2647,(R Z6305 u80 80),Z2647,Z2647⟩,⟨(R u96 Z3294 96),Z7280,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3327,Z7348,(R u1 Z10 1)⟩,⟨Z1129,Z4505,Z1129,Z1129⟩,⟨(R u103 Z2020 103),Z5505,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2679,(R Z6342 u80 80),Z2679,Z2679⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3581,(R (R Z7478 u64 64) u80 80),(R (R Z254 u14 14) u22 22)⟩,⟨Z1368,Z4732,Z1368,Z1368⟩,⟨Z2191,Z5690,Z2191,Z2191⟩,⟨(R u117 Z2781 117),Z6594,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3775,Z7664,(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1584 96),Z5301,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2320,Z5836,Z2320,Z2320⟩,⟨(R u121 Z2935 121),(R Z6855 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z941,Z4224,(R Z7793 u64 64),Z941⟩,⟨(R u4 Z1836 4),(R Z5405 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2475 u64 64),(R Z6062 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3100,(R Z7178 u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3384,(R Z7405 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1177,Z4617,Z1177,Z1177⟩,⟨(R Z2052 u39 39),Z5554,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2703,Z6414,Z2703,Z2703⟩⟩,⟨⟨(R u103 Z317 103),Z3620,(R Z7521 u64 64),(R u103 Z317 103)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨Z2221,Z5706,Z2221,Z2221⟩,⟨(R u117 Z2833 117),(R Z6652 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z745 79),Z3806,(R Z7687 u64 64),(R u79 Z745 79)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5321 u90 90),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u78 Z2378 78),Z5852,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z2953 57),Z6904,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z970,(R Z4288 u90 90),(R Z7831 u64 64),Z970⟩,⟨(R u53 Z1881 53),Z5424,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2505 u80 80),(R Z6194 u94 94),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨(R Z3179 u64 64),Z7221,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,(R Z7430 u80 80),(R u4 Z153 4)⟩,⟨(R u96 Z1217 96),Z4665,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2072,Z5570,Z2072,Z2072⟩,⟨(R u53 Z2725 53),(R Z6492 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3677,Z7576,(R u68 Z361 68)⟩,⟨(R Z1420 u32 32),Z5234,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2247,Z5804,Z2247,Z2247⟩,⟨(R Z2885 u64 64),Z6692,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3859,(R Z7729 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1737 u42 42),(R Z5354 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2404,Z5868,Z2404,Z2404⟩,⟨(R u57 Z3014 57),(R (R Z6945 u64 64) u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z1010 68),Z4352,(R Z7848 u64 64),(R u68 Z1010 68)⟩,⟨Z1942,Z5473,Z1942,Z1942⟩,⟨Z2601,(R Z6253 u94 94),Z2601,Z2601⟩,⟨Z3237,(R Z7253 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3506,(R Z7457 u80 80),(R u1 Z186 1)⟩,⟨Z1290,Z4708,Z1290,Z1290⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5586,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u117 Z2744 117),(R Z6545 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3735,Z7623,(R u79 Z538 79)⟩,⟨(R Z1497 u94 94),Z5284,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2274,Z5820,Z2274,Z2274⟩,⟨(R u57 Z2914 57),(R Z6781 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z888,Z3883,(R Z7763 u94 94),Z888⟩,⟨(R u103 Z1796 103),(R Z5389 u90 90),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u79 Z2443 79),Z5998,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3074 u64 64),(R Z7008 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u117 Z1065 117),Z4404,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z5489,Z1973,Z1973⟩,⟨Z2659,(R Z6313 u80 80),Z2659,Z2659⟩,⟨(R u96 Z3300 96),Z7284,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3341,(R (R Z7361 u64 64) u94 94),(R u1 Z14 1)⟩,⟨Z1138,Z4511,Z1138,Z1138⟩,⟨(R u103 Z2024 103),Z5523,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2684,Z6350,Z2684,Z2684⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3586,(R (R Z7482 u64 64) u80 80),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1373,(R Z5200 u90 90),Z1373,Z1373⟩,⟨Z2196,Z5694,Z2196,Z2196⟩,⟨(R u117 Z2785 117),Z6606,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3784,Z7673,(R u78 Z635 78)⟩,⟨(R u96 Z1588 96),Z5305,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2345,Z5840,Z2345,Z2345⟩,⟨(R u121 Z2939 121),Z6861,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z947,Z4244,(R Z7802 u64 64),Z947⟩,⟨(R u68 Z1851 68),(R Z5409 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2482,Z6082,Z2482,Z2482⟩,⟨Z3104,(R (R Z7192 u80 80) u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3390,(R (R Z7410 u64 64) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,Z4628,Z1181,Z1181⟩,⟨(R u103 Z2057 103),Z5558,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2707,Z6436,Z2707,Z2707⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3637,(R Z7545 u64 64),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1394,Z5219,Z1394,Z1394⟩,⟨Z2228,Z5792,Z2228,Z2228⟩,⟨(R u117 Z2843 117),Z6660,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z749 79),Z3828,Z7699,(R u79 Z749 79)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z5325 u90 90),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u78 Z2383 78),Z5856,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z2977 121),Z6914,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4305 u90 90),(R Z7836 u64 64),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5428,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6210,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3183,Z7233,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3479,(R Z7439 u80 80),(R u4 Z157 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4676,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2083,Z5574,Z2083,Z2083⟩,⟨(R u53 Z2729 53),Z6509,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3692,(R (R Z7596 u64 64) u94 94),(R u68 Z373 68)⟩,⟨(R u96 Z1438 96),Z5253,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2259,Z5808,Z2259,Z2259⟩,⟨Z2896,Z6702,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z814 1),Z3866,(R (R Z7740 u64 64) u94 94),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R Z5358 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2428,Z5872,Z2428,Z2428⟩,⟨(R u121 Z3028 121),(R Z6970 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z1016 68),Z4364,(R Z7852 u64 64),(R u68 Z1016 68)⟩,⟨Z1948,Z5477,Z1948,Z1948⟩,⟨Z2609,Z6277,Z2609,Z2609⟩,⟨Z3247,Z7259,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3546,(R Z7464 u80 80),(R u65 Z206 65)⟩,⟨Z1310,Z4716,Z1310,Z1310⟩,⟨(R u106 Z2173 106),Z5676,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2749 117),(R Z6561 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3741,(R Z7629 u64 64),(R u4 Z555 4)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),Z5289,(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨(R u106 Z2282 106),Z5824,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z2920 57),(R Z6791 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u86 Z897 86),(R Z3910 u90 90),(R (R Z7768 u64 64) u94 94),(R u86 Z897 86)⟩,⟨(R u103 Z1803 103),(R Z5393 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6014,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3084,Z7022,Z3084,Z3084⟩⟩,⟨⟨(R u86 Z1105 86),Z4413,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2004 103),Z5493,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2663,(R Z6318 u80 80),Z2663,Z2663⟩,⟨(R u96 Z3305 96),(R Z7289 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,Z7384,(R u65 Z24 65)⟩,⟨Z1151,Z4600,Z1151,Z1151⟩,⟨(R u103 Z2028 103),Z5527,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2693,Z6382,Z2693,Z2693⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3593,(R Z7486 u80 80),(R (R Z303 u15 15) u39 39)⟩,⟨Z1377,(R Z5204 u90 90),Z1377,Z1377⟩,⟨Z2207,Z5698,Z2207,Z2207⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6618,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z3792,Z7678,(R u78 (R u74 Z683 74) 78)⟩,⟨(R u79 Z1595 79),Z5309,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2350,Z5844,Z2350,Z2350⟩,⟨(R u121 Z2943 121),Z6870,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z956,(R Z4260 u90 90),Z7815,Z956⟩,⟨(R u68 Z1859 68),(R Z5413 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2488,Z6094,Z2488,Z2488⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7199 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3427,(R Z7418 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4641,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u103 Z2061 103),Z5562,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2714,(R Z6453 u94 94),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z340 4),Z3644,Z7557,(R u4 Z340 4)⟩,⟨Z1403,Z5226,Z1403,Z1403⟩,⟨Z2235,Z5796,Z2235,Z2235⟩,⟨(R u117 Z2847 117),(R Z6670 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z3833,(R Z7717 u64 64),(R (R u79 Z753 79) u80 80)⟩,⟨(R u65 Z1689 65),(R Z5332 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z5860,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u57 Z3000 57),(R Z6932 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4311 u90 90),Z7840,(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5446,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6222,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3208 u94 94),Z7243,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3493,(R (R Z7443 u64 64) u80 80),(R u68 Z163 68)⟩,⟨Z1235,Z4689,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z5578,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2736 53),Z6521,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3722,Z7602,(R u1 Z401 1)⟩,⟨Z1453,Z5257,Z1453,Z1453⟩,⟨(R Z2265 u42 42),Z5812,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z2904,(R Z6716 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z845 65),Z3875,(R Z7754 u94 94),(R u65 Z845 65)⟩,⟨(R Z1761 u66 66),(R Z5362 u90 90),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u79 Z2434 79),Z5966,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 Z3038 121),Z6978,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u53 Z1041 53),Z4376,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1961,Z5481,Z1961,Z1961⟩,⟨Z2623,(R Z6294 u80 80),Z2623,Z2623⟩,⟨Z3261,Z7269,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3564,(R Z7470 u80 80),(R u65 Z213 65)⟩,⟨Z1341,Z4721,Z1341,Z1341⟩,⟨(R u106 (R u74 Z2177 74) 106),Z5680,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z2753,(R (R Z6568 u64 64) u94 94),Z2753,Z2753⟩⟩,⟨⟨Z599,Z3750,Z7641,Z599⟩,⟨Z1564,Z5293,Z1564,Z1564⟩,⟨Z2296,Z5828,Z2296,Z2296⟩,⟨(R u57 Z2927 57),(R Z6817 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z922,(R Z4189 u90 90),Z7783,Z922⟩,⟨Z1818,(R Z5397 u90 90),Z1818,Z1818⟩,⟨Z2458,Z6034,Z2458,Z2458⟩,⟨Z3089,Z7027,Z3089,Z3089⟩⟩,⟨⟨(R u86 Z1118 86),Z4420,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2009 103),Z5497,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2668,(R Z6330 u80 80),Z2668,Z2668⟩,⟨(R u96 Z3309 96),(R Z7300 u80 80),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R Z7331 u64 64),(R u1 Z5 1)⟩,⟨(R (R u86 Z1126 86) u94 94),Z4499,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u103 Z2014 103),Z5502,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2674,(R Z6337 u80 80),Z2674,Z2674⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3575,(R Z7475 u80 80),(R (R Z249 u14 14) u22 22)⟩,⟨Z1363,Z4728,Z1363,Z1363⟩,⟨(R u106 Z2183 106),Z5687,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u53 Z2759 53),Z6585,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3761,(R (R Z7651 u64 64) u94 94),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1581 96),Z5298,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2316,Z5833,Z2316,Z2316⟩,⟨(R u121 Z2932 121),(R Z6838 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z935,Z4217,Z7788,Z935⟩,⟨(R u4 Z1831 4),(R Z5402 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2467,Z6054,Z2467,Z2467⟩,⟨Z3097,(R Z7035 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3375,(R Z7394 u64 64),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1161,Z4613,Z1161,Z1161⟩,⟨Z2046,Z5551,Z2046,Z2046⟩,⟨Z2699,Z6406,Z2699,Z2699⟩⟩,⟨⟨(R u103 Z311 103),Z3601,Z7510,(R u103 Z311 103)⟩,⟨Z1387,Z5210,Z1387,Z1387⟩,⟨Z2215,Z5703,Z2215,Z2215⟩,⟨(R u53 Z2817 53),Z6642,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z742 79),Z3800,(R Z7684 u64 64),(R u79 Z742 79)⟩,⟨(R u96 Z1641 96),(R Z5315 u90 90),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2374 u14 14) u42 42),Z5849,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u57 Z2948 57),(R Z6880 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z967,(R Z4284 u90 90),(R Z7826 u64 64),Z967⟩,⟨Z1865,Z5419,Z1865,Z1865⟩,⟨(R Z2502 u80 80),(R Z6174 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3158,(R Z7214 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3446,(R (R Z7424 u80 80) u94 94),(R u4 Z147 4)⟩,⟨(R u86 Z1212 86),Z4656,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2067,Z5567,Z2067,Z2067⟩,⟨(R u53 Z2721 53),Z6480,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3671,Z7567,(R u4 Z351 4)⟩,⟨(R Z1417 u32 32),Z5231,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2240,Z5801,Z2240,Z2240⟩,⟨(R Z2881 u64 64),Z6682,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3841,(R Z7726 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1734 u42 42),(R Z5337 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u78 Z2394 78),Z5865,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 Z3011 57),(R Z6941 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z1004 68),Z4336,(R Z7845 u64 64),(R u68 Z1004 68)⟩,⟨Z1937,Z5451,Z1937,Z1937⟩,⟨Z2582,Z6238,Z2582,Z2582⟩,⟨(R Z3233 u64 64),(R Z7250 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3501,(R (R (R Z7452 u64 64) u80 80) u94 94),Z175⟩,⟨(R u121 Z1276 121),Z4704,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z5583,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2741 117),(R Z6537 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3730,Z7618,(R Z515 u15 15)⟩,⟨Z1473,Z5281,Z1473,Z1473⟩,⟨(R u106 Z2270 106),Z5817,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2909,Z6762,Z2909,Z2909⟩⟩,⟨⟨Z864,Z3880,(R Z7759 u94 94),Z864⟩,⟨Z1789,(R Z5386 u90 90),Z1789,Z1789⟩,⟨(R u79 Z2440 79),(R Z5989 u94 94),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3052,(R Z6996 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z4400,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1968,Z5486,Z1968,Z1968⟩,⟨Z2648,(R Z6306 u80 80),Z2648,Z2648⟩,⟨Z3295,Z7281,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,Z7349,(R u1 Z11 1)⟩,⟨Z1134,Z4507,Z1134,Z1134⟩,⟨(R u103 Z2021 103),Z5506,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2680,(R (R Z6345 u64 64) u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3582,(R Z7479 u80 80),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1369,(R Z5194 u90 90),Z1369,Z1369⟩,⟨Z2193,Z5691,Z2193,Z2193⟩,⟨(R u117 Z2782 117),(R Z6597 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3776,(R Z7666 u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5302,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2321,Z5837,Z2321,Z2321⟩,⟨(R u121 Z2936 121),Z6856,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z943,Z4228,(R Z7795 u64 64),Z943⟩,⟨(R u4 Z1837 4),(R Z5406 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2477 u64 64),Z6070,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3101,Z7184,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z7406 u80 80),Z88⟩,⟨Z1178,Z4619,Z1178,Z1178⟩,⟨(R Z2053 u39 39),Z5555,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2704,Z6418,Z2704,Z2704⟩⟩,⟨⟨(R u79 Z321 79),Z3632,(R Z7527 u94 94),(R u79 Z321 79)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨Z2222,Z5707,Z2222,Z2222⟩,⟨(R u117 Z2834 117),Z6654,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z746 79),Z3823,(R Z7693 u94 94),(R u79 Z746 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z5322 u90 90),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u106 Z2379 106),Z5853,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 Z2955 57),(R Z6907 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4300 u90 90),Z7833,(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5425,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2506 u80 80),(R Z6196 u94 94),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨(R Z3180 u64 64),Z7224,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3472,(R Z7431 u80 80),(R u4 Z154 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4667,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2073,Z5571,Z2073,Z2073⟩,⟨(R u53 Z2726 53),(R Z6493 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3689,(R Z7577 u64 64),(R u68 Z366 68)⟩,⟨(R u96 Z1425 96),Z5249,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2248,Z5805,Z2248,Z2248⟩,⟨Z2890,Z6694,Z2890,Z2890⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3860,(R Z7731 u64 64),(R (R Z783 u15 15) u32 32)⟩,⟨(R u106 Z1740 106),(R Z5355 u90 90),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2407,Z5869,Z2407,Z2407⟩,⟨(R u57 Z3015 57),Z6954,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z1012 68),Z4355,Z7849,(R u68 Z1012 68)⟩,⟨Z1945,Z5474,Z1945,Z1945⟩,⟨Z2602,(R Z6254 u94 94),Z2602,Z2602⟩,⟨Z3243,(R Z7254 u94 94),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3540,(R Z7458 u80 80),(R u1 Z192 1)⟩,⟨Z1299,Z4712,Z1299,Z1299⟩,⟨(R u106 Z2167 106),Z5672,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u117 Z2745 117),(R Z6549 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z543 u73 73) u76 76),Z3737,(R Z7626 u64 64),(R (R Z543 u73 73) u76 76)⟩,⟨(R Z1498 u94 94),Z5285,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2276,Z5821,Z2276,Z2276⟩,⟨(R u57 Z2916 57),(R Z6787 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z889 u22 22),Z3884,(R Z7764 u94 94),(R Z889 u22 22)⟩,⟨(R u103 Z1797 103),(R Z5390 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u103 Z2444 103),Z6002,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3075 u64 64),(R Z7015 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u117 Z1067 117),Z4407,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z5490,Z1974,Z1974⟩,⟨Z2660,(R Z6314 u80 80),Z2660,Z2660⟩,⟨Z3301,(R Z7286 u64 64),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,Z7366,(R u1 Z15 1)⟩,⟨Z1140,Z4512,Z1140,Z1140⟩,⟨(R u103 Z2025 103),Z5524,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2689,Z6354,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z269 78),Z3587,(R Z7483 u80 80),(R u78 Z269 78)⟩,⟨Z1374,(R Z5201 u90 90),Z1374,Z1374⟩,⟨Z2198,Z5695,Z2198,Z2198⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6610,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3786,Z7674,(R u79 Z639 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5306,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2346,Z5841,Z2346,Z2346⟩,⟨(R u121 Z2940 121),(R Z6862 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z948,Z4248,(R Z7807 u64 64),Z948⟩,⟨(R u68 Z1853 68),(R Z5410 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2483,Z6084,Z2483,Z2483⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7196 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3422,(R Z7412 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z4632,Z1182,Z1182⟩,⟨(R u103 Z2058 103),Z5559,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2709,Z6442,Z2709,Z2709⟩⟩,⟨⟨Z334,Z3639,(R Z7551 u64 64),Z334⟩,⟨Z1396,Z5220,Z1396,Z1396⟩,⟨Z2230,Z5793,Z2230,Z2230⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6664,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z750 79),Z3829,Z7701,(R u79 Z750 79)⟩,⟨Z1659,(R Z5326 u90 90),Z1659,Z1659⟩,⟨(R u78 Z2384 78),Z5857,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6916 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4307 u90 90),Z7837,(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5429,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6214,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3205,Z7235,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,(R Z7440 u80 80),(R u4 Z158 4)⟩,⟨(R u86 Z1224 86),Z4679,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u57 Z2095 57),Z5575,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2731 53),Z6514,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3696,Z7599,(R u68 Z379 68)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5254,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2261,Z5809,Z2261,Z2261⟩,⟨Z2897,(R Z6705 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z833,Z3868,(R Z7744 u94 94),Z833⟩,⟨(R u106 Z1749 106),(R Z5359 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u103 Z2429 103),(R Z5914 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 Z3029 121),(R Z6972 u94 94),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z1023,Z4368,Z1023,Z1023⟩,⟨Z1949,Z5478,Z1949,Z1949⟩,⟨Z2610,Z6286,Z2610,Z2610⟩,⟨Z3258,Z7261,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3547,(R Z7465 u80 80),(R u65 Z207 65)⟩,⟨(R Z1311 u10 10),Z4717,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u106 Z2174 106),Z5677,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2750 117),(R Z6562 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3743,(R Z7631 u64 64),(R u4 Z563 4)⟩,⟨(R (R (R Z1524 u14 14) u22 22) u32 32),Z5290,(R (R (R Z1524 u14 14) u22 22) u32 32),(R (R (R Z1524 u14 14) u22 22) u32 32)⟩,⟨Z2285,Z5825,Z2285,Z2285⟩,⟨(R u57 Z2921 57),(R (R Z6792 u64 64) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u86 Z903 86),Z3926,Z7778,(R u86 Z903 86)⟩,⟨Z1805,(R Z5394 u90 90),Z1805,Z1805⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3085,Z7023,Z3085,Z3085⟩⟩,⟨⟨(R u86 Z1108 86),Z4415,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2005 103),Z5494,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2665,(R Z6322 u80 80),Z2665,Z2665⟩,⟨(R u96 Z3306 96),Z7290,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R Z7387 u64 64),(R u65 Z26 65)⟩,⟨Z1153,Z4604,Z1153,Z1153⟩,⟨(R u103 Z2029 103),Z5528,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2694,Z6394,Z2694,Z2694⟩⟩,⟨⟨(R Z304 u39 39),Z3594,(R (R Z7487 u64 64) u80 80),(R Z304 u39 39)⟩,⟨Z1379,(R Z5205 u90 90),Z1379,Z1379⟩,⟨Z2208,Z5699,Z2208,Z2208⟩,⟨Z2806,Z6622,Z2806,Z2806⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z3794,Z7679,(R u78 (R u74 Z685 74) 78)⟩,⟨(R u79 Z1596 79),Z5310,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2351,Z5845,Z2351,Z2351⟩,⟨(R u121 Z2944 121),Z6871,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z958,(R Z4265 u90 90),(R Z7817 u64 64),Z958⟩,⟨(R u68 Z1860 68),(R Z5414 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2491,(R Z6097 u64 64),Z2491,Z2491⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7200 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3428,(R Z7419 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1206 u22 22) u32 32),Z4643,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u103 Z2062 103),Z5563,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2715,(R Z6454 u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z341 4),Z3645,Z7558,(R u4 Z341 4)⟩,⟨Z1404,Z5227,Z1404,Z1404⟩,⟨Z2236,Z5797,Z2236,Z2236⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6672 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z3835,Z7718,(R (R u79 Z754 79) u80 80)⟩,⟨(R u65 Z1700 65),(R Z5333 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2389 78),Z5861,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u57 Z3001 57),(R Z6934 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4312 u90 90),(R Z7841 u64 64),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5447,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6224,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3209 u94 94),Z7244,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3495,(R (R Z7447 u80 80) u94 94),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),Z4691,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5579,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3725,Z7603,(R u1 Z405 1)⟩,⟨Z1455,Z5277,Z1455,Z1455⟩,⟨(R Z2266 u42 42),Z5813,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2905,Z6719,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z849 65),Z3876,(R Z7755 u94 94),(R u65 Z849 65)⟩,⟨Z1765,(R Z5382 u90 90),Z1765,Z1765⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z5970 u80 80),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R u121 Z3039 121),(R Z6981 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u53 Z1043 53),Z4388,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1962,Z5482,Z1962,Z1962⟩,⟨Z2634,(R Z6298 u80 80),Z2634,Z2634⟩,⟨Z3263,Z7275,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3566,(R Z7471 u80 80),(R u65 Z218 65)⟩,⟨Z1346,Z4723,Z1346,Z1346⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5682,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u53 Z2754 53),Z6570,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z618,Z3756,(R Z7642 u64 64),Z618⟩,⟨Z1566,Z5294,Z1566,Z1566⟩,⟨Z2299,Z5829,Z2299,Z2299⟩,⟨(R u57 Z2928 57),Z6825,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z924,Z4196,Z7784,Z924⟩,⟨(R u4 Z1822 4),(R Z5398 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2459,(R Z6042 u80 80),Z2459,Z2459⟩,⟨Z3093,(R Z7030 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z1121 86),Z4480,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2010 103),Z5498,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2669,(R Z6332 u80 80),Z2669,Z2669⟩,⟨(R u96 Z3310 96),(R Z7302 u80 80),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,Z7338,(R u1 Z7 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4500,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u103 Z2016 103),Z5503,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2675,(R Z6338 u80 80),Z2675,Z2675⟩⟩,⟨⟨(R Z250 u14 14),Z3577,(R Z7476 u80 80),(R Z250 u14 14)⟩,⟨Z1364,Z4729,Z1364,Z1364⟩,⟨Z2189,Z5688,Z2189,Z2189⟩,⟨(R u53 Z2761 53),Z6589,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3762,Z7656,(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5299,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2318,Z5834,Z2318,Z2318⟩,⟨(R u121 Z2933 121),(R (R Z6847 u64 64) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z938,Z4219,(R Z7790 u64 64),Z938⟩,⟨(R u4 Z1833 4),(R Z5403 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2469,Z6058,Z2469,Z2469⟩,⟨Z3098,(R Z7036 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3380,(R Z7396 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1167,Z4615,Z1167,Z1167⟩,⟨Z2047,Z5552,Z2047,Z2047⟩,⟨Z2700,(R Z6409 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z315 79),Z3602,(R Z7511 u64 64),(R u79 Z315 79)⟩,⟨Z1388,Z5213,Z1388,Z1388⟩,⟨Z2219,Z5704,Z2219,Z2219⟩,⟨(R u53 Z2819 53),Z6646,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z743 79),Z3801,Z7685,(R u79 Z743 79)⟩,⟨(R u96 Z1650 96),(R Z5319 u90 90),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u106 Z2375 106),Z5850,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 Z2950 57),(R Z6882 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z968,(R Z4285 u90 90),Z7827,Z968⟩,⟨Z1871,Z5422,Z1871,Z1871⟩,⟨(R Z2503 u80 80),Z6190,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3175,(R Z7217 u94 94),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3469,(R Z7428 u80 80),(R u4 Z150 4)⟩,⟨(R u96 Z1213 96),Z4660,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2068,Z5568,Z2068,Z2068⟩,⟨(R u53 Z2722 53),Z6486,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3672,Z7573,(R u4 Z352 4)⟩,⟨Z1418,Z5232,Z1418,Z1418⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨(R Z2883 u64 64),(R Z6686 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3854,Z7727,(R (R Z780 u14 14) u15 15)⟩,⟨Z1735,(R Z5338 u90 90),Z1735,Z1735⟩,⟨Z2401,Z5866,Z2401,Z2401⟩,⟨(R u57 Z3012 57),(R Z6942 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z1006 68),Z4340,Z7846,(R u68 Z1006 68)⟩,⟨Z1939,Z5452,Z1939,Z1939⟩,⟨Z2585,Z6249,Z2585,Z2585⟩,⟨(R Z3234 u64 64),(R Z7251 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3503,(R Z7455 u80 80),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),Z4705,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z5584,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2742 117),(R Z6538 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z517,Z3732,Z7619,Z517⟩,⟨(R Z1495 u94 94),Z5282,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 Z2271 106),Z5818,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2910,(R Z6763 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z885 u22 22),Z3881,(R Z7760 u94 94),(R Z885 u22 22)⟩,⟨(R Z1790 u39 39),(R Z5387 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u103 Z2441 103),(R Z5990 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3072,(R (R Z7000 u64 64) u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u117 Z1062 117),Z4401,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,Z5487,Z1971,Z1971⟩,⟨Z2649,(R (R Z6309 u80 80) u94 94),Z2649,Z2649⟩,⟨(R u96 Z3297 96),(R Z7282 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R Z7352 u64 64),(R u1 Z12 1)⟩,⟨Z1135,Z4508,Z1135,Z1135⟩,⟨(R u103 Z2022 103),Z5507,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2681,(R (R Z6346 u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z263 78),Z3583,(R Z7480 u80 80),(R u78 Z263 78)⟩,⟨Z1370,(R Z5196 u90 90),Z1370,Z1370⟩,⟨Z2194,Z5692,Z2194,Z2194⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6598 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3778,Z7667,(R u78 Z633 78)⟩,⟨(R u96 Z1586 96),Z5303,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2342,Z5838,Z2342,Z2342⟩,⟨(R u121 Z2937 121),Z6858,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z944,Z4239,(R Z7796 u64 64),Z944⟩,⟨(R u4 Z1838 4),(R Z5407 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2478 u64 64),Z6074,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3102,(R Z7187 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,(R Z7407 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,Z4620,Z1179,Z1179⟩,⟨(R Z2055 u39 39),Z5556,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2705,Z6430,Z2705,Z2705⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3633,(R (R Z7530 u64 64) u94 94),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1392,Z5217,Z1392,Z1392⟩,⟨Z2224,Z5790,Z2224,Z2224⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6656,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u79 Z747 79),Z3826,(R Z7694 u94 94),(R u79 Z747 79)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5323 u90 90),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u106 Z2380 106),Z5854,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 Z2974 121),Z6910,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4303 u90 90),Z7834,(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5426,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3181 u64 64),(R Z7226 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3473,(R (R Z7433 u64 64) u80 80),(R u4 Z155 4)⟩,⟨(R u86 Z1221 86),Z4668,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2076,Z5572,Z2076,Z2076⟩,⟨(R u53 Z2727 53),(R Z6494 u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3690,Z7582,(R u68 Z367 68)⟩,⟨(R u96 Z1427 96),Z5250,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2249,Z5806,Z2249,Z2249⟩,⟨Z2891,(R Z6698 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3861,(R Z7737 u94 94),(R (R Z784 u14 14) u32 32)⟩,⟨(R u106 Z1743 106),(R Z5356 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2413,Z5870,Z2413,Z2413⟩,⟨(R u121 Z3026 121),(R Z6958 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z1013 68),Z4356,(R Z7850 u64 64),(R u68 Z1013 68)⟩,⟨Z1946,Z5475,Z1946,Z1946⟩,⟨Z2607,Z6262,Z2607,Z2607⟩,⟨Z3244,(R Z7255 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3543,(R (R Z7460 u64 64) u80 80),(R u1 Z193 1)⟩,⟨Z1301,Z4713,Z1301,Z1301⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5673,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u117 Z2747 117),(R Z6553 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3738,Z7627,(R u4 Z551 4)⟩,⟨Z1499,Z5287,Z1499,Z1499⟩,⟨(R u106 Z2279 106),Z5822,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2917 57),(R Z6789 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z890 u22 22),Z3885,(R (R Z7765 u64 64) u94 94),(R Z890 u22 22)⟩,⟨Z1799,(R Z5391 u90 90),Z1799,Z1799⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6006,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨(R Z3077 u64 64),Z7018,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u117 Z1069 117),Z4408,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z5491,Z1975,Z1975⟩,⟨Z2661,(R Z6316 u80 80),Z2661,Z2661⟩,⟨(R u96 Z3303 96),Z7287,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,Z7374,(R u1 Z17 1)⟩,⟨Z1146,Z4592,Z1146,Z1146⟩,⟨(R u103 Z2026 103),Z5525,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2690,(R Z6361 u94 94),Z2690,Z2690⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3589,(R Z7484 u80 80),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1375,(R Z5202 u90 90),Z1375,Z1375⟩,⟨Z2202,Z5696,Z2202,Z2202⟩,⟨(R u117 Z2787 117),Z6614,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3787,Z7676,(R u79 Z640 79)⟩,⟨(R u79 Z1591 79),Z5307,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2347,Z5842,Z2347,Z2347⟩,⟨(R u121 Z2941 121),Z6865,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z952,Z4252,Z7812,Z952⟩,⟨(R u68 Z1854 68),(R Z5411 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2485,Z6086,Z2485,Z2485⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7197 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3424,(R Z7414 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1189,Z4636,Z1189,Z1189⟩,⟨(R u103 Z2059 103),Z5560,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2710,(R Z6446 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z335 4),Z3641,Z7552,(R u4 Z335 4)⟩,⟨Z1397,Z5221,Z1397,Z1397⟩,⟨Z2233,Z5794,Z2233,Z2233⟩,⟨(R u117 Z2845 117),Z6666,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z751 79),Z3830,Z7709,(R u79 Z751 79)⟩,⟨(R u1 Z1663 1),(R Z5328 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 Z2385 106),Z5858,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6928,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4308 u90 90),Z7838,(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5430,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6218,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3206 u94 94),(R Z7237 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,(R Z7441 u80 80),(R u68 Z160 68)⟩,⟨(R u96 Z1226 96),Z4683,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2097 57),Z5576,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2732 53),Z6518,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3718,Z7600,(R Z384 u80 80)⟩,⟨Z1447,Z5255,Z1447,Z1447⟩,⟨(R Z2263 u42 42),Z5810,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2902,(R Z6708 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z840 65),Z3873,(R (R Z7747 u64 64) u94 94),(R u65 Z840 65)⟩,⟨(R u106 Z1752 106),(R Z5360 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u79 Z2431 79),Z5954,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u121 Z3036 121),Z6976,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u53 Z1036 53),Z4373,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1950,Z5479,Z1950,Z1950⟩,⟨Z2611,(R Z6289 u64 64),Z2611,Z2611⟩,⟨Z3259,Z7262,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3548,(R Z7466 u80 80),(R u65 Z208 65)⟩,⟨(R Z1312 u10 10),Z4719,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5678,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u117 Z2751 117),(R (R Z6565 u64 64) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3745,(R Z7632 u64 64),(R u4 Z564 4)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),Z5291,(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨(R Z2293 u76 76),Z5826,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u57 Z2922 57),Z6798,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z3954,(R Z7781 u64 64),(R (R Z914 u66 66) u90 90)⟩,⟨(R u103 Z1808 103),(R Z5395 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2455,Z6022,Z2455,Z2455⟩,⟨Z3087,Z7025,Z3087,Z3087⟩⟩,⟨⟨(R u86 Z1114 86),Z4416,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2007 103),Z5495,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2666,(R Z6326 u80 80),Z2666,Z2666⟩,⟨Z3307,(R Z7291 u64 64),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,Z7388,(R u65 Z27 65)⟩,⟨Z1155,Z4607,Z1155,Z1155⟩,⟨Z2030,Z5529,Z2030,Z2030⟩,⟨Z2695,(R Z6398 u64 64),Z2695,Z2695⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3595,(R (R Z7488 u64 64) u80 80),(R (R Z306 u15 15) u39 39)⟩,⟨Z1381,(R Z5206 u90 90),Z1381,Z1381⟩,⟨Z2209,Z5700,Z2209,Z2209⟩,⟨(R u53 Z2807 53),(R Z6626 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3795,(R Z7681 u64 64),(R u78 Z687 78)⟩,⟨(R u79 Z1598 79),Z5311,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2356,Z5846,Z2356,Z2356⟩,⟨(R u121 Z2945 121),(R Z6873 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z961,(R Z4267 u90 90),Z7819,Z961⟩,⟨(R u68 Z1862 68),(R Z5415 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2492,(R Z6098 u64 64),Z2492,Z2492⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7201 u64 64) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3430,(R Z7421 u80 80),(R u4 Z144 4)⟩,⟨(R Z1207 u32 32),Z4644,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2064 103),Z5564,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2716,Z6457,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z345 4),Z3647,(R Z7560 u64 64),(R u4 Z345 4)⟩,⟨Z1409,Z5228,Z1409,Z1409⟩,⟨Z2237,Z5798,Z2237,Z2237⟩,⟨Z2859,Z6674,Z2859,Z2859⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z3837,(R Z7722 u64 64),(R (R u79 Z755 79) u80 80)⟩,⟨Z1706,(R Z5334 u90 90),Z1706,Z1706⟩,⟨(R u106 Z2391 106),Z5862,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u57 Z3002 57),(R Z6935 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z990 4),Z4316,(R Z7842 u64 64),(R u4 Z990 4)⟩,⟨Z1924,Z5448,Z1924,Z1924⟩,⟨Z2560,Z6226,Z2560,Z2560⟩,⟨Z3211,Z7245,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3496,(R (R Z7448 u80 80) u94 94),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),Z4692,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5580,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2738 117),(R Z6532 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z493,Z3726,(R Z7604 u64 64),Z493⟩,⟨Z1469,Z5278,Z1469,Z1469⟩,⟨Z2267,Z5814,Z2267,Z2267⟩,⟨Z2906,(R Z6730 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z851 65),Z3877,(R Z7756 u94 94),(R u65 Z851 65)⟩,⟨Z1773,(R Z5383 u90 90),Z1773,Z1773⟩,⟨(R u79 Z2437 79),Z5974,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 Z3040 121),Z6987,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z4392,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1963,Z5483,Z1963,Z1963⟩,⟨Z2635,(R Z6302 u80 80),Z2635,Z2635⟩,⟨Z3291,(R Z7277 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3570,(R Z7472 u80 80),(R u65 Z219 65)⟩,⟨Z1347,Z4724,Z1347,Z1347⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5683,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u53 Z2755 53),Z6578,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z619,Z3758,(R Z7647 u94 94),Z619⟩,⟨Z1568,Z5295,Z1568,Z1568⟩,⟨Z2302,Z5830,Z2302,Z2302⟩,⟨(R u57 Z2929 57),Z6826,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z926,Z4197,Z7785,Z926⟩,⟨(R u4 Z1825 4),(R Z5399 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2461,(R Z6044 u80 80),Z2461,Z2461⟩,⟨Z3094,Z7031,Z3094,Z3094⟩⟩,⟨⟨(R (R u86 Z1123 86) u94 94),Z4484,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u103 Z2011 103),Z5499,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2671,(R Z6333 u80 80),Z2671,Z2671⟩,⟨Z3311,(R Z7303 u80 80),Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R Z7342 u64 64),(R u1 Z8 1)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4504,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u103 Z2018 103),Z5504,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2677,(R Z6340 u80 80),Z2677,Z2677⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3579,(R Z7477 u80 80),(R (R Z253 u14 14) u22 22)⟩,⟨Z1367,Z4731,Z1367,Z1367⟩,⟨Z2190,Z5689,Z2190,Z2190⟩,⟨(R u117 Z2780 117),Z6592,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3763,(R Z7659 u64 64),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1583 96),Z5300,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2319,Z5835,Z2319,Z2319⟩,⟨(R u121 Z2934 121),Z6852,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z940,Z4220,Z7791,Z940⟩,⟨(R u4 Z1834 4),(R Z5404 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2472,(R Z6061 u94 94),Z2472,Z2472⟩,⟨Z3099,(R Z7173 u80 80),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3382,(R Z7399 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1176,Z4616,Z1176,Z1176⟩,⟨Z2050,Z5553,Z2050,Z2050⟩,⟨Z2701,(R Z6410 u94 94),Z2701,Z2701⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3613,Z7520,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1389,Z5214,Z1389,Z1389⟩,⟨Z2220,Z5705,Z2220,Z2220⟩,⟨(R u53 Z2821 53),(R Z6650 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z744 79),Z3803,(R Z7686 u64 64),(R u79 Z744 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5320 u90 90),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2376,Z5851,Z2376,Z2376⟩,⟨(R u57 Z2951 57),(R Z6883 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z969,(R Z4287 u90 90),(R Z7829 u64 64),Z969⟩,⟨(R u53 Z1879 53),Z5423,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2504 u80 80),(R Z6193 u94 94),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3178,Z7220,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,(R Z7429 u80 80),(R u4 Z152 4)⟩,⟨(R u96 Z1216 96),Z4664,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2070,Z5569,Z2070,Z2070⟩,⟨(R u53 Z2724 53),(R Z6490 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3675,Z7574,(R u4 Z353 4)⟩,⟨(R Z1419 u32 32),Z5233,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2242,Z5803,Z2242,Z2242⟩,⟨(R Z2884 u64 64),(R Z6688 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3858,Z7728,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1736 u42 42),(R Z5339 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2402,Z5867,Z2402,Z2402⟩,⟨(R u57 Z3013 57),(R Z6944 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z1008 68),Z4344,(R Z7847 u64 64),(R u68 Z1008 68)⟩,⟨Z1941,Z5453,Z1941,Z1941⟩,⟨Z2598,Z6250,Z2598,Z2598⟩,⟨(R Z3235 u64 64),(R Z7252 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3505,(R Z7456 u80 80),(R u1 Z180 1)⟩,⟨(R (R Z1282 u73 73) u90 90),Z4707,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 Z2164 106),Z5585,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2743 117),(R Z6541 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3733,Z7621,(R Z518 u15 15)⟩,⟨(R Z1496 u94 94),Z5283,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2273,Z5819,Z2273,Z2273⟩,⟨Z2911,(R Z6778 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z887 u22 22),Z3882,(R (R Z7762 u64 64) u94 94),(R Z887 u22 22)⟩,⟨(R u103 Z1792 103),(R Z5388 u90 90),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z5994,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R Z3073 u64 64),Z7005,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u117 Z1064 117),Z4403,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z5488,Z1972,Z1972⟩,⟨Z2658,(R (R Z6310 u80 80) u94 94),Z2658,Z2658⟩,⟨(R u96 Z3299 96),Z7283,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3339,(R Z7358 u94 94),(R u1 Z13 1)⟩,⟨Z1137,Z4509,Z1137,Z1137⟩,⟨(R u103 Z2023 103),Z5508,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2683,(R (R Z6348 u64 64) u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u86 Z264 86),Z3585,(R Z7481 u80 80),(R u86 Z264 86)⟩,⟨Z1372,(R Z5199 u90 90),Z1372,Z1372⟩,⟨Z2195,Z5693,Z2195,Z2195⟩,⟨(R u117 Z2784 117),Z6602,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3780,(R Z7672 u64 64),(R u78 Z634 78)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5304,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2344,Z5839,Z2344,Z2344⟩,⟨(R u121 Z2938 121),Z6860,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z945,Z4240,Z7799,Z945⟩,⟨(R u68 Z1848 68),(R Z5408 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2481,Z6078,Z2481,Z2481⟩,⟨Z3103,(R Z7191 u80 80),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3388,(R Z7408 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1180,Z4624,Z1180,Z1180⟩,⟨Z2056,Z5557,Z2056,Z2056⟩,⟨Z2706,Z6434,Z2706,Z2706⟩⟩,⟨⟨(R u103 Z323 103),Z3635,Z7535,(R u103 Z323 103)⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨Z2225,Z5791,Z2225,Z2225⟩,⟨(R u117 Z2836 117),Z6658,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z748 79),Z3827,(R (R Z7696 u64 64) u94 94),(R u79 Z748 79)⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z5324 u90 90),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5855,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6913,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4304 u90 90),Z7835,(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5427,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3182 u64 64),(R Z7228 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3475,(R Z7438 u80 80),(R u4 Z156 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4672,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2082,Z5573,Z2082,Z2082⟩,⟨(R u53 Z2728 53),Z6502,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3691,Z7586,(R u68 Z372 68)⟩,⟨Z1429,Z5251,Z1429,Z1429⟩,⟨Z2252,Z5807,Z2252,Z2252⟩,⟨Z2893,(R Z6700 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z811,Z3862,(R Z7738 u94 94),Z811⟩,⟨Z1744,(R Z5357 u90 90),Z1744,Z1744⟩,⟨(R (R Z2426 u15 15) u39 39),Z5871,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u121 Z3027 121),Z6967,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z1015 68),Z4363,(R Z7851 u64 64),(R u68 Z1015 68)⟩,⟨Z1947,Z5476,Z1947,Z1947⟩,⟨Z2608,Z6270,Z2608,Z2608⟩,⟨Z3245,(R (R Z7256 u64 64) u94 94),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3545,(R Z7462 u80 80),(R u65 Z202 65)⟩,⟨Z1303,Z4715,Z1303,Z1303⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5675,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u117 Z2748 117),(R Z6557 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3739,Z7628,(R u4 Z554 4)⟩,⟨Z1507,Z5288,Z1507,Z1507⟩,⟨(R u106 Z2280 106),Z5823,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2918 57),(R Z6790 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u86 Z891 86),Z3886,(R (R Z7767 u64 64) u94 94),(R u86 Z891 86)⟩,⟨(R u103 Z1802 103),(R Z5392 u90 90),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u79 Z2446 79),Z6010,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3078 u64 64),(R Z7021 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u86 Z1103 86),Z4412,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1976,Z5492,Z1976,Z1976⟩,⟨Z2662,(R Z6317 u80 80),Z2662,Z2662⟩,⟨Z3304,Z7288,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7379,(R u1 Z18 1)⟩,⟨Z1149,Z4596,Z1149,Z1149⟩,⟨(R u103 Z2027 103),Z5526,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2692,Z6370,Z2692,Z2692⟩⟩,⟨⟨Z281,Z3591,(R (R Z7485 u64 64) u80 80),Z281⟩,⟨Z1376,(R Z5203 u90 90),Z1376,Z1376⟩,⟨Z2204,Z5697,Z2204,Z2204⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6617,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3789,(R Z7677 u64 64),(R u79 Z641 79)⟩,⟨(R u79 Z1593 79),Z5308,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2348,Z5843,Z2348,Z2348⟩,⟨(R u121 Z2942 121),(R Z6868 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z954,(R Z4256 u90 90),(R Z7814 u64 64),Z954⟩,⟨(R u68 Z1857 68),(R Z5412 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2486,Z6088,Z2486,Z2486⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7198 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3425,(R Z7417 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1192,Z4640,Z1192,Z1192⟩,⟨(R u103 Z2060 103),Z5561,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2713,(R Z6448 u64 64),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z339 4),Z3642,(R Z7556 u64 64),(R u4 Z339 4)⟩,⟨Z1398,Z5223,Z1398,Z1398⟩,⟨Z2234,Z5795,Z2234,Z2234⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6669 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z3832,(R Z7711 u64 64),(R (R u79 Z752 79) u80 80)⟩,⟨(R u1 Z1677 1),(R Z5331 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u106 Z2386 106),Z5859,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z2999,(R Z6931 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z986 4),(R Z4309 u90 90),(R Z7839 u64 64),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5445,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6220,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3207 u94 94),Z7242,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3491,(R Z7442 u80 80),(R u68 Z162 68)⟩,⟨(R u96 Z1228 96),Z4688,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),Z5577,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2735 53),Z6520,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3719,Z7601,(R u1 Z398 1)⟩,⟨Z1450,Z5256,Z1450,Z1450⟩,⟨(R Z2264 u42 42),Z5811,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2903,(R Z6710 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z843 65),Z3874,(R (R Z7753 u64 64) u94 94),(R u65 Z843 65)⟩,⟨(R u106 Z1755 106),(R Z5361 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u103 Z2432 103),Z5962,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u121 Z3037 121),Z6977,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u53 Z1038 53),Z4375,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z5480,Z1951,Z1951⟩,⟨Z2613,(R Z6293 u80 80),Z2613,Z2613⟩,⟨Z3260,(R Z7264 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3550,(R Z7468 u80 80),(R u65 Z212 65)⟩,⟨(R Z1313 u10 10),Z4720,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u106 Z2176 106),Z5679,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2752 117),(R (R Z6566 u64 64) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3746,Z7640,(R u4 Z566 4)⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u57 Z2926 57),(R Z6805 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z917,Z3970,Z7782,Z917⟩,⟨Z1815,(R Z5396 u90 90),Z1815,Z1815⟩,⟨Z2456,(R Z6026 u64 64),Z2456,Z2456⟩,⟨Z3088,(R Z7026 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u86 Z1115 86),Z4417,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2008 103),Z5496,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2667,(R Z6328 u80 80),Z2667,Z2667⟩,⟨(R u96 Z3308 96),(R Z7292 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,Z7392,(R u65 Z29 65)⟩,⟨Z1156,Z4608,Z1156,Z1156⟩,⟨Z2041,Z5530,Z2041,Z2041⟩,⟨Z2697,(R Z6400 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3596,(R Z7500 u64 64),(R (R Z307 u15 15) u39 39)⟩,⟨Z1384,(R Z5207 u90 90),Z1384,Z1384⟩,⟨Z2210,Z5701,Z2210,Z2210⟩,⟨(R u53 Z2808 53),Z6630,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z3797,Z7682,(R u78 (R u74 Z696 74) 78)⟩,⟨(R u96 Z1637 96),Z5312,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2362,Z5847,Z2362,Z2362⟩,⟨Z2946,(R Z6877 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z964,(R Z4268 u90 90),(R Z7822 u64 64),Z964⟩,⟨(R u68 Z1863 68),(R Z5416 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2494,(R Z6099 u64 64),Z2494,Z2494⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7205 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3441,(R (R Z7422 u64 64) u80 80),(R u4 Z145 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4648,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u103 Z2065 103),Z5565,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2717,Z6462,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z346 4),Z3649,(R Z7565 u64 64),(R u4 Z346 4)⟩,⟨Z1410,Z5229,Z1410,Z1410⟩,⟨Z2238,Z5799,Z2238,Z2238⟩,⟨Z2878,Z6678,Z2878,Z2878⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z3839,Z7723,(R (R u79 Z756 79) u80 80)⟩,⟨Z1712,(R Z5335 u90 90),Z1712,Z1712⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5863,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u57 Z3003 57),(R (R Z6936 u80 80) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z999 68),Z4324,Z7843,(R u68 Z999 68)⟩,⟨Z1926,Z5449,Z1926,Z1926⟩,⟨Z2576,(R Z6232 u64 64),Z2576,Z2576⟩,⟨Z3231,(R Z7247 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3498,(R (R Z7449 u80 80) u94 94),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),Z4695,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5581,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2739 117),(R Z6533 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z503,Z3727,(R Z7611 u64 64),Z503⟩,⟨Z1470,Z5279,Z1470,Z1470⟩,⟨(R Z2268 u42 42),Z5815,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2907,(R Z6754 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z854 65),Z3878,(R Z7757 u94 94),(R u65 Z854 65)⟩,⟨(R Z1787 u39 39),(R Z5384 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2438 103),Z5978,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 Z3041 121),(R Z6991 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z4393,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1965,Z5484,Z1965,Z1965⟩,⟨Z2639,(R Z6304 u80 80),Z2639,Z2639⟩,⟨Z3292,Z7279,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z225,Z3572,(R (R Z7473 u64 64) u80 80),Z225⟩,⟨Z1349,Z4725,Z1349,Z1349⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5685,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u53 Z2756 53),Z6582,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3759,(R Z7648 u94 94),(R (R Z620 u14 14) u15 15)⟩,⟨Z1571,Z5296,Z1571,Z1571⟩,⟨Z2308,Z5831,Z2308,Z2308⟩,⟨(R u121 Z2930 121),(R Z6828 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z928,Z4200,(R Z7786 u64 64),Z928⟩,⟨(R u4 Z1827 4),(R Z5400 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2463,Z6046,Z2463,Z2463⟩,⟨Z3095,Z7032,Z3095,Z3095⟩⟩,⟨⟨(R (R u86 Z1124 86) u94 94),Z4488,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2012 103),Z5500,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2672,(R Z6334 u80 80),Z2672,Z2672⟩,⟨Z3317,(R (R Z7306 u64 64) u80 80),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41168 ok41168)
