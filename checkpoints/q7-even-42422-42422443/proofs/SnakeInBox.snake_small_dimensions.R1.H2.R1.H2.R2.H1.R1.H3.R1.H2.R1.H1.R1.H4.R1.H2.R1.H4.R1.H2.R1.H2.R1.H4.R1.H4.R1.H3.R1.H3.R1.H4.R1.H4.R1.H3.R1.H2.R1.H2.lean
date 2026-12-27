import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s25208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 1297054836638023696) (lf 1144027566593130540) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738356162593) (lf 882795693562429476) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 8191345269503022563398) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 3959775267) (lf 7600923351756606799930) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 5682272792713718054926) (lf 15638012101) (lf 15638012101)) (lf 15906480301)) (node (node (lf 10403111059) (lf 954868679756480517) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 1144030867409764430) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 6493947550754970746902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1024123)) (node (node (lf 10403094669) (lf 1080950779504132126) (lf 10403094669) (lf 10403094669)) (node (lf 12953526425) (lf 882783598934523918) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675210) (lf 6936804518712649908250) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 1135009369000722484) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 882802290632196144) (lf 106115557171377) (lf 106115557171377)) (lf 1621353597059530792)) (node (node (lf 11611021453) (lf 1035914784774340638) (lf 11611021453) (lf 11611021453)) (node (lf 90673421238059478307651596) (lf 1144030866067587130) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8191048001141289992206) (lf 1679437) (lf 1679437)) (lf 7584161873)) (node (node (lf 84022336846697872777953286) (lf 139651667558407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 8855473103149164445786) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8117288050842128351254) (lf 1728595) (lf 1728595)) (lf 140203773386943)) (node (node (lf 990879889287708812) (lf 8855301933377975222302) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224218816401005428890) (lf 990873288526495764) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 7010609512704666730528) (lf 14832853197) (lf 14832853197)) (lf 3211569))) (node (node (node (lf 122887) (lf 3539303) (lf 122887) (lf 122887)) (node (lf 10846928731713944436742) (lf 139652607197236) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747289283) (lf 990895278759051324) (lf 117111747289283) (lf 117111747289283)) (lf 892971)) (node (node (lf 7600770206283894702214) (lf 102263641554996) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884109) (lf 8043708263219759530048) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 6936804512115580141582) (lf 114912724033677) (lf 114912724033677)) (lf 958563)) (node (node (lf 3825475609) (lf 139652204494853) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 137999850168358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 7010609507207108591638) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 34636696870935) (lf 8855473070163815612446) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091067) (lf 999881587292880918) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 8117459196424061763622) (lf 14967070927) (lf 14967070927)) (lf 3211577))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 7046766629) (lf 1144026467752575030) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 999920070199853148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613)) (node (node (lf 10805715085) (lf 1080963975187660854) (lf 10805715085) (lf 10805715085)) (node (lf 12819194023) (lf 7822347340931912024140) (lf 12819194023) (lf 12819194023)) (node (lf 122609573945547) (lf 675621313871790100) (lf 122609573945547) (lf 122609573945547)) (lf 7852433461)) (node (node (lf 10671579275) (lf 139653412855910) (lf 10671579275) (lf 10671579275)) (node (lf 7010591510958326464662) (lf 828739303894351884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856315781190) (lf 990874387568328726) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3195157)) (node (node (lf 105014032031895) (lf 8486322023603420708908) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114341567) (lf 747685505717813280) (lf 17114341567) (lf 17114341567)) (node (lf 14899970208) (lf 8117459206319666413624) (lf 14899970208) (lf 14899970208)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 1297071879269580816) (lf 1144034163662995500) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362575929) (lf 999889283874275364) (lf 4362575929) (lf 4362575929)) (lf 131407277777095)) (node (node (lf 13624270987) (lf 3277185) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 8855301948771138011194) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 6936651389728249266190) (lf 6107537483) (lf 6107537483)) (lf 7449927759)) (node (node (lf 14161240211) (lf 1035933476472012864) (lf 14161240211) (lf 14161240211)) (node (lf 12953460905) (lf 1144040763014561870) (lf 12953460905) (lf 12953460905)) (node (lf 12396716465226405969936) (lf 7305604289999667413014) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2089211)) (node (node (lf 14832607387) (lf 8855256897381701435422) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124558541550665770) (lf 675621314609987604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 8191093047033168429088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 954868679756480564) (lf 12013854883) (lf 12013854883)) (node (lf 869299194036617376) (lf 999895880944042032) (lf 869299194036617376) (lf 869299194036617376)) (lf 1908967)) (node (node (lf 1171471) (lf 139648580173829) (lf 1171471) (lf 1171471)) (node (lf 103915728511147) (lf 8855473085556978401338) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458639373) (lf 7010483402019495477262) (lf 51132458639373) (lf 51132458639373)) (lf 111225344864161882050265136)) (node (node (lf 711652314142883974) (lf 1035941173053407310) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837769598262853778) (lf 1144046261378089050) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 680003) (lf 7305649325995941199894) (lf 680003) (lf 680003)) (lf 1148555359906676926)) (node (node (lf 990895282853150860) (lf 8855355976573503766558) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738222026797) (lf 720658410395402262) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810645) (lf 7674701306558673305632) (lf 1810645) (lf 1810645)) (lf 3391797))) (node (node (node (lf 1171591) (lf 3260777) (lf 1171591) (lf 1171591)) (node (lf 15503532199) (lf 139654889177140) (lf 15503532199) (lf 15503532199)) (node (lf 13758963909) (lf 891817186468347966) (lf 13758963909) (lf 13758963909)) (lf 811051)) (node (node (lf 3288473615) (lf 119852807651333) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488486540) (lf 8043735284817523802176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8191201123528620867598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 811091)) (node (node (lf 10805780631) (lf 1035947770123173978) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 138001460781118) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 846759199223808022) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 34636696838159) (lf 1144046257351557150) (lf 34636696838159) (lf 34636696838159)) (node (lf 1135012671898730668) (lf 747682207182929946) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14966972575) (lf 8117396151526836600880) (lf 14966972575) (lf 14966972575)) (lf 3326265))) (node (node (node (lf 1384593) (lf 3424627) (lf 1384593) (lf 1384593)) (node (lf 11342766245) (lf 8855392018564662329398) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 6936642381429482881036) (lf 1646665) (lf 1646665)) (lf 8389501005)) (node (node (lf 14027071633) (lf 864793387331960837) (lf 14027071633) (lf 14027071633)) (node (lf 16040583335) (lf 8855392030659290234956) (lf 16040583335) (lf 16040583335)) (node (lf 114912858267791) (lf 8117288049742616723476) (lf 114912858267791) (lf 114912858267791)) (lf 974903)) (node (node (lf 14698111123) (lf 139654083960944) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 76972458442764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 6493974574551758274586) (lf 5973385241) (lf 5973385241)) (lf 3326229)) (node (node (lf 105014031999119) (lf 7084387488397454164012) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866551) (lf 855771896774901792) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 891816086218522684) (lf 843875) (lf 843875)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 1144052855360946220) (lf 12953329823) (lf 12953329823)) (node (lf 4362543153) (lf 846767996055027750) (lf 4362543153) (lf 4362543153)) (lf 131407143297191)) (node (node (lf 1155085) (lf 119855827861509) (lf 1155085) (lf 1155085)) (node (lf 1400971) (lf 8855355991966666555450) (lf 1400971) (lf 1400971)) (node (lf 14698520779) (lf 8117243010447808053262) (lf 14698520779) (lf 14698520779)) (lf 1974511)) (node (node (lf 10182981044251920580612) (lf 139650862719040) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 132503030833321) (lf 8855419056655101018196) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948559) (lf 8559982887014198624278) (lf 16174948559) (lf 16174948559)) (lf 8389566525)) (node (node (lf 12684894349) (lf 8855274911780210950174) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 747678908648046612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 7010555469509138186272) (lf 68725718605901) (lf 68725718605901)) (lf 3227943))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 29140078338083) (lf 139650862153780) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 101161714253880) (lf 14161584323) (lf 14161584323)) (lf 1974505)) (node (node (lf 81605370651179753903570950) (lf 837764092583575557) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915728511141) (lf 1144046259230605370) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 8191075022739054264334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057660081)) (node (node (lf 1253401) (lf 1135020364117164037) (lf 1253401) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 1144052859253260390) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916739) (lf 7010555464011580047382) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 34636831121435) (lf 9298086841542593069086) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860077) (lf 828744801452490774) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832804045) (lf 891800693055733792) (lf 14832804045) (lf 14832804045)) (lf 3522869))) (node (node (node (lf 204817) (lf 3391851) (lf 204817) (lf 204817)) (node (lf 8486322021408760414342) (lf 7600923349557583544374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 990899676805562436) (lf 1630279) (lf 1630279)) (lf 2056429)) (node (node (lf 5435957261) (lf 138547525812276) (lf 5435957261) (lf 5435957261)) (node (lf 12819243179) (lf 8486484164185122619456) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 891790797451083790) (lf 1695823) (lf 1695823)) (lf 2056439)) (node (node (lf 12416458905) (lf 1135026961925505114) (lf 12416458905) (lf 12416458905)) (node (lf 135802505339063) (lf 639588119544446988) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112082825364) (lf 7305766419586253045782) (lf 117112082825364) (lf 117112082825364)) (lf 3260685)) (node (node (lf 86441664369572614550798358) (lf 864785690750517292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738356211743) (lf 855768598240018458) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699514015) (lf 8191237171017337569328) (lf 140202699514015) (lf 140202699514015)) (lf 3473723))) (node (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 11879653541) (lf 9298140897932261146678) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 8191029985643268849676) (lf 5973286981) (lf 5973286981)) (lf 16980517101)) (node (node (lf 1543675923) (lf 1080966172666970117) (lf 1543675923) (lf 1543675923)) (node (lf 1071953479747289230) (lf 1144034165810479180) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609439695047) (lf 8117360107336654782484) (lf 122609439695047) (lf 122609439695047)) (lf 17114783975)) (node (node (lf 102815008776339) (lf 139654889267324) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953542169) (lf 675618016075104270) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357961242) (lf 7305631313796454940698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408159)) (node (node (lf 7010483411371519295630) (lf 1144016571476688940) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819292319) (lf 990879885596262432) (lf 12819292319) (lf 12819292319)) (node (lf 15906709669) (lf 999902477678215228) (lf 15906709669) (lf 15906709669)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 12953329817) (lf 139650190983220) (lf 12953329817) (lf 12953329817)) (node (lf 106115691421881) (lf 91266109603878) (lf 106115691421881) (lf 106115691421881)) (lf 1908841)) (node (node (lf 9887797121270329483268) (lf 864777998933950494) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538124898317) (lf 9298086856935755857978) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 6936669404126758780942) (lf 13893197963) (lf 13893197963)) (lf 17114718415)) (node (node (lf 14295441557) (lf 1035940071326973957) (lf 14295441557) (lf 14295441557)) (node (lf 3691421747) (lf 1144040763417215060) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 7010483406417541988374) (lf 14027432081) (lf 14027432081)) (lf 139105000063164)) (node (node (lf 14832279693) (lf 7600923336363444011038) (lf 14832279693) (lf 14832279693)) (node (lf 105015911211163) (lf 855765299705135124) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353243) (lf 7010591498306157215776) (lf 16980353243) (lf 16980353243)) (lf 3375405))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 11611218085) (lf 139651801792564) (lf 11611218085) (lf 11611218085)) (node (lf 945866985711370435) (lf 882808887701962812) (lf 945866985711370435) (lf 945866985711370435)) (lf 16175145161)) (node (node (lf 13892722831) (lf 139649519812613) (lf 13892722831) (lf 13892722831)) (node (lf 130304812916909) (lf 8043699256020504772672) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 6936768483318561112078) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919390896)) (node (node (lf 5972893719) (lf 139651802259534) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 137998642208788) (lf 34638441930791) (lf 34638441930791)) (node (lf 981901281160872082) (lf 8191147084731138834454) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293443)) (node (node (lf 52229017165847) (lf 1144030864188538910) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570810925) (lf 882787996981035030) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087631) (lf 8560280130087163756576) (lf 6376087631) (lf 6376087631)) (lf 3473719))) (node (node (node (lf 598041) (lf 3375473) (lf 598041) (lf 598041)) (node (lf 3825541159) (lf 9298023804341949300790) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 990900776317190214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958059)) (node (node (lf 9731956877) (lf 864791188308672517) (lf 9731956877) (lf 9731956877)) (node (lf 16040468647) (lf 1144040762075037760) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 8560280120191559106574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1728691)) (node (node (lf 50031738740763) (lf 1080990361923141637) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 720652912837263372) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376071191) (lf 8560145016600784257046) (lf 6376071191) (lf 6376071191)) (lf 3244303)) (node (node (lf 88521357582479) (lf 7084369473998944649260) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691405471) (lf 990876587061379098) (lf 106115691405471) (lf 106115691405471)) (node (lf 14966988961) (lf 990888681219489840) (lf 14966988961) (lf 14966988961)) (lf 3375425))) (node (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 15637815465) (lf 9298239977124063477814) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 8117414146134136815628) (lf 13490512069) (lf 13490512069)) (lf 1941709)) (node (node (lf 10134659219) (lf 139650460082234) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1144046260438564940) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 8117414150532183326740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2015464)) (node (node (lf 10805797013) (lf 9297933719155262193694) (lf 10805797013) (lf 10805797013)) (node (lf 12953526455) (lf 747675610113163278) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350227) (lf 7231916395095520575514) (lf 122610379350227) (lf 122610379350227)) (lf 3211553)) (node (node (lf 8191210140627843072142) (lf 8043699245025388494892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 792723701014855716) (lf 1581121) (lf 1581121)) (node (lf 15839592612) (lf 8117459212916736180292) (lf 15839592612) (lf 15839592612)) (lf 3408207))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 1297071879269629976) (lf 8855392013067104190508) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592305) (lf 891802892817186852) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798918) (lf 8560280150977884684358) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 3959775243) (lf 7822284280641524072506) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 5903633721598635327502) (lf 15638077641) (lf 15638077641)) (lf 1957999)) (node (node (lf 12013723795) (lf 981890277923356677) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 8855419053356566134862) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 6789095455934860443670) (lf 1712209) (lf 1712209)) (lf 1007707)) (node (node (lf 12684845205) (lf 1134993975837884446) (lf 12684845205) (lf 12684845205)) (node (lf 864792845495894168) (lf 891790798189281294) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956933029675162) (lf 8560226083593100328986) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 139650459451444) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 891809489886953520) (lf 106115288670369) (lf 106115288670369)) (lf 13282160193960348811304)) (node (node (lf 13758505101) (lf 1080950781048127518) (lf 13758505101) (lf 13758505101)) (node (lf 90673421238057828838834188) (lf 8855419042361449857082) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458688525) (lf 6493974567954688507918) (lf 51132458688525) (lf 51132458688525)) (lf 7584161841)) (node (node (lf 100615985504407) (lf 139651668041804) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 9298194960918998990938) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 8191075027137100775446) (lf 696403) (lf 696403)) (lf 1148555360443678942)) (node (node (lf 990895282853200020) (lf 9298023791147809767454) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227823600260169882) (lf 999880487781253140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 8117414157129253093408) (lf 16980353243) (lf 16980353243)) (lf 3244337))) (node (node (node (lf 188423) (lf 3178857) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 139653412601908) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758931139) (lf 999902478013808700) (lf 13758931139) (lf 13758931139)) (lf 909387)) (node (node (lf 1187857) (lf 105557411659781) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 8486430120989594075200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 8191183109130111352846) (lf 130306155323533) (lf 130306155323533)) (lf 958547)) (node (node (lf 5972959257) (lf 139652204896340) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 138000521257008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 7231970436092025864214) (lf 51132995510293) (lf 51132995510293)) (lf 3227913)) (node (node (lf 52228882915351) (lf 9298194927933650157598) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953559213) (lf 1044917583902171158) (lf 12953559213) (lf 12953559213)) (node (lf 17114587355) (lf 8191345251910836518950) (lf 17114587355) (lf 17114587355)) (lf 3227961))) (node (node (node (lf 1384583) (lf 3506545) (lf 1384583) (lf 1384583)) (node (lf 3825606697) (lf 8855364996966898057270) (lf 3825606697) (lf 3825606697)) (node (lf 1035937878814244998) (lf 1044957166320771166) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8389533805)) (node (node (lf 11879456909) (lf 1135007170716205110) (lf 11879456909) (lf 11879456909)) (node (lf 11476983951) (lf 8855365009061525962828) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300559) (lf 8191029990041315360788) (lf 114912858300559) (lf 114912858300559)) (lf 2023543)) (node (node (lf 12550660251) (lf 139653412872294) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925158) (lf 846753702403866636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856315781142) (lf 8191345243114743496726) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3227925)) (node (node (lf 122606218076311) (lf 8855256905078282829868) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200686117023) (lf 792721501991600160) (lf 140200686117023) (lf 140200686117023)) (node (lf 122060556337312) (lf 8191210156016643063868) (lf 122060556337312) (lf 122060556337312)) (lf 3293509)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 12953329823) (lf 8855473077860397006892) (lf 12953329823) (lf 12953329823)) (node (lf 4362575921) (lf 1044925280483565604) (lf 4362575921) (lf 4362575921)) (lf 135805324288199)) (node (node (lf 11476885643) (lf 9060122629) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 9298023806540972556346) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 7010438366023221690382) (lf 6107553867) (lf 6107553867)) (lf 16175194343)) (node (node (lf 1220629) (lf 1080969471201902597) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 9298239990318203011150) (lf 12953460881) (lf 12953460881)) (node (lf 14027448525) (lf 7674539171474529533974) (lf 14027448525) (lf 14027448525)) (lf 2056411)) (node (node (lf 10805747853) (lf 9297978755151535980574) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550665754) (lf 693635713119502356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 6936723457217891975200) (lf 1810525) (lf 1810525)) (lf 3326245))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 981890277923356724) (lf 12013887651) (lf 12013887651)) (node (lf 869298094524989600) (lf 846777891659677752) (lf 869298094524989600) (lf 869298094524989600)) (lf 16175145191)) (node (node (lf 43432789811215) (lf 139648581017630) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059301) (lf 9298194943326812946490) (lf 103915460059301) (lf 103915460059301)) (node (lf 59929625468941) (lf 7305631307199385174030) (lf 59929625468941) (lf 59929625468941)) (lf 132507192074449)) (node (node (lf 819738705199775878) (lf 1080977167783411717) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339638464533) (lf 1144052858447954010) (lf 31339638464533) (lf 31339638464533)) (node (lf 679955) (lf 8191093041535610290198) (lf 679955) (lf 679955)) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 9298077834343338311710) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 738672808904917014) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353229) (lf 8117423164328507850784) (lf 16980353229) (lf 16980353229)) (lf 3424565))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 9297996782744185028662) (lf 12282290339) (lf 12282290339)) (node (lf 14295834821) (lf 104460249137214) (lf 14295834821) (lf 14295834821)) (lf 614443)) (node (node (lf 5435957263) (lf 126450682724357) (lf 5435957263) (lf 5435957263)) (node (lf 8707709974640019669132) (lf 8855392024062220468288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 8560136005003482988558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059)) (node (node (lf 12416393367) (lf 1080983764853276677) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 138001863434308) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 8117414151631694954518) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 52228882882575) (lf 1144052854421422110) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 792718203456716826) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 846773492874969136) (lf 17114587295) (lf 17114587295)) (lf 3359035))) (node (node (node (lf 1646737) (lf 3473779) (lf 1646737) (lf 1646737)) (node (lf 11879653543) (lf 9298113876334496874550) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 6936651388628737638412) (lf 5436416071) (lf 5436416071)) (lf 8389500973)) (node (node (lf 14027202705) (lf 864793392096739386) (lf 14027202705) (lf 14027202705)) (node (lf 16040583311) (lf 9298113888429124780108) (lf 16040583311) (lf 16040583311)) (node (lf 131406606508239) (lf 8191075026037589147668) (lf 131406606508239) (lf 131406606508239)) (lf 2089207)) (node (node (lf 12550627467) (lf 139654889177093) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 999876089734742028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205720621080) (lf 6789122479731647971354) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3162391)) (node (node (lf 122606218043535) (lf 7527109346167288709164) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 882793494539173920) (lf 12819325087) (lf 12819325087)) (node (lf 811075) (lf 8117459208518689669180) (lf 811075) (lf 811075)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 1319065) (lf 864791188308672564) (lf 1319065) (lf 1319065)) (node (lf 4362543137) (lf 855775195309785126) (lf 4362543137) (lf 4362543137)) (lf 1108016365787996358)) (node (node (lf 9887652990688889487364) (lf 131950455947269) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 9298077849736501100602) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 8191029986742780477454) (lf 13758980235) (lf 13758980235)) (lf 17114718439)) (node (node (lf 83418980840614172431630340) (lf 139650862153735) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766673) (lf 9298140914424935563348) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448465) (lf 6493974572352735019030) (lf 14027448465) (lf 14027448465)) (lf 8389369917)) (node (node (lf 14832377997) (lf 9297996769550045495326) (lf 14832377997) (lf 14832377997)) (node (lf 105016045559987) (lf 792714904921833492) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718556749) (lf 8117360113933724549152) (lf 68725718556749) (lf 68725718556749)) (lf 3260711))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 10773096719422698307588) (lf 139651667558452) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13624729795) (lf 999900278990553144) (lf 13624729795) (lf 13624729795)) (lf 16175145161)) (node (node (lf 9961593089371192508422) (lf 864785690750451717) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318390243469) (lf 1144052856300470330) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 6936714440123032567822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132506789224625)) (node (node (lf 1677910037) (lf 1135020364855738446) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 1144052859924349040) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 7305703369191469744150) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 52229017165851) (lf 1144027565653606430) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 846759199962005526) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980353237) (lf 8117459193125526880288) (lf 16980353237) (lf 16980353237)) (lf 3359031))) (node (node (node (lf 335889) (lf 3441003) (lf 335889) (lf 335889)) (node (lf 1384489) (lf 7822284278442500816950) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 999906876060319812) (lf 5302198343) (lf 5302198343)) (lf 1941707)) (node (node (lf 3288604689) (lf 17046077445) (lf 3288604689) (lf 3288604689)) (node (lf 11879669903) (lf 8855419045659984740416) (lf 11879669903) (lf 11879669903)) (node (lf 44535523106831) (lf 8117459183229922230286) (lf 44535523106831) (lf 44535523106831)) (lf 2023635)) (node (node (lf 828750302635278484) (lf 139652607197189) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107859607) (lf 666609717308719116) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960574849172) (lf 7674701301061115166742) (lf 120960574849172) (lf 120960574849172)) (lf 3293453)) (node (node (lf 86441664369572064459407374) (lf 1135001672419278892) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 882790196004290586) (lf 34638576148511) (lf 34638576148511)) (node (lf 1144036915530023070) (lf 7674737344151785357360) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3506491))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 1144034164334084150) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 6493947545257412608012) (lf 7047028805) (lf 7047028805)) (lf 16175177933)) (node (node (lf 1812111379) (lf 1135009369739460666) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176731369614) (lf 8855473095452583051340) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609439694991) (lf 8191147083631627206676) (lf 122609439694991) (lf 122609439694991)) (lf 17114783927)) (node (node (lf 120409073901723) (lf 6715389548831227346974) (lf 120409073901723) (lf 120409073901723)) (node (lf 94298575369917379513745432) (lf 693632414584619022) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 104576584825608357357895706) (lf 8117288053041151606810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490079)) (node (node (lf 8191075032088930599054) (lf 8043645201829859950636) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 999887084851019808) (lf 17114325175) (lf 17114325175)) (node (lf 15637979301) (lf 8191345264005464424508) (lf 15637979301) (lf 15637979301)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 864793387331960884) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421873) (lf 1044926379995193382) (lf 106115691421873) (lf 106115691421873)) (lf 62129454243913)) (node (node (lf 11610988683) (lf 918821194462494750) (lf 11610988683) (lf 11610988683)) (node (lf 26941055082509) (lf 1144027567532654650) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 7010456380421731205134) (lf 14698504387) (lf 14698504387)) (lf 2089199)) (node (node (lf 954846693886673028) (lf 1080976068271767557) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959857203) (lf 9298239993616737894484) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 7305631311597431685142) (lf 16174948553) (lf 16174948553)) (lf 139104999932092)) (node (node (lf 14832607381) (lf 7822284265248361283614) (lf 14832607381) (lf 14832607381)) (node (lf 9224227824150620029098) (lf 882786897469407252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810651) (lf 828750298272432160) (lf 1810651) (lf 1810651)) (lf 3440941))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 774711505958748292) (lf 139652204494900) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 891816086956720188) (lf 1613893) (lf 1613893)) (lf 16175145129)) (node (node (lf 10671480971) (lf 139649520541740) (lf 10671480971) (lf 10671480971)) (node (lf 103915460010125) (lf 9298077853035035983936) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 7010555459613533536270) (lf 112713566560397) (lf 112713566560397)) (lf 1085498367650955440)) (node (node (lf 2214797333) (lf 981901273039798277) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930775) (lf 137998776426518) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 8560081966206000955414) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 34636831121423) (lf 8855419026968287068190) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 891795196235792406) (lf 106115557187757) (lf 106115557187757)) (node (lf 6376087583) (lf 8560289137286418513952) (lf 6376087583) (lf 6376087583)) (lf 3506487))) (node (node (node (lf 598057) (lf 3408241) (lf 598057) (lf 598057)) (node (lf 7046766631) (lf 1144019870682710070) (lf 7046766631) (lf 7046766631)) (node (lf 127007486189767) (lf 1044943972181237830) (lf 127007486189767) (lf 127007486189767)) (lf 2056395)) (node (node (lf 10805715087) (lf 864791193073483830) (lf 10805715087) (lf 10805715087)) (node (lf 12819243151) (lf 9298239982621621616704) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 5903633724897170210836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 137455463973042)) (node (node (lf 50031738707987) (lf 1080990363466727526) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 738667311346778124) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973270551) (lf 891795195497594902) (lf 5973270551) (lf 5973270551)) (lf 3293455)) (node (node (lf 105014166282391) (lf 7527091331768779194412) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117051) (lf 999883786316136474) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832771233) (lf 999895880608448560) (lf 14832771233) (lf 14832771233)) (lf 3440961))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 15637881001) (lf 1144046258962169910) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 8117450174931155845132) (lf 14027399367) (lf 14027399367)) (lf 1941677)) (node (node (lf 10403094675) (lf 918839882200645637) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1144052857508429900) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781587041621250719886) (lf 8117450179329202356244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16510681272)) (node (node (lf 10805797005) (lf 1144008873955655710) (lf 10805797005) (lf 10805797005)) (node (lf 12416639145) (lf 792711606386950158) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 7674638252865355120666) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 1318945) (lf 8855355984270085161004) (lf 1318945) (lf 1318945)) (node (lf 35738356228145) (lf 828752498033885220) (lf 35738356228145) (lf 35738356228145)) (node (lf 15570862244) (lf 990899676335767620) (lf 15570862244) (lf 15570862244)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 1297071879269629968) (lf 1144030865128063020) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362592289) (lf 90166597976100) (lf 4362592289) (lf 4362592289)) (node (lf 108203214782563847118798886) (lf 999920069864292440) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 1417387) (lf 8043645209526441345082) (lf 1417387) (lf 1417387)) (node (lf 1663051) (lf 6493929531958414721038) (lf 1663051) (lf 1663051)) (lf 7584211047)) (node (node (lf 14161207443) (lf 981890280943468608) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 9298140911126400680014) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434573) (lf 6936669408524805292054) (lf 62127843434573) (lf 62127843434573)) (lf 1007675)) (node (node (lf 14832328853) (lf 139648580354078) (lf 14832328853) (lf 14832328853)) (node (lf 1531963) (lf 78071970070542) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 8560289133987883630618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3293529) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 918839882200645684) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 96763667742768) (lf 869299194305118368) (lf 869299194305118368)) (lf 1621357445551554600)) (node (node (lf 13758734477) (lf 1134993975837704197) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307602444) (lf 9298140900131284402234) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 6789122473134578204686) (lf 44535388872717) (lf 44535388872717)) (lf 62129454063665)) (node (node (lf 100615985488019) (lf 954876379760590926) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 1144040763819868250) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 8560009908611962896406) (lf 6107603027) (lf 6107603027)) (lf 1148555360443678910)) (node (node (lf 990895282853200012) (lf 1144019869072097310) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1548349) (lf 1044916484390543380) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 8191201133424225517600) (lf 14832804045) (lf 14832804045)) (lf 3260721))) (node (node (node (lf 319495) (lf 3211625) (lf 319495) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1135039055815114804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295802051) (lf 1044938474623098940) (lf 14295802051) (lf 14295802051)) (lf 909355)) (node (node (lf 1140973581) (lf 105562176487476) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486564) (lf 9298086860234290741312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 7010609502809062080526) (lf 121509793800333) (lf 121509793800333)) (lf 958515)) (node (node (lf 5973155865) (lf 139652204912724) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 138001058127928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 7305757412386998288406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260681)) (node (node (lf 34636696870927) (lf 1144040759793336350) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980123837) (lf 720660609418657818) (lf 16980123837) (lf 16980123837)) (node (lf 14967070879) (lf 6936804530807277813808) (lf 14967070879) (lf 14967070879)) (lf 3277113))) (node (node (node (lf 1646727) (lf 3359091) (lf 1646727) (lf 1646727)) (node (lf 7046832169) (lf 9298086854736732602422) (lf 7046832169) (lf 7046832169)) (node (lf 1035941177416278150) (lf 6936615359831718608908) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7584194637)) (node (node (lf 14026940557) (lf 139650190983173) (lf 14026940557) (lf 14026940557)) (node (lf 12819193999) (lf 9298086866831360507980) (lf 12819193999) (lf 12819193999)) (node (lf 122609573945543) (lf 7231844334202947633172) (lf 122609573945543) (lf 122609573945543)) (lf 974951)) (node (node (lf 14698143899) (lf 139654083772421) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925142) (lf 882782499422896140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422855913029654) (lf 8560280124589605617686) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3277077)) (node (node (lf 122606218076303) (lf 9297978762848117375020) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 828750299010629664) (lf 12819325111) (lf 12819325111)) (node (lf 14899871904) (lf 882808886963765308) (lf 14899871904) (lf 14899871904)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 1319071) (lf 1144040760732860460) (lf 1319071) (lf 1319071)) (node (lf 4362575905) (lf 792724800526483494) (lf 4362575905) (lf 4362575905)) (lf 135805324288167)) (node (node (lf 13624369291) (lf 105562176487429) (lf 13624369291) (lf 13624369291)) (node (lf 1400995) (lf 1144019870951145530) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 7305586271203111387150) (lf 13893214411) (lf 13893214411)) (lf 17114734831)) (node (node (lf 46732801122323) (lf 1135012668274344000) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817457) (lf 1144046260572782670) (lf 16174817457) (lf 16174817457)) (node (lf 114912858316945) (lf 8117261029244364079126) (lf 114912858316945) (lf 114912858316945)) (lf 2056379)) (node (node (lf 12684894357) (lf 1144014371513876510) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550600218) (lf 720657310883774484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 6789194540624220913696) (lf 51133398294605) (lf 51133398294605)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 801734203301724323) (lf 1080969471201902644) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13356277955) (lf 882806688678707256) (lf 13356277955) (lf 13356277955)) (lf 15638257865)) (node (node (lf 43432789794827) (lf 139648580173831) (lf 43432789794827) (lf 43432789794827)) (node (lf 95119232770189) (lf 1144040761672384570) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 7674566188674247294990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507191877809)) (node (node (lf 819742003801809030) (lf 1080977169192976462) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 93091568025198314593337380) (lf 9298240003512342544486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586579) (lf 6936723451720333836310) (lf 6107586579) (lf 6107586579)) (lf 8389533761)) (node (node (lf 18144022454295) (lf 1144026466141962270) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504365) (lf 747680008159674390) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810637) (lf 882793493800976416) (lf 1810637) (lf 1810637)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1144016572147777590) (lf 15503515811) (lf 15503515811)) (node (lf 14295867589) (lf 891820485003231300) (lf 14295867589) (lf 14295867589)) (lf 109412288176133264657432618)) (node (node (lf 2214731789) (lf 131948911951877) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 9298113881832055013440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 7674701296663068655630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 10805780629) (lf 1080983766396960858) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091751) (lf 16845135960) (lf 105015777091751) (lf 105015777091751)) (node (lf 120960574963908) (lf 8191201127926667378710) (lf 120960574963908) (lf 120960574963908)) (lf 3195149)) (node (node (lf 52231030431767) (lf 819749693805723692) (lf 52231030431767) (lf 52231030431767)) (node (lf 35738356244535) (lf 828747000475746330) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612367) (lf 8117423173124600873008) (lf 140202699612367) (lf 140202699612367)) (lf 3391803))) (node (node (node (lf 1384601) (lf 3506547) (lf 1384601) (lf 1384601)) (node (lf 12416524455) (lf 1144030865799151670) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 7010438364923710062604) (lf 5973286983) (lf 5973286983)) (lf 7315497005)) (node (node (lf 7674638256168252850316) (lf 927843786880041018) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855780697633505422) (lf 1144030867275546700) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609573945487) (lf 6936714443421567451156) (lf 122609573945487) (lf 122609573945487)) (lf 2023655)) (node (node (lf 14698111115) (lf 139654889250940) (lf 14698111115) (lf 14698111115)) (node (lf 1515577) (lf 1044912086344032268) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 6936696432321592819738) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 122608365592727) (lf 8855274919476792344620) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325179) (lf 891800693793931296) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 8191246184813662093372) (lf 811043) (lf 811043)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 1319057) (lf 918834384642424884) (lf 1319057) (lf 1319057)) (node (lf 4362477601) (lf 882796793074057254) (lf 4362477601) (lf 4362477601)) (lf 1108016365787996326)) (node (node (lf 9887797105876965343236) (lf 17046757381) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 1144026468021010490) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 5903651735997144842254) (lf 13893198019) (lf 13893198019)) (lf 16040911055)) (node (node (lf 10182981059645284720644) (lf 139650862735424) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8855301943827363070096) (lf 1144034166347350100) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14027432137) (lf 6789122477532624715798) (lf 14027432137) (lf 14027432137)) (lf 114852565098911132447113276)) (node (node (lf 14832607393) (lf 1144016570537164830) (lf 14832607393) (lf 14832607393)) (node (lf 105016045559963) (lf 828743701940862996) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853205) (lf 8191147090228696973344) (lf 14832853205) (lf 14832853205)) (lf 3309863))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 10773132748219717271556) (lf 1080977167783411764) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161600707) (lf 1044936275599843384) (lf 14161600707) (lf 14161600707)) (lf 1908937)) (node (node (lf 9961593097067841052678) (lf 1035922479140667397) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130304007577765) (lf 7600977398250670227520) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 8191093037137563779086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1085498367919587536)) (node (node (lf 2214797335) (lf 139651801792517) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593222676) (lf 137998105337868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698569923) (lf 7674638250666331865110) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 18144022421519) (lf 8855392005370522796062) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311925) (lf 1130506870629826582) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353229) (lf 990879885126467616) (lf 16980353229) (lf 16980353229)) (lf 3408183))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 2751782949) (lf 8043645207327418089526) (lf 2751782949) (lf 2751782949)) (node (lf 5302181955) (lf 1044942872669610052) (lf 5302181955) (lf 5302181955)) (lf 1941675)) (node (node (lf 5436088337) (lf 17046741044) (lf 5436088337) (lf 5436088337)) (node (lf 12819243175) (lf 9298140903429819285568) (lf 12819243175) (lf 12819243175)) (node (lf 52232238784527) (lf 990869989521817614) (lf 52232238784527) (lf 52232238784527)) (lf 2023603)) (node (node (lf 1269787) (lf 139652607549530) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 675616916563476492) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973368903) (lf 855766398478565398) (lf 5973368903) (lf 5973368903)) (lf 3162383)) (node (node (lf 88521357615255) (lf 139649519878188) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691405495) (lf 891797395259047962) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967087313) (lf 8191246178216592326704) (lf 14967087313) (lf 14967087313)) (lf 3522875))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 15637749925) (lf 8855473083357955145782) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 6936696424625011425292) (lf 5973352521) (lf 5973352521)) (lf 16175177901)) (node (node (lf 1812127763) (lf 139650459451397) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731336846) (lf 1144040762880344140) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609439662223) (lf 7231970434992514236436) (lf 122609439662223) (lf 122609439662223)) (lf 16577781943)) (node (node (lf 120409073868939) (lf 7527046288075924013086) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511025036863824265240) (lf 720654012348891150) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584816600607743361050) (lf 8191075029336124031002) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522847)) (node (node (lf 8191210140627843104918) (lf 9298023798844391161900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 1044923081460310048) (lf 17114325151) (lf 17114325151)) (node (lf 15906414757) (lf 8560181067388035842110) (lf 15906414757) (lf 15906414757)) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 918836583665713204) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421857) (lf 828759095103651888) (lf 106115691421857) (lf 106115691421857)) (lf 62129454243881)) (node (node (lf 13758472331) (lf 927828393717252126) (lf 13758472331) (lf 13758472331)) (node (lf 90671650296583557193433100) (lf 8855392020763685584954) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504331) (lf 7305604285601620901902) (lf 14698504331) (lf 14698504331)) (lf 1958095)) (node (node (lf 1237015) (lf 139651667558405) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1144046260975435860) (lf 3959873587) (lf 3959873587)) (node (lf 16174948497) (lf 7674566193072293806102) (lf 16174948497) (lf 16174948497)) (lf 1139548160517701820)) (node (node (lf 14832607373) (lf 8043645194133278556190) (lf 14832607373) (lf 14832607373)) (node (lf 9224227824150620029082) (lf 891794096724164628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455565) (lf 8117396142730743578656) (lf 121510733455565) (lf 121510733455565)) (lf 3457325))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 1080983764853276724) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 936852083230507068) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 893027)) (node (node (lf 13892706443) (lf 139649520558124) (lf 13892706443) (lf 13892706443)) (node (lf 130304812884133) (lf 1144026468423663680) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 8117360104038119899150) (lf 121510062301381) (lf 121510062301381)) (lf 1085497268139327664)) (node (node (lf 3825410069) (lf 1035944469373550597) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 137999447515168) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076869) (lf 6936804516513626652694) (lf 51133264076869) (lf 51133264076869)) (lf 3383707)) (node (node (lf 52229017165839) (lf 9298140884738121613342) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559227) (lf 82470016581654) (lf 12953559227) (lf 12953559227)) (node (lf 52232909873183) (lf 8117360116132747804708) (lf 52232909873183) (lf 52232909873183)) (lf 3522871))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 7822338321638029361206) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 120952923586648) (lf 127007486173379) (lf 127007486173379)) (lf 1663147)) (node (node (lf 11879456911) (lf 981884780365135877) (lf 11879456911) (lf 11879456911)) (node (lf 16040583345) (lf 1144046259633258560) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644899552838074382) (lf 6936651393026784149524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389566549)) (node (node (lf 50031738707979) (lf 1135033558256893957) (lf 50031738707979) (lf 50031738707979)) (node (lf 135802505322647) (lf 747674510601535500) (lf 135802505322647) (lf 135802505322647)) (node (lf 6375923735) (lf 8117459187627968741398) (lf 6375923735) (lf 6375923735)) (lf 3326223)) (node (node (lf 122606352326807) (lf 7600878308063751618604) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575607) (lf 1044919782925426714) (lf 12953575607) (lf 12953575607)) (node (lf 14899970256) (lf 8560280138883256778800) (lf 14899970256) (lf 14899970256)) (lf 3547567))) (node (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 1144052856032034870) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 5903624714399380570126) (lf 15638012103) (lf 15638012103)) (lf 16980484301)) (node (node (lf 12013707411) (lf 927847081589604357) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132547092496) (lf 8855392031758801862734) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092566125297806) (lf 8560280123490093989908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2015416)) (node (node (lf 12684894363) (lf 837756396002246686) (lf 12684894363) (lf 12684894363)) (node (lf 12416639129) (lf 828740403405979662) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 8191147086930162090010) (lf 122610245066907) (lf 122610245066907)) (lf 3277089)) (node (node (lf 35736342749201) (lf 1144026467081486380) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356228129) (lf 846766896543399972) (lf 35738356228129) (lf 35738356228129)) (node (lf 15839297700) (lf 8560280149878373056580) (lf 15839297700) (lf 15839297700)) (lf 3457359))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 10625612834976808763408) (lf 8855419034664868462636) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738222010401) (lf 990882084619517988) (lf 35738222010401) (lf 35738222010401)) (node (lf 108203214782563297027211302) (lf 1044956066809086040) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3178881) (lf 10403045515) (lf 10403045515)) (node (lf 11611234467) (lf 8486367067296275890234) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 6789077437138304417806) (lf 5302231115) (lf 5302231115)) (lf 7584211023)) (node (node (lf 12013756563) (lf 1035933474257108997) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1144034165944696910) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226540187664) (lf 7010456384819777716246) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2072827)) (node (node (lf 12684845197) (lf 7084369466302363254814) (lf 12684845197) (lf 12684845197)) (node (lf 33539064487979) (lf 990869989991612430) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224362949183415074970) (lf 6936714450018637217824) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 927847081589604404) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305052832) (lf 990888681689284656) (lf 869299194305052832) (lf 869299194305052832)) (lf 16175145191)) (node (node (lf 7527046280383705464964) (lf 1134993976576671774) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1144034164602519610) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140365) (lf 6936696425724523053070) (lf 51132727140365) (lf 51132727140365)) (lf 7583965233)) (node (node (lf 6715326495144419672198) (lf 981897977524863054) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824083) (lf 9298239996915272777818) (lf 12550824083) (lf 12550824083)) (node (lf 745555) (lf 6936714444521079078934) (lf 745555) (lf 745555)) (lf 1148555360443547838)) (node (node (lf 990895282450497676) (lf 7822338308443889827870) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 35738222026805) (lf 693636812631130134) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353237) (lf 8560136014899087638560) (lf 16980353237) (lf 16980353237)) (lf 3375413))) (node (node (node (lf 581639) (lf 3228009) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 139654083772468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 882809987213590590) (lf 117111747322053) (lf 117111747322053)) (lf 811083)) (node (node (lf 2214731791) (lf 112155286732805) (lf 2214731791) (lf 2214731791)) (node (lf 8707655931444491223180) (lf 1144027567935307840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 8117414147233648443406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974947)) (node (node (lf 10268893333) (lf 1035947767908483077) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 138001326563388) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510330785989) (lf 7674692293861860409366) (lf 121510330785989) (lf 121510330785989)) (lf 3293449)) (node (node (lf 52228882915343) (lf 9298239963929923944478) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 738675007928172570) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 7010591507102250238000) (lf 17114587343) (lf 17114587343)) (lf 3309881))) (node (node (node (lf 1253521) (lf 3391859) (lf 1253521) (lf 1253521)) (node (lf 7046897705) (lf 1144027567264219190) (lf 7046897705) (lf 7046897705)) (node (lf 1035941177349128326) (lf 8190993956846249820172) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584194605)) (node (node (lf 11879587985) (lf 139650191646774) (lf 11879587985) (lf 11879587985)) (node (lf 12819161231) (lf 1144027568740614220) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967751) (lf 720657310145576980) (lf 131405666967751) (lf 131405666967751)) (lf 7986798647)) (node (node (lf 12550627475) (lf 139654083944560) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 891789698677653516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 8560289131788860375062) (lf 5973385289) (lf 5973385289)) (lf 3293461)) (node (node (lf 122608365592731) (lf 1144014372453400620) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911309471) (lf 846764697520144416) (lf 105015911309471) (lf 105015911309471)) (node (lf 14765654176) (lf 8117450201319434911804) (lf 14765654176) (lf 14765654176)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 1144046258291081260) (lf 10805829777) (lf 10805829777)) (node (lf 35737953509409) (lf 828753597545512998) (lf 35737953509409) (lf 35737953509409)) (lf 128108608413863)) (node (node (lf 7453250302387237781643) (lf 112159246352389) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1532075) (lf 7822338323837052616762) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 7674521152677973508110) (lf 13758980291) (lf 13758980291)) (lf 16175194319)) (node (node (lf 46732801155093) (lf 139650862153733) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 1144052857642647630) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448521) (lf 8191048005539336503318) (lf 14027448521) (lf 14027448521)) (lf 8389566557)) (node (node (lf 14832378005) (lf 7084387480700872769566) (lf 14832378005) (lf 14832378005)) (node (lf 94905178115550791936065562) (lf 738671709393289236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605909) (lf 6936768493214165762080) (lf 68725718605909) (lf 68725718605909)) (lf 3211559))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 1135012667535654964) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 891813887933464632) (lf 13624713411) (lf 13624713411)) (lf 15638257833)) (node (node (lf 9961376916589078724614) (lf 139648581034014) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915460059277) (lf 9298239979323086733370) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827885064449117683724) (lf 8117288046444081840142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057856721)) (node (node (lf 819742003734659206) (lf 1080977169327194190) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93091568025198314593337364) (lf 1144046262183395430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698586323) (lf 6936768487716607623190) (lf 14698586323) (lf 14698586323)) (lf 25770721344)) (node (node (lf 18144022454287) (lf 8855364983772758523934) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 792716004433461270) (lf 68723570860085) (lf 68723570860085)) (node (lf 2072797) (lf 8117450185926272122912) (lf 2072797) (lf 2072797)) (lf 3506485))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 7527136373262611120182) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 107758784020548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958125)) (node (node (lf 3288473613) (lf 131950455947316) (lf 3288473613) (lf 3288473613)) (node (lf 11879669927) (lf 1144030866470240320) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898083468) (lf 8117423154432903200782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 111830139851395718072385586)) (node (node (lf 12416393365) (lf 1135026961187028997) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 138004279394403) (lf 105015777091735) (lf 105015777091735)) (node (lf 120960574963860) (lf 8560136009401529499670) (lf 120960574963860) (lf 120960574963860)) (lf 3244301)) (node (node (lf 52231030431759) (lf 837764092583641132) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738356244511) (lf 846761398985261082) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699612319) (lf 8117450194722365145136) (lf 140202699612319) (lf 140202699612319)) (lf 3440955))) (node (node (node (lf 1646745) (lf 3539315) (lf 1646745) (lf 1646745)) (node (lf 15637749927) (lf 8855419040162426601526) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 7305586270103599759372) (lf 7047028807) (lf 7047028807)) (lf 1974509)) (node (node (lf 1204243) (lf 981886979388424197) (lf 1204243) (lf 1204243)) (node (lf 1071961176731369638) (lf 9298140910026889052236) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967695) (lf 6936768486617095995412) (lf 131405666967695) (lf 131405666967695)) (lf 2023607)) (node (node (lf 14698373275) (lf 139654889177095) (lf 14698373275) (lf 14698373275)) (node (lf 35737953558581) (lf 666610816820346894) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961290) (lf 7010483408616565243930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277079)) (node (node (lf 122608365592719) (lf 9297996777246626889772) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866527) (lf 87967574720544) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906709701) (lf 990895278289256508) (lf 15906709701) (lf 15906709701)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1581217) (lf 1135007169977434164) (lf 1581217) (lf 1581217)) (node (lf 96716463925156082222497824) (lf 891803992328814630) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1108016365720617126)) (node (node (lf 81000834017446539126980612) (lf 864777994168942597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8855364999165921312826) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 6493947546356924235790) (lf 14698537163) (lf 14698537163)) (lf 1958119)) (node (node (lf 14295408787) (lf 927853682484691020) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 9298194957620464107604) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 6936696430122569564182) (lf 16174948557) (lf 16174948557)) (lf 139105000063196)) (node (node (lf 12684796045) (lf 7527136360068471586846) (lf 12684796045) (lf 12684796045)) (node (lf 103916399583387) (lf 846758100450377748) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 6936804522011184791584) (lf 14832853197) (lf 14832853197)) (lf 3326247))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 11611185315) (lf 1135020364117164084) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 855787289937690684) (lf 14161633475) (lf 14161633475)) (lf 1908905)) (node (node (lf 10671497359) (lf 1080958476085460997) (lf 10671497359) (lf 10671497359)) (node (lf 103915728511117) (lf 7822338327135587500096) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 6936723447322287325198) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919587504)) (node (node (lf 3825410071) (lf 139651801792519) (lf 3825410071) (lf 3825410071)) (node (lf 1499191) (lf 137998239555598) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 8117360108436166410262) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 34636831121431) (lf 9298113863140357341214) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723839311917) (lf 855766399216762902) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 8191345248612301635616) (lf 1826911) (lf 1826911)) (lf 3424567))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 3288670247) (lf 8486367065097252634678) (lf 3288670247) (lf 3288670247)) (node (lf 6912860231) (lf 108858295648326) (lf 6912860231) (lf 6912860231)) (lf 1958091)) (node (node (lf 5436219409) (lf 17046757428) (lf 5436219409) (lf 5436219409)) (node (lf 11879637135) (lf 1144034165005172800) (lf 11879637135) (lf 11879637135)) (node (lf 52232104501263) (lf 8191345238716696985614) (lf 52232104501263) (lf 52232104501263)) (lf 2056403)) (node (node (lf 32437673615379) (lf 139652607565914) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642841239) (lf 693631315072991244) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376071239) (lf 8117423158830949711894) (lf 6376071239) (lf 6376071239)) (lf 3211535)) (node (node (lf 88521357615247) (lf 6863008545114027376684) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 84669039837210) (lf 12953575611) (lf 12953575611)) (node (lf 14967087265) (lf 8191291214212866113584) (lf 14967087265) (lf 14967087265)) (lf 3350935))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 12416589993) (lf 1144040761403949110) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 8191075021639542636556) (lf 7047159881) (lf 7047159881)) (lf 2072813)) (node (node (lf 3422740499) (lf 139650460065850) (lf 3422740499) (lf 3422740499)) (node (lf 1071961176328683662) (lf 9298239989218691383372) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 846758099712180244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577798329)) (node (node (lf 8043618172539877081226) (lf 8855211861385427648542) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511056563710617518104) (lf 738668410858405902) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 104576584825607806998102042) (lf 8560009910810986151962) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178785)) (node (node (lf 8191210140627843104910) (lf 1144019870011621420) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371810785588751548574) (lf 747687704741068836) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15839592644) (lf 1044939574134636606) (lf 15839592644) (lf 15839592644)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 1080966172666970164) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 846773493613166640) (lf 106115691389105) (lf 106115691389105)) (lf 13282160193960348811304)) (node (node (lf 112711552835723) (lf 981871589245796382) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651620) (lf 9298113878533520130106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8043708269824413548682) (lf 8117261024846317568014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1974385)) (node (node (lf 3691241495) (lf 139651668025420) (lf 3691241495) (lf 3691241495)) (node (lf 12550856883) (lf 1144052858045300820) (lf 12550856883) (lf 12550856883)) (node (lf 8855378520966094717072) (lf 720658409657204758) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1139548160517701820)) (node (node (lf 846764701211852940) (lf 8486367051903113101342) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150619963546) (lf 81370504953876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 8191183119025716002848) (lf 14832853205) (lf 14832853205)) (lf 3506477))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 1135026961187029044) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495683) (lf 103360737509436) (lf 13490495683) (lf 13490495683)) (lf 893003)) (node (node (lf 13892837519) (lf 102258474123269) (lf 13892837519) (lf 13892837519)) (node (lf 130303739076749) (lf 7822347334334842257472) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 8191147080333092323342) (lf 130306155323589) (lf 130306155323589)) (lf 974965)) (node (node (lf 5972893717) (lf 1080980466318344197) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 137999715950628) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076821) (lf 8191183113528157863958) (lf 51133264076821) (lf 51133264076821)) (lf 3178761)) (node (node (lf 17044242358287) (lf 1144034162723471390) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107373) (lf 990874388038123542) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 8117360117232259432486) (lf 6375989279) (lf 6375989279)) (lf 3178809))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 3825541157) (lf 9298077847537477845046) (lf 3825541157) (lf 3825541157)) (node (lf 927851487757353094) (lf 127550328954968) (lf 927851487757353094) (lf 927851487757353094)) (lf 1126030764565676202)) (node (node (lf 14026940559) (lf 1035927978913873974) (lf 14026940559) (lf 14026940559)) (node (lf 16040468623) (lf 1144052856703123520) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300615) (lf 7305586274501646270484) (lf 114912858300615) (lf 114912858300615)) (lf 8389566517)) (node (node (lf 10671579283) (lf 139653412601861) (lf 10671579283) (lf 10671579283)) (node (lf 135801968320663) (lf 792710506875322380) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986536471) (lf 8560226081394077073430) (lf 7986536471) (lf 7986536471)) (lf 3178773)) (node (node (lf 87421577519247) (lf 8043600165833586163756) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 738678306463055904) (lf 12953575583) (lf 12953575583)) (node (lf 122060556337312) (lf 7674701319752812838968) (lf 122060556337312) (lf 122060556337312)) (lf 3178821))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 3959791659) (lf 7527136375461634375738) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 8191020979543525720078) (lf 14027399365) (lf 14027399365)) (lf 16980484269)) (node (node (lf 14161191059) (lf 927847085414924352) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661736) (lf 9298113889528636407886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092566125265038) (lf 5903651740395191353366) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1900728)) (node (node (lf 14832378011) (lf 864777994169122846) (lf 14832378011) (lf 14832378011)) (node (lf 12953526441) (lf 846754801915494414) (lf 12953526441) (lf 12953526441)) (node (lf 122610245001371) (lf 8560081968405024210970) (lf 122610245001371) (lf 122610245001371)) (lf 3326241)) (node (node (lf 10625612834976808763408) (lf 8855364991469339918380) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592313) (lf 855774095798157348) (lf 4362592313) (lf 4362592313)) (node (lf 1892455) (lf 990900775847395398) (lf 1892455) (lf 1892455)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p25208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3db27b2c7011ec93d863808f609d9b1c2c7664f258cde3c9279bc6751e6d3dce3848f728e631cc40074f758e121bac7b9c5c70e450226044865e9ee3118c21a86da9b8b37146cb84111b1d371620984151b893dbe0d481a30102029a7b6c0df09c63d9a7b5c4df086611827b4c4e10ba53d9e04480c09ecb1c0c3828aa49ec718c437c4f618e062caa7afc4131b253d5e1be8f569ebb052c37e4f5b8daa1be27acc52f0db53d5e1bd80729eab012c026836a9ae735cc69081bf195d3d4e377837d02460d927a8c4571c013d3e186837907ba085c21447cb842210a239ec73d0f953d363758ea29e970dbc08f8d3c9e931eb43cec8610f393d1e2458e189ad7345465281bf1ad53cb631586ed1e593d16154865e9e8718ac34586b69e830fa479747fd90c21ff279fc3290db53cf636a86fc9e7700e401e8f329e7309fc1d48e8c9e6f00dc01d8307050a0b1a79ac31906de0d02799c5a90aa538ce71986ce9e2f017478b80989e63145c35a4f2f8d1a1c92796c68b0c293cae37586f88fb338b43ec468f8d1e144435a4f298d220c3435b4f2786f21bbc37d483b907621cc3fd4f258c6217da791c5c90bc902ce02080b28e8721c43a1805c9e43052c039476b90ea1daa781c1511e05219e43d88670d9d27a678f89e9075e274278fc3b10772286a786c2011e1a1db278ec0d304111d8643b8760904315ac41088711e293c6e4ea83af13e13c66238856a9e2f3c143a04f158ef60822738c049009a0bc23a6ce710e993c4e53e83cd15bd1ede43987b690d321cc43486ce8f5321ec3d44f1190e22082787c7770eab21d43aa4f0d90e21dea785c5b70bc93c263bd82009e0f163457d4f0590ee1d32781c0e700e53c061d588c09dff03a40394ef98c623be277ec05d04661e0c3a04efb8f9a1ed23a2c56b00ba1d144114ef98da21be23c2c8710f093bde36886fc9deb14740394ef3861a10a2778c3070e3f1a4417945b38e0e16cc38f4eef886a117a776c36b06c604040a581289dbb1c2c2c285830cae3b72775c435085a153270ec3bf1c393ba61938325091d3a8e384869b1d453b9e381831d02b238942b887d58faa1f744184ee58e121bc434987249daf1ba476b4e8b8e0e3a2a762cec50e49205e439881690a31a1c282864d10a213623ffc8350ffd3b8e3ee87d4907b218441e43e38b960f8a748c64d1d221f42770c705063a0f4c1c44edf9c5a21e276ec6d30e553a3638283cd1d191b3638283cf02b23b6c1c5864b0d993b6e1e78e168fef22143fb46078bd2181a76cc0dd01813b5e08f83449dab115c3014ed38ce21c62768c48d098d3b3e24080729d9b1244297859d0b0d3a7e3868e130742385419283271d3d3b2e100846d1d931df4763c74500b9384e386865d05260a5470947c390e21f0a428c85110f61fe23e3c8330f8d158e29385628f331c341f687288e7b1cf43cc4ec58daa0e6a42ac8550c993b0e34687229d4f19d424b8ea69d831a441774e9d8e1a1b6419283271d3a162275ec70d1d7a160a75fc70d0b3605bc2c285830cba3af636c83a29d7719d428b84ca905f1c34147882e9d730a3c32f44fd817e13f275bc44d098d3ad636c854e9d631a047584eb385120efc758c0a50591209e44288269d5f16cc38d4ead820204ba747c70d063e3a3a755c5310a6600b2754c70d0e453a9e347865e9d4b126424a802c9d470fb4392484f8e7a213c326482f87ae0e7a39dc73b105d3a8605282ca905321ec4144e9f893a3a7624d802c891f124c247802c9c4f21fc3f9c8610fe516ae2d58e269d3717240fb4e998a4a16342b74e5d8cf6397274bc8731075386e70d864c8c0f115c3034e95907a218440c4e938c9a20b4748c86110a93a3e1f3839a9d1b0c741c44e8b8b4e1c5a744c56f09623a1e41388850fd93a163f388429d07209c44288789d0303e408d4e7f8d2e393a73ec3fb06e539ee1bb805d0f8a1d1642b87449cf310b42304e77807a021425d80a69ceb0d3c1c14e738ec239c643b87789cdf03340ff4e6d81fe03f436d4e0f8dea383a735c47b09ce147a734c6a70a0d399e01c814f00e53996307847d1ca9398e110823a9cc3013c219848d08bd13c6278843308bd397e23c847b098d397638682890cbd39560268e549cb7013413680729cb31a6c1fb457f8afe197a72bc2850d02124432f4e5584a200ac2314e53809e11f40394e518e121bc436d478390ee1e0a727c269009a088412847e790ea1f9a726c7090dd63902725c5e10bba084c10a8e498a2a01ca723c20d0b961782722c7011c8615cc1c588270d8a1cf443c87149c871c043e587d30e7a1cec43c882f0ae215cc361863f0e29390634d83e10e491b3636685749c7f1c1c33b87189c7b1c1c2d783c50e3538ee1bf838100e538e61bc83dd084938de24180729c6b38d438a88790e7a1f2c43283890c921b3a71ac63d0c821b3c1c48e3390d221cc3e74e318b2a1782717c52f0b2a388638585c11c4138b644287ca9c2338442c44e2b8e0e19fc1e387189c531c2c24885869c4f19f438e4e2582b20e42711c11f03a1388624b85809c3f11342fe47cd90f61f3270ec289073d386e43d885087c71c241f187289c331c0c292858f0add385e3818159071938562c386d90741384e2c38e118a6a14dc0164e0f8d2e093c30b4e0d8866119a705c6f30e553826033806d0629) (q (ReplayFast.packedGroup 6 0x2a422b1ce4d0ac62cca443c6ed0c2d158e7268b291c9a174c2688f61086a0fe44e4811f0dd2149c2d485ad163a2be436e88471056205c2b2856308da1cbc4438a4720221f9c18c85ff08b217ac43450158606109a809c30307ae109a808ca47165e403e18c86df2005403633487149feb0c747fa43db877a0f6c43a500b8cd23e42804c11f08ae1592093c147024d401e33589faa00b0ee438a50038bd21b9c434500187a62ac27ffc5270ae13ff6245848915c53fee13f83b11dc138560ac831d1c293fe60528681050a0c0c1644ec99d9207fa7fbc31d1dad3fd618c8a1e9c2b38542b8864910a53fce32e82c89fe3047c37485629fdf0c741c54fed9c860e2a7f5c77510613fa63d886ce90eb1a6c14788749fcf11042a64a63877e298a15ec2bd0cbd3f960a481269fc719ec2fe4fe184fe0c6c1c74fdf8d3a197a7eec28907353f6e24885a10b0d3f6614783a0931305440394435931210d47e68a7a9e2f124478b4fd78a16165c2f14fd58b3617827e2c6ed1f893f4e2d485e09fa318a47b54fcf8862113a7e6c6f10d261c8a7e5c3d71f2d3f2634080a509953f1e370886890071f744014f7d877a20ba21acf7d08693f163148fbe9f8716a42f34fc18a5e153274fc16f1d3d10d621a8a7a9f7f1a5c3094fbd82de0ef474f4fbb902222027dcc4910b2e05bc2c34fb78dda3ed631486f8886b170c21a4fb3885a117a7d8c6cb10d910d64c485d30de2394421a4f5b842a179a728c62d0df110d634986f10c52184c22f84351eb639427d7c14f07053eb610b85e49f5719dc38b4fa98c6a1be27d3c679089217da429c73b10a53e960a58126931329ec4c48f809f47144c2f24a75843638ea531c2890741262653a898914c629ea7d0c2770705298e2db85c30b8e29bc53186890bd21b9422b8f9b10ee3e7e30c8f2a9f3b186437c4f9b8916149c41c883f10521ffc40d857709ba06fc2b24f998da616a42a74f7385e60bd414682508b4f169c7b94f97851e0e6a7cacf910ae53e4e18d838a9f233a0c38a4f8f8cd61c527c6c5ad0bcd3e2e14783bd07351676297859d1f1311342a64f878e661d5a75bc50b091a19e42d28eb69f0b021c0604f838a16123427b4f818d363dfe37587228b570f142d54f7d8b8e29ea7bdc2170bcd3de6185830900e53dde30c86fe9eeb0f8434d87289ee70f1438d4f6b8cf211342fb4f598cee3a2a776c48b1dda38627aac7fd105919f633e85b50e2d3d0629385911e3f12242b74f178b2e1602781c6991ee53bb641687fd09b53b9e33b8ed58b5e1c5a762c5251d43122c2b7430f86260c3c0394e998202049a744c6990e4539f634c8f748ac31fec40b856089f3195c27c4e7b885a118a73ac1411cf539a63988736908f12244234e63805e3c5a428c48710a1392e3818e889c6b16b47254e258e0238d270ac3d31dcd38467aa8eec910b1c2c708487b8076398a43bc6e51da921d63848ec490e7098c73e487188ea39a2437c70d1c2921b63828e2490d70edc78f48658da61bf2430c70b1eb1217e3848f4090af09dc7814855829639d2424c6811d41211e3818e98871b1c141c646038bd2180a119c033046508d60198234887b00d421e4097805e025a049c02f012502560178094813300bc04c412180860482089c031022502be02080ae8163010405840b5808202d2121c045048509160228244848301141204247808a091a08ac03102290446018811088b3011c22c46058bd218123f7c87b0fdd202e43d880a8e8f22143a34837910a20da3d9c8850f65003e42b800e8f27215c3c9478790ae1e1a3a8c8570ea120d642b88488f4b215c3d2480590ae201239ac8710e691fa643888468f2321c43c8476d90e21db23b1c8710ec51f7643887e88f7b1f743de47b18fba1ec23bac7dd0ee9206e41a881a902320d440847f5906a1fd23b9c8350ee521364308854901b218442f47ab90e61eaa3f2c87310191f5e3eb87e490971f5c42648078fae201a3f5c7d70fd520ce419884a8f2b20cc3ca478990661e22399c8770e651f8643b87e08e6321d4398478d90ea1e32367c86f0d9d214e43686ce8e9321ac367474790ca1b3a326c8530c9901763a4805c8e831d1c02e473f8e82017239bc73f00b9003e39b800e8e731ce400747358e6a003a399c733001d0e26382838887231c141c8438b8e0a0e2a1c7c705071d1c5638087148ae71c0c2b945778e0615da2b7c7030add15c638185708aeb1c0c2ba4f67809e3daa797c0491ecd3bc63848f2e9db3012476c4eb38d023aca777c04f1ddd38763868e1c9da70a1477847078e0e3b4a761c7091d851e6634d87989d5f1c1c7574e8180723a0273cc04f1cf13ab60258eac8b571c1c2d544f1809e13c2732c26f1cc939063848e4084a301341284463809e118a233c04f08cd1186027846088bf013c22f4465809e1192706c04f1c191c9e38487268e4b1c2439247298e121ca2391c7090e451cae384872a9c171c2470545858e1616122c1c70b0b050e8e38683a28b131c2c2c445818e1616022c3c70b0b0d1c6e383871a8253012c094412b809604aa097c04b025d04b6025812c8183012406040a7806e029a08dc0390235049e0258126847700ec11d444f807a113a1cdc70d07350e76386839c873f1c341cf43a18e1a0e8238ec7070e391c6638387188e2f1c1c38b4f6d8092) (ReplayFast.packedGroup 6 0x21432f50fd806208243bc877b0ec21d0c003811090f709a443d50fb837e02ba82ec1bf20554136018905c81c300dc07080728987130c82644e389c613be277865e9e1b1a7427b4f079e0e2caa16fc2d305be197a25cc0e50972021405342a58536025a14ec29d0c820a92300c04508de18043a087950489048609a80f5035a3c340904f2f820a04a2279c4f31e5d43e613d82730bf143de0698ec881ef03d407b885390a615d2739c2011ce6044287ac47909ea3eca71bc0eb1c6d152e23f84bd0a96113a38cc07b015d0f1e1e38718a1e704cc0788120a1e31d9408842cb807600dc16550ef819a43b603c8092a1cf033403c90e6a1d721343e8838ea1d31d5405750e7812643963a68200a1c71ddc3b58120a1c3192c2ba50df89da414a86ec8330e81436e188827b0d6d436624186f8a1af0c1c35b50d584f60e0a869c8311dc60e2a868c3c70e39433e0b6816900591f1e3a087c710e54336327865505e5432e33d85f6a1931dec10350c784da0942740c1471d010e6e1928293073543162fe82750bed430e33c84430bf9430635886ad0cbd3a760b988851d3942fe24885970b093a760b982950745221636c8e9c852b19741498295110942f62938576a1771aec21186fea17338ec039863b0dfd402e37783648d7b3d042c8900a8d771af432786ba9e6319cc79848778bd221da85bc1c9194d42d60a481288af31b642bc857d1c260e8a859c6a109b142c618c86e90e8d42be0a5812c9d3b162424e8e9c9e2b1d0c78a4fdd8dde3f72856c67b05913f763868fdca157033c17e80931e0a1e82854c2fb053d3e8e4268748841f083c7d150a7a0a20c647f450a58b861c8a851c7fd09b1408e0ac8ed68d8b1b1435f87b72045428613f8388a13f11347924ed18a163b42839c16f1d99406e839844e9cc3118c22f8e61203542760958103820a040c36d509b891a1a7481e44cf8d2e0bba264c4cf0ca6132284cc32505260e8284bc023014e425611b90938cf617e2848c02f01a21cda82ed05d0e7d13fe35786ab0cbd13e627c84fea11f41e43c0508d82420034120508ba1060442844c6d30a9d421e34d83f50e5142163278657099540f6340903ca1071f5c3b4508188de1d0a83fc6f50d2e093c30a507d8ca6197416243698972130c32f436186d21b541b0507b907a1d2283cc78d048541de06c904ca0eb071c81581110ec61d62839c50b08bd41c608386daa0df03c4088506d866e0912835c35506961b6a834c23320cf1e243a950658f0a1d3c04950638ea20442830c0f30221417e272845ea0bb1d84088505b88c2189c28f47678f121d9a82cc78d0489415e19e821d048941567828756816701dc059505380fe0364060505186320dbc1964ecf807a3b3a827ca2f13ea0eb454549d394420ea44e949ef87660e9c4f7504d80fe029a825c5ad1f9133b605f83f698d333bc676829b18d1412629c86daa08f149c2918b12a08b03d4090502b80f602c273dc53f022127a61a7812c8c4b1d044198624939f11e473d486b93d221ac1d583b5139d0fa62cd83e8a053134c2b24875863e21d2811d029068540760a4812c87d30fa47a68b28a0371a5432f4ca9837e32a22b1c3d10ac5406618c9002a01b0fb480c4fff8dba40327f5c3ed051e3a8c36a83a2873b0c7c1ea839c9f1f1b747c747518ea21d9276bc31b074e0e2a1f4c5af07d121d61f2828f0745158e08f86e92075101e1f6887487d3158c2c583e91dae3ffc557882b10621edc7718b330356171c585848b20720f3c0ac831d023e1ba41c58feb080e0d0a76bc3e91dae2cca7fac31f07ca406a76dc24f06d53b5e1f4858b0356171c5858527091615bc4158817203a047c374856508ae2cb43788ea287d3158c2c583e91ffe20c439d8ee311023b5c5588edb0d8a05648114edb8756410c76d4ed787d23ffc41588170f6e158c2c581ab0b8e40e41e89017152e149c08f86e90aca114422b8aa90de21a4c30b823d1fea3b5a1f4c5630b160fa4815502d820204a21f4c3e90ada06ac816503b86de0c641a1501b851e406a80bc3d102b2405a818c11f0685408e1d583cf1fd9405e1d590229fbb0c7c36d45638ac62b742d78fdca023192c1c84fff8a4e162c2b8856f02b2122480b4fdd835615b48088f8b8dde40c270ac31f07aa3e2a56dc3bb1fb9158e2c5903b0ac6411454481591ffe2b6c81d8563208a2a240ac831d07a620c4771838b074a38fa56dd03b0ac62b6c81d85630b16411454487030b522b2c29386e90dba3852822c5af2076158c19b856d035640b456d4563866e06ac2b685af0ac5410e3208714a0830a14164503f850a0bca81ec2850cbd40ee0d59039886a40de37983f30d361c9281ac0cd013140ce0ac838e9c831bcc720501d886a0fa61f4831f0de6407439250078cd2401a818c3790df940be29285709d531a6c7544feb9fd615ca816d0110b163d3456e902b8b5216b458e8af90dba19a4423873b11021c541da8a46a0530db437e5019851e3a8c43a86d503120e8a808d0110ac63dd45994feb9fd60742808d01120322ca2813c7bd0d9d4096181842aa0470c747f650118ac640447ba89c8a02316a480c84350e022c7429285ad15f2211c41588172022047c3748565204311447e2501f8c8e15ba802c6df0cd6401280ec65920370e8c0c4839aa033158c7ba50178b5a))) (q (q (ReplayFast.packedGroup 6 0x34fe6538d1703963692217c42f093d330e6578d21039636da652cca51a9a06f46444ca5837206d46644c87990e367c68a81cb1949321e6618d3f037a321a675c5ad014a06a263eccdb19d6072c63e51b78a4a16f42458576910b06f46424295852a22141d051b58746196432e872b23671b4c2c451b18a4a12242ba51af891a13f28d6c62923571bb430a4da38352038c7b74cc7998e368c0da8d4aa27f0f9489f519b9b9e466c22751a9885e113a8d3c6291f8a17e42fd8479085a19e422751a58cae16228d1c24f099d3b6e37a8edaa34314942ba519f809601240fc519d81d60c5221bc4370a713af675e865d0b093b661778ed905ed466e6e78071090208ec2fc51998cce0a828cbc4c9099600f4247519581ba0c528c9c5c9017e07da6e7c5fd218a08ea0bac31f10ea05d429a8e11049600b2678cdd919e215046e744fd8d3a13f28c8c28f07d60e8a8c7c6750d71463653683d31371462e0a58128a3132a841e68a6ca30f03e40945185863a05642938e331fdd3bbe146824b045913c683f8e0f08fa3bbc2788586a30717148c0c59b22fa433c2c185850a6e45fe24e802ca2fb14d424d8580a2f7124405286810999392628c8e48a1d71c1487551798dd61c928bbc2850cea197a8bace0f20fe45ce23e845ea2e3142c246904aa2df166c74f4f95891216447ca4ef58a363bd28b6c21107be109a87ec31b075a4282296c13b21f903de29680f6811b196c046510b826a442a300c25b0c0139ce09d8e72a03711ec80d4f9b8b7a3e6a7b8c04f1ee1214633288509c971224725505b88ee416a87dc07b21f544d60a591349a8711dc6a14115827a045277fc04b1dfd0a9606782a4a1b719d486d501382760442107c5c9041d0fa62db83e89ca31bb47284fd78b823f5a438c3bb2025182606b887088c311f423044c388fa182206cc0d90985448e1379122a2d7053c08d48778d1221da059c0c5016527a60a589e8a00f198c8034ff987863fe242fc6f310bd3ece23c8fb29ecf11ec7b34e7988f239e28b4c69d017e0bda046d071011a05da661c1b50372330a774c48f1dd2059c1d05167860e41028b2c6eb1d8518ce3198fa6a2c71f541c751618dea185a8adc27104750d0643387b50681456623a80d70e6d455641a8822a2a711ec2728464a26b0d5409551058a921b6a874c69d20a5418610e823288c3183c2304f8581be13b40f28f8489f71a7427d4e7b81e604fc73d505b84ce351e0a287429a8705142b54d2d8cb21974280405580aa350c2388d48822b0cac08a474d8e9a082266ec3df05d92ed634f851e8ec71054104474b835e1c6202ac0551a8a11b46a444bd88260822234c2090efa1e9417e40598c9e1964162405588d210b46a380590a76113c25e8d4b00aa34148ad8cdd0a7e352202ac46900aa351c21680590a76113c2608c6b00f2128404a874b0eaa418473c85ff0e9e1e448aa8d2700b6352423b8d2d1a9d01668a98d47085a11a402c876318d60394260905a80b30164234842d1a8e17bc3048bb509be0a3432f507581ca44d202cc469085a351c2f78609220a3414027803d00b201545da876318d6039426090ff223e00b482d80ef022e134427284e919ba353483a8c888ec711a46a391051a0a4554693805500b601e43b184a1012a1d3c3a587910eaa418473c85ff1a5b183c696821d0485418626884e509d235348ac8c888ec7441468280791a8e4554693804f007a016402a90e909a213942748d4d1912071c05887590eae1d543b18f050eee418466e809304020a6c68b8d2f029a38de13c8e36a1d310b42348d4720b603a406f8d17191206bc874515f811a022c32f515b88d210b46a38bb51a9211dc6a785ef0c1203ec027803d096e457a882d15322b6351c216804f007a11a45da8609220a17bc8afc65f01164576146802ca2b7351c23484df1f65455e25b84bf0cbd182630484e708c144162168469176a44148384d47a2ae351a8acc1c70161455e23a8d48a2ab17cc8a9cd4908ee353a874c07700b2015487482008a9710b42a544ad8cd212242c884ac9dff052477f5151863a0d1477d8388a29f192c32287fd107a13643508602a29b1a6c1fa8724a29711ec2305149a29226cc2dc89bea29316fc2dd8b06a28f1c2434d865e85eb19c474542ed85ea19641765145966229f48a1c62920fd0f5618f83d515b5450611b822ca27f0c7c7cb513d81b63e1289dc6d30df141be099906ea273113c88f842f09ed44de33785f8a26b13040535133a1ba1882881c45f2206118a838c10920e144c6253912f80ee44ba70fc6791c3d44be0628094a25b19e42fc42ad855a197a872d0e50129437e0f590de859b11ec166512b9d8e1df410044efa0a63db427751298eee0802166c4e908bd0b0e16186550599449e1098152a24b1bdc36d51238c1e094282fc47b20bd4486865823aa1c7438c0ff511f885a11e4227511d80f2025288dc27b00e544662cf91178a5e161a88ac26d070540b60ea902ca22701dc06280b0a22318c433786b6a21f040c094435d8ef208021abc35706ba1b6a886c7790411442e0788e72868f0d441a386daa1d343a43bb48af8a5e160a455c8af115601ca394c6990e5142060239080a213004c00d8072a20f089419440118022006403944a989520252882c6ed08c5440e34a8614a20304ec83050ff8106) (ReplayFast.packedGroup 6 0x4aac5564623a1ba188a838d15f20e14ab608c8552a55718c479548018f7a2002264c44d09924314724511b8906446a954c52f0b2a1602953c5c50bc14a9629791a28ce319c476a433582160cd2115c22b0651423618c86e110cd1db63b6879121194a8e03b80aea5430ac443d529f8ce21c5a94ec6ef07054a6e1df839ea533058c8c8429d85f20a72915c5e9214d1c7638e85a324550e7e1478163073d4a5e0b785849fbf0a3c7ef52958a4e16e475051e5a3ca21e2949c5b90d794136078904ca45f1224426501f875e0eac51843118622407a8f2c703245d3ae63868eb8a3c319e48f050fb819243ea8d1c59b23c921be1ee91a28e3b168c1e0816f0e3a21ba812c3c3204916662cc87172523170c3278653251f42943698580a51b400c326528b8b263bba80ac3c320294a2634d83e2a50f491c4fe44538b86421a055c4870a0a1a1c26d84d9015602b422952858786497a868c67f21a14a0e292858f040a1c5431e863f10d220ac70c52818a4a163c7444ebb814a3aea798c6911e6149fe415883110d23b8c324838ea48f19ac923527d8b863c5a93dc5cb210d3dd62e18f74a4f30eb450852778e463964393507d80de41f292ec3d30721487e33b921e8e3b194c38e507d80ce147a744c3d31d1105762db815c9ce305940f946b98cea45dc1428f37060e39c435b86b924ba41f20aec15502b940463e688292021435e33a869121ad22be2cf88aea02340442bb52758cae1332939c70504fe199c42652719eda3b4a937c5110bc9475e08f89bc9cd308448eb445388a639a2936c30d0f970f7c3e5526b850a1a4418382eea4d3197417852658b364992933c5e9048549962e085e2a4c70a1417852618ca6195c35b42b5842e109a153c2a7056a197a92fc30322d9497613a8ef4a4b7145c35d5259861a45b292bc45109b105762ef81a50a060572263c679091e131c01651d787be464a856c289215946ce0a3812a898f110c26350e18d221ad2744c31d0e06056492291d721c117362e6849723663a2292acedf0711491e1d88ffb1dbf3b7c38a521b8b76491a86dc65705e13efe0978ead243512c613b8e66840717dc88f8fbe82bb0244258415b82b60574101501f84e6016486d4203801e080a102c87d10f221a4413901e84071df410180510409494e3378f28a4a3040c097524f85da09bc7b9524da0a63e14265524b829604aa870d0e107214926382827f1b3f121c6cf524787a60c74382852502b249142bb886d8c96191c719886ca48b0f4c18e8159239d490e18d8332a48320ac2b74e178cba0bca441c1590b1e385c3e98ee30e76220c38a863f234107e605f81f8a47f003c3be42c98cb20b2291ec24b06c5162636c9187093616228bfd17d22fe16020b6c16d093a162291dc6750591213e2f4884e873b0ef41ce47c784c61f1a8bdc5a122f5468e1428303234548e67169032a46f068c0d4808102ed48d606d80c0a46705bc53151df8b2638928c3c32123bd0b2e32e849b093a0b2c0164d31828e461a65dcd911a6206d465d51ef879e47ba914c7050f9a48a2918c24f05d945768ae85869d731a4475c409780ee031404b51778d2245da917c5e90916213a916c7090d363ae272bc7090d36395a744c5cd1d1148ae0b78e12a36b173c1f7817323690e5e1cb865ea45348544335023879e408a913c3cf071148960b18874a44712447ed915d8a6a14dc8ae865e9b57333c6ab81b51b5548860ac91b0a3ab14948ea521f807a00ec2fe521d83860d0a90dc5371fb5483e24884caa0971244825520984ca44aa8ecc5930b1e2bc2777c31d0dba48220fbc1650b3617142c186d9217e0834907919f03ea47648c18e810342068c15d8eef03ed46be2e491aea4331b7438092178a46474a278d17509e245f290ac6490d960e22904c523241107de2e291830b3605941068027217e464c0fb81f5016e04ac2ef806f0a3d484e08e823d06d548462dc8f46a41f00dc01c81a0a05f163c81751a18b1e4682814c11f0dd240a40e9520d8dd240c28d7c50b235d0e7e1f5839e8c271bb4309520b87d6464a904c6e91c49481e1b7832ea40b090c901c7930ef94806117829ea3ff055476b46cd9c5a209c1d5858f0d9947f6026804f0c2d0b1e32e82c6a3f716f476251cb8a4a472a8fcc3bf22dd12d601a802f09693c3e7878200a1cb01e406690e4a3ef19e42fb51f5806200d42a251b782b246da8e9c5e923a547ce3ca8738a3e30c847774585892e17042c251ef82b246c43ea8ed6a3db20443d7515d852245721a0c6e9068147ae382831d1e721ba47194edb87e23b6a8f4c83d10ed479e2a08db481db02dc07651e582ca17142c151e38bd21a24426484f8d12213a8f0c02b0886373a8efc32300594776325838ca3b70fc48c951d9841a17140b281f503ee3a0483b81a0a3af1f3c2ba864710d147568e791b0a3a71b944344edd82ca3b728e8c6930de2185207dc0fb0235043e087832ea39f1c14415883110d23b8c3248390a36316348d84f9b88ae3e6c43b51cd813606928e5c48b0ae9472638281591b4b16342448da49dbb170c2cd8edca38f414c0d251c5851a093411642c3807600dc1614e0b8d360fcc70551c38b8642fa8e0c4310902113a8dfc02902ed41c68388176a37b364c65e81b51a6d46ee24384b2a373038c0534da59d2646c26cfc66d1099)) (q (ReplayFast.packedGroup 6 0x141473f4fdf8e1a3f7a7cdc66b25cd34f632b8d3c9e771a247cd474b8b763fc224cc0df1e7502f624c80bc8e4f1bac39343ef818e1d2a0b9c3ef02e542a606292a2a10b166c94b40ab8b7e02aa814c5bf205141663829184a0ab079492642058e0608126d2c7031b4903de38180f68597194c165501b8cce42a225cc42d2035123e3078f7086d703948dc84b9062a020c860409f802611342998eab091e027c266436386d60d8c082918aa09b192c32487030a4a36849204fc9835e324268ec1bb039234727c1c50b1f0613e4874908481c3004c2e3899908ae1b9434485c3133a122c2db88990dd64aac4d08f2b0c3218dc31a8603107620e4281850510521bf44cb92950cfa19e42c589a30bce48440a8899b01c2132273ac62b1c9d1db612b876c8007050473a8377000641643df4f9582860802797c14b1e5e41ac09642a58026446a005c29b054a002c1194f7d808a47cc1214e73818e39ca1b9c13d06560dca194c26d029e08a41c18f7d0651034601780d10e813e460de82009e7f00bc06287369e7713a4060483b8c0620ec26c498980261b4c37c886504f6262279bc52f25e222ba790c0131c6e1acc7044e7f890e1a1c26c4059860640fc1768e7f00b136be1b686fe9a4709fc1d4922699d3103c0d78e6e9963052c1c1474d8e9a43ba05ec291017a023a654c0131c923f224b6c697235a21ec8d349678cde18c42fc49618026012c79049558dba163c7c891a09287004c6d184268e4b193c392491f83760724689468b8a4e15d2089c68b022524462c786dd0cd23e4442348f787ae0ef421348d580864132315c6ed0c561be245dc27f07520e22009cf3b002515c63348f94838f071c0df8d22858732c40e18c82806f35bc6548d188027004c01b403d8d362aa2009c69b1552004a00bc159002b434c2b840139e9a40dc37587090026005400b85391e7d00ee362882a807336bc8f38ce8806f487c4a1896d11aa0b0c33583b9052e1b8400a803b007a3c946e785fb12ce19e4314891f12c2164c2f4872d0d0a1c54488887f10fa21e44138217006e255424491b124e605547be88f6806f00e401b859b034205bc90c831b11ed0b0e79b896711760b0c396891085870f0c16150438cd64b8276fc077018a4154951488386361b842c98669075e3b7c1c542c386060b0a366c6cd110621e482153078a223eb2982c04d0092197432b82f68fb3105c3ec8ed6a607037c981417182e20c9c8c8530388f613a428f530189d23eca97fc1c50e314bf60d081a30582029a871c1ad026a438a88ec6f31e053e1e78287611f0e02523a8c0cd22021d4488e4e7381e606bc73952fb88ee099c3a252f984f63b3a97bc40f1e294bd613d8e66a5e713a473c504d826641323adc7950eb54bc60bc854e9a8f11b46a352e787621c522a2c5230a8940b60a4902ca0ab415404947c595de2a4c0ac89aa8f2704dc19e92e706ee1e4c3e252ef85364bb603c80cf01251d8e0698762a5d701dc04952e983ba04b2973c259067a0902972c049009a0bda971c3d1079a2652970c27f24a94b7e06392db015d4b7638c92db8eaa1ddc0ff52799e362acc93c8a48a5b301bc03883829cc70a6c73152d784ee467296acaf90e5a2bea76ecedd163d4b4e53e8a19075e293278dcf1b07720ec45114f379e6e22ea968ca1115660ea456f52cf833615322b9c48b0ae54b36019825f1e2946d657d872d15793e1e00490129dbb2b3c3968b1c9d7f195432c86b69d3b03346f3c13b03fd2ad6244848b156924be33d86290bf11ca624091388e3b18e431d80728d271a4c37891fc822718ac309400d8226003411a45cd8b9a1ca46f38b3312d2259c38e492d925e24b40164de79d3a173439485b712d2259c75f8de715b93afe4e48ebf0b7e38bc5864ebf82de16dc4b38969052a0e9458e90bf077e2be450785931d7e21d421a4ebf948e401443e87ab163a1b7418c9051045e469c90c8b2e9d3b1ca42e685b703560fac74e472b9f0e02c2394cab10b9b1ca41fa872b132217342df8a968b9b1a642e6872325651cae1f687298e5216dc75f47299dba26442db85bf0e522a5a0b9c173236a1b5436c872a9d3b2ac44e4896912ce3a72255c4ab09462132430c6ef10c139ae23d8e6b0a3e137c32f52cb867a0912093c0f9024d379e0b783bd052933e66f38cf90a8237ba8eece0f1dd645d28d2d1dd1c89454628585dca1671a6c8524ff787a63fda843c5c32301137624592951eaa13722e8c5d1210d3f1e08f91508c0f1b9430347238da615f43914da18a4a3f1a2b9c5bd0ae534f630b8615086645ca149c32505260e8a697ccc51b4206d46a04cb99a5e06d465c4cc1998206d469e46078d12181a70dc1631ef9379634484570bd2193470d8e970ff242cc43b4cf799ee150c6f24ef19dca3bc4596472ba34a1caa2bbc52702b215da964c57710621dd40e952c7876227da8b3c5ad0a164ae289ec67522cd075e0eb913ca58b162c94a52c38a06179a960c5bd257d484e9098564a57f3d1c2c78f90a36f1f548db52bd8a2e3e3290dc6e924354aee2e484f8a573085c2f14f9b8dca3e6a95bc0eb0a3d4ad62dd8f40a567166c71052b18422172428585ad0bc54abe10b8424955b1a3485246738ce63ae2393c3ef0b961c9a543caad1c9a2a1a555c68d15531bac8524a879dce2aac543872d1552) (ReplayFast.packedGroup 6 0x22442d487af00263cac4a947af8a3a3d6a3a3c9030da61cb47b1894a8ce73cdc7184545866202e433987ef10160f0405c83310ce61fbc3d78545074a0eac40788c88a8b1b741e080350062487c2a286dd0e2a1cb433488c90b3620fc248888b1081151636e87010bd200d401886e50a46151440487e50e8e21f418b8f8f0e2a1cb433487ff11911ebe36e8033006a00c41da88110f5e0cca408c31b076a1b7438085e9006600d401886e50a46151485388090fca1d1c43e8317200a1c543968669102223bc4788aab11e920463ff88dd1296217c4a947ff907e05bc91991c311711fbe446890112061b74461881111d242148b788fd074a1fbc3ff88fa90231b7401a8031078e1ebe3d788110a8919ce1e085e90ce6240448186dd0b2623ec37285230ffe23a44618701078e0c6c7f447ff82de470c48746738ce61cb44a592ab12a519ce1e0867310c622c439687fe91631c3c445c5e90e5a222c28b904b1556250445c852323d62394452c6ef1ec5222e01e896490c723d43758aad0e5a23c2420c6630cd623c475d88b08ce71cb433987ff907e164c3ff483f923a2aac48d467382de12448e1867312c9203e445916f117d202e49d872d0fff24fc55589408feb21f438a47ef8cd246ec71387148e471b742c789591f763e3a34cc6991c421c8c2c243319dce0cc23e5d2ab12391ece337863121c10cc61988e7d12d512d61938ea486630cc425a479f8dd6170c75446778dde1be2336c4870cca141425744b58df21bac4b543318c3224c41e08331114a49ec4b5433192d63e042e18f3b129d02e671e80b90cd90a7610885c9041e232c2f240b98782241c05c83310c324a2410886630d0a1b9414e8941096a24d422b8877107220fc41487ff0cee16dc2e28e7f12a6247424585a5258620ea33bce310bc24b144a944b5a5120cc43318619053a250431a889504221a142e4893d041e17943fa8e3b0a06218c35482f90f950a7694482110cee24d42e4829d0bc21794407858b0a06142c3f984b5123919de36e8035006221dc41c8829101648442a289530b164a9a198d2890bd23c9c47286e70dfe4a241088701006600c41b688d30dbe0c6419886770f4e25043a3852712a6171471840b9920e0f0405c8e4d1152198c79388e512321b9c2f4867712823dac37f891d0f3e1eb43f987fd127a24d422b85bf1cfd19de29186dd0e021d1c3d3879f0dfd02e605c89068caf170c301caa90b47195c95440b98c320f0472680b9126a168c4a08877107a180c7c588e48c071b7438085e90dce246429187488b47393405c8935115218641e08877107e1ffc22b8f3b0b7e254c73f859d123902e672686370c6a186433183c10d0a02e214ec6dd006a00c42a286770b46142c48e40b9915200d4018829d107221043f7880b0f7a24f405c894110ca1b742d989530b82125c2c0858b0a890a7645483c1006a00c414e87ed101224f44a086dd0b66254c2e086e50a8a19dc301858b123a11447c1479f806600c41b688d30dbe0cc214ec69d07821ecc71680b90dfa0a74377879b0f3e23943fa89192432250449ece2f1d6e254c259891c81731a7444a83c106da0de41c08e3b11a623947bc80b906321b9c7b983cb20610a7637e86d50dc61bbc30288e5047a0a7447a8ffb1172085c812429d805e00cc1eb828f1f962b6c17783a5053a22e248cc31911a5241e726871b12c9232e2878e3a916b081c3bfc84b0efd1c6e3189252896700bc01a84890b2212ca33bc0350062164c2a2466d9c9a25aa2dac38106fe29d472485e68b67163c4ac45a38b164ae21e3c03300620ebc92143c18782251c483895d0b463eaa1e0c3c10b16241c7d5895c8783241c4ae83c7123216d41e08a8711960c6c01980310e360e942d9844d127a149437091f523da0cca2d9c02f006a00c463d819719f50f1e1e08a8711960c6c483895d005e00d424483c709661fc43f287ab0cda19dc2d986e11d1624f22d9c90712ba00cc01891f5066624f41d285b28cdb00bc01a8489078e12cc3f887ab07822a1c465831b120e257401980310d861494199893d074a3aba1e3c90712ba198433683c711690f06483895d078238fa4acc52523e90a8e1998f490545241e91189590e5a241c726895ea37700bc01a91baa4474aac4af468f8cde18c4347521f90fa1f942a2471d8e3a0ed41d58a1c8e3b29fc1d78a248ac31b9422b86890b72122c293856109b1004e009871ca10f004c8434e9f80263a7a264c0130991131e00984c6852b004c14a51878026461a8bfc01322fd16260098588a2bb004c8ae51f98026488a8f3c01323f14606009918082eb004c0ba4da38026368a724c0131c91460e0099182a2df004c8b74ef580263bd277fc0131dfd3ba60098ee89f7b004c7de50cf8026433a71bc0131c6d42e600990b88af3004c2bc4f7980263de253ac01314e93dbe0098f6e861f004c1874f5780263d5a42bc01310ad384e0098e129d4b004c7524eab80263aaa72dc0131cb5394e0098e529c6b004c71a402d802600b2039c01300e538ee0098e3aa3171b4c36b92509b431c04941476d8e06368219fc33f0ed9002e12e800a99d30504674474d819a1d328c2c0c905f93e1e0668f86a1c703d48714d47808e351a3c9c2590f2513762dc84dc897b050425e511b8dba4b02874c6dd257d3fc636e92809cff)))) (q (q (ReplayFast.packedGroup 6 0x32863279274881b10342048d8c8d4f1a9c6504da988263c526afc6a31abd36565498a5f24362bba6b9c69b22f1344e36f86bc907f1054198c83f159a2aec2c68ad4857f0afc13a833091f723ec686cd0d035e06b46424d0d994606fc68940178a4e005a477cd0d11de3f246b94d85880a104c6e34d83836e06ec6444d779a42072465744938102029a047c493011d34960218d5c86bb3e1c1ae41c39a4a36ec0e18d769aff03e48d94d0d91de34326bac2b91e890b263298ff2857b193c16442ab85560af26b7c27f21d535b6971898c8023442400881769ad31a6c17846b582b21ad215fd1070db50ab615f82ac858f194c1634d6782763b2268ec1a1056e068a67fc02319fd33360db81b51999344601291be928f251c0d681b31acd251e68881b91b0900de4a3803699ff009c0bb4c958a6614bc91b4469881e11a2647d0cb10f532060de8c809283323c68e8d52806f00dc4a08c95039233fa234c0d308d134ee890802b0442440a694c16b0059343e3c182349907010c6414d07809a09ac0394ced80823242671c5271d113386889902b18e5320e0208c82995b01340394ca7a29a1a6c83849479282251c0dd81b7190132863508d3a993f32b468e8da8993706d40dc8cbe943b04d450e465b88fe196a64bcca31a26072c6ca491592e21cb448a4c938dd24162645c213042a01ca53ac8d30b9200640bb465b81ca29d2328c6510cb6132a205c40b1b8931ee34b91fc826704ec0994089852202241784c79809e11e40394c7182960d4c09542ef8caa0bba04cc29b01310cfe09a833e98df06f40da8ce295b706d46384133827e04cc68f433f836e0cfa058d2db01612ab609a814319c129d60089074943b06d43064a1583c23ab24afc5a9035125761a7924a86d30da4053495982824b324a9c2790bf112d61eb8fcb1fbe0e6c25a494f8056373a4a5cca71ada06fc68b49479a0e35bc0da8c9a928325040e281b10382320a4a0c037035e06b464541c78586071c0d681b319250b0e4a081c70585250664a8cff039635d249fc64f0caa0bc249ec6eb0dfa1be413d81511c7a40dc1c1493b84f2394a39ecedf09b50ea613f83a91e721cf480d4441888200b2498c6e90a4e1644744492b8bc2177448dc15101d20a9248cc2850cf6197a485c58f205e3a0c7c749078cba19642e1928e827b088c11d400d827a0cac0064903808606d420a90f6920303ac35984830a3d040e08190b491fb1a5c8d641c7835e071a112c5fd1b9e009c112904891f7325c6b481b51a0123d629186e92011236634e88d891e3453c6f2425184520942477c11d1ae606b40da8c9e91d30c6c18e8a1891cb285418e8a1c86c3012c026836091bb0134137807291b302fc7b948d38a26143c03945018ca6193c024804f0a01233646686a70d46360a466cd7b0d4235fa465c3d314c1232632a864f25c9231e68781b51941230e526831914451e4e10e8792917f0b947b6865e9173166c0b78e13074522de24d849d005922ce10d82192172004c28d90ba9163147428d8e3b0dfe1acc2144897863a3fdc0ac90110f69224e13192f691230c6c1d38388911f428c416488d80ce0e0a445c3d106321c0c293811f10ce218e3da903a90bf17048c04087810e0bda428c471087921061f8865d1d4a092c8b4445d849e117241fc83f1592164455b483f8b1e164c55c4813850e4502408c6f5139d202e20090aa90130a6c87740ffa22e161c07f811a8f970334871433f88020cfc86447b18982113a284c6a701ae1422391c5e908ae214235ac27f24e61f441c6463383ba34c205ac4d5016918360628f0f215107ce0fa8ced03e5117634a916108ba02fc1f882f705220a348c3802d024a3b6a2d9c6ed0c521bea212c3df041610922a2c58f091625548e5864122c512ce87f80a6878f183472743c18e0648ba198c0270475038631886b4817302e41988545078e038448086dd0b662024413921111fa39f448740e1878e12cc1e088fb0b5a22347b58eb70c3218dc47e890f1c6a3cec72380e089670f1c38083c109661fc43f688270c660e9446186df075e0ee447488b305121c8c46c8e8f256a225a391c3190a4e400a319c4b30fe621fc2c886690e2a1b7c46144b38cd212ca1e3c72d10160f1c1da88cd0c623cc446343c7901620443e585ad107e0f1c319863110810f1e017893f0dba163c3918959116e204c05287b1119a31e41e383bf11e1210695e925b10ae1bfa41fc06300c2224c3188f63253a1bfa3e5c7cb123520462d488111236223c79289670c623d8c3d786ff08963e641398e66902316a42268f6b0cf2427c86285530c6a224c08c807301461322407c6eb0df9202e396866909661fb44138591252a3d042db880b126a1a3c4b2480b9cfa1bac761892a8fcb039428f474788fe147a2a2c545066202e41e085a90e8e38bc7e08e790ce6170c3f2872d121d1f962d4852f0a9e04648d18d311c5e00cc3f2888d11fa225c48584570f5e004c37c86ff0dde0e0c46c8273023e34a23f2c5a90ce6170c3f288d28fff1bfc37787ef84e60e0a3f2c5a90ce6170c297854f0232468c36f87e5078e0c6c3d38e2d115222544b28d230f5e004c86b88b88fcb16a4297854f234634c4717802f112a23d4454893522de3f7422b819711ca047c63747478b521d1c2a7811912061f94396894a8fcb) (q (ReplayFast.packedGroup 6 0x1bac3624de987563bba2aecde90aba37c27c7c45108ae3f144e14f898dca20ea147c28f218122fe17588be9f0f186474a4e4582b239127b9c66b0cd227f274ac8f51d2a21da7afca590a4e2a2c08f86e90d8a3a227adc66309161c0c3024f498e5a28c27a2c72d15ad3ca679489c89e7f052c72d4f398b762ca279bcd31006d342e2dd8b2a98fb047c8148d0a8c0b1b94478423f847e181256dcadb18f9388e1e88e229e5326b428289b29e2b272c4e48ebd8e5a26926f6d2d5157936de3968ab69b0b04d46db4d399c1a37b22bcc5791d7905b636c816c8d4f13e435348b1916622c2264c5a5099105d63698174994b0c1465243bb863a497215ec3bb057918b620a8d84867f034c19f43638da60d8a217c085085d0d2634b862c81fb0d2407e42498d2e092263bc4b718ed29d68668d388007011400149038b8229d2445c1351205202e374888a891f095c405447d88fa123a654c5ad1951132633c84c882eb14dc0ba4c9387a6324a234c14108d123d62df88f4801b097c00646738b2a19ca787c1a11a3a00848dc4f0d8762410a4f7c1ed13d117f62fe886b13a727bc4e94efb91d623141d7890c9b6f06d41034d978df224ac37e4d1f857632ea661d0cd1985200e0a088029a0b3aac2a7435186a20fda2bfc70b0afd200e09b81451a3d11ae23584591006141a67eccdb21fe10ba660ccc11b2d326668281b51931142640385088e3f0fac147871e955b130488f47a38a22177225dc2571b6e090c3c887a2885f12ec21743978e1a0e5a099caad0265336e15782c10cbd263e67e8e070a8237f2099c133131e04e466d4eeb853608ca68ac1431a293ba631485f69db7010c0208c889d873d5473f4ebb84ea08ea6f8cdf10ab63532446c06911193ac60a4909c9d4f1ba410245218db2148422b86e5102e3a5c753484f84fe1c144274ea1958e115c56c40e18cde03826bdc6351f4d15762ab855d1a9135e631a844b219531ce5608505157112966398d79094a35ea73cceeb08cd23c622b88f09ad716942f385190a2a38ec4328f888d97004c35d44dd8b721c0c34484dc85e71a5c17946c788ba296a101c6ed0c52080a317c6c10d8d18b61468d6a88b71a5422d862d0c25154636985508493092431791aa8d93052c84e4345863a3fbc77d834488bb1bd463d845c89bb115c2f485271d421374749882d015209f441e8e7905ed1b1e36486c70d963a0e74185749cbf47a45684ded9cbe11926f4cded1bd215646a24dab8c5236ac7e24eaf8e5a2a32126c697049a185a754cfd11571027e340809e994b1a5c6524ea7a426181a294c5eb0a5221a2752cea51e4a18c4015844f25b21bfa749c48b1d264a522b8c6df0ae13a96318896719761bfa747c5311fcd3a2e23b87449077115c41d4e838e0a49fa177c30d0c0e21dc11e861905de3ca273cc23d0c0d393e2aa88689c8f148c83d4dab9f66432a6c4c6e11a7d35de374831d10d133e63488307231d0c0605f869d060240fa1b2c4111ebd0d861b08364931f2ab40998ce6930735d413b919492fb04641c145798af2161a4a7c98f13060eac1da897c844b253c1124c7f88fe3f3a63bc47f23510a467b686b105bd023e148808e98df120446e4c67835e06b4644498f92fe268c1d7898e95b731bc63f49199d563f9c01642c998ee2b6c63342bd8e1a0c0c16482bd123133d667a8cf888d3098c2344c91992235dc6d5440d8cf6103267bc27f1f8d33d667b853d0a7e33d2695c47708de37fa68ac139028a345265accb51a5606d46c44e3f826a07fa71ec28d0d3a0bca220c6d30a990a2e34082c91d6213341458287088138d634e89189c6314bc2a74d3d8dda34f2713c97b13ce0f4c4f84e17886a40044e44df986421bbc36d4db38dbe1b7451d436786420d9a058c0c70161124e07284929ae3047c5304d6b849a0bc26b4cd211b66156c6da4d3f86360e9c9144d3582363dba4c1c993074e260a68dc0130df134263858ea699af03942594ccf88de11cc6fc4cc38d22493c35b4c91992206dc0da8cce9923355c0dd8c9089f3012402784f8995723ec20884151ad51b3636e858f079e1b32652c0b7207d327631490ca991b0b4416e865e9903330c6b48d63036a335a463c68513891a9e7528f0c85870b0c6558d1b037e35c2161c2c3193a06d468442c3835e06b464641c7838e0b0c46381b9190116263538d3482db05b42c44365a30e0d92474c0c71f210d8e36c83629187329469f4099819e02620e3c155038d0ca647488c2816b032c05a40fd81fa0ca26e2c0411e7d0dce12f83729b6f095c8c2425584aa415a556c13b15591ec623f87b09b1f09548304cbb84e608ea2e7c637047105ce2e781728d731a4435c417587ca05d241dc68910751f661d387d899471c2c8fc4c858cba3ba248fccbb123e32140db8ca29ad306e40de8c909a4b011c69246fb8c6e1bea69cce1722b932f606380d319790bbe32782ee86030c1418080729a5b031c0668c64916f22dc88b4c9b855e41da11cc239212517f6435904e89af135c6db440d846e17f2205c40b0819251e39689048387251c0e14c979a5a35a247fc72d11fd221664b8c9b110a34e226bcdb309ae32ba206c40d1b8932e665c8d8e9abf1b7490d4d359abe34d26e3c13d0bea197a29cc8990e5a229a218c4310a71368636e8da09b77068c0d080a50791) (ReplayFast.packedGroup 6 0x2b7c58f8afb23224a6c90586d514222c3c17d86870a0a3cf440c888d25b2209c28f8f0b108d0e7e53e86e90cca122494a85b9073d206633288591f3a1aa21cfc82d11e21ff44408b30853b166c14e8b29053a10e42cd839f1e8a198c2cd8aa70b52166c58a86dd0b5a2bc42c583df202a083c5048b071f36121c43c884f12da2c921cfc59b1c363d1214ec4390b5216b414e839f10322ac458e8af91f1619a42448add075625540aa86dd2526476c58648198b5a16bc41791b5105e0e7c14e84390b52162c244881907e21b74331872d151a407c38a895510f20554413919324222b1a417cf8b053910962db85c91d8a2b9a1cfcff5053b16a42d6858b053a10941cf8ab1163a2be453d8add0756149436e866912220f3418e87150b6e3894786887f0bca1b9c50787f30a062cbc256843b19390e7e212829d087216a42d68af9163a058c1cf919124160e9479e8911111a4b642db851f0bc910962c585af0b5a16a42cd8439053a20bc7b08edd084a46d2498c61907061bfa212c6dd0a4a198c3968a5b151a0c7480f84250e2a16dc43f887d0bca1fcc8018503095a3af456c482f82c60e7c1f5919124160e9436a8f3d0df209ec44692d912c207d42db86631dba24448748ae690331cb456744259f76211a14ec59b0b5e3d8421c85a90b5a162c70d829d084a0f7c10790151ffa401c36e8ab1161a283c13f8f9b10fe478c2c4c96d165d10962d48b1c853b16a421c859b0b5e3d842d6858b053a083c1ef90151c361b74292866306523c6c38a887d10f210942c48ae713fa122c427896d15e9162633186dd0e2a21f443f8525091216242f48685200649cc4f34589a52628e441786ed161110961948a4d200625b4543429d8872386c14e420f87be17241078e6903f217940c4850f084a45b41848960853b0f7c80a86630b52162c14e849595422c045028a3b12da09fc80291e516310a7614e8e690312109221cc439092a24c481b85af0b3629c42d68aef0b522c4c59391d71cfa2c147a6869b1f023d948bc85d5103218a437f91d1215e0b542c44819937a16fc5938a710dd22c8c47a84570e46453c40c4931887240dc24a8439126210d42cd85a9162226ec2c58e4d15a60f446f4900d154524c621c84951c9a166c2d486c51e9a1a6c8bc858b12621cb452a493187961cb45428eef075e28aa362c72d1591125621c8495206e16a42d685af12622bdc58d89c7086a16ec08f88471056205c3758e7d161623d47788b2d07963f3436283e924362aba498c5ad0b5e162c49889a9135639f44d885b91d8a20b43fe8f8f1cfd26a6498859b0b5a16bc2c58e4d0dd639f44d48a5f15762b941e8811f23f620ac3628f4d1b2926a673e85bb0dd6211c4158f4d0d3645e41e58f5f1352292c8f78a16935316ec423882b102e1494374811f0aca1b142288e89153223d47e28a86926316a42d7858b136e29ac7268acd07a229ac4db86eb1cfa2bfc94a85270dd2047c41586c51d123d3454f44958872125452985a90b5a40dc21a858b1cfa24c436e8a5d15c626a48fd921b10562a4440b83e911ea3f345794a5d8dd63d3493b85b7122229744c883ab1341297636e843514ba2a3e1d583b5143d297690d8a8892631bac57489b5159616ec7a0811f07a220ac362893107d23e02529c5a90b5a16bc2c5903714a5295e1d2840694a739f47a68a530dba295c3968f9894af1bac93b85b71222253c37592770b6e1cb436e8a57108e20b43fe888114b9295e423872d105a1b7452e8f5b14ae357c5434a5d9502486c5284a538dd649dc2db869b22f20f2c7e38a53156e2a3c80b8a5c94a71cb42938a5315063c7c08f86e900763a227e3c72d133524c654e8ae9126226d224ace4d087316bc2cd849508722caa694c1671a513eb679e8fca887312542cd8b29137e1cb456b8439154e166c2d48b151f1629cc2c583d314820ebc77744398b361254594872d08722b5a39dc3792049125624a85a90b5a16bc39d8fad13962c7c57d8fc715653eb66f68edd1e2a19a42448fad0cd212247578159203e255239dcf8b0e7523de0ac86dd06360ebc38a895510f2192c91c473b892a16a42d685af0e762bec4d68aed14c2357c54a473b892a16bc2d4873b13962c7c47b8ab29f8f2b7c8f78a4891ef29f452486e124351cee24a859b0b5e3d842d485ad0b161cec76e8f150cd2122447b8fad95622b740ac83ab12a923de7578fbb24411cee7b0873b132a26e44c6831d0a4a1b7447b85b71f5a140c4c283af1ffe21fc43e87f3200612b44e28ebd887632744b648f792220ebc4c2473b9ec21cec2dd88471056244436e852506524b4c80186dd24363edc543473b954229b48c685bb063a05647f683af147512567fa84950b5e16b46f6859b0b5e1cec47b8d0b9a16272a47bc73b092a23dc2dd89c891ef16ec75e473b91ee12542cd85af1ec216a42d6884710561edc39d89cb15be29f42b18a489103408473f473b908e1cec440858b1ffe3eec52383b515b93eee36e873b110220ac292872d1462296c802901913ee3e9e56c82038cf6080a47bc4950b5216bc76e482f94ce40647da8b08892b166c21cc3bd105e3f2c47b816702d61b5436c8f3d064a0c24185802d0df20e0471b92f91ca63eb421c84950ba53c8e2888f229be337c44154f99932e29fc90d8a4e9f232a042828a889be3))) (q (q (ReplayFast.packedGroup 6 0xf16030805f00360f142d785ab0b4e434469a44fb80c2017c031806507be22aa27cc04f00924c1427d43f58f6613e44648d5f0d26006c00c801d003e0fd4476892d12521a1493d889d1b1a24cc3318539042e23fa29cc69309f224a437285e90bca179c2db85c30b5a16a44938917124a149c0ac92210dba47244888387239d0fd66b987750a720fd445145398eea49ec44d8217127a14e244dc6931142115c2f285e70b6e170c2c585ad113e4a54761889a8eeb06ac4648f810b8616dc6af89310356006400d81770d26012c543894902b2122c29390bd105620c440b877518fa237a6c6c5af127a179a498cd731192018400d801900c6115c1f090370d362aa40bb82c3127a251c4988f3a928f25344a3895091930fb498288c92459237e349903711bd357e1e58d729a9f16447224d098b36179a27cc5c709f10f66024804b04160f640b181f08d2b013c026893912c61a544434cbf8092012c1068e7098f719e49074a1b8dda31ea460c8c11ba90b0e027804900960b0a509c1ed1e5d230665f84d31bad029e07280a68e2311dc90443ab8dc2485a143c28707560e9c50988c0874f23441d38efa850f0eac38888f30bfa23041438e570b86166c2f085dd042a147c3758fa891830eac68447118756166c71086d31e0634221d5c4251a9e0ed41d58a1b11820a1c3884a1b9a9e0ed450d87118e5a1c4250dcd4f07560ed44608a1a850f17f41d28ccb050e421a6a7cefb14261092694c687090e141426d4d0995662b7c1d38a4499c717648254ccd884a2acc1d38ade948b10945244287850e44f434890531489332e2cd85c5195308342f04a5d9e6e068a522c675060e498c11082c4945b3c044684a1b8bfa3424143885e868f0d1c37e4a138dd6166c2e18d968e3b286c517901f145e1c7451383b70e26253c2de8a2d14351c7651785fd22e21c742c883b7129e286c2dd80151426447480f4a2d802a40dc5094711948a2a3c516401582b2149c18e83d313521c4400a428b842e0f0c0528ceb0232045c145851514b9327e0a080d31125250664f8ccd128103061e78ed6817b43fc05e408981120302392c72513420f344c8472587a20f4c544409d8e4a1c5a047c09d011d32862d88918993b153c2a9913b25f22192642c1011fc92cb623a81450e812c8e0a787ee963704d48224b098b722b5a46ec48311b92c16831913095ef10b482f4af38cde12ca572c27b1ca52b260d58d3094bb16a47bd4849877e0a24424823714b9297e193816714c529761df8c851cba0a244248eb304e2029465485ad042632840d284431a510ede93d8a30861f167c7de428b8b620c3c145421b8cd60eda10cc21b043201ca529c5931ffd125629d8f630dde27ac24a8ea493f323bc1ca8cc690331ba440c4399914a29ca008c8ef19220e6400849eb8c623cc24dbc9a507a62a324d5c1bb08024b7a4d4c6e919c525d62e388808bc714442e385e2916342343da4881873e1782435c4e522951fd66d38ccb036a353a2efcf5d221d13ce1cf85de83df07bc279462d8b2619a436e831b075e1db43fa44b587563d1c87488310c823b8c74642bd85f627f493d82fb12ea0af44ed89fd0d3612d44fc862d13d60fb48bc462d8b76149c374811f07a20c740ac90110ee21ed47118469068512d617d803d13f90af617d903713f901661eb82bd00b212d482944118bd21b947238876848309043ad90a8880718b420883ff08063632208c62d1b3210446c846d78dae153a427d2c715191b2e365820e905f1bac93b46cb914a0e7e10792ab0b5e0e7c52485af073e213c4e58a7d0b5a2bec2d48b1f0b362cac107858b105e1b2c42391fb0b6e49bc58746cb8b5e272c56f8a7d0d9620aa417cb1f1656149457d8f61105e211c8fd85b7260e2c3a417c6e1105e20aa427c5a90b5e0e7c58f8a490dc2166c59585251ec2083c2c58f23161e213c4159294909f292453e882fa03218ac5984819a04e158a365c7b70ac519360b1920a873f083c1cf84958c62435a212d01f151a0ed4511439f9032083c1cf8f230b5216b42c5882f1ee612542d6882f041e1b2c40c839f0b52162c36e8f7310d61c5443c8827084a19342f2482f8d9620642cd85a90b162c545398ad714122a9c36e831d079a3c32212c5b712221092365c20f073e496493683df061a06741c088b101da1b2a40cc39f2536083c2d485ad10310ede1db90e8903319343d94439903233e21cfc439041e3be42d485ad073e179438d83f71032193628d864c903349c48bb464d9e4a259c318844f0dfe00ac65d4439841e0e7c2f2851b0b5216b43378f2523523ae21cfc20f0baa1eca107c43924f6083a14ec5e92519083e2cd85af053a2cac14e85af16660e7c1078819053a166c2d78f61087216a42d6858b15662b7c58f8afb0912149419b8a490dc20c6c1d3864d161e4a5441591d3228919361f8845d23262cc40aa86e51d050e7e2d7820f10320a742c585ad0b5210e42cd8f6115f619341cf8b0e8c9b29f42e486e9156629f418e8afb163e14947898adf14921b846c4836f23aa1ed41a18155023a07ca107c819053a10e47c585ad0b5e2bec33284890b522c7c2928ab30b363d8453e83df041e40545878a1114921a1c13f86e112da2cc42f490190c99206614e859b0b5e2cac14e85af16663fd421c8e1b053a16bc2d485ad02c6) (ReplayFast.packedGroup 6 0x172c281907d083a0af44d382a50d52037c42d8d0d0035217e40188411b6d215e33885e690931bb472885b3234e3f141bf911f1a7521067268aec9007200c576483b82de21d2401d2ab15d11ffe0ac831b075e434c85e47b389f6179a362c7b30ffe2c4477386c516251ffe9558b148f67393458a47758dda1be23a4c5d70ce10a2e736916a80230044145471b80223272279c01109e51c1e00888808433004410c430f80220c3a365c01119411ae6008884880b3004402c4695802225d2349c0111081083e008820e873f00441cf467180221b2a2f2c011123517560088d048b6b00446b5430180220c022bcc0110af112c600884b08b57004448c456f8022346a0b6c01102d915a600888b68acf004453a455f8022465a2aec011191514e6008892a8a2f004445c45018022234a27dc011116513e6008885e89af004497c44c9802216d204fc011013d131e0088988883b004479042a580220a921fac01125e9004e008801287db004484343d980223a7a1e2c01109910e9e00884c6852b004414a43158022461a165c01105950b26008917e8587004465142998022479a147c011230105d6008817484770044724421f8022460a0e3c01122dd05de0088ef481ef00447de407d8022433a039c0111c6d01960088ece80c700447bc406180223d5a02fc01110ad013e0088e12809b0044755404b8022399a016c011005901260088072807f004471d401f900634546cd401da53e0654383401b905242f200ccd631c02156c702401180222324726801d00c2006c00c804b00c600fc1d290370706012400f803d11c623cc468895106de49ec453817702b2047c681401f803a393400f803f074a40dc0248693009a256c47088cf0bd21b7c34d927b1146202c554894c809b0074726803f074a40dc39680498d26243448488eb11b617a429c869b24f622646498aa9120900fe81b8e4d003a018400d801900c60e0c93d803f007a254445388e311e624341d388d102ee05641b78d80807f393400f927b003a1a4c027804b007e0124484889911d6236c2f485390aba324c2e189468093018c030838300921cb4470404980961cb44518f4b119d007e93d801e807f3bec1da8a2c803f2aac01f83d90a2e1444384801b0032007c24f8177051e013402483ed05d900fe7f583d90a2e1444726801d0e12018400c8aab22ca17642ea803f034a1ae4053403f8032007c24f91770791007600e82170789007633885af21a20f6402f806300ca0c5400e867d0a3d0076027804d0092171c64b40119dce0f64008851712d225c439689150a1624e400e83f5128a1b74380823b00c2017c027801b0096018c0328a1b12c6115c01f858f12ae171445582c3083a05bc29f88f900fa186479388e70236047c66f407d88220c6c46b403f88ae1b941ec85d50b6e2254281806100be013c026803f0092012c03180651ad237fc6698d5d1b82159c2b480c7036a3b24455825b0b8a20ec245895680230f6400e897104760fd44a2806100be007c0318065089e004445585c900f9004629189230cd2164c2ea85b70a06018402f801b0092012c031806503563244477815500fa134428885c109d61384481869512d2255c008870d13f217a43428e4b0cbe369414c867b117901f602f80651e4a147a00ec3f5128a08ec164897107b2018402f80490096018c032801d12ae166c65f84fb115624e4640850b0b26248a00ec3f5128a08ec27c83d900c2017c0318065003a1344285869500fa16ec0e3407d924612244b486850bd20fd44a2858f0cc6148c36e870104760f642818911108e15bc725882d109a0e1c14c88f910e222f200ec58f09f225a433186dd0e0222541ec850300be013c026803f0092012c03289390a3e1a1c24585b91e8e16b4776882d09ae00746e18d631c0231844268135018e08042af845500fa087c3bc80f70e6513e61ec8511127213ec27c895689f7018402f806300ca166c65f801d11550b264b883d900c2017c024804b00c6019448a89690a2e13e449189570b26166c65f8c81115508ee1fa894507b2018402f804f00c6019410b820d0bb2176c455823b12e224544b485110a2e044c49c892312c616fc2c98f508477017c032929f0e2e19f4280851e838f22ac27d919e803b0074024804b00c632040e385bf0e26230c1e181870306235c45e823b05922b6c65a832b0536321c2108884883b013c024804b1b62356c0da8cd087eb16a41ec841d12ae1c0c2938f5912e213e44b48663122a3e2c10b88d711ce178436f86e907ea16dc2b7850b1272122c2d38a1b12c5169e2f488f10e9115be293870300be0194491851f1e82134441591d30d2913e62938503009e144428b81131272248c4b185b90916164422b8689111e15ba20ec5a900c23eac20e891512d218c44b387ff1ec51076717859d07b2017c032871b0a3d0fd618c88d6834f068420e81a687b31ecc1fa83d909f114e636f88c489f325a448a805f00c616bc8688315122a0134024893f1da90f661fa87b312d20fd41ec8217078a3f0c4b889451436258c27c83d707ba23e447386e71fe234244ab44f98a7213e449c4539842e012402589410a0a3e3449143d987ea013c0248217078a14e41ec92bb1f863dec2cd84fb233e16dc4b88945127223e44ab88d70cc60ebc874453980c2017c03180651155)) (q (ReplayFast.packedGroup 6 0x9dc1ac40e3841645546a140dd82062f9c61e80d5001a01442f685eb1afe2e5c01880e316fe010406e80ef02022f3c03d81af04f103760718b7f008200346bf8b970062040c5f38c3d187e11d406a80dd1856014409781ab1e12014482d8743188a097c165c5f317f9038e0068d7f172e040c5f38c3d187e11d406a80dd18560b6c61b82cb01c604ba165c3fd0062040416b8bcf182206c402282591acd09e63989128820730fc073814901ba30ac2f685e90206341c0248c1104a609e4622820b20f2210a081c149001a11e461d855725d2310a06ec00d029609dc06e84d718f2311461d810317ce108c658426f9afe2e5a081cc3d01aa052c2f585e902062dfc26986a108d5040e006812d03f60034071c1eb09e503760a5800d06163e82006c051001a3044081814b069e30dc1378c390596094c12d8257188a307c03280e701ba038c5f38b7f16c606ec30642cb85962e5c018826f1872040c0a5800d1822011461f833700a217b42f585e9048a1e5c3c687950fd60b641398355183e0d6461e847521221d045b180c301aa032c63c8be716fe30ec0ec905309a211621acc47f01d625821aac10305b209cc19b85ed0bd2003460882450f1a1ddc1658b97006209bc61c834f186e011461f805122b230f423f8eff12c22f9c07280df08022d8c5bf81bb1d390b6619b85ed0bd2003460882450f1e1e0c1378c390206052c61f8bfd1b1e0a5c16c847508ee30f4622807304f6307c32d829b16c50b6619b85ed0bd20034608824502060b2c3cb884b0f2a2e5c018826f1872052c02280510e82030c26b862118890b2e1378c3902060d541a58b47220a3a02137c103001a304461f83370bda17ac2f4847105962e5c07c916b0a7609bc21e42cb987e11c40068c11066e17b42f4810504df1f8c3ca8246820700346088c3f066e17b42f48c2b04b209143c787e102062e5c1378c39056711c4082426f985600346088259066e17b42f482450f1e1e0c0818b97046a2ff461f87971096082c135c5f3188908d62f6832b0469040e61f8c2b066e17b42f4800d1822096412287971096082c622878d0eee1e3c7828b47028e040c61c84811d0215241ab8c3704d62f9c0bc818b179e2d8c017826f04f209d460f92ef17f909be19b85ed0bd200346088259048a1e540228c3f00923bfc0618b2d187909ae02883fd1e3a082460f80c304f20192081c3370bda17a40068c11048a1e3c3f0878d008a30fc02885eb006a11c439b843d0a7a31040c7819917ce03460668b62801b30fc5a385eb06a60d641af8c2b01a214ec0068147220a30e4238843d0fc61f84419877904163114887847d035630ec2ab8c430c6607ac5f38b7f018e3e52006c0d106b630dc1a98c2b06be0d6461f833700a22e5c00687c1108a040c61c820b188a09bc24085f317fa0cac1b9887307fa307c5f3814901ce0122105c5e904ce11dc310410381a210ec799400d972e14ec6158c3f168e17ac3b087830fc200345fe82210db6013408188511871040e5cb8c3f0a8e310473d8bcf205a02040d440d186b630dc1a98c2b187e0cdc02885e90206311413384770c42211442588330fc21f241bb837507fa0fec5f38c1f1d020524073826b172e01241958bfd10f60acc5b18105187211e423f8c3b187a011c06841058bd6150421e410386be0d645a386db06be0d645a382d90206307c082826f06b630dc1a98c2b187e0cdc028804708da0b2c61e80d7041630e42f98bfd1d0200cc5cb832b0f8d0b2e61f846d008e01442418eff17ce034c1058c39238217cc25084c117fa398c5b1410386be0d645a3810305960b6623e8c3a82070d7c5a382d9187a03540658be716fe076408142d984de120c77f8be7018e0b5c5bf42cb987e11b4023810506a630ac02885ed041630e42f98bfd1d0200cc5cb873f0656343a105cc3f08da011c02885eb006a01743eb843d0a823a045cb410586a630ac5a3820b04be098c0828bfd183e088416c887b054e0b2c21b420b968e0964608835906be1b6a028c05117ce050c61f41d583aa3212028c0511856051461f405180a22e5c09f8c3e80a30144098820b176604e461f420b83162d8c09381ab03b2082c5bf8fa10fde307c5fe829b1dbd014602880570bda17a419b8c3f027e04e40a28b97176630ac0bc80f906960d4c1aa8bcf182209143c78f05168e063c0c58c4116c601e42548c39220a45aa468c18b16c5233e03d88c982f22f3a462c5ed24cd22f697189b68397378c6a081cb198922e63438b0e909318a442444ad895a3a1c95a48b78cf21232459c20f0bcd22ae6668a44914f3abc55948a390ea44fc0aa83a512a922862ae85e6913f140c354489d8b1e23da44dca471e92292244cc3bd1f59225643c882725692216106870690e3085c4384881801e43c22bbc5bb0aed217e0d18e810cfd210692881272111200e2f4880a891b12347ef47bd89421c5e34d90371c9a1bac37e8f2b1efe16642e392ab0c6b18d444690d50a3e1b3e0a885e68cff471c4774661950a2a8c3968aa48b33175c1cf42c59a62462c2a742bd86321b8429284890cca1c0c2f486850dce400c14e86cf105641343de921d2361027616a82c480372bb4401870910822adc34f86eb10be2bac795893d101e186473e8599041e2b843628717013a17842f386870b72122c330867f1426) (ReplayFast.packedGroup 6 0x11fc01880e50bda17ac1178115037e1d1c09d888101e203cc5e68ba712ba052c74d812882770114021804116e22df479f8b7881af000426081870322035c83a907700ea04ea0dfc4ff226d067e58b8a9f1d1a383c53540d780020aec15b82970322061c60280d70f0e1d945f7910117ad04ee0cf80310bda17ac5c2813b17dd067e0798bd6833300c42f685eb178e2ddc5ef80f30277010409d8880830b17cc082cbc716ee39cc5ef4103881e3c7206bc5ed0466097461240d5833a314203fc5ed030e06440ce8bd917e203cc88087650f0e01fc83a8297056e0aec6138c0701a30974119407f806217b42f5807500fe22040208b868197336c5794001800230fa05ac5eb0bd211bc22c405b81d612c2028c0e509823ecc2fa84e709be0ab4259400180a2016c61c8001176615642ad8c4315ee30ea028cc3f00022ecc05a8be700a203c407a88c9172d014606580b517ce30f40008bb301aa2dfc0df8bcf02fe31040288179172e14fc582817b16c5032e05a8be7187a03445cb80011766032c07a88c88197032c5bf80d580022ecc2ac81031885032e61e80b517ce03445cb80d7019600bc46840cb8196016c61c80011766010c06a84d109a63ecc61d40d781a2233c5cb40d180b630e40008bb3008600c407880d11886156c0818c3b16fe3ecc06584d101aa01dc03d8b6302f62f3a06ac5ed0bd61caa068c0010ab22eca05acc3d00022ecc06a80b5172e035c02d8c3900022ecc0688b63020a156c61d81850a7614fc88f84c518810616000910b176504160008bb3035606d45bf90530ab613d461d40d180022ecc08281b501a104160008bb301e200c402180510bda17ac10087770e6201dc068c10316fd02d661e847500022ecc06881ad036a06dc5e78b7f186e061416d8c41183e06045b1802f094e142405a410380b630e40008bb30ab643d461d40d1987a00045d980d101af156462140d181aa016c61c80011766156c61d90f51f662dfc26880d10eaa1ddc7ca40d180022ecc82e911301ae2f3a02dcc3f0bd6016c238843d0a7a31041598b9700022ecc0c28bcf031e2f9c1cf83370332034409040dd8d46187a02dc05b187d02d60008bb3008601440da81b716fe30dc16d8c1f01a6017412b82e71821016e02d8be70fae1da40008bb3016a2e5c07885412025035e0c08b62816b1f8440f80511e321f7c01a80011766010c2f685eb0a7a31040c28bcf01ea1cc403c819916c5016e3ef8035016a30fc2a0805b172d02d63eb876900022ecc05a906f172d02d63ef803500b700045d980430bda17ac0c5817916c62f3c006c07901ea1cc2000c00d04de003402d81d5179e03cc0008c3900a230fc2a0908b0565016e006826f00b602d45e781e31886077c5bf8001187230fc2388be700a204143f0877911d102d60008c39187e11c45f380b5172e15040829083220102d60068d7e80b72f9c61f800d024e2e5c0008c3908e2150408287d70ed244047568bce8003003402d901d01ba307c0288be700021df43b14001801a016c0938b9717ce00c406e8c1f00a230fc0008c3b04e242bc6154001800230f461f880501ba307c7d984d10c11016e06e8c1f000230f406b800d00a206ac02d81d503be07840f18be716fe30dc621840125b602d202dc1ab01ba307c0008c3d01ae01445e7805b188607740f581ed17ce2dfc61b840125b9016e0008c3d187e11d40d580dd183e035c0068b4700b630ec23c842d020607645bf84d5016a1d7440385070d4a3114231860b1d61040e00085b7001a13ca02dc557187d000661f847f01ba307c006805102062f9c06981db00b600040938b97033e052c6158263081e08d41388c3b155a14ec08a852d17fa11dc135427181a6011c2368892846b11fc08181db00b600040068127073e06a20cfc00d024e012474c80e5033d016e018802f172e2d8c0a380e5009100060008c4508ee037460f82650356040c5f380d304e230ec2168051059a2dfc020912a8003040c5f380dd183e00345a3805b000230441138c3b046a09c4131825d18562ff40a583c7213909c602381ab01a600340288ec70efa155c6bf8c43172e07b461b84011bcd08d601982ca844f10b426185ef044d000612b800080b706ac06e8c1f02062f9c069800d00a22d1c02d846d187610b426185ef044e3044462878d2251089e891860f044e3d9c32f41db81ba307c0818be701a601442f685e900d201b412981db035609c4622827b11ba30ac608840f046909c60d5825301a6014423b8001182209b4615840f116a082a000c1ab01a601442f685e900022dfc0f48c37080208d61219203040d000602285ed0bd2090c3c687910e6e1d6400080ae83b701b4006812c820711fc0068eff01d2407400681d5179e094c0a480dd183e17b42f481db03b230dc5bf80c925fe1d643c887e9048630441368c6f1856082c62240dd801a17b42f480dd08fe03ac0808c2b02062f9c0a48eff00e6341c1298271188a30445fe8c3f0416210c422878d0f06091411a8339172e30dc0ed8126820730fc06e800d1afe2e5c0fd8051073e310429f8103094213045b180cd0ea20d745e781ab1d59040e06e8101185600346bf8b9703f60e7c620853f0205045612f82350ece0452081c0510bd617a42f08af7187611b42b58825103a20cc3f3820b08b2311426889008203))))) (q (q (q (ReplayFast.packedGroup 6 0x108435989011c6a4672004d11f173a011c63b800b17262e7c2368145010a2e942f785f312022e3c268825f00121f9c03a4085828a11b4023802f04ce082c425805d019a155c0428b8c812f099c02385e9012d002e0058b9e812f11bc899407f881e098c06785ed053601fc1194067836e081a005c263019e447c5ce8047005e17b423681450e7e01743c1884b04162e942f9802104662e3a002c05308fe2d4c25080d9172600145c680e9173e02645ca826300162e9404b8b891dfe09d4033409784c6128459c85ed0bd2156c5ce842d098617cc8ab8b8f053608cc3c087850f1a1d3c12a809717220b8c5b7400b828a098c067802f08ee082c422884b1e0a1e0c02e800b008a010c5c78b91171209a40a48cac813303a42508b5302a2012412980d6800b12840028f050ef22e7c0a18762800b033c63b802f08fe2ce481a8099225e025414b8b8f16de001406f85f3174a038c5ca82731b8e21ec4b08b9117120cfc1758b9881c7327c2379301173903660298c7701b22e740778b53171a033425f84a101c63c143bc80b3097a2e52077cb9f0aae0212071cb39225e0b7c5b740d98a163eca06bc0e9009209cc033c067171d014e22680528197212c31040b184f6258405840678bda019a05ac29b211e08ca042c5d9174501d60178b391b8a1cdc5b780cf05be2e4a033c29b04661e143a7809880a72d4c29d847f00a62e4c03389011f662e945ce808500be01d45cf4085808e11bc0178b8d019a02145ca80b3820202c65cf855b171102160a082671b51019e5a98053172616a459c84d100ce2e3404284e509c213b42758b9d16de35d403b80b307f2108420d8b95173205040dd80b0816710745d280b50fba1d64059408596a616a40298b930bc2019e23f805f00a1014e29d802f08fe2ce40678053174a09940658067010a2e747d985f50a2213a427384df1cd62dbc1558223008232ec5ca8b9f028a3a2a057c0770282103c0de80b0810b0994057851f09a21a8c04240af88de011c2f4869f0c3e212c41a805d104604c40bb8273172a350c5cf406780a6032c5d28265019e00bc03380e901be144c5c68b6f008201dc7d98b9d08de035c64f874f0eb22e5404982971976009c0578a1d035604a45c440d781d22e348408143173d032e5d28265019e17b45c7829b04661e143a780cb018f037c06340cb8bda2e3c11987850e9e1e2c42587810fce2e942f480cb173a11bc05a861f09a2035634f8746819744dc98180c7a5d62dba042c5e908de02d4742861e80a716a40108053171a17b42f98b8f04ba08cc20a80cf00ff1e0c3d082fc80a71794028d0890df9008614d85f3171d00262f585e908da1162003c001000e01440108009032e014c0ce8ba080a703942608187032e2e2c59c847f0b16014c3278653058203640658b6f0fca06442688b8d035e031c81587550eee3e545cf4053832e2ce402980851725014e0cb8b9f032e2ce406a8b6f01ca1304041807f00a5035607284c1010641dc27784e30e8e4a943488cfc810b0394260808308fe0adc73b8cd721821a743f240838cb20abc259407f832e130407282bb0be62e9484b8cbb00eb038c5ca405381920104260818717162ce42f68b8f006609740298233052e41d466b8025032217e42618b8d173a050c0d78eca80a7130407287810fce1e0c5c7803321123ad459c847f0bd617a42fc8053173a11b422c873f09a204c4009874680a73dc43138e6a80a314ec010c009098231dc3d8818718fe009483a82b71c560f0c0c88197033a2e4c5c68ba10b0e20fa004c1971735001e00080070a7600242608c770f622ab40c38c7f004a41d414b82b7057638ac1e18191033a161c010853f06622fbc20a8c24804300c42f68c5d184e301c62c8bf1027e11b4069825d008e3bf2004cc4f0a7e0352003c001000e313c01885ed0bd617a409f8009030e2f4c07981110ebe1d843c6877900420144626807f182a0114440807500f62e040c8849917d606ac7ca8053048501fe0288c4d08f604fc07981110eca20d45a5803101ca17b42f58e6518aa11dc1058c2d04da258472d8e5517720544308804317d6220403f807500f630841b482d3170101fe13280d311a90146079813f006217b42f580470ab6155c4408bb918a601ec86f8b80804304fc0c38bd301e604443b288350ebe1e343b5833700a230540108c2d022a082c6008c5504423aea028c5ed0bd2091a010c33706a60d345dc8c47038243ca004c5ed0bd20a5c15b82bb1842300412e8115046630b43c087870f1a1d948378111177203bc0a58c71025641b460a40078002024428186470c7a17a432484c1030e035c09f807f0b16001c63b87b1155a31fc00d80250b0e12bc83a86c50fda38ac1e183bf0b2238b40cf8330800f04fc03f858b098211fc08586d7000e326c83b82c109de138c3f292a5085e45da003c13f01ca061c23f85ed000e41d414b82b70576064408281150042002408887650f0e08cc12e8bcb00f62dea010c13b006217b42f581d5110203bc07880f3178a2dcc5d38bcb12ba26ac5e84007827e01fc2c5810b0dae008c0108075010a020c0c8813f01ca061c23f80310bda17ac0df81850332347c02881d5000e220402380411705001e09f8031000e03cc5e28b7317ba031c97d41d5806217b42f5813b179a03cc44041bf8982) (q (ReplayFast.packedGroup 6 0x2c43ca808501ba038a077ceeb178d038e0c1818d1789037601780430bda17ac03c80f50e710216058878d0eee103c09b8f1c80130214058878d0eee0cf45af80dd00122f8c06684bc801300bc24180e9009209d45fc817900122f2a06ec14d17c60334090818317950216058878f0f0609642f68073029a03745b48bef010a0fe420e8297056208cc602408581621e343bb813701090376058878d0f7e1e3c3c1833d04b204dc062c05d01ba107202ec6b301d617b414b82b905520ac41198b3f0ab6300c2168e6b0986455a023c5ed16ca011c616805d184201cc09881471772031460a8259067a02c43c7878d0f061efc06e841d052e0ac41198c0081bb0fe41bb40c580e6051c5dc8c4f2542156c6268fe3083a3e2c73240b184b2031202ec0b100b903162f685e9259502c60588047185a03743bb87790f1a3c1406240dd8282040a062c047185a098c06785ed0bd220248768c01052e21ec1218c14808f120c0c183f50bca2f4c06180df17d62e040d780470eaa0fba059c41910a9011e3bb8f95189d00a6399875707dd000e0008007000a000c0148c21008e313a058c18317a5011e023805d831a2faa023cc5508ee09945b285e90286060c5e980dd18aa0994067802f108a212c782805d101201146008c8f182900a600080070006001401480b116be06345b6826516b2050c06980b3008e2d52059c5590ab62dac57b8b668163001c5b440298002001c00180051b5e02c40148c311d0215245a680c4805306340148e810a9202cc5a780c481673a042a480b316860312059ce810a9202cc0a180ca81673a042a480b301972cf4062d06b1afd02ce13280cf008d00a60c68c1d186a2f940678028808f11dc2f486210fd21dec5648200805300a413284770bd210540238620816302c40c6802f0166060c0a780c501b2033c0658bc317522e9c23b82650286439c8958297053601145d5887b1759032e067802f008604e40658bc50e222f72065c1390086033c01785ed0bd601e400680f50eee1ccc7ca80cb17e903665f18bcb175e03347ca80d7801a1dda062c0c517c62f2c0d68bae818b00bc06780c5038611dc13280d7008604e439b800d178a06e45ed40d797522e9c0d98bc0818b06ac23f80c517522e9c59d81af03622dc45db80df09da0b9472d82eb22ae0224337851e818b033c01785ed0bd6010c09c80c500f206b407a8bf50e66032e23b82650e7d03165e281b516e6156c9808bd4816700bc60e8c35176234545f280cf04ca11dc0218737225600340dc81b5179a30cc7c28b7c816306346128bbd17de033c09a818317ae025e00681ad22510216066820880eb103c0a080cd0bda0a6c11987832219011e3bf8208804307a41ab8126803f4814104400b8bda17a46128c05170a103c14d84ba8007000c002400980f201142f685eb0bd2095407a91f280070024005802100062d845b48b6516ce05141058477106a208c2b5853b0971000e0c68047003e066c23b85e1028e03ac2f48d7f066e01d46268c2f17da11fc1338413019a341c0018c1680eb03ac2f4847b1a0e012457b8253185a2fac60a8413019a000a023cc4f18ae10b42a5905f031a178200fc18d005e007c62b8c2f17762fb423b8d150086033403a401f805e011c5f58ba917de2f9400f842d0086021406282cd16e9011e0148047012e313c5de8b4d005211ec04a80b3170902560668077036a08043bb87790eaa3c14889809509a2128495b4097819a00bc04b842d01622ec40638a1d16f9031e5a280b3a60612fc25b82de816302140218041059a2dc204bcc2d1772010c0424047819a00bc0238029035602c404b8b4d177a0a440da8b84816306ac5a28bb1052206d45be4097810a010c5dc85111f65011e06680290402011c3bb877b001a1fa45de820b1761021623b8074808f00a4100877b0fd2060c5e6820b17ad0086005800916da315461a8c5b031a0082006c043005e17b42f5800c8043317c5fa842d028a060c5ee802121ca128482f8fd3223d00860d98af718c5002e00480eb00162db462a8c5f186a00bc23f8145008e0084066818d17e9011e12f825918164a8460d402188da011c2f685e90e82156c3ca8bc3028e35fc6838337048a306a005c00901d617b42f4800b08fe00840428b6116d2099c10588430f1a156c5aa81471afe341c19b824516b9021601480eb005e0334042804708de01d42f6855b1762051c6bf8d07066e18046074085819a00bc04b80298282050c61840218042014c01780850052051404cc18d17c902160428097812e30c2042c46f008e06345f2807584ce437410540218042014e0c68b58804303140108029831a2fba010c18d16ea156c2ab8ba91a6207ac5f9400b88de011c5b28c2d189e00bc13381450416212c02e855b019a155c5dc8beb0c66314a004c0eb0bda060c258842104ee3ebc23f847b189e0cdc5b28c5517a63134017818d17d603340a181210c022ee41a98c14800b2e6c5a9847f00a6001488f844f173a00a40048b9500162e9401080b317250086237802f0bda17a4067826500422e340748151009209cc5c7829b0466032c3c540218bda2e7c0a1855b1712052c638812b17220cdc300400b973600245ca911f173a31dc23f8b390bda17cc2f28b8f171a03340058b930042097411987890ea6031c058400b84f6) (ReplayFast.packedGroup 6 0x3e8435d4085829e12c407d8084814f3ebc05881a30342029c059836b079241dc38f40b3a2ee026c24f40a78346068402d8691004a00ac86392fd014e197c183926b03de0bc2058c16303ca079c6618ed30792368a04cc0990dfd02be31c80998c76157204bc53b0c621bfc3488092812b0e040bb87b28127259c1398f251df244440708c7721820a9c09e4085a4c2161a041c97b0b76282203fc527112d01ee2ed820e80f339343468f7f0dfe09dc81b859900ef1b3c1c140758c2e45cc30a406b81d2131a033c6690912353a032c7051aed0176035871a801b01c4006405b8caa020a02bd15f0179014e88e8694808f083432640458dce08fa020c6470c5d00ce7518ca6805f1b4c29040298e063a4a010c70b0acd007e4ca83af1395003e03986fe801b112c89085fa801707340e78c8880131a7c1074007841e1782002c69105be1ada001c007000200140018483008e002400680f9028e01cc005800f004230745a1818307ea44d45e58e8101be441403c8b7b069630940d790d502860fe496f400b801a007c5b08099028e00a45be80df00ca09d45fd800b008900a601480cf00ee024c3a78785006617b40684029853600ca00fc48303060fd42f2827b0186037c00f80b300522f445ab8b7317ae01dc0a189aa80533a042a4802900ae097412b802f080206c40ff87770eaa0fbc2f98b76805f09ec059802f182500a6740854901f200a41a98d7e805301047d281ab0be6014c0148b5d00162fda029cb5100162dda020c5ed066e41ac59b8b35168206bc120402f81f244d40c1814701fa0d4c36d90d508322d22014c5ed0bd2090c3ad8718803f3a042a480ca801b120c2f685eb003e010c00680210052060c1fa85e5178a037c5ac807901ea2dd401787350eb243ea014c0210bda17a45b08be501d2053446e8065181e094c13a80b517f500860108c1d17ca05340394021829e17940398be2801b007c2418021001e003401480338be62fea014c14f00e617cc5fc400f96be016c5b0400d806607ec02184830bda17ac06680290306053c1fa807301be2f2c47d8079001a03d400787770ede38fc58d83f9066e2232014c135090630743598c31012a2df4063855b185d00862f680d3004200cc12e80290536002c11987850e9e0104022c18317990106241818307ea037c03340298086120c2f685eb16c2060c1fa8b5701be03d45a8807b0051008601085f316b5008606981350306025c2f98bc6803f2ec45aa8183029e17945d3807317522ebc00585f31755002e2f6825d053641a44044009808e0024005801f031a2ea200fc14700e6007c0c68be2803f17b4131805301c617cc00f829b0466419c976401f831a2f7a005c14100162d540a3807316be103c010805d16ba31bc06f8b51003e1d540c183ef16ad00863c6801f8eee3c72005c1410bda17a401780cd0016008400f814700e601d46068259008a308c57b8c2903062f2c0d982010eee1e3402040758282103c78e87770ef21e34782805d03062f24404807480bb098c4624045808a17b42f4846d0e821e54020d06d1afd007e0a08bad04b2007c5d7840f04b205042f685e9240a3c7200fc0cd0bda007c14b8041056208cc5d540418bda17a4847401f8bda17a420e83f9003d008600580cd005e05042f98021008201745d782d5176e0ff4104877b1a8e02145dd405d8be62eac01085ed053608cc3c2874f21de060c5d34041819a00bc0a085ed028e01cc63780df00ba060c020829b04661e143a790ef00cf4bac5b9404196f601045e581af1f2a44ac3bb846d0eaa308c670842d09a2118202ec14718de037c03985f317f22ddc0338077167e0334017814119d226ac3bd8bff1a8e0d6c1138c028043097c0788bab028e01ca005c00b04be17cc602400b801630642f980cd0bda2ef4602814700e631bc61280df05362e14119807720c9002e02e8549177a051c039818317ae01e42f98c25169a002c60280210536123c625405d9d022ef2004c047001202c406280cd00ba060c5e480d7097901d62f98bf680bb011c05880c500ba04dc2f982d501e201d405781b9036a0364207807f1e3903665e58c291f0a2dea057c1370be60b540788075019a080403fc7790f06060c2f680ef179501d6066809680cf060c5e3405d8be6031400480b101ba04741b6805d00ce03c403f842d0c1e1184979886b09a202bc03a8b43123e03cc06c40af97f22ddc0578c0881e3097c1318bf880ff156c61180751805019e612807f180901762f980b1018a017462583fd06761f2c0c18bd680bb033408e836d00ba1e043c1800d0ef2156c0338b49189203cc5e84067826e0ff4033405d819a040400681030ab60174078841d05ae1f0c1fc877b010a36145c14103823a0db412f855b167e2f1c0798c02820304dc3df877701e2097c5ff83fd036e39ba078c1370ab6017420e83f906ee0cdc19d8b49044e3122062c0090162037409b836d17c217cc5ef825f17de03c45f182d517d20cec08087bf0f020312080cb3d023a00345e280f30ab62fb2079c42d0986089c2f7915f10220d82078c5f317be17b414d82330f02003407140dd8bda03a40a6807318de0194606825304ea2fdc14d82330f0200340bc8bc881632da40048b5d010a156c5b340858c1e273a004c13701621e343bb8009010a06340818b58810b))) (q (q (ReplayFast.packedGroup 6 0x3f0c109801280f71d2403d806b000a18e404c867081c7085c7a7839e81c335ec31b821880f701ec459859b0b5e038410b80e301cf2ca47a28b2a81c716a4070807b0b5a16bc10b820d032a063c0bf80e31e2a37b40c9821504261a7407380e9114e05644668729094903a67ec90990daa0c9c79e86f915ca1a9a073c5a901c201ec2d685af042e08340ca818f02fe038c34e85a901c201ec2d685af042e08340ca818f02fe038c78a819301de039c0748dca81df33bc074cadd16660ed444d40e79dba15042dd8d7d1ba2056488f9139156242b427b843f2132194c8cd40e39e2a37b476e80430b7a376c6eb8d7d19e6039c2a0850502b248d46e88ab1004a21d47ec844f25b23cf2070c0e101c63e02073cddb118233cc2a0911f1ba1038e2eb820e81c31d248b240dd802a10d206dc6ef068d03660e0838e81af38cc81940d38a06024a068c5c30e0d033e369927c819706340ca854e8193122c29385a6818f1b641908107059100562dd86e90e02005438780bc809b01342a78117005a0134222854c818b00e429e854319cd02f618e83d30a4e21b42bb8527248902be0d181a1032e02bc2a940b9a38e297205ac48b08ae16e444790bc8163060c84440af885e336a053c03f0851025e1d6800124e5015e34e805681270e7c2f340898d2613f2028c0891342017c29d85a90f5e001403580510232004a044c69f01263c54053805f101e0db404b87a70126268c044899d0b161644389870f132e25fc70f844d045e0cd42a940a78112267473e89990b72122c79580931346198c3819295105a1814314899e812f024c4d1869f0112267404b8591132e017c41b8f151e5639f430c899910ee3f444cf4097904e024c34f8089133a3c5473e92951331024e7ac805e811326942e189a50c06017e02f8078810b05d47ee40799dce01e202fc05f007a267202fc9a51dce268c02f89971336021443c8827108e16dc7c0408594a6253c52b8a5280bf19f44d189a500be26940428e0b130d021619b8799105d02062e084970e16165c33c90bf1e2e3b447c1850b099645f404081090892398414683a680f33c5403bc63100d7001437f405f9336170c2e3899d13324844416883d1e5618643148877133d0146028899a80b70c8491e4043958e00d6587872d161900c62c985910d8900760a780fa803322f46b68986800b00640028151042a004c8b285d900f21aea00cc00502a2085400986770d1e00140a88215002644ec10684fb00964b647d09115203a1aec9308f2d0bb61764232858122920062002c63110ae147428d80610e0e0e7c94f803f0a22007477c89eb000a09dc0358031006a1714053403590ae1ac41cf89eb0d5a4a7c383851d21ae3dbc1e4816f072e3d347b44031803a215c28e851b00c20e7c00286ad0d623be44f58d1d19ae0682002c03124c23be4337800480633afc00e88570a3a146c030839f2276153c018805b008500c602589eb006200d405c8cfb223e044a02dc8570a3a146c0308707029627bc72d8ec080870e7c89d854f009627ac09980431c0e35946dc8cd91bba06d465e8415040e1dec788855b1c06447c4c78f191bf9010e1cf804b00860994130825b1b7a39d46df404380960e7c02181330e0e215c4f5869f00b632f402f807722a617fc311847708e637ea021c04319d901de1cf8cbd026634946678ec70efa01dc3a2876319e101de66a8d611116376202fc69f223e3494695862480b704cc6da8c831b2632bc23b80c90e8a35a488f8038803b053c00e885702ee09cc4b3401d829e063c3d780130df2053c0c787af002644ec0c6820d003a016c27d86ef01621b540bc84fb0dd63f640a780130096146c28885d902ee02148a4831100bd016e27d814f00960bd402d818f0f5e08340c6818b02f2004c2b78f2b22761aec9308ebf0daa14442ec858724760e848a4805f8bfa37ca02dc4fb029e09dc07380890add012e02d804b00be3f0a025c04b00ee016c2c5851d0a361acc258913b0a9d017e03b804b04ee0c3402d858b01ce017c0a8856f00ba0226377897c80970224057804b00ee022427d805b0c56162c37c8f2b1d7e1b54377908902f208340c683a106a2330a025c0770112054402d858b01b6004c02586ba811301dc02d858b0bce1474025c51b0cde3d8c87c804b211101de02d858b0dfa1bfc844863b00ee04640bb407780b61bfc31c80991f8501ae0898f2d1df2146c288845f059e10cc860405b8c56025c2c5929f00b64aac58f405b93d6025c00d85910d8a229402d85c51109016e2c5809713d6006c2c886c500ee031428d851d114a3be4044806b22761c1c1fa857b0afa13fc0d1805b0341022645280c5215e025c4f5801b0b221b14555858b016a02f403b8095159e146c28e84651df2024c063863b0d5e1aac89282510112179438380cb24d2161a065c16902de08ac2bf40c7a4c2161c0b783f7231237dc6fa855b1ab1024e3568092818b162c04b89eb0036164436280b500ee1a4488889eb12021bfa03bc58b00ee18e431d88a080ef1bfc2c588a500ed02f64528f770b16186405e80778d7609dc3d98076817b162c04b89eb0036164436280b50a361474281861915561bfc89d8061012a468c56789b916022c645368a3b090e1a242df84570ac6200426c40b58b821e8a04ac37f012902ce092802c8163) (ReplayFast.packedGroup 6 0x1c42b85b70b8a140c073848b0df21bf430c848306fa01847c48073016e48c40c541ad9ae608348c9803507f21cb453d86ef148e1b7c00388570b8a039c9498af90a2a14640b2c0610df905860b281ad02c607740aa83f91ae6039c081816102be08341fc83ff041e001c42b85b70b92140c01a848b03721cb429390bd045620ac18d85710dbe1eac2a2832d15f2474c1978207045e2cbc08582650d9506e624581ff027e1a1c85e80b5105a062c3fe8270835b0ffc202820d009622941cf8005800a36720cec6d3259e154204dc5a9013601320cbc52323bd065632e90da82270d946ce84151b910236046819c819f18a4795408da06e39f4726808d25561bac7c086f9101e166431a408d9cfa1a6c0678d7307e60f847a687090b5a1bac04686f9101e09b444692d907ea4ab410985e703d212fc838408da556063c6b98f4d07c20fcc34d81bd019e06b42dc819700a216b4375848b0e120654089903d1af6173c37e808d0aba0a2c0f441958e0a06e4333827f0752379411791a70329033e06790a484bb09740ce40e18b4a16747b585d301c2178212ec25d0b4a1a7c100821704de1134220425d8d3e3ca44d689850dbe26142d481bd090e1a7c10082171f163f0c4c68707063216dc2e98fc101ee38c421d8995003e042c001825d0f5a0cbc1b686fd0dfe1bb430c8f891389097624386870fe61ff4924873d0cd906f64d981bd255626ba0dec1bd0e5a393402842399296319c64c40838c6e1572033c067007a1cb403b8a0e80cf0fe4033825b00ce020c12e416b90ea0f9489f818302d60d8c12585d48107019c041801313d627f435e86df13a9019e033823925563d3473e903700a63e042db872d140627b425a89fe84bb1cb450740678b523d344078f2b0a7216dc95582891ae60f2c11c825d00261cb44f6806713f50a262d2827904ba08e43968f2b0c324aac4ff8f3b1fa2282a13cc5c722a109764bd92ab04b908e601e823884bb1cb44bb42398e5a4aac503400d8cf6297c2d485f704720034222855d005a05ac8e6409d8cf60a24192839b046e0274409401384f23d341da83f90e2610241158495147616a43158013000a290c73c825d14710a4628c80a30abd0a1e3de826884f309e43968a8e84f30fe495584248417082c51542778b92001a13acee91f663f12138d2571c1d09be37e82510991027e226840d013e1532079c435031e26d40798eee83430a2c0d041b79b2634dc0db8dcc84db3cac86a86fc84d7037c45f84ed097e1d1a134c1151529099e1ef88d8822b04549558a90822b04541338e4d1529099e3968a7e8093432c11c854f0896046402442659d6a471212dca4101ce096c50483070cea2b5c77c90d719f23d0c8bb86390c761444592804b0aba19c47068b07000a0d9412ec4571bc1096e56b825d10fa1eac12d425d826e1cb412e8b2884b7039c56b825b0731097609b866b076a1b7c025871484b704dc1da86df20a208bc4b342578632481a12ac3d90441094e36f8f0c84a343642f34093842e024a123c6fd0bca1be2122c7bd1521090e380900e81cf3b9c07342419dce229a11fcee71a1500d6773803480873b9c02142359dce37b2119cee71e0d08b677388b884573b9c44d42279dce1982111cee711550886773828684173b9c38e42079dce3b72100cee71e2907fe7738f1283df3b9c4e941eb9dce17f20f4cee71b75079e773927883cb3b9c96941e39dce1f120f0cee723ad077e773904683bb3b9c7b241db9dce3d820eccee712dd075e773896a83ab3b9c4fa41cf9dce2aea0e6cee714b1070e7738a4a83833b9c53841bf9dce2a620decee7136106ee7738a3683733b9c4c541b39dce28820d6cee71379067e7738b1e833b3b9c4e5419b9dce29920cccee714f9065e7738992832b3b9c4e141939dce2a2a0c8cee71589063e77389c6831b3b9c559418b9dce2cc20c2cee714f105367738b0a82973b9c56f41499dce2c3a0a2cee715f504fe7738b32827b3b9c508413b9dce2aba09bcee7165504d67738b2682673b9c56a41319dce0f22094cee7142d049e7738a48824b3b9c51f41219dce28ba08ecee715dd04567738a9282273b9c4bc41119dce2b32087cee7153d04167738afe81e33b9c1e4852f0b3e38c40c18197029e04142c380f11f420b1a084c7ef222a08b2083c04f052615e41d1849b093a0c9c016401f9dce007c4c241058e162c8c73680f122d5040e77388a7156103467c281d70bcd014e029810301a20412081c04b13c5034672689e680a7279c08189d900a63dd44ef405380a6278c08189d90d1a0f8c4b982170ce2178c4ee810713ae05642b9882d107a0f8477282ef13c1014e773810313b2085c4f2866301a2014c4ef89dd0d360f8477284dd13c1040e9558102820f101c77381070e4e25cc3cf89df0b7627941d289cd0dbe1af44f589da820f278c1ed810593b21a7c081cee713c61cb44f241019dce213c96840fd84960d9a07dcee71396047c53e40f986e2043a07ac9771322260418d90a081e71c9421a4019917a006452683cf14b502be36b80ae81e3167c4308323064215a2077c31b2451036618d83ad04fe036487e40e98e0602f2062c3b700a1026620e92d70dfd01c62e485e080d301c4034851e811f058405d808e80d70f2c87e4039818a00e46d6853f19c9004e288806b0f5e)) (q (ReplayFast.packedGroup 6 0x1c4c387886910ce1f3c3da8ee11fde3fdc1a182810506055c4b2805881e34a9403c407d80f24a9403c800508a62c7203ccb2900f249ec4dd4079965201e47a68aa280f339f45818f2b0c32203c1b68d730796016c08f86e900760c741a187b90f6a20f43e688771ff62c846d58a0680b7016c5378f8b00b629bc81b80e680b701f4952807d0a5e016c385803b086a045456e801302d201e408185951c5e1bbc43083cf0a9a3cf406d86f90bbe0c8c190867306f603c4240856901a215746974169863e218208ac6f30103170c2d190a480fb00145348067800a40dc58e405b80b63e2c21a405b800a016c9528a6880b309647be40258a4642c2002c005004900ae2858856800b00ec02c8f4d000a2a8c2e683ed0b86166c0158fcd25221a644838467150e2a5c22b8e010b2604542489146800b01646b98005007a148c0d5803b0dba0f841f98ad3086a063c51e4059807600140d586dd00b2486c81c40599e9a01646b983e11511016673e803b000a01f436e8f4d002606ac54b911b0c7a287c4059038804b00ec00280251e722ca436e805900261af457c867900fa2ac40d586b900ce086c2468b0c80fb004c366405995ba009459480051e7200ec523814f156201641ea839d141e05541dc890a80b300ec00280251652291c0a78ab1077a163c79c852303561b7421a86e9063208148028a0f0cf60162012c0250a4600140d5803b0dba14ec3808a470b36051c0b7829915ba041c1f28435063220642f48588804b2ac4523808115ba00942cd818115f201f47db8b2e80fb0c6c01d92190f9e43f47fc8a0e804b00940408add1562291c18d800503560f2c70b8363049e092c59784f902d22c32012c08115ba2ac4523831b000a06ac9598b0d00fa0f2c70b8169004a2cba0b4c03b0dba1c0420886191e4d009643791751c1e093c34b802480fb4acc00281ab0b360c6c01d83af0e16148c36e870103022be42488f171fb605541c587cf24322cbc0b48e2510d200040c3867918f6133482a843b0886000c03e853f189632341a4416995ba1ba421a83790b650206523800503562ac42cd83cf03022be40408005035600ec36e85231562063c21a831b079e1bbc2cd818115f22c340b48185165d05a62cd870b032e3f6c0b48df90cf235ec2d9829100c1065e29a9174831f0f3c2b186e91a7e1ed20c2c03b0dba1c047ce841083030c6c01d83af000a06ac36e928b032e220c21a86e502aa2cbc2c284f0829f056444e83af0636190431f838f0faa46820a6c01d00bd03ce10b870680bf10ac02a92ae800b05340798add029a00ec009805f02e2053c1e5800482e3083413b414f81e62c3402f803b0026332c12d848b041a053c0b885b71c32086c8748831141e190477186b915622244523417180be05861068006829f00ec57c8161122103ce93d805f8a76017c0a782011e9a264401d8013206e03ca0a7c03b0b1e26ec01e8200829b05340a7816b9c9a27220a7c03b0b1e14ec0a79289165105360a68e1b251214ec01d814f148e2ac41d7831b1f164a245948211007629ec3748da102c316dc003414f87be07da0a6c14d1e9a27220a6c03b132226041d7814f029a10d20a7ce411391053601d8eef1abe27220a3c3bd02d504fe09f844d0b4a154a0a0c5b9161904fe6bd844d0b4a110437e8f6b07ea053c05183c4827709fc33585a5089a11040858e1f045e1b7c18d82a301220f1409ac14f0df900967d980250056373c32a8ed881af1c1429380d6807700ec09f405b8dde0f741bc805b043d00ee01d9037030900ee09f803b24f6063a05ec6291f8a46b46d58fb310f617ea01dc337035604fc73e86eb029a10d40c7803b216604d201dcd730796122c7a68703023e1ba409d80bd007615da04bc38100aa085c7cb80630bce1b5486c405587be051c20d821700aa06a4186820e80ab051c186841b042e015410781a480ab34c40b080970836085c16d88c300aa054c20f830307ae0b74168915b19fe15fc2f886fe80ab085c20f8161012e106c69882db1982097c76d814707f205c46968141041225643bd80550f8606d41bb833d05aa32da0b8c217083e058404b841b1a620b6c6608d170836085c1fc82d50f26362a0a9cd87196606d4693414785b6058418680970836107c10b88b3041e003c0a38153030208e20a3c41b042e051c0d183dd14290586181816082d703dc0b783e9052905861f083d703cd025e03b83d7083605841f0841f0796085c17c808d0ce20c0c380800112f626144ca89c90cd61b7c18d827f21fa49543e8879d101a0a8414f8091045e16cc46384ab012e26b4242912d0cf2186444f84ca82c30f8400f40c98a7e2082039c6e5019100e622d86ed007e1bf2002c00507f235cc03c83d1007200640cc80730e1a10e4033804b13d628648028a6110f2209c95a825b02de166c0834039800a0fe46b98079079e101445286ef1ae60fe40818ff50e1a0c7c43a913f0a2e059c0be81830176081c36d8431007102ee43a913f03063fd40b5854e80e710d43968198800b0ffc202820d00e60014452839e800b012c106800480e70584039802d87f248948c886d50dfa464436a820d232605c470e82930e1a223496c8cbb0d9207d40f88749017600b4861851f20ee3f0c0d04073841a35cc0b083f902060f348c98035035a07fc10686ef1ae6) (ReplayFast.packedGroup 6 0x6e400b41c3837a09a40e080151571070601e8abc837b02347a68abc83370db490640e3842e024a04ac21701c602548124181809e166c297854d01aa3f0a0b6c2170e75004e0098127076604f2028c05118e903f6384869b2079031e3908d72812f232c134408d87ae085c1de8427011a38542cc83bd012e2262046c2171c2a1c1a033c0950301016e1bf8381004f08ec0b9400f9f42003a011c067083a1bfa005cfd5042e08342cd800b0f3e20bc379816c80173f54106828f004e42d40cd81c71faa085c110819b038e3f54027820d051e008c91a801f004e085c10982150b36002c1fb80c70dde21848f880fd04e617748b5806100b611fc046419b9faa166c0be819b0b05013e0de85c10382001c02741c1a4ca06f62e0859b2566066e369816c82ff0f440cc416d848e1772094c05d0e5a00f409440c7818e05fc0b64129a06e007c7a681c3038239f40cd848b0aee20c47719023025106e62c88ab504d2032c512415780260ebc0ab41b584d20c6c47241ad8de201d20d1c5bf029106865848ac6815f047c6b2400d877e425400640338d36395c00885b10d02203c81b80331f5e0e0c10980ae832f16c404f4113850a383c83f860f194a24ec267407b9a5e360c03d40f78cf64102005c1cb001635340e48cc8811b33d40a3407ba16e345a028cc6b036a3192020c07b022500b693d801f80a23934046800500a200b44df859b01ee007c4ca81a1131a261418c8217032e26e436e86630e0201044e281a30f3621f452989ad1fae3fe40de897b082209fc070c6190d46480489640418c5221247e28fd71f6647da016c041132a15b40d08051042e00b42e987068083023402882170ce226141d781a1131a0c6436f856d115222b41fc86e9008226b40d68da113723adc07041ad8b6e459c8a441a19f1601460d080508347023438089c5075626e20d0c08d01171cb400240879c220c540458086832f38bc12e418f86da203a0c3c1cd0222486c0c94185957e2a0c24580ca80ef0e942cf8254800b01dc00240698d3e01a2073c69f01cd001e34f800681c7038c002404b8096001201ac69f0069025604a800480871a7c02141819de600120bbcf4f000905ce34f88b282e31a7c31a416b8d3e089a0b4c69f20f9058e34f8f90828f1a7c10340998d3e026206ec69f256d020634f87e480cf1a7c96b405da556001202dc1770009016634f8e08809f1444002403b874a071c110402d9c2a016a002c0591c9a00b40d5803b009e0174040800500ce0372084c1590211017602c9037005a06ac21a8059101e3cac13d86191cfa1bac6b987090076013c00a8081152e39642d4897d1e76051c747805d0aa62a1c03a855d05c2455c42b40819e9a016601d804f02c602042c8805882c700ec0b18ab1075e291a0b1ca470076004c56e83b910e2283a0b0c5a504dd03e637080f880ff16ec03f41578442082a0a3c245156102d634480b480df4764119405d80de01720a0c5a92559031e063816c822b004c0f74005800a2a72084ce43071a19048d241038dca169a07ac1ab10bd03ce2c682bc81e306ac33f40cb8b761ffa04cc421130500ce3848032810300b4027803b010221e441392b500b1020601d809901021c5204cc03b0cd20162040c6df148d01f64be86fc80f316a410b826f0992111c220402d819601f401680430102386c03c40418b2219a4293870106360ebc38a887d0a5221a42f68bf102b60102040c07900fa0834016804f000a00ec040809901962bf40a08a350dbe0ebc35e85b515c5032e0b88078813301e40168a970b92024e7c58706810301e4106827700fa00b4021407da4f601e601681bd1cfa272202dc21701260ef4289850f007e017a016c02d00b6080402d8005136a16a401684d1206e203c795813f0c69016e040813f005a05842e58235009e00ec56e801325261b7c115402d805a05ac9449285141d00b603c807d005a016a040c005136a49ec58e402d9e9a27241f581630059016e03c805b01021a2404c8f2b24f618a44e0409980760264027408180f2016c14b8131000200ec027848b0102026611586df25260162040c03b0cd60a5c3808d73079649ec4c880f504fe3a4203ec05124f62b7202dc05b007501e6027803b0b7201e40b592890422386c55883b10b6a291c6898af880f300144da92891639016e00983b9018901660028b1d027e2be2027c04f00b201e403e8147000a3d34103404f80fa06ac02c80790e16016c19b852f0cae16544208e311f8202040788107038e013c4578393077e032c08b81190ad204240d58fc3013209ac6558adc81e301e40b78058810301e403e814700b101f603c805900fa02040288005061e26d2040c059000a03c470d8aca80fb0fe403c8059000a01f40b980f1040d01f603c807d1391016602c803d00f101f63758005010226d202cc07d1392016403c805b066e040c2e080f28207040c0028b1c8207016c08f86e900b20cdc03e8e1700f21c2c01d85951c623f04420810b1f662ac4586831d02060d0c3da87a9148e1b7c1d7832e8207047c1fc803b06da1bf437f86ed0c322cbc22b88771aa220e439780550f9a22246998ffb0f4a098c17f405980b60cdc03e8e1700f21c2c00283f7040e080408185951c5e3f0442080431f660c7401d87010dd2047c6aa8d511aae2edc22a855508ae)))) (q (q (q (ReplayFast.packedGroup 6 0x52a025c6ef1f520592024c20d00fd00e60908f4d00720444370803d026649ec00f9037030d00e67a6800f032e3d340c98121063600f409981d5026207ac333827f000200e40c88687091643ac0ac802c80733d3475b800e803706c47f0400f8e2e063400786450c8608b40278137003600e40cc8049003e08342e48e69232602a40f9404982b215dc3ea83ba80731c5c007822d009e04dc342818b0c86063422e801f02b215dc01c83dd009500e638b800f0d0a062c116845d012e007c0c6814b079e022a00dc717001e08b4027868503161a0c00d845d0dea093c00f8d11012e021c1e583dd0115006e0aa8717001e08b4342818b0c8a06340cc86e90036049c22d82490aba01247e18513007101260cc814b03fe22443e787b71e6a08f447e401b8e2e06340cc831d001e08b402781370d0a062c3228003033e46c44188ee3072221240ff400f8036003c0aa87171996083403f81370006052428280b50316008634b80bc801f1c5c010801b041a003c02485a900e6038c7e18d7f0b92153c0b48533025501ce2d48003199604dc244820d01c63f0c2db85c90a060524039806701ca037c0d2841903e1019e7e185a9007e0354220825080931c5c0c68199063a332c09b8705033e01bc29281270dc221240c5900310564a547348148801f1c5c0c6802103320c7400d8ccb026e08340d580030cca052c0ff800f00ce067c29280a9018607cc0a485050b720122061cccb026e14940d580030cca16dc2e481490a0a0122054c20d03da001a044cd8910c5019e38b801b00420834033814900ff17240034067841a13440338ccb026e000c2dc8505199604dc24480738dfa1bfc37686191f12062a007c717003600840c681ff0296066418e8ccb026e08340d580030cca464c0a485270a0a16e4024819f024e0dbc0338ddf02d2003c2014067911a4b645da8fc28093000c244806f108e392c41688310ffa3b8c26d88bb1dbd00be2f685eb17b2056c5f8402180360fc40018717199604dc244820d031a1994093831b1f16052c111802102aa057c01781490b9207e422e80890246062c28783010bd235bc09e402f8912019c2dc8e7f1eaa42f2010c3f1199604dc106870503ae076433291930292149c28280670b7239fc3fd87f90fee205c74b882910b24a54423858b033e00840c586e50e4621dc2b0802f0aca09fc30c861b0c3a04e409e804901861d12010c3f120fe383c30c8fb30d52050417d81130279006e00f8717031a000c04b801b033200841fb80730f721ed43e6883d00aa085c1e9812721fa04f41e1902506fe0e04054823d05d201fc07b81370142013c0b9803f054a052423d86130c0e062a054c095029214040b94073842e06340cc83d3063a48347fb836d047a01cc09b804f029202543e88127204a43f409e40958ffa39fc228845703161a5c4434073842e1ba4244857701d220b43609273204a04f2010c0030e2e006c0cc86e9003e06341e9831d01f6025c0108137091201fc0ac85270aee03a411e9011259220b436087b5015249cc176813d060601ca010c0030e2e006c00f818d03320f4c07d804f0016052428280eb00421ee43e88094804303ec00f819907a6002c001804f02921414075859b012e1ff473f8d2908a2115c054818b0d2e042c6988ead025e3c3c010410b8d2e000c02781490a0a121c1e987050cca06e45db8169109a49cc13e813d05ee0bcc309830511b903ae2ec901d1aa5025638b818d0332007c1e98073202a04f487e812680e7066400f83d30dd203ec0a5903b024d006e38b8097003e006c1e58717031a000c1ee814b0116062c04a804f0292121c28280731f11025e2db800b047d022e38b814b031a000c045804f012b04dc244857710623b8c81181268117383c228814b031a05242438e7f0ff220a43e68577026e166c04a401b8e2e007c0c680030036022c7c5814a8117013c0d1814900ce39fc3fc87cd0b360f3c045818b012b13c48ff81268117013c0a48e7f0ff63a5c43b80738c3219da033c45108ae383c0c5401b8e2e06340018137091205642bb804b02960f3c00d404b8e2e20c4771818d024e019c09e81e71fc1006e0018717026e12240c6857710623b8c41681590cca006c13f813d00960e2c1118067842e4052025c31b024d006e7d883c0802f0f4c374811f01d237c42bb4003800605146b983e1000605147a6803d04d249ec0f1801f1ae60f2c08e81cf02520c7429385bb20221ed40cd880e8007022c001801f24f62af400b820d011a09a40bb804b012a19c403381b5146627f41e58252802f000c00f927b157a1c043318a330dbe332c578808d04d228cc18d80e30b6e172457380731f6e2bd2001c1bd002e3934519800302ee000c36f826914c2012c04a9286800709a418d86df075e3e2c04b8a610382013c57386e90006006c29180ef0f6a205490688f506da16cc57a400384d23e2c0e086df075e1c042cd8e310216085c7e18fc10876000c08b80971ae2013c573818101be03ac061850303560b1400585b714c224744908269015a055468691190ad21a8c24283491f122bd2056c6e906363fbc1a287cf0fa61eac29480650ee60cbc199852b03a2074c25e821d015a48fa0e0ca61002a2bc20dcc3d3023e354a00bcabd037a09a40ab8a250636070455c81c3149e35cc88e83cb0b76) (ReplayFast.packedGroup 6 0x62a01cd27b041a332c00a8019005a08ec007806f1b260104202838307ce3732013c20d000e17240b9806d00d2148c09386e10026049c66581db041a19e40138033a1f218dc2d986fb0bf2062c37186ef045e17a48538198803300ec01985cb199600e412d848b003100ee01985cb0072010a019c0330b5232a201cc033041a16a403840358292062c2828f88803300cc93d8019005a005401a818b199608340738fc30b72140c7c48619027e1be400786d52531006601986ed0eea1bf410685a923ba3f0c0038171011e1a5c747801920be0a3412686d122ae110200cc0190b5500ce93d8146805b1cb400a4019822e175200ac0191996005200cc01f00323d3401d801520e63ee43698acf005a013c5638a5b0df218a430c8e9515b100b600c803b002a05d47dc401580323d3400a40198032450c0198a3100662b64023804f1d420064377806513ee0404665801f00761684385802d00720c6c098859d0cf22b3c69c85df243235143e780d880cb006401d8047209614640254019808e002c2db8ccb003e00cc0278ac71226243c01d85a1005a00e4380801914b63efc1fb811f1aae2edc389870f00ca27dc825917b014a17647d98c6d1462355468c8d51028603343a6846d019202b2032c047199600cc00c83f700763efc00f8a5b023e00e42d08d570e26350414b8130808f00cc00ac01501cd00ce0168015007600e43318701007a35cc73e83cb24f62b0400f85bf00661b1436e852300ca27cc0ab8a2b0636011c90a83890c96040c07e903715a234f452a818f047a0d02023c015007235cc1e580330d8a28ac18d804680cb28ac18d90fd008f1f3c90c807e8067005401d8e7d158212845158f2b0c3200cc4f990fd0fa23aa472f40339e56203c13d86eb1cfa00cc01d402d802a2a1401e8240802b00ec00a802d151a49ec00f804715023cac30c8f3b019e2a1a016cf4d0072198c2b6806503422b1c01d86b913ee28c41dc90e9159e149c24580391e9a28c436f8ac70cc61c040108ad902060c5c18c92990059019645b803a805b02ec52d401580e601ac032803b00721c040168a2724f616b46b986df0636007c1e58159029e3e4c55f87cf1d1e203c7c08527002a474c3908a5115860d340d6402d80e601ac1c28687091600b414b8131000249cc3e880751ae603141e586b480eb357c87e402d80d600b403a848b00fa00ec0cb89d080fb01ac6b983cb019600e203ac07300d601941c280390cc601d400f911b145235cc1e5818480eb49ec0354073870a055c01c406b870a088c01c866300ca2b1c03981470076065c03540738ada01ca035c06500720e142b6866313ee0404563806b159e01ce58490e880d700ec2d680391462113409d855280cb00ec8d7801f00ca00ec0238039029e3adc0a34065807600e47a480478b5a09e201dc0390006011c7a6803b0b2201ac0ab80650ba2007c6b983cb0b760422032c0471e9a00e403581570076000c016859102b201942de8d5f0211019651385bb0ae100ee01d807d18e6019402387091ae616a493d801f0dd63cac40780731f0205c41a68ad1018e036c298807480fb39f4023401b803643f2032c0471cfa011c7a6927b003e35cc1e5803b00720194362818514510196023803b00d6019403e807f819e2b4203ec039008e3d3493d801f00d6000c331848902b2055c4aa406b808e3d34143406580d61a142f4804724f6007c6b983cb000600e433186e500e6056403280b5157d01ce023803b00062b0424385bf1f3e3e22032c6dd0912056403291c880d71a142f480471e9a49ec00f8d73079600ec00180390cc614140b18c73157e056424486dd23921b94032c955070e4752023c0030076096c03289f7008e007c01c8591146222548024047807216444fb8a31200a21e4716882707721b7c24492930d162b1c0aa820d008e464c0358a8c80cb01cc01d80030072198c380807d04b6243c4898acf151a1644244815714621b7c18d871510fa21e4413807f0356149c949868b23a62b1c0aa8ad90b52083401780650d8d01fe5468003091215dc00f407d877e01cc01d800304b62b3c89f803914621b7c24485910e02296c18c807d0daa1b8c3768a6315b205542f4852710a501f61df809d1af2173c04d855d0dfa25f44af40738076000c01c86630e0214ec36e859301ce1224292807314b601f4045807f062e1b547a485cf04063ea456c855d0d0a40643738671053a1fc4415904d02ba46c203fc07314b600ec073800300fe021a045c07d007201cc52d803b01ce149429d8003074a294c7a4887d04863e9a043c039151a244c4878593010e05540ac801f041a19c401786e90c5a3d22043c4890072198c111895480ff01f401c807314b600ec0738525000612242c986dd0a761c0453181550aea20ac1018ad920323d2203ec039000600ec073807313ee296c03e83b91e9101f601c85250a76294c43e80391e9225b41218ad880e700e4039803b01ce000c1118911009616dc10a800680e700ec0738003091200e433188a28077000c039800b0b6e013c01e8acf007600e45638a5310fe1ff473f84511f8a3a82039c04f007a002c2db859f1f823ecc718811900062b1c28280730ff63a5c7db8ad91d4221dc30c86a30df21bfc37783831f4201a46e94073958e39fc75086ed0492383c03e40398072)) (q (ReplayFast.packedGroup 6 0x19c03c807b047201542be8493197206a402886a3003a128c3fa854d0dee0afc2f7815304ea0a6c01980819f12009a03cc5e1003e034483b8f6d017203fc0d340678bc2331c06880f080470024000808d002202541ef8671199645b402f830b061201241c08173007e08ec23d80031286019c0188e811a9637bc2ad8dea802300041e18079013e000c2c88593042e05b405880110d8a008c00b807f00be025c003809d1faa332c02783af0dd20db42db801f215e022c00a920d1a921a1c24385050f721ed43fe80ef0aaa136203cc00102da00041818ff9011a00441e182170ce2497c15a805f003e27a41c0837f0bc205cc28080f501a203dc66391bd010202443518483015d004600083c3042e3f0c008805f07020dfc28080a0801b000410b807902c23b34006805e8163023400040718002085c03885e08057000410b802a815b16d400140ab9f160002054d2b10001028e051850d01d90296059836080fb00e403e8ffb006902860338313014203da04ec3c324be027400f816d023e01fa04ec09f0006164c00781770139027e05283c30b16085c0088ceb029a0692003c0071b65027600380fa8137001c1164099800e389a04bc0070651025600381e68123001c0f2408b800e4632044c0071ed1021e0038934810b001c49b4083800e27c203fc00714d901f60038a1880ef001c53b4075800e299a039c007153501c600385d280df001c526406d800e2a9a035c007148101a60038b2480cb001c5394061800e2c1a02ec007033d016600381988097001c0c64047800e062a022c0070291010e003813c8083001c09b403d800e049a01dc007147100e60038a22806b001c4ea4033800e2802016c0071411009e0038a0c8047001c51d4019800e281200bc007154100560038b0080272c64003c00700b900360c480b0801743f40e28fe08013085c00040079c9a000600a800900161cb4007803d0032005400b8115026200040038129066e1bac78185ad001a203c1368151023232542a7400d802a001c094831d0e5a007c009800d0c96122c770810503761f3c374876c8033077400a8017022a04c4000872d000e04a400f81b302d604fc29385630dd222c40874017800e0054094872d0e12007c84d8017037e16b404f80cf1e56043c7c38a86802f03f42428e57000e00540cb80138252007c00b800d803e0f4409286c503c21ba40ef808880170054396800b001204fc007400b8012088c093818d001e067c0098019002a001c00f815501821f443ce87cf0b5a002c09e813105f609fc8cc901b0cf2024411781a90bf2007442b841d0815002e3db818d06361c140078007003e00548b88149001a096c005904b22f62bdc1d585630316383c0cc401982aa001c00f801502fa05ec0bc8019027a45c40a4800d04b6338c005401983f603043e8879d079e0bec13f87d920360cac33c8d7b045e31a44a9855c8027002400785ad024e063418d8223000e007c00a8013027a04c417d8d2304fe1f446bd879d0cf2466480d8091045e069404185f88027067c004800f0b5a06340938007003e00548b88149001a096c005904b1c521764369853703d204d408d400da36e408a004c0150e5a3d340038009033e02ec7a6812703320c6400a836f000e007c0bf8009033e16a40068299009e01dc839816f027a052407d8097058a000c08382fb241a1ee43db80950ffa1f6c16a8d29082e06bc680400d9e9a00240cf813f1e9a096c004819f0b521c3400380030912004c1df823f0cf6003404e86190c52013402b803480273d3412d8009024e066418c801506de001c00f817f03ae076409e801305f6006436186bf01f608fc90687b90f761edc41e881b0fb61d2c2b284170286114423681fd0e8a3f140c586850c3a011200cc0151e9a04f417d8199024e1c34003801f00461be437e80fb24a243544058059175d00267a68127000e007c00a86e1001204f4009801902fe06641b78027000600b412d802301e63ed40c5402d86320dbc33382fb0dc2075c0ec801f009e08b40a480970a0a48343dc87b50ffa20343d48e7f0d52414412b80f908aa0984118810d0155009e7a68127002a002409e80130032066418c836f000e007c0bf866705f614ec013804f029248343dd881b11ea25b40c54027824e066418c86e1002a001c00f81db04b6149433c8d7b0066157401186f90c3218a40c586852006217406986a880471bb4401818a803300547a6800900261bbc09386e1003220ec0ed825b0a4a19e46bd80330aba1bf442b851900c1006600380851e9a01bc0048f4d002a04f417d913f0dde14ec3868007003e177c43a831f0dde1c3436d8167086210dc112864f072a05f40c4900b192202640db4009877e44fc35c8f4d0532049c00a819906de001c00f817f000614ec12d80f30406062a003c0072536001c016927b1996005400c867b024e1b840ed8523041a06340078223063602948b885ad0292008c11782370012012c3778519052219440af8e6d03d100260cc8dab0011008e66581db212624bc30c841103150026374922b0315001e93d8019005a005409e8ccb041a05cc003800905f6199c0ed825b004616dc2e481490916009c01c81690076063413f8de51f6e062a01dc5b703b6148c09e8667024e1b848f0905f00760c7c1f38f52807706647e283190206) (ReplayFast.packedGroup 5 0x1b7c38a8879104e21f4041831b0e0200b4293929523a600cc0139143000202340418053009226a400f400380260004046800b000602ac0248097000e00e4036807300de1b7c80285270b723a9a003c001011a000c0558097009206ac0058013042e19c400880950cc61c0413f80070e2a21fc43c8e2d071e055413f8001042e0034035806500c200542f4802100d100563438001042e00946cf80ad0d890036413800107f2149c94a80850076021c03a802f2161001e33186c10dbe01ac01d86870051000e00580130002085c338808d0022025400f80710bc205cc015850f0b6e140c2898003007e21947c5800d002a1b7c003854d00d610ec25640158d7a491c032400d8072344c036400b8026000410b8671011a004404a86630e023f54665804f1f1616dc00f809702e6005438a887f10fa21e43fe8e2d00fa002c039806f023e1ba400c800d1f7e005c5df80248033000c0b48e7f025a35845df8e4e802b000410b8ccb02e6007c7ea85b71f16013c3858671003a02340088095000e003442080368017007c36f9005248e21fc43c80750ffa38b406c800b003634a46908fbf0005004e00082170ce200740188ccb1f1605cc0098fbf0a2a132437f88651fb6060c89386370475004e00082170062332c0b9801f1faa16dc7c5804f003219c400e808d00220254380800302d2164c0968037002a005c424827f0e46004a01bc5030e160004046852f1f8238c423f80d5022e060c06e80df0b0e15a401b88fb090a06541a4822907961a8c11e86db0dc601347c48a8719ee01da026c07319ee01d2018c001042e19c400e805100e217840b9802b0a1e1a740448513000600fc01886fd0dfe3bdc0ce85ef0cbe015c146804c80a300640008217011a1c04024805100061644049806d00c216dc13f87231f6e01a2028c001011a02ac04b80490032085c00880950cc61c042da800700a2163c036806104fe25b4034921908221e6c0704051800e000404680ab012e012400886630e021b1400a801700fe149c343848b12da09fc14e801280330044028802d0b1e164400c813f000501460088001042e19c400e808d1faa332c0278f8b0b6e007c019809900a605cc2818023000605a42438593025a00647188181022e060c18580df0ad223ec1a486a30101008e000821702e6140c3748ccb003e047c008804f00661a1c01a808d01060c6c36f8671012a198c00685150922006426485230dfe219407786190b0e1dc43da885b0d520554906846903a10076004801d0002016c02f401d8006008c00f80090002023400880950ce217840b9805f1c7216dc281838106fe42bc28080710e16))) (q (q (ReplayFast.packedGroup 3 0x387c8d390c3017e028c1338e3d007e1bbc052400b800602c400780071c3e017401e86e100960c6c0008ff9012a469c02385e90cf217e430c804304fe1c1400f86e50756104406b87cf008a01047f0869d02aa0b0a003c003007a000c058804b0002003c7fc804304fe1c1418d83ad10f623f40238007003e04fc02e83ab00133e2c3e78ee100b1001e00080030162003c7fc800910f635ec1ef8cdd016e029a001c001011a004404a86630e02085c3388013000600d404186df06361c5443f887d0ffa001c7ea8ccb009e3e2c2db801f013200cc029811f02e6008c3748018800f004c000808d002202543318003006a) (ReplayFast.packedGroup 2 0x44b2005c003007a000c058800f00023fe40218667009609fc382831b001604fc02e400b8dca17a4001804501361b842918fa30916332c0204007800602c40258705001e19e40038e1f0bf201748d38619008e00f418d86e100161044022400b800602c4007800b011e00041ef8d7b0cf2001c2fc86370432)) (q (ReplayFast.packedGroup 1 0x4fc1d28047008601741d5827f0011001e0008007000602c40078d7b0702018a005c0030162003c05480030162003c0008ff90016011c47e862910f6) (ReplayFast.packedGroup 0 0x14005801f0002085c00180b100961c14007803d0636001c02f85b3204a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25208 : (runProg 6 (evenMask 217) (s25208,get4 s25208 0) p25208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h43 h63 h64 h78 h87 h90 h108 h112 h114 h124
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u107 := (R u43 Z2189 43)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z5147 u63 63),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1614,Z6369,Z1614,Z1614⟩,⟨Z2623,Z7827,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1041 53),Z5510,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),Z6901,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z424 65),Z4429,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1209 87),(R Z5716 u63 63),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2029,Z7176,Z2029,Z2029⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z683 78),(R Z4948 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u124 Z1439 124),Z6069,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2342,Z7343,Z2342,Z2342⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z5338 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1643,Z6461,Z1643,Z1643⟩,(R (R Z2690 u50 50) u60 60)⟩,⟨⟨(R u78 Z268 78),Z4104,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1100,(R Z5550 u63 63),Z1100,Z1100⟩,⟨Z1924,Z6929,Z1924,Z1924⟩,(R u64 Z2876 64)⟩,⟨⟨Z514,(R Z4511 u63 63),Z514,Z514⟩,⟨(R u121 Z1276 121),Z5828,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z7198,Z2083,Z2083⟩,Z3257⟩,⟨⟨(R u78 Z700 78),Z4987,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1498,Z6153,Z1498,Z1498⟩,⟨(R u78 Z2383 78),Z7444,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3792,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z938 u23 23),(R (R Z5396 u63 63) u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1743,Z6553,Z1743,Z1743⟩,(R u53 Z2725 53)⟩,⟨⟨Z329,(R Z4260 u90 90),Z329,Z329⟩,⟨Z1122,Z5600,Z1122,Z1122⟩,⟨Z1963,Z6982,Z1963,Z1963⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z563 4),(R Z4585 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,Z5902,Z1363,Z1363⟩,⟨Z2151,Z7248,Z2151,Z2151⟩,Z3352⟩,⟨⟨Z717,Z5047,Z717,Z717⟩,⟨(R u78 Z1536 78),Z6221,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2429 112),Z7614,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),(R Z5453 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,Z6689,Z1814,Z1814⟩,Z2753⟩,⟨⟨(R u68 Z371 68),Z4356,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1166 87),Z5653,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2005,(R Z7048 u108 108),Z2005,Z2005⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z627 78),(R Z4706 u63 63),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1388,Z5985,Z1388,Z1388⟩,⟨(R u43 Z2210 43),(R Z7283 u108 108),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3413⟩,⟨⟨Z743,Z5097,Z743,Z743⟩,⟨(R u87 Z1588 87),Z6297,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z7714,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z5171 u63 63),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1619 64),Z6389,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2645⟩,⟨⟨(R u65 Z214 65),Z3890,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),Z5517,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z6907,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z431 65),Z4452,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1213 87),(R Z5746 u63 63),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R Z2056 u48 48),Z7181,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z688 78),Z4962,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1469,Z6101,Z1469,Z1469⟩,⟨Z2347,Z7408,Z2347,Z2347⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5342 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1657 u128 128),Z6481,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u124 (R u114 Z2694 114) 124)⟩,⟨⟨Z281,(R Z4117 u63 63),Z281,Z281⟩,⟨Z1104,Z5577,Z1104,Z1104⟩,⟨Z1942,Z6937,Z1942,Z1942⟩,Z2882⟩,⟨⟨(R Z541 u107 107),Z4536,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1282 u90 90),(R Z5834 u63 63),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7208,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z704 78),Z4998,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1502,Z6173,Z1502,Z1502⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7455,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z950 87),(R (R Z5417 u63 63) u90 90),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u114 Z1750 114),Z6573,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u4 Z340 4),(R Z4281 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1126,Z5609,Z1126,Z1126⟩,⟨Z1972,Z6998,Z1972,Z1972⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z577 68),Z4632,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1369,Z5918,Z1369,Z1369⟩,⟨Z2171,(R Z7252 u108 108),Z2171,Z2171⟩,Z3359⟩,⟨⟨Z722,(R Z5053 u63 63),Z722,Z722⟩,⟨(R Z1548 u90 90),Z6241,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u112 Z2436 112),Z7639,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),Z5469,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z6738,Z1818,Z1818⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z378 68),Z4369,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u87 Z1173 87),Z5668,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2010,Z7078,Z2010,Z2010⟩,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u78 Z632 78),(R Z4720 u63 63),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1392,(R Z6009 u108 108),Z1392,Z1392⟩,⟨(R u43 Z2246 43),Z7295,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3420⟩,⟨⟨Z748,Z5102,Z748,Z748⟩,⟨Z1592,Z6313,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7749 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 Z794 112),(R Z5192 u63 63),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u64 Z1624 64),Z6409,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2658⟩,⟨⟨Z228,Z3942,Z228,Z228⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5528,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1905 117),Z6913,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R Z462 u14 14),(R Z4466 u63 63),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1221,Z5764,Z1221,Z1221⟩,⟨(R u112 Z2064 112),Z7186,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u78 Z692 78),Z4975,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,Z6117,Z1473,Z1473⟩,⟨Z2356,Z7425,Z2356,Z2356⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z869,(R (R Z5351 u63 63) u90 90),Z869,Z869⟩,⟨(R u65 Z1694 65),(R Z6513 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u124 (R u114 Z2703 114) 124)⟩,⟨⟨Z303,Z4133,Z303,Z303⟩,⟨Z1113,(R Z5583 u63 63),Z1113,Z1113⟩,⟨Z1948,Z6943,Z1948,Z1948⟩,Z2901⟩,⟨⟨Z546,Z4545,Z546,Z546⟩,⟨Z1312,(R Z5868 u63 63),Z1312,Z1312⟩,⟨(R u121 Z2117 121),Z7229,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨Z708,Z5010,Z708,Z708⟩,⟨Z1509,Z6189,Z1509,Z1509⟩,⟨(R u78 Z2392 78),(R Z7469 u108 108),(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z967,Z5432,Z967,Z967⟩,⟨Z1765,Z6613,Z1765,Z1765⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z347 4),(R Z4308 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1157 87),Z5627,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1977,(R Z7017 u108 108),Z1977,Z1977⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z589 68),Z4644,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1374,Z5953,Z1374,Z1374⟩,⟨(R (R Z2186 u108 108) u122 122),Z7258,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3376⟩,⟨⟨Z728,(R Z5075 u90 90),Z728,Z728⟩,⟨Z1559,Z6257,Z1559,Z1559⟩,⟨Z2447,Z7664,Z2447,Z2447⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),Z5486,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z6761,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u1 Z389 1),Z4405,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1178 87),(R Z5686 u63 63),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2014,Z7114,Z2014,Z2014⟩,(R u121 Z3036 121)⟩,⟨⟨Z637,(R Z4732 u63 63),Z637,Z637⟩,⟨Z1406,Z6033,Z1406,Z1406⟩,⟨Z2318,Z7300,Z2318,Z2318⟩,Z3462⟩,⟨⟨Z752,(R Z5114 u63 63),Z752,Z752⟩,⟨(R u87 Z1596 87),Z6333,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u114 Z2599 114),(R Z7760 u108 108),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 Z803 112),(R (R Z5326 u63 63) u90 90),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1633,(R Z6429 u108 108),Z1633,Z1633⟩,Z2666⟩,⟨⟨(R Z254 u14 14),Z4072,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1084,Z5540,Z1084,Z1084⟩,⟨(R u117 Z1913 117),Z6922,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u78 Z479 78),Z4493,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1239 57),(R Z5782 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2071 112),Z7193,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u78 Z696 78),Z4980,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1487,Z6133,Z1487,Z1487⟩,⟨(R u112 Z2377 112),Z7435,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u114 Z903 114),(R (R Z5372 u63 63) u90 90),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1706 u113 113),Z6537,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u124 Z2709 124)⟩,⟨⟨(R u87 Z317 87),(R Z4185 u63 63),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1117,Z5590,Z1117,Z1117⟩,⟨Z1954,Z6972,Z1954,Z1954⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z4552 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,Z5882,Z1346,Z1346⟩,⟨(R Z2131 u107 107),Z7235,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3325⟩,⟨⟨Z712,(R Z5020 u63 63),Z712,Z712⟩,⟨Z1518,Z6201,Z1518,Z1518⟩,⟨(R u43 Z2412 43),Z7484,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z978 4),Z5441,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z6637,Z1788,Z1788⟩,(R u117 Z2745 117)⟩,⟨⟨(R u68 Z361 68),Z4317,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1162 87),(R Z5646 u63 63),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1998,Z7032,Z1998,Z1998⟩,(R u121 Z2944 121)⟩,⟨⟨Z615,Z4693,Z615,Z615⟩,⟨Z1381,Z5969,Z1381,Z1381⟩,⟨(R u43 Z2196 43),Z7263,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3385⟩,⟨⟨Z736,Z5089,Z736,Z736⟩,⟨Z1582,Z6277,Z1582,Z1582⟩,⟨(R u112 Z2489 112),(R Z7678 u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),Z5504,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z6844,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u65 Z415 65),(R Z4420 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5704 u63 63),Z1182,Z1182⟩,⟨Z2025,Z7133,Z2025,Z2025⟩,(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R u78 Z679 78),Z4919,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u124 Z1427 124),Z6049,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2322,Z7335,Z2322,Z2322⟩,Z3470⟩,⟨⟨Z756,Z5130,Z756,Z756⟩,⟨Z1606,Z6353,Z1606,Z1606⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7799,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z781 u14 14) u48 48),Z5153,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u64 Z1615 64),Z6373,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2634,Z7828,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1043 53),Z5511,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),Z6902,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2806⟩,⟨⟨(R u65 Z427 65),Z4437,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1210 87),Z5728,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2030,Z7177,Z2030,Z2030⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z684 78),(R Z4950 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1441 u90 90),Z6073,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2344,Z7386,Z2344,Z2344⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R Z5339 u63 63) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,Z6465,Z1649,Z1649⟩,(R Z2691 u60 60)⟩,⟨⟨(R u78 Z269 78),Z4108,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1101,Z5562,Z1101,Z1101⟩,⟨Z1933,Z6934,Z1933,Z1933⟩,(R u64 Z2877 64)⟩,⟨⟨Z525,(R Z4512 u63 63),Z525,Z525⟩,⟨(R u121 Z1277 121),Z5830,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7199,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z701 78),Z4989,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1499,Z6157,Z1499,Z1499⟩,⟨(R u78 Z2384 78),Z7449,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z940 u23 23),(R (R Z5411 u63 63) u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u114 Z1744 114),Z6557,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2728 53)⟩,⟨⟨Z334,(R Z4261 u90 90),Z334,Z334⟩,⟨Z1123,Z5603,Z1123,Z1123⟩,⟨Z1966,Z6989,Z1966,Z1966⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z564 4),(R Z4586 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,Z5906,Z1364,Z1364⟩,⟨Z2154,Z7249,Z2154,Z2154⟩,Z3353⟩,⟨⟨Z718,Z5049,Z718,Z718⟩,⟨(R u78 Z1540 78),Z6225,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u112 Z2430 112),Z7627,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3831,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),Z5460,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1815 u107 107),Z6701,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z372 68),Z4364,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1167 87),Z5659,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2007,Z7050,Z2007,Z2007⟩,Z2999⟩,⟨⟨(R u78 Z628 78),(R Z4708 u63 63),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1389,Z5989,Z1389,Z1389⟩,⟨(R u43 Z2212 43),Z7287,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3415⟩,⟨⟨Z744,Z5098,Z744,Z744⟩,⟨Z1589,Z6301,Z1589,Z1589⟩,⟨(R (R u112 Z2504 112) u128 128),Z7738,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z787 78),Z5183,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u64 Z1621 64),Z6393,(R u64 Z1621 64),(R u64 Z1621 64)⟩,Z2647⟩,⟨⟨(R u65 Z218 65),(R Z3910 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),Z5519,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z6908,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2833 117)⟩,⟨⟨Z440,Z4453,Z440,Z440⟩,⟨(R u87 Z1216 87),Z5748,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R u112 Z2058 112),Z7182,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z689 78),Z4964,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1470,Z6105,Z1470,Z1470⟩,⟨Z2348,Z7413,Z2348,Z2348⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5344 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1658 u128 128),Z6493,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u124 Z2697 124)⟩,⟨⟨Z290,(R Z4118 u63 63),Z290,Z290⟩,⟨Z1107,Z5579,Z1107,Z1107⟩,⟨Z1944,Z6939,Z1944,Z1944⟩,Z2891⟩,⟨⟨(R Z543 u107 107),Z4537,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1302,(R Z5837 u63 63),Z1302,Z1302⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7212,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3263⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1504,Z6177,Z1504,Z1504⟩,⟨(R u112 Z2388 112),Z7457,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z954 87),Z5429,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u114 Z1752 114),(R Z6581 u108 108),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u4 Z341 4),(R Z4293 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1127,Z5613,Z1127,Z1127⟩,⟨Z1974,Z6999,Z1974,Z1974⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z580 68),Z4633,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1370,Z5922,Z1370,Z1370⟩,⟨Z2180,Z7253,Z2180,Z2180⟩,Z3372⟩,⟨⟨Z723,(R Z5056 u63 63),Z723,Z723⟩,⟨Z1553,Z6245,Z1553,Z1553⟩,⟨(R u112 Z2437 112),(R Z7647 u108 108),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),Z5471,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z6754,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z379 68),Z4372,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u87 Z1175 87),Z5670,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2011,Z7079,Z2011,Z2011⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u78 Z633 78),(R Z4729 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1393,Z6017,Z1393,Z1393⟩,⟨(R (R Z2268 u48 48) u60 60),Z7296,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3422⟩,⟨⟨Z749,Z5103,Z749,Z749⟩,⟨(R u87 Z1593 87),Z6317,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7750,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 (R u78 Z797 78) 112),(R Z5314 u90 90),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u64 Z1625 64),Z6413,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R Z2660 u113 113)⟩,⟨⟨(R Z249 u14 14),Z3958,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1067 117),Z5530,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6914,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2843 117)⟩,⟨⟨Z464,(R Z4467 u63 63),Z464,Z464⟩,⟨Z1222,Z5766,Z1222,Z1222⟩,⟨(R u112 Z2065 112),Z7190,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u78 Z693 78),Z4977,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1474,Z6121,Z1474,Z1474⟩,⟨Z2365,Z7430,Z2365,Z2365⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z887 u50 50),(R (R Z5362 u63 63) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1698 65),Z6521,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u114 Z2704 114)⟩,⟨⟨(R Z304 u23 23),Z4137,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1114,(R Z5586 u63 63),Z1114,Z1114⟩,⟨Z1949,Z6949,Z1949,Z1949⟩,Z2904⟩,⟨⟨(R u4 Z548 4),Z4548,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1313,(R Z5871 u63 63),Z1313,Z1313⟩,⟨(R u121 Z2119 121),Z7231,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨Z709,(R Z5011 u63 63),Z709,Z709⟩,⟨Z1511,Z6193,Z1511,Z1511⟩,⟨(R u78 Z2393 78),Z7470,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3805,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z970,Z5433,Z970,Z970⟩,⟨(R u43 Z1770 43),Z6617,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4309 u63 63) u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1158 87),Z5628,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1984,Z7018,Z1984,Z1984⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z595 u108 108),(R Z4645 u63 63),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1375,Z5957,Z1375,Z1375⟩,⟨(R (R Z2188 u108 108) u122 122),Z7259,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3378⟩,⟨⟨Z731,(R Z5086 u90 90),Z731,Z731⟩,⟨Z1565,Z6261,Z1565,Z1565⟩,⟨(R Z2453 u107 107),Z7667,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R Z5487 u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z6767,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1179 87),Z5698,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,Z7115,Z2018,Z2018⟩,(R u121 Z3038 121)⟩,⟨⟨Z641,Z4906,Z641,Z641⟩,⟨Z1415,Z6037,Z1415,Z1415⟩,⟨Z2319,Z7303,Z2319,Z2319⟩,Z3465⟩,⟨⟨Z753,Z5119,Z753,Z753⟩,⟨(R u87 Z1597 87),Z6337,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u114 Z2602 114),Z7763,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z804 112),(R Z5327 u90 90),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1634,Z6441,Z1634,Z1634⟩,Z2672⟩,⟨⟨(R u78 Z262 78),Z4076,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1088,(R Z5541 u63 63),Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z6923,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R Z490 u90 90),Z4497,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u57 Z1242 57),Z5784,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2073 112),Z7195,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u78 Z697 78),Z4981,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1495,Z6137,Z1495,Z1495⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7439 u108 108),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z911 u90 90),(R (R Z5381 u63 63) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1712,Z6541,Z1712,Z1712⟩,(R u124 Z2710 124)⟩,⟨⟨(R u87 Z321 87),(R Z4186 u63 63),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1119,Z5596,Z1119,Z1119⟩,⟨Z1957,Z6973,Z1957,Z1957⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z557 4),Z4557,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1347,Z5886,Z1347,Z1347⟩,⟨Z2136,Z7236,Z2136,Z2136⟩,Z3337⟩,⟨⟨Z713,Z5032,Z713,Z713⟩,⟨Z1528,Z6205,Z1528,Z1528⟩,⟨(R u43 Z2414 43),Z7486,(R u43 Z2414 43),(R u43 Z2414 43)⟩,Z3578⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z980 4),(R Z5442 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1797,Z6645,Z1797,Z1797⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z365 68),Z4320,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1163 87),Z5648,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2001,Z7038,Z2001,Z2001⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨Z1384,Z5973,Z1384,Z1384⟩,⟨(R u43 Z2198 43),(R Z7273 u108 108),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3388⟩,⟨⟨Z737,Z5090,Z737,Z737⟩,⟨Z1583,Z6281,Z1583,Z1583⟩,⟨(R u112 Z2495 112),(R Z7679 u108 108),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1016 68),(R Z5505 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z6859,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u65 Z418 65),Z4421,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5707 u63 63),Z1197,Z1197⟩,⟨Z2026,Z7148,Z2026,Z2026⟩,(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,⟨⟨(R u78 Z680 78),(R Z4920 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u124 Z1429 124),Z6053,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2332,Z7337,Z2332,Z2332⟩,Z3471⟩,⟨⟨Z758,Z5134,Z758,Z758⟩,⟨Z1611,Z6357,Z1611,Z1611⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7808 u108 108),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z5156 u63 63),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u64 Z1616 64),(R Z6381 u108 108),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2635,(R Z7843 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5513,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1871,Z6905,Z1871,Z1871⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z428 65),Z4440,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1211 87),Z5730,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2033,Z7178,Z2033,Z2033⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z685 78),(R (R Z4951 u63 63) u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1447,(R Z6081 u108 108),Z1447,Z1447⟩,⟨Z2345,Z7395,Z2345,Z2345⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z5340 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),(R Z6473 u108 108),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R Z2692 u50 50) u60 60)⟩,⟨⟨(R u78 Z274 78),Z4113,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1102,Z5564,Z1102,Z1102⟩,⟨Z1937,Z6935,Z1937,Z1937⟩,Z2878⟩,⟨⟨Z531,Z4516,Z531,Z531⟩,⟨(R u121 Z1279 121),(R Z5831 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z7200,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z702 78),(R Z4990 u63 63),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1500,Z6161,Z1500,Z1500⟩,⟨(R u112 Z2385 112),Z7450,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,(R Z5413 u90 90),Z941,Z941⟩,⟨(R u114 Z1746 114),Z6561,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u4 Z335 4),(R Z4264 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1124,Z5606,Z1124,Z1124⟩,⟨Z1968,Z6992,Z1968,Z1968⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z566 4),(R Z4588 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,Z5910,Z1367,Z1367⟩,⟨Z2161,Z7250,Z2161,Z2161⟩,Z3355⟩,⟨⟨Z719,(R Z5050 u63 63),Z719,Z719⟩,⟨(R u78 Z1542 78),Z6233,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u112 Z2431 112),Z7633,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z989 4),Z5462,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1816 u107 107),Z6721,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z373 68),(R Z4365 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u87 Z1169 87),Z5661,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2008,Z7074,Z2008,Z2008⟩,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u78 Z629 78),(R Z4717 u63 63),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1390,Z5997,Z1390,Z1390⟩,⟨(R u43 Z2215 43),Z7288,(R u43 Z2215 43),(R u43 Z2215 43)⟩,Z3417⟩,⟨⟨Z746,Z5100,Z746,Z746⟩,⟨(R u87 Z1590 87),Z6305,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),(R Z7743 u108 108),(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u78 Z788 78) 112),(R Z5186 u63 63),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u64 Z1622 64),Z6401,(R u64 Z1622 64),(R u64 Z1622 64)⟩,Z2648⟩,⟨⟨(R u65 Z219 65),Z3922,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5520 u63 63),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1900 117),Z6910,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2834 117)⟩,⟨⟨Z450,Z4464,Z450,Z450⟩,⟨(R u87 Z1217 87),(R Z5749 u63 63),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2060,Z7184,Z2060,Z2060⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z690 78),(R Z4965 u63 63),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1471,Z6109,Z1471,Z1471⟩,⟨Z2353,Z7423,Z2353,Z2353⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z859 u113 113),(R Z5348 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1689 65),Z6501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z2700 124)⟩,⟨⟨Z296,(R Z4119 u63 63),Z296,Z296⟩,⟨Z1108,(R Z5580 u63 63),Z1108,Z1108⟩,⟨Z1945,Z6940,Z1945,Z1945⟩,Z2895⟩,⟨⟨(R Z544 u107 107),Z4538,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1310,Z5864,Z1310,Z1310⟩,⟨(R u57 Z2102 57),Z7217,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u64 Z3279 64)⟩,⟨⟨Z706,(R Z5001 u63 63),Z706,Z706⟩,⟨Z1505,Z6181,Z1505,Z1505⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7463 u108 108),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z956 87),(R Z5430 u63 63),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u114 Z1755 114),Z6601,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u4 Z345 4),(R Z4297 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1128,Z5615,Z1128,Z1128⟩,⟨Z1975,Z7003,Z1975,Z1975⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z583 68),Z4636,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1372,(R Z5934 u108 108),Z1372,Z1372⟩,⟨(R (R Z2183 u108 108) u122 122),Z7254,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3373⟩,⟨⟨Z724,(R Z5073 u90 90),Z724,Z724⟩,⟨Z1554,Z6249,Z1554,Z1554⟩,⟨Z2441,Z7656,Z2441,Z2441⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R Z5472 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z6755,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2763 53)⟩,⟨⟨Z384,Z4380,Z384,Z384⟩,⟨(R u87 Z1176 87),(R Z5671 u63 63),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2012,Z7085,Z2012,Z2012⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u78 Z634 78),(R Z4730 u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1394,Z6021,Z1394,Z1394⟩,⟨Z2295,Z7297,Z2295,Z2295⟩,Z3425⟩,⟨⟨Z750,Z5111,Z750,Z750⟩,⟨(R u87 Z1594 87),Z6321,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7751,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z5315 u90 90),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u64 Z1626 64),Z6417,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R Z2661 u113 113)⟩,⟨⟨(R Z250 u14 14),(R Z3970 u63 63),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1069 117),(R Z5531 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6917,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z466 u14 14),(R Z4468 u63 63),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1234,(R Z5767 u63 63),Z1234,Z1234⟩,⟨(R u112 Z2067 112),Z7191,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3183⟩,⟨⟨(R u78 Z694 78),(R Z4978 u63 63),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1476,Z6125,Z1476,Z1476⟩,⟨(R u112 Z2375 112),Z7431,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z888 u50 50),(R Z5369 u90 90),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1700 65),Z6525,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u124 (R u114 Z2706 114) 124)⟩,⟨⟨(R Z306 u23 23),Z4169,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1115,Z5587,Z1115,Z1115⟩,⟨Z1950,Z6956,Z1950,Z1950⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z4549 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1314,Z5874,Z1314,Z1314⟩,⟨(R u121 Z2126 121),Z7232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨Z710,Z5017,Z710,Z710⟩,⟨Z1513,Z6196,Z1513,Z1513⟩,⟨(R u78 Z2394 78),(R Z7479 u108 108),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),Z5435,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u43 Z1776 43),Z6621,(R u43 Z1776 43),(R u43 Z1776 43)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4310 u63 63) u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1160 87),Z5630,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1986,(R Z7027 u108 108),Z1986,Z1986⟩,(R u121 Z2938 121)⟩,⟨⟨Z599,(R Z4646 u63 63),Z599,Z599⟩,⟨Z1377,Z5961,Z1377,Z1377⟩,⟨(R u43 Z2191 43),(R Z7260 u108 108),(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3382⟩,⟨⟨Z732,(R (R Z5087 u63 63) u90 90),Z732,Z732⟩,⟨Z1580,Z6265,Z1580,Z1580⟩,⟨(R u112 Z2482 112),Z7670,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3596⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R u68 Z1012 68),Z5499,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z6783,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z398 1),(R Z4417 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1180 87),(R Z5701 u63 63),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z7129,Z2021,Z2021⟩,(R u121 Z3040 121)⟩,⟨⟨Z645,Z4909,Z645,Z645⟩,⟨(R Z1418 u60 60),Z6041,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2320,Z7304,Z2320,Z2320⟩,Z3467⟩,⟨⟨Z754,Z5125,Z754,Z754⟩,⟨(R u87 Z1599 87),Z6341,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u114 Z2605 114),Z7780,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5328 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1635,Z6449,Z1635,Z1635⟩,Z2673⟩,⟨⟨(R u78 Z263 78),Z4080,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1097,Z5547,Z1097,Z1097⟩,⟨(R u117 Z1917 117),Z6925,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨Z493,(R Z4509 u63 63),Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5785 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2076 112),Z7196,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u78 Z698 78),Z4983,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1496,Z6141,Z1496,Z1496⟩,⟨Z2379,Z7440,Z2379,Z2379⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R Z5393 u90 90),Z917,Z917⟩,⟨(R Z1736 u50 50),Z6545,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u87 Z323 87),(R Z4188 u63 63),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1120,(R Z5597 u63 63),Z1120,Z1120⟩,⟨Z1961,Z6978,Z1961,Z1961⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z560 4),Z4569,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,Z5894,Z1349,Z1349⟩,⟨Z2147,Z7238,Z2147,Z2147⟩,Z3341⟩,⟨⟨Z714,Z5034,Z714,Z714⟩,⟨(R u78 Z1529 78),(R Z6213 u108 108),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2416,Z7508,Z2416,Z2416⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z982 4),Z5444,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,(R Z6673 u108 108),Z1803,Z1803⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z366 68),Z4337,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1164 87),(R Z5649 u63 63),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2003,Z7043,Z2003,Z2003⟩,(R u57 Z2952 57)⟩,⟨⟨Z619,Z4701,Z619,Z619⟩,⟨Z1386,Z5977,Z1386,Z1386⟩,⟨(R u43 Z2207 43),Z7274,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3390⟩,⟨⟨Z738,Z5091,Z738,Z738⟩,⟨(R u87 Z1584 87),Z6285,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z7683,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3876,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1023,(R Z5508 u63 63),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6886,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z421 65),Z4425,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u23 23),Z5713,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2027,Z7168,Z2027,Z2027⟩,(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R u78 Z681 78),(R Z4938 u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u124 Z1430 124),Z6057,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2334,Z7340,Z2334,Z2334⟩,Z3472⟩,⟨⟨Z766,(R Z5137 u63 63),Z766,Z766⟩,⟨Z1612,Z6361,Z1612,Z1612⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7813,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z783 u48 48),Z5168,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1618,Z6385,Z1618,Z1618⟩,⟨Z2639,(R Z7844 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3887,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),Z5516,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6906,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z430 65),Z4449,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1212 87),(R Z5731 u63 63),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2055 u48 48),Z7179,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z686 78),Z4953,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1452,Z6085,Z1452,Z1452⟩,⟨Z2346,Z7401,Z2346,Z2346⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5341 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u128 128),Z6477,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u114 Z2693 114)⟩,⟨⟨Z277,Z4116,Z277,Z277⟩,⟨Z1103,(R Z5565 u63 63),Z1103,Z1103⟩,⟨Z1939,Z6936,Z1939,Z1939⟩,(R u64 Z2879 64)⟩,⟨⟨Z540,Z4524,Z540,Z540⟩,⟨(R u121 Z1280 121),Z5833,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7205,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z703 78),Z4992,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1501,Z6169,Z1501,Z1501⟩,⟨(R u112 Z2386 112),Z7451,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3795,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z943 u23 23),(R (R Z5414 u63 63) u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1749,Z6569,Z1749,Z1749⟩,(R u53 Z2731 53)⟩,⟨⟨(R u4 Z339 4),(R Z4265 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1125,(R Z5607 u63 63),Z1125,Z1125⟩,⟨Z1971,Z6997,Z1971,Z1971⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z574 68),Z4629,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1368,Z5914,Z1368,Z1368⟩,⟨Z2167,Z7251,Z2167,Z2167⟩,Z3357⟩,⟨⟨Z720,Z5052,Z720,Z720⟩,⟨(R u78 Z1546 78),Z6237,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2435 112),Z7634,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z5463 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1817 u107 107),Z6728,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z377 68),(R Z4368 u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u87 Z1172 87),(R Z5662 u63 63),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2009,(R Z7077 u108 108),Z2009,Z2009⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z631 78),(R Z4718 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1391,Z6001,Z1391,Z1391⟩,⟨(R u43 Z2244 43),Z7290,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3418⟩,⟨⟨Z747,(R Z5101 u63 63),Z747,Z747⟩,⟨Z1591,Z6309,Z1591,Z1591⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z7744,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 Z793 112),(R Z5189 u63 63),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1623,Z6405,Z1623,Z1623⟩,Z2649⟩,⟨⟨Z225,Z3926,Z225,Z225⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5522,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1903 117),Z6911,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2835 117)⟩,⟨⟨Z456,(R Z4465 u63 63),Z456,Z456⟩,⟨Z1219,(R Z5752 u63 63),Z1219,Z1219⟩,⟨(R u112 Z2061 112),Z7185,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u64 Z3170 64)⟩,⟨⟨(R u78 Z691 78),Z4966,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1472,Z6113,Z1472,Z1472⟩,⟨Z2354,Z7424,Z2354,Z2354⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,(R Z5350 u90 90),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6505,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 Z2701 124)⟩,⟨⟨(R Z302 u23 23),(R Z4120 u63 63),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1110,Z5582,Z1110,Z1110⟩,⟨Z1947,Z6942,Z1947,Z1947⟩,Z2897⟩,⟨⟨(R Z545 u107 107),Z4540,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1311,(R Z5865 u63 63),Z1311,Z1311⟩,⟨(R u121 Z2115 121),Z7228,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R (R (R Z3289 u48 48) u60 60) u63 63) 64)⟩,⟨⟨Z707,Z5008,Z707,Z707⟩,⟨Z1507,Z6185,Z1507,Z1507⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7464,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z961 87),Z5431,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1760,(R Z6609 u108 108),Z1760,Z1760⟩,(R u117 Z2737 117)⟩,⟨⟨(R u4 Z346 4),(R Z4300 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1156 87),(R Z5616 u63 63),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1976,Z7005,Z1976,Z1976⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z586 68),Z4641,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1373,Z5946,Z1373,Z1373⟩,⟨(R (R Z2185 u108 108) u122 122),Z7255,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3375⟩,⟨⟨Z725,(R Z5074 u90 90),Z725,Z725⟩,⟨Z1556,Z6253,Z1556,Z1556⟩,⟨Z2443,Z7663,Z2443,Z2443⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3841,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),Z5484,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z6757,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨Z387,Z4389,Z387,Z387⟩,⟨(R u87 Z1177 87),Z5685,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2013,Z7108,Z2013,Z2013⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u78 Z635 78),(R Z4731 u63 63),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1395,Z6029,Z1395,Z1395⟩,⟨Z2316,Z7298,Z2316,Z2316⟩,Z3427⟩,⟨⟨Z751,Z5113,Z751,Z751⟩,⟨Z1595,(R Z6329 u108 108),Z1595,Z1595⟩,⟨(R u114 Z2598 114),(R Z7759 u108 108),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u78 Z800 78) 112),(R Z5325 u90 90),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1627,Z6421,Z1627,Z1627⟩,(R Z2665 u113 113)⟩,⟨⟨Z251,Z4069,Z251,Z251⟩,⟨Z1076,Z5538,Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z6920,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u78 Z473 78),Z4472,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1235,Z5781,Z1235,Z1235⟩,⟨(R u112 Z2070 112),Z7192,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u78 Z695 78),Z4979,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1481,Z6129,Z1481,Z1481⟩,⟨(R u112 Z2376 112),Z7434,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u114 Z897 114),(R Z5371 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1703 65),Z6533,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u124 (R u114 Z2707 114) 124)⟩,⟨⟨(R u87 Z315 87),Z4173,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1116,Z5588,Z1116,Z1116⟩,⟨Z1951,Z6961,Z1951,Z1951⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z4551 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1341,Z5878,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z7234,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨Z711,Z5019,Z711,Z711⟩,⟨Z1515,Z6197,Z1515,Z1515⟩,⟨Z2401,Z7483,Z2401,Z2401⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z976 4),Z5438,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u43 Z1782 43),(R Z6633 u108 108),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4312 u63 63) u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1161 87),(R Z5631 u63 63),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1995,Z7031,Z1995,Z1995⟩,(R u121 Z2940 121)⟩,⟨⟨Z611,(R Z4648 u63 63),Z611,Z611⟩,⟨Z1379,Z5965,Z1379,Z1379⟩,⟨(R u43 Z2194 43),Z7261,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3384⟩,⟨⟨Z733,Z5088,Z733,Z733⟩,⟨(R u87 Z1581 87),(R Z6273 u108 108),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u112 Z2484 112),Z7675,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R Z5502 u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z6790,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u1 Z401 1),(R Z4418 u63 63),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u87 Z1181 87),Z5703,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2024,(R Z7132 u108 108),Z2024,Z2024⟩,(R u124 Z3087 124)⟩,⟨⟨Z651,Z4917,Z651,Z651⟩,⟨(R Z1419 u60 60),Z6045,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2321,Z7305,Z2321,Z2321⟩,Z3469⟩,⟨⟨Z755,(R Z5126 u63 63),Z755,Z755⟩,⟨Z1602,Z6349,Z1602,Z1602⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7789 u108 108),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z5336 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z6453,Z1637,Z1637⟩,(R Z2689 u50 50)⟩,⟨⟨Z264,Z4092,Z264,Z264⟩,⟨Z1098,Z5549,Z1098,Z1098⟩,⟨Z1919,Z6928,Z1919,Z1919⟩,Z2859⟩,⟨⟨(R u43 Z512 43),(R Z4510 u63 63),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u121 Z1274 121),(R Z5788 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2079,(R Z7197 u108 108),Z2079,Z2079⟩,(R Z3209 u122 122)⟩,⟨⟨(R u78 Z699 78),Z4986,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1497,(R Z6149 u108 108),Z1497,Z1497⟩,⟨(R u78 Z2381 78),Z7441,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3533⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,⟨Z926,(R Z5395 u90 90),Z926,Z926⟩,⟨(R u114 Z1741 114),(R Z6549 u108 108),(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u87 Z327 87),(R Z4257 u90 90),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1121,Z5598,Z1121,Z1121⟩,⟨Z1962,Z6979,Z1962,Z1962⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z561 4),Z4573,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,Z5898,Z1358,Z1358⟩,⟨Z2149,Z7245,Z2149,Z2149⟩,Z3351⟩,⟨⟨Z716,(R Z5035 u63 63),Z716,Z716⟩,⟨(R u78 Z1534 78),Z6217,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u43 Z2419 43),Z7574,(R u43 Z2419 43),(R u43 Z2419 43)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z5452,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1813 u107 107),(R Z6681 u108 108),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u68 Z367 68),Z4352,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u87 Z1165 87),(R Z5652 u63 63),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2004,Z7046,Z2004,Z2004⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z626 78),(R Z4705 u63 63),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1387,Z5981,Z1387,Z1387⟩,⟨(R u43 Z2209 43),Z7281,(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3412⟩,⟨⟨Z742,Z5094,Z742,Z742⟩,⟨(R u87 Z1587 87),Z6293,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u112 (R Z2502 u108 108) 112),Z7699,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),Z5509,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z6898,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z422 65),Z4428,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1204 u23 23),Z5715,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z2028,Z7173,Z2028,Z2028⟩,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R u78 Z682 78),(R Z4939 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u124 Z1438 124),Z6061,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2336,Z7341,Z2336,Z2336⟩,Z3475⟩,⟨⟨(R Z779 u14 14),Z5144,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1613 64),Z6365,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2613,(R Z7823 u108 108),Z2613,Z2613⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25208 ok25208)
