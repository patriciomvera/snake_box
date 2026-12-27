import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s15642 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 119854821228620) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 8191075029336124031002) (lf 1450033) (lf 1450033)) (lf 119311374549144) (lf 94566926499884)) (node (node (lf 2214731791) (lf 1026940570264436826) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124557991190806554) (lf 7674701319752812838968) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9076870067985174806694) (lf 7822230229749414133804)) (node (node (lf 2214813709) (lf 1022431475360464928) (lf 2214813709) (lf 2214813709)) (lf 1646665) (lf 2023651) (lf 981880382721572910)) (node (node (lf 3825541159) (lf 7674638245168773726220) (lf 3825541159) (lf 3825541159)) (lf 14027440272) (lf 3309881) (lf 981897974504865846))) (node (node (node (lf 1155205) (lf 8043735292514105196622) (lf 1155205) (lf 1155205)) (node (lf 12148170915) (lf 7969840204539308245024) (lf 12148170915) (lf 12148170915)) (lf 794701) (lf 98964972961844)) (node (node (lf 14027202705) (lf 126452293828710) (lf 14027202705) (lf 14027202705)) (lf 103916399665325) (lf 109412288176133264657432618) (lf 927836086473424940)) (node (node (lf 172045) (lf 1044959920737026108) (lf 172045) (lf 172045)) (lf 14564335817) (lf 16443547829) (lf 954862082686812212)) (node (node (lf 15637815465) (lf 7674566188674247294990) (lf 15637815465) (lf 15637815465)) (lf 1744981) (lf 3359067) (lf 8456503350))) (node (node (node (lf 1187973) (lf 8412679184486756958292) (lf 1187973) (lf 1187973)) (node (lf 101716973740197) (lf 7969786163542802956324) (lf 101716973740197) (lf 101716973740197)) (lf 14967038159) (lf 116557158711372)) (node (node (lf 10256632912558071889926) (lf 1022405085873045518) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1564849) (lf 7315693645) (lf 8043744281021662281772)) (node (node (lf 999903581619568782) (lf 6493920523659648335884) (lf 999903581619568782) (lf 999903581619568782)) (lf 5167947789) (lf 1040507) (lf 954862084565925940)) (node (node (lf 6862972516324592599178) (lf 7969714097152671875092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1098995421161226388) (lf 3408241) (lf 954865383637680186))) (node (node (node (lf 11476885643) (lf 116556689178708) (lf 11476885643) (lf 11476885643)) (node (lf 34638307581975) (lf 8560118003799113007142) (lf 34638307581975) (lf 34638307581975)) (lf 57731139018789) (lf 9060679776)) (node (node (lf 10805780629) (lf 1022413882771505178) (lf 10805780629) (lf 10805780629)) (lf 55531042086981) (lf 16040714415) (lf 95663954509870)) (node (node (lf 6641602578041397330052) (lf 6789122472035066576908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8781650092566125297862) (lf 3293455) (lf 1026919679543509044)) (node (node (lf 130303739076749) (lf 8560136008302017871892) (lf 130303739076749) (lf 130303739076749)) (lf 9076798002144061571222) (lf 3359103) (lf 113257751363660)))) (node (node (node (node (lf 1204359) (lf 8053850188) (lf 1204359) (lf 1204359)) (node (lf 11215841098488869093392) (lf 7674701303260138422298) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122060489244826) (lf 95666437718062)) (node (node (lf 3288473613) (lf 125351842578528) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844221082) (lf 8560145037491505184828) (lf 855787295844221082) (lf 855787295844221082)) (lf 66528037642343) (lf 810742499382820908)) (node (node (lf 4093861909) (lf 1022420480512458788) (lf 4093861909) (lf 4093861909)) (lf 5436416069) (lf 1859763) (lf 95665565466670)) (node (node (lf 7046766629) (lf 7231952416195958210572) (lf 7046766629) (lf 7046766629)) (lf 5839167571) (lf 3522875) (lf 116554675683382))) (node (node (node (lf 122887) (lf 8486466157483194499150) (lf 122887) (lf 122887)) (node (lf 837768498751226002) (lf 7969849211738563002400) (lf 837768498751226002) (lf 837768498751226002)) (lf 53332690034767) (lf 9060483126)) (node (node (lf 10403094675) (lf 1022401787203895308) (lf 10403094675) (lf 10403094675)) (lf 1548461) (lf 1941675) (lf 1026915279751970860)) (node (node (lf 10805797007) (lf 1022439174492110918) (lf 10805797007) (lf 10805797007)) (lf 5302231115) (lf 8121147479) (lf 98964100186164)) (node (node (lf 3154485291) (lf 6789077440436839301140) (lf 3154485291) (lf 3154485291)) (lf 5973385237) (lf 3375457) (lf 954865381221695546))) (node (node (node (lf 1253521) (lf 981901273442500692) (lf 1253521) (lf 1253521)) (node (lf 101716973625493) (lf 7231952429390097743908) (lf 101716973625493) (lf 101716973625493)) (lf 6510338081) (lf 8926462028)) (node (node (lf 1677910037) (lf 1022405086275698708) (lf 1677910037) (lf 1677910037)) (lf 1548449) (lf 1941677) (lf 981879284283686956)) (node (node (lf 1319065) (lf 7674512144379207122956) (lf 1319065) (lf 1319065)) (lf 52232238784527) (lf 1941693) (lf 963869284357554228)) (node (node (lf 33538393350157) (lf 6936714443421567451156) (lf 33538393350157) (lf 33538393350157)) (lf 48934106488855) (lf 3359091) (lf 981886980865081402))) (node (node (node (lf 5167751181) (lf 981902374027870294) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136281) (lf 7969849215037097885734) (lf 66524279136281) (lf 66524279136281)) (lf 128108474179749) (lf 125353252028516)) (node (node (lf 14564139161) (lf 1022425977399590938) (lf 14564139161) (lf 14564139161)) (lf 8412670170696942895236) (lf 13577312605488510795824) (lf 837765194645454894)) (node (node (lf 8412526040113757855876) (lf 7969714092754625363980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8781650092566125265038) (lf 3293463) (lf 102259682132022)) (node (node (lf 8707709976289488486540) (lf 6789122477532624715798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1777753) (lf 3473791) (lf 116554675683404)))) (node (node (node (node (lf 1335443) (lf 125352379449420) (lf 1335443) (lf 1335443)) (node (lf 11879686313) (lf 6493992592248802672672) (lf 11879686313) (lf 11879686313)) (lf 6510305365) (lf 95666438012974)) (node (node (lf 5436219409) (lf 126451891093600) (lf 5436219409) (lf 5436219409)) (node (lf 1548349) (lf 8560226102284798001212) (lf 1548349) (lf 1548349)) (lf 1049465172316979368) (lf 94565516623916)) (node (node (lf 499739) (lf 972878681226281016) (lf 499739) (lf 499739)) (lf 7047159881) (lf 8121131093) (lf 98963563135028)) (node (node (lf 11342766245) (lf 7969840193544191967244) (lf 11342766245) (lf 11342766245)) (lf 14698586323) (lf 3457357) (lf 119853210615862))) (node (node (node (lf 1171591) (lf 8412697195586731589710) (lf 1171591) (lf 1171591)) (node (lf 33538930286629) (lf 7969885240535582031904) (lf 33538930286629) (lf 33538930286629)) (lf 69825498701903) (lf 8926511158)) (node (node (lf 12013756563) (lf 1022420478901846028) (lf 12013756563) (lf 12013756563)) (lf 69823216705591) (lf 1859787) (lf 8043708252224643252268)) (node (node (lf 14966546583) (lf 1022439175700070488) (lf 14966546583) (lf 14966546583)) (lf 14698537163) (lf 8523800631) (lf 927840485727911988)) (node (node (lf 11745468587) (lf 6936669407425293664276) (lf 11745468587) (lf 11745468587)) (lf 117112149942421) (lf 3424613) (lf 102262098198586))) (node (node (node (lf 1646745) (lf 981901275455766612) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759956) (lf 7674692301558441803812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12986944728738332016672) (lf 113258758144078)) (node (node (lf 2214797333) (lf 1044959918052671508) (lf 2214797333) (lf 2214797333)) (lf 855787295642878112) (lf 7584210991) (lf 94565516967980)) (node (node (lf 11476967587) (lf 5903651734897633214476) (lf 11476967587) (lf 11476967587)) (lf 114912858300559) (lf 14093884496544902398014) (lf 981883682867068980)) (node (node (lf 90673421238057828838834188) (lf 7674638249566820237332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 122610110881991) (lf 3252619) (lf 102262098362426))) (node (node (node (lf 94567664820356) (lf 117655261151318) (lf 94567664820356) (lf 94567664820356)) (node (lf 11511308765289750265880) (lf 7010609521500759752752) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 9003074083391570215076) (lf 126452897923174)) (node (node (lf 14698111123) (lf 1022407286104293408) (lf 14698111123) (lf 14698111123)) (lf 118211393167559) (lf 974899) (lf 981880382318805038)) (node (node (lf 96218610196643) (lf 6789140486433576091660) (lf 96218610196643) (lf 96218610196643)) (lf 62127843434573) (lf 3260711) (lf 116553870311478)) (node (node (lf 26941189316623) (lf 7674593214670058078230) (lf 26941189316623) (lf 26941189316623)) (lf 66526963769429) (lf 810742499852582956) (lf 116556688949324)))) (node (node (node (node (lf 106501) (lf 8053981260) (lf 106501) (lf 106501)) (node (lf 3691421747) (lf 7674638256163890004000) (lf 3691421747) (lf 3691421747)) (lf 745557) (lf 837768495663366196)) (node (node (lf 10805715085) (lf 8456700000) (lf 10805715085) (lf 10805715085)) (node (lf 4094074925) (lf 8191327260602071187536) (lf 4094074925) (lf 4094074925)) (lf 909411) (lf 8043618180232095678508)) (node (node (lf 4093911053) (lf 1022421581634715708) (lf 4093911053) (lf 4093911053)) (lf 15638012103) (lf 2007269) (lf 837768493180338228)) (node (node (lf 11879653541) (lf 7969930265536739541004) (lf 11879653541) (lf 11879653541)) (lf 14430134467) (lf 3424599) (lf 125351037239350))) (node (node (node (lf 79791760605869320014184452) (lf 113258154164302) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93091568025198314593337380) (lf 8191327234213792120864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 69825364418639) (lf 102263641866298)) (node (node (lf 810731505810817156) (lf 1022435872064864268) (lf 810731505810817156) (lf 810731505810817156)) (lf 1564859) (lf 1941613) (lf 954857685445673004)) (node (node (lf 14966841487) (lf 7674485122781442850828) (lf 14966841487) (lf 14966841487)) (lf 44535388921925) (lf 66527500640313) (lf 7896161325630509187124)) (node (node (lf 11745452195) (lf 6789122476433113088020) (lf 11745452195) (lf 11745452195)) (lf 1098997070630109380) (lf 3457383) (lf 927843784262795322))) (node (node (node (lf 10403029131) (lf 116556689047636) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 8560172045895129923620) (lf 31339772796967) (lf 31339772796967)) (lf 1892579) (lf 116557159006292)) (node (node (lf 5972959257) (lf 1022435872735952918) (lf 5972959257) (lf 5972959257)) (lf 13624713411) (lf 8523735119) (lf 94566456623148)) (node (node (lf 1351717) (lf 7674539165976971395084) (lf 1351717) (lf 1351717)) (lf 122609573945487) (lf 3260681) (lf 98964100350004)) (node (node (lf 97318390243469) (lf 7010609506107596963860) (lf 97318390243469) (lf 97318390243469)) (lf 135804250415255) (lf 3449251) (lf 981897974504865868))) (node (node (node (lf 13892706443) (lf 1026940568519573594) (lf 13892706443) (lf 13892706443)) (node (lf 34638710399003) (lf 8560136023695180660784) (lf 34638710399003) (lf 34638710399003)) (lf 135805324288167) (lf 6862972516317008347180)) (node (node (lf 120409073868947) (lf 1022420480244023328) (lf 120409073868947) (lf 120409073868947)) (lf 127008023109831) (lf 2023669) (lf 954858784957300782)) (node (node (lf 1035920284480454790) (lf 7969732107153134878732) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 101553310987325458780586000) (lf 3309873) (lf 125351037075510)) (node (node (lf 7010555477762724118670) (lf 7674737329858134196246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311441764505) (lf 1026915281966759980) (lf 117656200593484))))) (node (node (node (node (node (lf 286731) (lf 119855223881804) (lf 286731) (lf 286731)) (node (lf 62125695688749) (lf 7674638252865355120666) (lf 62125695688749) (lf 62125695688749)) (lf 119311240331416) (lf 810743599364210734)) (node (node (lf 3288473615) (lf 119855224062042) (lf 3288473615) (lf 3288473615)) (node (lf 103916399648923) (lf 8560172056890246201400) (lf 103916399648923) (lf 103916399648923)) (lf 1908841) (lf 8043591158634331406380)) (node (node (lf 4093911067) (lf 1022435873407041568) (lf 4093911067) (lf 4093911067)) (lf 4899528773) (lf 2023635) (lf 981880384734838830)) (node (node (lf 7046766631) (lf 7969786150348663422988) (lf 7046766631) (lf 7046766631)) (lf 114912791167120) (lf 3391803) (lf 113256140750902))) (node (node (node (lf 1220741) (lf 8043744299713359953998) (lf 1220741) (lf 1220741)) (node (lf 12148170899) (lf 8191201133424225517600) (lf 12148170899) (lf 12148170899)) (lf 696397) (lf 98964973010996)) (node (node (lf 1204243) (lf 126452293894246) (lf 1204243) (lf 1204243)) (lf 12685107381) (lf 1958125) (lf 954857684640301100)) (node (node (lf 499733) (lf 972881979761164350) (lf 499733) (lf 499733)) (lf 15638077641) (lf 2023543) (lf 98962489573428)) (node (node (lf 15637881001) (lf 7969714093854136991758) (lf 15637881001) (lf 15637881001)) (lf 48933972369477) (lf 3391835) (lf 125352782102582))) (node (node (node (lf 1253509) (lf 963886876006727764) (lf 1253509) (lf 1253509)) (node (lf 103915996995733) (lf 8191147092427720228900) (lf 103915996995733) (lf 103915996995733)) (lf 122610177982670) (lf 116557292929100)) (node (node (lf 14429659287) (lf 1022431474152505358) (lf 14429659287) (lf 14429659287)) (lf 1564833) (lf 7315693613) (lf 963864884700430380)) (node (node (lf 999903581619536014) (lf 6789068428839538032652) (lf 999903581619536014) (lf 999903581619536014)) (lf 100344827885064449117683724) (lf 1007707) (lf 954862085102796852)) (node (node (lf 1417261) (lf 8191075026037589147668) (lf 1417261) (lf 1417261)) (lf 1098997070629994644) (lf 3441009) (lf 8043744288718243676218))) (node (node (node (lf 13624369291) (lf 116556689244244) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 7010609516003201613862) (lf 1515577) (lf 1515577)) (lf 107598678076773038304280644) (lf 8926511200)) (node (node (lf 12416393365) (lf 1022418280818081818) (lf 12416393365) (lf 12416393365)) (lf 97926090784102505085681668) (lf 62129454063665) (lf 95665028251694)) (node (node (lf 8412490009117514285188) (lf 6936696424625011425292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8191291231262545068174) (lf 3162391) (lf 1035926878798266420)) (node (node (lf 6936768500368374268044) (lf 7674701299961603538964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9076770979996205891734) (lf 3383707) (lf 113258154016844)))) (node (node (node (node (lf 1204363) (lf 8456503372) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795094032) (lf 8560145018799807512602) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 122060489179290) (lf 954858787440328750)) (node (node (lf 5435957261) (lf 125352379449440) (lf 5435957261) (lf 5435957261)) (node (lf 855787295844155546) (lf 8560172059089269456956) (lf 855787295844155546) (lf 855787295844155546)) (lf 66528037642341) (lf 837764092583657516)) (node (node (lf 221205) (lf 1044959919126413348) (lf 221205) (lf 221205)) (lf 7047028805) (lf 1728691) (lf 95665968119854)) (node (node (lf 3825606697) (lf 8560117989505461846028) (lf 3825606697) (lf 3825606697)) (lf 6107603027) (lf 3350935) (lf 116556688949302))) (node (node (node (lf 188423) (lf 963883578008715342) (lf 188423) (lf 188423)) (node (lf 1482805) (lf 7305793446681575456800) (lf 1482805) (lf 1482805)) (lf 69825498701915) (lf 125353251864630)) (node (node (lf 12013707411) (lf 1022405085738827788) (lf 12013707411) (lf 12013707411)) (lf 12685058221) (lf 1958115) (lf 94565516804140)) (node (node (lf 14966595739) (lf 1022435876628267088) (lf 14966595739) (lf 14966595739)) (lf 6107537483) (lf 8121147447) (lf 98964502839348)) (node (node (lf 3959791659) (lf 7674521155976508391444) (lf 3959791659) (lf 3959791659)) (lf 102762974708232082422267924) (lf 3490145) (lf 963872580610654266))) (node (node (node (lf 1384593) (lf 8412697198885266473044) (lf 1384593) (lf 1384593)) (node (lf 103915996881045) (lf 7674674287159932289060) (lf 103915996881045) (lf 103915996881045)) (lf 6510288977) (lf 8053686279)) (node (node (lf 2214797335) (lf 1022420479438716948) (lf 2214797335) (lf 2214797335)) (lf 1515697) (lf 7584211047) (lf 981879284820557868)) (node (node (lf 1319057) (lf 7969660049559096819724) (lf 1319057) (lf 1319057)) (lf 52232104501263) (lf 16376496316) (lf 963869284760207412)) (node (node (lf 33538124849165) (lf 7674584206371291693076) (lf 33538124849165) (lf 33538124849165)) (lf 103367511432038939215151126) (lf 3391859) (lf 981886981401952314))) (node (node (node (lf 774698310208405636) (lf 981902374564741206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279119913) (lf 6936804530807277813808) (lf 66524279119913) (lf 66524279119913)) (lf 9003074085041039229124) (lf 125353252077668)) (node (node (lf 1269787) (lf 1022431474957811738) (lf 1269787) (lf 1269787)) (lf 1026937276495052932) (lf 13577312604388730732592) (lf 837765196658720814)) (node (node (lf 1368103) (lf 8191075021639542636556) (lf 1368103) (lf 1368103)) (lf 8781650092016033906830) (lf 3227941) (lf 102261024309302)) (node (node (lf 8707709974640019669132) (lf 7305631311597431685142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332287348821) (lf 3506559) (lf 1026937269984591948)))) (node (node (node (node (lf 1597587) (lf 125352782102604) (lf 1597587) (lf 1597587)) (node (lf 11879686289) (lf 7674584212968361459744) (lf 11879686289) (lf 11879686289)) (lf 6510305357) (lf 95666438078510)) (node (node (lf 9731956877) (lf 126452293746784) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504365) (lf 8191327249606954909756) (lf 33539064504365) (lf 33539064504365)) (lf 128108541313192) (lf 94566456148012)) (node (node (lf 2214764557) (lf 1022435875017654328) (lf 2214764557) (lf 2214764557)) (lf 13490512069) (lf 8121131061) (lf 98964100005940)) (node (node (lf 11879653543) (lf 8191201122429109239820) (lf 11879653543) (lf 11879653543)) (lf 14295916739) (lf 3457359) (lf 119854284357686))) (node (node (node (lf 1237127) (lf 981897976920883278) (lf 1237127) (lf 1237127)) (node (lf 33538930286613) (lf 7969930276531855818784) (lf 33538930286613) (lf 33538930286613)) (lf 52232909938767) (lf 9060728886)) (node (node (lf 14161240211) (lf 1022424876948422668) (lf 14161240211) (lf 14161240211)) (lf 69823216705583) (lf 1859755) (lf 927836087681400876)) (node (node (lf 12819062927) (lf 1044959922616074328) (lf 12819062927) (lf 12819062927)) (lf 13893197963) (lf 7986798679) (lf 8412643138097551884340)) (node (node (lf 11611234467) (lf 7674539170375017906196) (lf 11611234467) (lf 11611234467)) (lf 119311307415701) (lf 3457381) (lf 102262635069498))) (node (node (node (lf 1646761) (lf 1026937269984690260) (lf 1646761) (lf 1646761)) (node (lf 9002839869819446395028) (lf 7969840206738331500580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 827491) (lf 1026937272199315540)) (node (node (lf 3825410069) (lf 1022401787874983958) (lf 3825410069) (lf 3825410069)) (lf 4765294659) (lf 8523735143) (lf 94566053838892)) (node (node (lf 12013838499) (lf 6493947545257412608012) (lf 12013838499) (lf 12013838499)) (lf 122609573945543) (lf 3514795) (lf 981883683269722164)) (node (node (lf 97318390292621) (lf 7969786154746709934100) (lf 97318390292621) (lf 97318390292621)) (lf 135804653084887) (lf 3375481) (lf 102262635233338))) (node (node (node (lf 1171471) (lf 117655798022230) (lf 1171471) (lf 1171471)) (node (lf 11511308765289616048152) (lf 7674692308155511570480) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 108203214782563847118798918) (lf 8926511216)) (node (node (lf 12550627467) (lf 1022408385615937568) (lf 12550627467) (lf 12550627467)) (lf 118211393151171) (lf 811091) (lf 95663954690094)) (node (node (lf 127005338427555) (lf 6936714439023520940044) (lf 127005338427555) (lf 127005338427555)) (lf 62128917192783) (lf 3440941) (lf 117653516156982)) (node (node (lf 34637904994319) (lf 7674674279463350894614) (lf 34637904994319) (lf 34637904994319)) (lf 103971162662587912732344344) (lf 94566925910060) (lf 981902372551442508)))) (node (node (node (node (lf 172037) (lf 8456634444) (lf 172037) (lf 172037)) (node (lf 3959857203) (lf 7969786161343779700768) (lf 3959857203) (lf 3959857203)) (lf 745549) (lf 954862085975212084)) (node (node (lf 11879456909) (lf 1035953267077333092) (lf 11879456909) (lf 11879456909)) (node (lf 12685107381) (lf 8560262142076933308496) (lf 12685107381) (lf 12685107381)) (lf 909387) (lf 837764095133827116)) (node (node (lf 270349) (lf 1022424880169648188) (lf 270349) (lf 270349)) (lf 14027399365) (lf 2007253) (lf 837768494254080052)) (node (node (lf 12416524453) (lf 8191291194421656813580) (lf 12416524453) (lf 12416524453)) (lf 14430134419) (lf 3277145) (lf 126450683084854))) (node (node (node (lf 1187975) (lf 113258154295374) (lf 1187975) (lf 1187975)) (node (lf 93091568025198314593337364) (lf 8560262115688654241824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 122610245099727) (lf 1026922978548154426)) (node (node (lf 954846693886673028) (lf 1022439170599796748) (lf 954846693886673028) (lf 954846693886673028)) (lf 1564847) (lf 7584194661) (lf 8412670155297269645356)) (node (node (lf 855771900466610318) (lf 5682263784414951669772) (lf 855771900466610318) (lf 855771900466610318)) (lf 5436448837) (lf 13872496543863466164312) (lf 8043735278220454035508)) (node (node (lf 12550791339) (lf 6936696429023057936404) (lf 12550791339) (lf 12550791339)) (lf 972894631594852500) (lf 3457387) (lf 927843785336537146))) (node (node (node (lf 11476770955) (lf 8486529211176512684116) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930791) (lf 6789194543922755797030) (lf 34638441930791) (lf 34638441930791)) (lf 1859779) (lf 116557159055444)) (node (node (lf 5973155865) (lf 1044959918186889238) (lf 5973155865) (lf 5973155865)) (lf 14161600707) (lf 8523735087) (lf 94566456688684)) (node (node (lf 55528894341157) (lf 8191048000041778364428) (lf 55528894341157) (lf 55528894341157)) (lf 131405666967695) (lf 3293449) (lf 98964503003188)) (node (node (lf 103915728511117) (lf 7674692292762348781588) (lf 103915728511117) (lf 103915728511117)) (lf 122609976631447) (lf 3473785) (lf 113256140750924))) (node (node (node (lf 13892968591) (lf 119854284406874) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665770) (lf 7969930285327948841008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9076870068535266394310) (lf 783720899605282860)) (node (node (lf 120409073868939) (lf 1022421579755667488) (lf 120409073868939) (lf 120409073868939)) (lf 7896134315035445444742) (lf 2007267) (lf 8412670156396781273134)) (node (node (lf 1035923583015338118) (lf 8191093036038052151308) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 101553901350691461298454544) (lf 3424565) (lf 7516815414)) (node (node (lf 8781505959783715651750) (lf 6789122479731647971354) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311374647496) (lf 94566926385196) (lf 119853210615884))))) (node (node (node (node (node (lf 286739) (lf 125351037239372) (lf 286739) (lf 286739)) (node (lf 62125695672361) (lf 7674692296060883664922) (lf 62125695672361) (lf 62125695672361)) (lf 104576584825607806998102042) (lf 95666437537838)) (node (node (lf 5435957263) (lf 119855224127578) (lf 5435957263) (lf 5435957263)) (node (lf 105015911276699) (lf 7231979464182001549372) (lf 105015911276699) (lf 105015911276699)) (lf 62129454243941) (lf 810742497369554988)) (node (node (lf 270363) (lf 1022439171941974048) (lf 270363) (lf 270363)) (lf 5436416071) (lf 2023603) (lf 1026916379263762478)) (node (node (lf 3288670245) (lf 8191147079233580695564) (lf 3288670245) (lf 3288670245)) (lf 14027391120) (lf 3440955) (lf 1035941170838618166))) (node (node (node (lf 1351813) (lf 963883576398102606) (lf 1351813) (lf 1351813)) (node (lf 12550824099) (lf 8560136014899087638560) (lf 12550824099) (lf 12550824099)) (lf 1826911) (lf 116557158711350)) (node (node (lf 1812127763) (lf 1022398488668962828) (lf 1812127763) (lf 1812127763)) (lf 12685107373) (lf 1941731) (lf 981879282807177260)) (node (node (lf 499725) (lf 1044959920871243838) (lf 499725) (lf 499725)) (lf 15638143177) (lf 8523817079) (lf 1026919677798481972)) (node (node (lf 8560118009301034123428) (lf 7674692289463813898254) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933972369429) (lf 3440987) (lf 8456634422))) (node (node (node (lf 1384581) (lf 963886876543598676) (lf 1384581) (lf 1384581)) (node (lf 99517816152213) (lf 8560081973902582349860) (lf 99517816152213) (lf 99517816152213)) (lf 6510338137) (lf 119852807847943)) (node (node (lf 14429642899) (lf 1022439170734014478) (lf 14429642899) (lf 14429642899)) (lf 1548473) (lf 1941733) (lf 963864886713696300)) (node (node (lf 999903581216882830) (lf 6936642381429482881036) (lf 999903581216882830) (lf 999903581216882830)) (lf 1695823) (lf 1007675) (lf 8043744285419708792884)) (node (node (lf 33538393350181) (lf 8560009907512451268628) (lf 33538393350181) (lf 33538393350181)) (lf 1761367) (lf 3457393) (lf 963872581281824826))) (node (node (node (lf 7453250302387237781643) (lf 981902372954128470) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 7674692302657953431590) (lf 66524279136309) (lf 66524279136309)) (lf 107598678076773038304280612) (lf 9060728928)) (node (node (lf 14563877013) (lf 1022420479841370138) (lf 14563877013) (lf 14563877013)) (lf 954873085387358340) (lf 13577312605488510992464) (lf 95665967775790)) (node (node (lf 8412526037914533249156) (lf 7010483400919983849484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8781587041621250719886) (lf 3227927) (lf 98964503134260)) (node (node (lf 8707709976289488486564) (lf 8191291198819703324692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9076798002144061472918) (lf 3408255) (lf 963886874261880908)))) (node (node (node (node (lf 1335435) (lf 1035953265466703948) (lf 1335435) (lf 1335435)) (node (lf 11216124826914660876304) (lf 8191291202118238208026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410617757850) (lf 981880385204600878)) (node (node (lf 3288604689) (lf 125352782102624) (lf 3288604689) (lf 3288604689)) (node (lf 846779546229620890) (lf 7969930291925018607676) (lf 846779546229620890) (lf 846779546229620890)) (lf 128108541542600) (lf 94563100704812)) (node (node (lf 4093861901) (lf 1044959919260631078) (lf 4093861901) (lf 4093861901)) (lf 5973352521) (lf 1108019663920054450) (lf 98961147215924)) (node (node (lf 7046832169) (lf 7010609501709550452748) (lf 7046832169) (lf 7046832169)) (lf 6107619411) (lf 3547567) (lf 981902372551442486))) (node (node (node (lf 319495) (lf 963883578411368526) (lf 319495) (lf 319495)) (node (lf 31339638579237) (lf 7674728328156437577760) (lf 31339638579237) (lf 31339638579237)) (lf 53332690001999) (lf 8926396470)) (node (node (lf 14161191059) (lf 1022407284762116108) (lf 14161191059) (lf 14161191059)) (lf 1564735) (lf 1958091) (lf 94566053675052)) (node (node (lf 14966595727) (lf 1022439175163199568) (lf 14966595727) (lf 14966595727)) (lf 6107553867) (lf 8523800679) (lf 7822347327737772490804)) (node (node (lf 3959808043) (lf 5903651739295679725588) (lf 3959808043) (lf 3959808043)) (lf 119311307530437) (lf 3375461) (lf 981886979388571706))) (node (node (node (lf 1646737) (lf 981901274516242516) (lf 1646737) (lf 1646737)) (node (lf 6936804533563976614036) (lf 8560118002699601379364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510288929) (lf 8926511180)) (node (node (lf 3825410071) (lf 1022424877485293588) (lf 3825410071) (lf 3825410071)) (lf 1515681) (lf 8523751535) (lf 981879285223211052)) (node (node (lf 2617548835) (lf 8191020978444014092300) (lf 2617548835) (lf 2617548835)) (lf 100949364644900102929465358) (lf 14093884496544902529118) (lf 981883681256456244)) (node (node (lf 90673421238059478307651620) (lf 7969732111551181389844) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122610110882003) (lf 3424627) (lf 1026922976333529146))) (node (node (node (lf 79174300680324) (lf 981902374967394390) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524279119897) (lf 7231952435987167510576) (lf 66524279119897) (lf 66524279119897)) (lf 9003074085041039229092) (lf 125353386295396)) (node (node (lf 6107389979) (lf 1022435873004388378) (lf 6107389979) (lf 6107389979)) (lf 1026937276696404100) (lf 974947) (lf 927837185985052718)) (node (node (lf 56628540203047) (lf 8560009903114404757516) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 3326245) (lf 102263037575222)) (node (node (lf 8707709976289488437388) (lf 7674566193072293806102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66526426882133) (lf 3539327) (lf 116555749425228)))) (node (node (node (node (lf 1597603) (lf 126451354222668) (lf 1597603) (lf 1597603)) (node (lf 797232803100295312) (lf 7969732118148251156512) (lf 797232803100295312) (lf 797232803100295312)) (lf 794715) (lf 95666438127662)) (node (node (lf 11879456911) (lf 8053981280) (lf 11879456911) (lf 11879456911)) (node (lf 4094124085) (lf 8560289152679581302844) (lf 4094124085) (lf 4094124085)) (lf 128108407095464) (lf 837764093791649836)) (node (node (lf 4093911061) (lf 1022439173552586808) (lf 4093911061) (lf 4093911061)) (lf 14027399367) (lf 7852564565) (lf 98964502659124)) (node (node (lf 12416524455) (lf 8560136003903971360780) (lf 12416524455) (lf 12416524455)) (lf 14295916691) (lf 3244369) (lf 119854821228598))) (node (node (node (lf 1368199) (lf 1026933971449806926) (lf 1368199) (lf 1368199)) (node (lf 31339638464533) (lf 8191291205416773091360) (lf 31339638464533) (lf 31339638464533)) (lf 69825364451415) (lf 954865384510095418)) (node (node (lf 1220629) (lf 1022425976460066828) (lf 1220629) (lf 1220629)) (lf 69823216672815) (lf 1663147) (lf 927836088755142700)) (node (node (lf 14966546575) (lf 1044959923018727518) (lf 14966546575) (lf 14966546575)) (lf 14698504387) (lf 7986798647) (lf 927840486801653812)) (node (node (lf 12550774955) (lf 8191048004439824875540) (lf 12550774955) (lf 12550774955)) (lf 134704738771093) (lf 3359079) (lf 102263037722682))) (node (node (node (lf 7379454317793767374980) (lf 116555749523540) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857884217955877012) (lf 8191201135623248773156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 843875) (lf 1026937272333533268)) (node (node (lf 5972893717) (lf 1022405086409916438) (lf 5972893717) (lf 5972893717)) (lf 5570601027) (lf 7449927759) (lf 94566456492076)) (node (node (lf 12013854883) (lf 6789095450437302304780) (lf 12013854883) (lf 12013854883)) (lf 114912858267791) (lf 3178761) (lf 1026919677798645812)) (node (node (lf 95119232770189) (lf 7674674278363839266836) (lf 95119232770189) (lf 95119232770189)) (lf 122610110881943) (lf 3408249) (lf 102263037886522))) (node (node (node (lf 9961448974183116652550) (lf 117656200675414) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716906541208) (lf 7969840213335401267248) (lf 101716906541208) (lf 101716906541208)) (lf 108203214782563847118798886) (lf 8926511224)) (node (node (lf 14698111115) (lf 1022413883174158368) (lf 14698111115) (lf 14698111115)) (lf 127007486173379) (lf 811059) (lf 95665967956014)) (node (node (lf 783718705347707014) (lf 7231862344203410636812) (lf 783718705347707014) (lf 783718705347707014)) (lf 62128917192781) (lf 3457325) (lf 119852807847990)) (node (node (lf 91277957943850287122169894) (lf 7674692293861860409366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 103972048137830297449857048) (lf 837764097616855084) (lf 117654187327564)))) (node (node (node (node (lf 303109) (lf 8456699980) (lf 303109) (lf 303109)) (node (lf 3959873587) (lf 7674674284960909033504) (lf 3959873587) (lf 3959873587)) (lf 6510256205) (lf 1026919680013271092)) (node (node (lf 14026940557) (lf 125352782200932) (lf 14026940557) (lf 14026940557)) (node (lf 12685107373) (lf 8560289163674697580624) (lf 12685107373) (lf 12685107373)) (lf 909355) (lf 837764096207568940)) (node (node (lf 499745) (lf 972880880249536572) (lf 499745) (lf 499745)) (lf 14564270277) (lf 2007221) (lf 837768494790950964)) (node (node (lf 15637749925) (lf 8560226075896518934540) (lf 15637749925) (lf 15637749925)) (lf 14698569923) (lf 3293529) (lf 7516979254))) (node (node (node (lf 1253511) (lf 8043744303011894837332) (lf 1253511) (lf 1253511)) (node (lf 93091568007182266614972436) (lf 6789194542823244169252) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14967070935) (lf 102263507779642)) (node (node (lf 954862087049461892) (lf 1044959917515800588) (lf 954862087049461892) (lf 954862087049461892)) (lf 1564861) (lf 7584194637) (lf 954857686519414828)) (node (node (lf 999887088542466190) (lf 5903624713299868942348) (lf 999887088542466190) (lf 999887088542466190)) (lf 44535388872717) (lf 13872496543863466164280) (lf 954862083492184116)) (node (node (lf 12550758563) (lf 7010483405318030360596) (lf 12550758563) (lf 12550758563)) (lf 1098997070630109332) (lf 3285391) (lf 8043735281518988918842))) (node (node (node (lf 13624254603) (lf 1026937270790029396) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930775) (lf 8560081975002093977638) (lf 34638441930775) (lf 34638441930775)) (lf 1859747) (lf 7516979207)) (node (node (lf 10268893333) (lf 1022405086678351898) (lf 10268893333) (lf 10268893333)) (lf 8338874188302428700867) (lf 16040911055) (lf 810743596881182766)) (node (node (lf 88253503491431971867082756) (lf 8559982881516640485388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 122609439694991) (lf 3326217) (lf 8486529193584326639668)) (node (node (lf 130304007577741) (lf 7969840197942238478356) (lf 130304007577741) (lf 130304007577741)) (lf 9076798002144061571270) (lf 3187075) (lf 1026933971449659468))) (node (node (node (lf 7600842263877932630150) (lf 119854821277786) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 7674692312553558081592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076870068535266394278) (lf 783720901618548780)) (node (node (lf 981886983751221386) (lf 1022424878290599968) (lf 981886983751221386) (lf 981886983751221386)) (lf 8486430125394151096454) (lf 2007251) (lf 954858786567913518)) (node (node (lf 2751782949) (lf 6789194529629104635916) (lf 2751782949) (lf 2751782949)) (lf 101553901350691461164236816) (lf 3473717) (lf 8053686326)) (node (node (lf 8781505959783715651726) (lf 6936696432321592819738) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 977398781112287384) (lf 94565516541959) (lf 1026940568519524428))))) (node (node (node (node (node (lf 1138823) (lf 7516979276) (lf 1138823) (lf 1138823)) (node (lf 62125695672337) (lf 8191201130125690634266) (lf 62125695672337) (lf 62125695672337)) (lf 122060489244874) (lf 837765197128482862)) (node (node (lf 2214731789) (lf 1035953265466703968) (lf 2214731789) (lf 2214731789)) (node (lf 855787295844221098) (lf 7969849227131725791292) (lf 855787295844221098) (lf 855787295844221098)) (lf 66527500755045) (lf 810742498443296812)) (node (node (lf 1812111373) (lf 1044959918857977888) (lf 1812111373) (lf 1812111373)) (lf 5973286983) (lf 1859795) (lf 95665028595758)) (node (node (lf 3825541157) (lf 8560081960708442816524) (lf 3825541157) (lf 3825541157)) (lf 1728595) (lf 3473723) (lf 981901273039798326))) (node (node (node (lf 1613957) (lf 8412679181188222074958) (lf 1613957) (lf 1613957)) (node (lf 12550824083) (lf 7674701306558673305632) (lf 12550824083) (lf 12550824083)) (lf 53332690034775) (lf 8926265398)) (node (node (lf 10134659219) (lf 1022399588180606988) (lf 10134659219) (lf 10134659219)) (lf 1548469) (lf 1941707) (lf 94564443062316)) (node (node (lf 10805797015) (lf 1022431477910601798) (lf 10805797015) (lf 10805797015)) (lf 1663051) (lf 8121147495) (lf 98963563315252)) (node (node (lf 1400875) (lf 5903633724897170210836) (lf 1400875) (lf 1400875)) (lf 46734814781461) (lf 3318163) (lf 927843783054819386))) (node (node (node (lf 1646725) (lf 963886876946251860) (lf 1646725) (lf 1646725)) (node (lf 103916265447573) (lf 6936804524210208047140) (lf 103916265447573) (lf 103916265447573)) (lf 6510338129) (lf 8053686277)) (node (node (lf 963853893275631750) (lf 1022401787740766228) (lf 963853893275631750) (lf 963853893275631750)) (lf 1548465) (lf 15906676909) (lf 981879283209945132)) (node (node (lf 1318945) (lf 7010429357724455305228) (lf 1318945) (lf 1318945)) (lf 44535523106831) (lf 2007229) (lf 963869282746941492)) (node (node (lf 26941055082509) (lf 6493992585651732906004) (lf 26941055082509) (lf 26941055082509)) (lf 52232775721031) (lf 3482023) (lf 981886979791339578))) (node (node (node (lf 1155085) (lf 8412697199984778100822) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 7674701309857208188966) (lf 66524279136297) (lf 66524279136297)) (lf 107598678076771388835266596) (lf 125353251962980)) (node (node (lf 14563942553) (lf 1022424877887946778) (lf 14563942553) (lf 14563942553)) (lf 1026930679425286276) (lf 13577312605488510992432) (lf 837765193303277614)) (node (node (lf 8412526040113556504708) (lf 7674566187574735667212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8781650092566125297806) (lf 3277079) (lf 98964503199796)) (node (node (lf 8707655931444491223180) (lf 8191327227616722354196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9076798001593970114710) (lf 3441023) (lf 981901273039798348)))) (node (node (node (node (lf 1597579) (lf 125351842578508) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 8560226083593100328986) (lf 11879702701) (lf 11879702701)) (lf 999919527894007962) (lf 1026916381478387758)) (node (node (lf 5436088337) (lf 126451354222688) (lf 5436088337) (lf 5436088337)) (node (lf 855786745484361882) (lf 8191291220809935880252) (lf 855786745484361882) (lf 855786745484361882)) (lf 128108541542568) (lf 94564442882092)) (node (node (lf 221197) (lf 1044959919931719728) (lf 221197) (lf 221197)) (lf 7047094345) (lf 8121131109) (lf 98962489393204)) (node (node (lf 7046897705) (lf 7674692288364302270476) (lf 7046897705) (lf 7046897705)) (lf 14430150867) (lf 3342661) (lf 117654187327542))) (node (node (node (lf 581639) (lf 981897974907617358) (lf 581639) (lf 581639)) (node (lf 31339638579221) (lf 7674737335355692335136) (lf 31339638579221) (lf 31339638579221)) (lf 69825498701911) (lf 8926462006)) (node (node (lf 10403111059) (lf 1022418279878557708) (lf 10403111059) (lf 10403111059)) (lf 34638576148527) (lf 1958059) (lf 94566456328236)) (node (node (lf 10403111055) (lf 1044959922079203408) (lf 10403111055) (lf 10403111055)) (lf 13893198019) (lf 8523800663) (lf 8043708256622689763380)) (node (node (lf 3959775267) (lf 6789095454835348815892) (lf 3959775267) (lf 3959775267)) (lf 119311307530389) (lf 3391845) (lf 102261024456762))) (node (node (node (lf 1384601) (lf 981901275053113428) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759972) (lf 7010609514903689986084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510223393) (lf 963883579015348302)) (node (node (lf 5972893719) (lf 1022435872601735188) (lf 5972893719) (lf 5972893719)) (lf 1450145) (lf 7584211023) (lf 1026915279752134700)) (node (node (lf 11208532131) (lf 8559955859918876213260) (lf 11208532131) (lf 11208532131)) (lf 122609573945547) (lf 14093884496544902529086) (lf 981883682330198068)) (node (node (lf 90673421184014633310388236) (lf 8560027921910960783380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 119311441748119) (lf 3539315) (lf 1035930175722487866))) (node (node (node (lf 94567463469188) (lf 1026938369496318038) (lf 94567463469188) (lf 94567463469188)) (node (lf 11511025036863824265240) (lf 8560118009296671146032) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 9003056068993060733092) (lf 126452763656294)) (node (node (lf 12550627475) (lf 1044959918455324698) (lf 12550627475) (lf 12550627475)) (lf 56630687948871) (lf 974931) (lf 954858784151928878)) (node (node (lf 88858040197222780681601030) (lf 6493992581253686394892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53331750412365) (lf 3227943) (lf 113254932774966)) (node (node (lf 34637904994343) (lf 7305658333195195957270) (lf 34637904994343) (lf 34637904994343)) (lf 66526963769431) (lf 783720902088310828) (lf 116556286296140)))) (node (node (node (node (lf 7158066364012550996100) (lf 126451891093580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 6936768493214165762080) (lf 1466419) (lf 1466419)) (lf 6107603021) (lf 95666572345390)) (node (node (lf 14026940559) (lf 8456634464) (lf 14026940559) (lf 14026940559)) (node (lf 4094124077) (lf 7969930293024530235454) (lf 4094124077) (lf 4094124077)) (lf 892971) (lf 7600896322462261133356)) (node (node (lf 270357) (lf 1044959920468590648) (lf 270357) (lf 270357)) (lf 14564270279) (lf 7852564533) (lf 8043618184630142189620)) (node (node (lf 15637749927) (lf 7674701295563557027852) (lf 15637749927) (lf 15637749927)) (lf 14698602707) (lf 3424597) (lf 119855223881782))) (node (node (node (lf 1630343) (lf 113257214640206) (lf 1630343) (lf 1630343)) (node (lf 33538661720085) (lf 8560226086891635212320) (lf 33538661720085) (lf 33538661720085)) (lf 69825364451407) (lf 102263507648570)) (node (node (lf 5704687637) (lf 1022431474018287628) (lf 5704687637) (lf 5704687637)) (lf 12819325103) (lf 1071986468854513834) (lf 8043735273822407524396)) (node (node (lf 14966841499) (lf 5903597691702104670220) (lf 14966841499) (lf 14966841499)) (lf 14698504331) (lf 16577781975) (lf 927840487338524724)) (node (node (lf 11611234443) (lf 6493974571253223391252) (lf 11611234443) (lf 11611234443)) (lf 134704470204565) (lf 3424615) (lf 8043708259921224646714))) (node (node (node (lf 9597722763) (lf 116556286394452) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 7674728330355460833316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1876195) (lf 116557158940756)) (node (node (lf 3825475609) (lf 1022425977131155478) (lf 3825475609) (lf 3825475609)) (lf 13356277955) (lf 7449927727) (lf 1026915281496997932)) (node (node (lf 12013887651) (lf 6936669403027247153164) (lf 12013887651) (lf 12013887651)) (lf 131406606508239) (lf 3227913) (lf 98963563479092)) (node (node (lf 103915728511141) (lf 8560117993903508357140) (lf 103915728511141) (lf 103915728511141)) (lf 135804250415303) (lf 3424633) (lf 954876376337989708))) (node (node (node (lf 9961593105863934074886) (lf 1026938371241181270) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1531963) (lf 8191201142220318539824) (lf 1531963) (lf 1531963)) (lf 135805324288199) (lf 783720896786710572)) (node (node (lf 14698373275) (lf 1022418281220735008) (lf 14698373275) (lf 14698373275)) (lf 127008023044291) (lf 111830139851395718072385586) (lf 927837187193028654)) (node (node (lf 8486285992611741450374) (lf 7674584201973245181964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 62128917192777) (lf 3457327) (lf 6443073590)) (node (node (lf 97318524477583) (lf 7674701301061115166742) (lf 97318524477583) (lf 97318524477583)) (lf 119311441764553) (lf 954857687928700972) (lf 117655797940300)))) (node (node (node (node (lf 565253) (lf 7896161339924160348238) (lf 565253) (lf 565253)) (node (lf 12550840499) (lf 7674692299359418548256) (lf 12550840499) (lf 12550840499)) (lf 794709) (lf 98964972896308)) (node (node (lf 14027071633) (lf 125352782266468) (lf 14027071633) (lf 14027071633)) (lf 1548475) (lf 811051) (lf 837764097147093036)) (node (node (lf 4093812749) (lf 1022439173821022268) (lf 4093812749) (lf 4093812749)) (lf 15638012101) (lf 16443547861) (lf 927840484519936052)) (node (node (lf 12416589993) (lf 8191327223218675843084) (lf 12416589993) (lf 12416589993)) (lf 14698569875) (lf 3342681) (lf 8053850166))) (node (node (node (lf 1646727) (lf 963886874932985940) (lf 1646727) (lf 1646727)) (node (lf 93091568025196665124454420) (lf 6936768495413189017636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14967070927) (lf 102263507845178)) (node (node (lf 954862087250813060) (lf 1022401787338113038) (lf 954862087250813060) (lf 954862087250813060)) (lf 1564857) (lf 7584194605) (lf 954857687458938924)) (node (node (lf 999903581619568790) (lf 6051198665889813790732) (lf 999903581619568790) (lf 999903581619568790)) (lf 5436448781) (lf 13872496543863466033208) (lf 8412670159695316156468)) (node (node (lf 12550758539) (lf 7674566191972782178324) (lf 12550758539) (lf 12550758539)) (lf 9002984002601856041108) (lf 3375473) (lf 954865382027067450))) (node (node (node (lf 10403045515) (lf 1026937271729553492) (lf 10403045515) (lf 10403045515)) (node (lf 31339772698647) (lf 7674674288259443916838) (lf 31339772698647) (lf 31339772698647)) (lf 1876069) (lf 8926462048)) (node (node (lf 14563877015) (lf 1022407285701640218) (lf 14563877015) (lf 14563877015)) (lf 1613893) (lf 16040911023) (lf 95662612332590)) (node (node (lf 125906229502117) (lf 6493974566855176880140) (lf 125906229502117) (lf 125906229502117)) (lf 131406606491791) (lf 3244303) (lf 1026919678603984948)) (node (node (lf 103915460010125) (lf 8191201126827155750932) (lf 103915460010125) (lf 103915460010125)) (lf 8191327264458147414166) (lf 3416479) (lf 1035941170838618188))) (node (node (node (lf 1140973581) (lf 119855223930970) (lf 1140973581) (lf 1140973581)) (node (lf 94905178115550791936065562) (lf 8560136028093227171896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9076843046387410583718) (lf 810742496027377708)) (node (node (lf 2214813717) (lf 1022425977802244128) (lf 2214813717) (lf 2214813717)) (lf 8486466154191170060422) (lf 2007219) (lf 963865984212058158)) (node (node (lf 3288670247) (lf 6936768482219049484300) (lf 3288670247) (lf 3288670247)) (lf 14027440328) (lf 3277113) (lf 8456339510)) (node (node (lf 8781505959783715618958) (lf 7969714100451206758426) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311374647448) (lf 94566926450732) (lf 119854284357708))))))
set_option maxRecDepth 524288 in
private def p15642 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ca60ac8464964f137429b82f908f52c9619284949647056c28b8464964308642e64b01853a2c0258fc1b103f92c760d884b69637056c11c4b1985c2119a58bc72706de1cd258ac2830a192c4e29b850c83770adc0dd4b1182be11b23b2c2650ec92c3e0df828a9587120c23e41bb83762b0a586c053009e100a585c4b503d12c26241846c960f0e3c1de4b0580920e12581c04908052c060da828695ff06d45614afd837e0e4a57dc05b15812b0e14d8aca8b170adc561447f801a08a201ac47b08fe128c26f8ad90b1600d257cc39107712bde0a981608b17053c23642fb85ae0bea171c197006900e6171858b00710e061c0853b0b6316c42e94aed8b9617922efc263049d157626285de8aab15742aa4ae181c602e2561c1bb050d2a9e05680b8841715542ae820a9543121c2e7c4c10b9d178e28f846a8bbf146423545d987a210022ebc19902d108362aa855d041917461cb84068b9f0b842314363895a0d8a2e4c2d705fd171e1f6853a84a3009412843818a662bb208ac2b1070103fe08a80fe8b8b151455341af803a06ba2dec0e31585118e229846288e71154239415d803a0572171c01f05c5030601580c080eb00a403a4077805201da0b7c02d02dd16d62a28aa08aa315042a8447588aa11d22d7c5df0b5d156e2f1855a8b63178c2da45718b7a15c22b7c5d10add15962e885648943171c25045a78b8e17122cfc5d90bad15ee2ec857a8b2f17642cb458f8bb216c22c5c58b0b1d15e62c5859e8abb169c2bc44f78b9e13da2adc5c909ed00e62ae80388aab156c01c45438aaa00e213dc54504f50a062a2828084fb151413e427f8a8a09fa202c54308091196229846488cf114c233455983221562035c09b00d52b6622b8ae084af00dc12b4ad5836a2b62563c4d915a90c260c88308958b008c562417580462b1a01ac03502e905e601a817882f700d40bd42ff806e0bfa17dc03705f5058e012816280df0084037406d804201b216ec45b05b902f601180bc8177008c05d40b9804602e203ec03100f9120622c8480818f00cc0634071804201c205fc023017d11b622b846c88df115c237447f88b211fa23ec45908f911ee22c847a82c300940b04169804a05a20b2c02502c9059e012816685cf009c17342e5804e0b92175c02705d50ba601382e885db009c176447188ae11c20bbc03502ed0e661cc839b002d019625984b100ca2b5a57ac4c302b607324dec117023625324b2c965024226f229ac5e10b59135e22a84d70a6a05b423a427181a609c22bac5c70ae92bce08388dc954f06b45534a8995e62a222c9c5c70b252bce2308a8495e310d42a6490981fe258c08389fc81ff03fc0898956905b08a42864825847216ce2d985c70af9193e2d885d90ae517760ad89088b33171c2d945578ba2155c01c437b86f6166401c45638bba158a2e5c5df0b9613da2b0c3470792193a219c5790b4e1582214c433084e10a4215882c8867209441c843310e9209621a843710492196417843910c920ce436842d1065208e217843110452b3e28b85cd8bb2173427b466d8856219a17ec03905fa166a2ccc5570ba216522b5c5d10ad50f0e335866d00a903a6074805487770eec27e83c285b70b6c16b83b88aa715141588552835f06ac0d7815c8b1b17642cc45898b1a16222dcc5c70b711c762a282b1159d1c4e389871c95df12c4283840c95db0bbc239448f87fe1d621cfc39f051a123c112822715bd2bae17e8038873f12d40de81bf073d16762ce85818b4e16022ddc4cd0a9912862dd84a095d31024285828e95cf0e442034ae583760adc145472980f60d9a2d5c3e9077916862f185a08aa714c42a8454f8aa616aa1ffc4210e510fee28d83bc87cb0fec02883fe87270e4c1ca801687bf0f9428183de8667136c2a08531056a153a197c333065e005a571c5410a5a134c2a74ae1832e0644236417788b211740bb45a38bbe168a56fc337066a005a56ec4c7054a2b6e28c854a95b30a9426481e495af116c22e801695ab14bc21c854c8b23171c2c845bf8bc216fa569c5410a9d2b4622b8519098a11b2389c2b10e2516de2ec85b6959f087413d454d8a8215322bfc0db04e115de2e385768ab300d40ba84df157d09c613880390afe0bf62de855884af0b5c17e424d804a06440a7816483b7093427f825680d700840ed806a959b0e5c20440ad815a02ac2864acb843e0a1a518c5050a160f72183c3cd07a61432182c30714620c145194ac986220c3451b4307860e0c345174a2b8046038c02a4251829e058c0b0852104a10c260a7816286070c24182830314590c26517830914552b1e05480b884df062c1374ac58152038c05c4353862a0d4c1c14ac38152092405c4ac1804201aa55fc191006a053c0bc4abd89ee09ec2e685d90b092aee07b8ab985722aca55bc4e106d52ad607880f5002d0e062a0821d0a620a04554854e86ff0dfc026838085e70bcc00b4ab3836a0a741454ab189920aa40f44aa588a6145c2618aa4955f087c12a446b88ae11aa556c289051613fc555c4a90a95272614c815b016e27222d4c5e10b512aa62f285838bbe160a21dc397066210ec2034aa7843609ea552c15b08cd2056210881495470c7c2494aa1843a09fa2f0c5e30bc12a7e28d854a891f1034285828c873f10341ce839f002d12362468053091d) (q (ReplayFast.packedGroup 6 0x2aae555828c92cb134427342d985b20b924a3c965022e046c4a34bef8a520fb429f4bed806e0bdc00b4beb813a14ca44dc48911352fa60f48b5b03f12c7e58f81e895d32ba425a840a97032e04249846a95b32b645f3c46d154611c21c0c51107012f9603d814097c711c45c08160908b149429788448e5313843944b2980b201ba56fc48b0a1e12ec5ae8b11040217a459481e4881f16642d38465038a139a111c50b04462b7c207439d866e005a19ac39d066a101a5f0c4bb091616642d38463067613925efc1b503c92f762458bd396762c4246cc54511b12d7626684bb1622122c5ae4bd18a2e122c1394bc3898212ec3f64b7196e2139a5afc4c30a2e122c1398b5f16452dde034829912e5016e037805b16ed2ec62458b91856a09cc0ae8b1096d7086c1498b6a84e70994295853c81b7036c13942f388820bca5c7c4ff160116c629885b096af0c445e944ed97222e3a24cc32516ad094624c84ec83230644128427b843a09ea5c9c31117a1233e06c88ce970f00845c9455781be155a565c2a315952d160738bc28483066c1204b2d833a2cb20bec331168905360be814c88c712ec23143d7864a0f5a0ecc19903b116f601185bc8ab30c4c5c3409381262ec217dc31305f5053e0a7855884af0c4c12b4309804a0c222d8c2b10b621c7213dc1ab056209ea5cccb990d7212fc42a4b9997ba214c25c851917312f7625d885497b71474153854a833f0c9420140e9833e03a20d0c323034212522abc3d9018d11be04e8070876f147c23743b187620edc28640cf8056033c2ab4bd988820f7a5ebc4a706cd2f56270836497a7063c06d855697a3036c29c83f4979f026c299436b895e12d41b54bcd813a018e2ce806c80c3018c03084b696a3027c1c24b3d80b22cf20ffc04d16a107e60ff84af03f12b6e2628ada979713fc2a54acb9596147455542e988b6115c17445a98b7616a42284bc9813214ce02c8ac0870314cc1f68380969306b408a45d1887a1742059c0b3169107560ea84b683db0c5c02a41e383c612a40f64b1f96b62c7a5e3c31f05d12f1616b831305c90ff618e83fc8b030e4420645698b0215a250bc0a7018d25fe50b811b12fd10261c8840897870c842004bc1815a02ea120c24102c92efe1238ac48b3b016c02e84b684e70fd42ce8272970706445c1435b871e0f9a1a8c35106b612da5dec32107092d361558b4c968b10fc2034b2d863e2d12081c01d019e00ac1888b2c81ff03fc49d810312892ede5db8119020622a25ddc05f15ad2e4e0038b92918702044614bb989c6240240bc485102d2ede472810111612ed6012802103d5037606e80a70175001e003803b00d92ece26484fb17330aa42a5424984922e625d8c05700f92ebe5b784e685ff0c5c17f4bad862e100a46cc4a10b0e09fa2dfc4bb0b7d233e06580d111b22e244674bab81c202fa5d4c0a901792e9e2cd83f4971303745c44b9988ae11745cc4ba5890e12244444ba3801601b246bc02f0056235a1e8c44f089a24aa17fc45908b60f4417f4ba186360b9a5cac02317292e7e2f2858304f923464838105022e2e5c47788d1007a05d25cecb9d1156041408b88a916fe22925cec11b021e048446e8b7f11912e5e0828b968aab15541044b9b81ea03c456b4b9983360592432c42910c92e5e47781170236234445e8b9581522e4e02c8ad68923115c22c8051009e1242588c4cd0a4a2b4a290c52116212e4621a842b0f892e3e3e1842f0f8d2e3617e83f29717128c25481fc9713029c05c4b8785ae0ba20cac19502f12e1605380dd018d2e0e0a7816088fb0594126819d08f9120611281bd050d0b8e24082e308f52e06238819d08d51bb61ba83730dd92c3e07d8b0e96ff03940ba44638a1e118a52ac99314aa071c53b4b7d833605a22d5c0b50b552dee5b784e48703133c22a848907012bc62978af096f3122c29d4b7780b20a2a5bac0f7051116c62c485ed15a511ce29d85b108e51276569849d04f52dce2bd859f0b9a08ec1d2853e96e314f45b7c59f0b8508be117855a96db0c7c1734b6b835609ea5b4c20109cd16fe2668525091616fc5694b6783ca07ac109806c95fb142c2b18afd0519177e2f485e70b32167c232853d02b2177a5aecb5d0bd12d9610f8aaf049e038c05d45c182be131c0f245af8b5e170259dcb3b0bcd2d8e245846516be14f25b0c38f0801118e245846296bf16bc2ea4b298b322ca25aec5a709cd2c462638b108b7f16fc2724b5b80ae024c0364b5982e6150e26f81fa88ef11dc2a14563844a06f414644778ac603021ebc47707ae0bfa1b4c32307090d8e1b1836896af124c5aac04f08012d4e050838496a301242004005818200140b74b4f81ce10025a6c4c9169714742a540b18162016414180fc969302c42864b4782a60592122c24501712d162348494968702a405d4b4185522a7a27ac05900d913b627684f5167f2b4c554827a967b02740364399866210fc20742f3873221dc1ee80c505e52cee2cf853c9673145428b850f0e852cde217843510f1174e2ad85d2925f0c34497487787320f822e4c3130b9105762cf85e6829b05340ae41d983b2058a336c8770cda21ba59ac0e5017d2cce04c80709663024c0384b2f843202dc11d4b2d83122baa58cc4c116311eee3ab888902b61b423d8c7bb06de1ec2595c0490175) (ReplayFast.packedGroup 6 0x59c236822d0dba19ec5af8704845b14ac15a822d18261d5423a86ce879700d414f848102ce0e845728ba908da03dc1e584d3082e1a9a269c41708f71c8c5af880488eb02dc14c89d888db1d5c36889c911110fb65658034879721e43a6887b16be1b1a1d5c22d16221c1a1d4c22701f20a221c0c4cd09b220da1b6c40307c508b615a8c02806b08b43d08419045a21fc116838110ea0fb41c483a107ca0db444b84c5006a087429585450a220ea41e5814f07561c2c3ad81ad055e0a5455e43cb90ea0fb41d083e50a8a1b5414b8919123a2fc42378af514ea138c54643ab87da0db42628035043a08b42a2814f0a421c2c24182af12462bd21d4c3ed071214ac28882a7058a1d6c132891117d10e061b6822d006a08742958adb05220aa415386d50eb606ac13283a90b0a16d40758a8486db10641c0836d006a0874295822d0a8a1444446887508a6122c1c485d2870308b41c0887e874713240a7438186da08b421d888d107215dc405436d845a225a1b5c4190f210bde5b58b1084472b6c3cc42218442088c17b8ab484b30e5c589422d84b2108c3bb4217891612ec29285110ae208b410b870f0a3a177a12cc03504b2094614a8265056208742928545093a09442934259806a0ac412c82f50eae2c442f2858306461a141548ada85eb0a9c56d4259806a0ac410e81f9054e096417a85e90bca16642dc858306460b841b58571110e2e9426b84c9029e1c121b5c889100e2a844474323852e09ea17acb1115c6223a0fcc75703f21d5212cc0350562087412c8b4d05c1053e107814e84b31474153825885db0ac410e8407081a10940758c150aa1096601a81ab056208742928511052e13dc2d8838707121334438853704b10b8636881f90d9d096615883a103560a5c2d883a3099a0fa4444880705c20bb20fcc571162106460d585b0806b1dac28887d5006a0ad437481910f9e134c19182f50f8a1f4412c848903f20e0421285c30662138458e87290d360db425f84e485eb1f3c269876b056a1ba421e87af0fa2122425e81f90b8613941b6837117de1ee20fcc4890a5616dc2cf847504b614f20c8c3230ed61f5401a82b50dd218dc31c81910f8a1f4412c842508721ee41988bef00f62adc18a82f5070a2d4c04f81f917ca05cc55a4259871216ec2f3858d0b3e0daa0c8c76b0faa00d415a86e909be116431b86390a220e8429b819108f60e5c21e87b905ee2f143d784d90fa215dc3e68519098a0f2c286846b08e2170c24181530b3e09cc55a82230e3100d63ea876b0a221f4458885e90bce16e42cf80350f9e12245fb847504e6096438c8571054e2b6c3e64035806a0c8e20c87c68323110403d8322806b150458885e7032217a42d38599099a00d20c8c59f0ed614ac28883a107ca1f141c483ed175e305c2e3892304c6096410b848309162c2453487cd0a3a0a9c262852108da0eac05a8190806b11641d08397087a14dc3d78b1f0f9a1464262850d079600d451883e701be067a1e5c7af097a0be45e287b90b5e11aa1b5c52b07da2ebc12e83ca8647138459382f906d60d8c0fe832316a511ee29b843d072e0f9c1ee847b0186067a60bc511182d17060d885c098332ea405e82270511305e1c483ed12461732550c51115413056554828097fb05b423a45bb8a4a16ea57ac51107122ff2327c4bb04062c8c3278af48b2f056c59185b3047d0eae1f683890a22165c2cf8c1507552cfe15984db035a2cfa60ac7850b8d304e24584bb099a17a411685a70d0a1b7410184e6845b122c25d85250a2208b2608c20316b908b62f485e70ae216642cf8465045a14f2607c22d08c915c624584530a4a150428885e90bce16642cf85710b99303603d84e10e52302e25a81fc96d717942c18b6a957b248c55e4be5887e2f92604c4af03d10e7619a839d080d301e2458886980b20142458806861313ec22b8309049d1cc6391875706e21cc2566c06f165201742064a8781ee2a12205c331087e102a542c43d15990e061c087d092330e841f2880b10ea01a41f68990874b108c40543a3950e24641d0850d042e13dc1d183a5150a27645e280dd07c514d626486d10d9e2c4429a8b1e89ef150427b4c0389b62b4a24ec585093913de12884f70b9a162424ec5e70939094624f82509803050c09f805f00f92c8627e83e687031f143dc83810f9d2c2638c8b210ed529ee0ac8519161120962278a7a80c301844124bff823e25425fec5290ba7174c2e34b1d89922ecc58e42ed950a2a1c18e82ec97f713142384bf9804e009423841f589a207d2111c221044516be24185ae96e702dc311478589060b7c23545718a760e8c2314567899e1e120b7c16f0ae2159a293c52b04322dca23ac4cb0912149c23a4bf78912149c29e4ba380922e8a416c013002a20b25f7c3310e510ea6288857b0b3e08ec1d4853e97d3174c5d745c78a22171a5d7c51117dd2c7e17084629587016407e45c78a52171a412c0b301f913c625f815b09162d8c23284f1104916be1b884e48aef133c24584bb05c20dc423185af09c9053e0d88be9163e053c0f241f58976122c5d78bd082d715dc2d381f509ce05ac5614bf5834e12825b9c51116e50b9618e82e497e7009401081e2964314ac59040e381c62d0a5b3c1b5043e0a841464b6389762d8a0f5cb6700b207aa5f8c09b00e1))) (q (q (ReplayFast.packedGroup 6 0x56423d880887130e24439838b10fa0c9c2e84577827e017c0a142538a3a0094011825289ab10a4419447386ea1f7a177c52905de135423945718596076a2b7c781022a1eda239c48708e515b63df81150f1115961598b5c8aa7074404481cc874b0fc401a415d8a4a16ec0ae83a48aa32a24527453585621e7a293c29b05722dd2290c29b051114562928b3b0b7514461b985a889ef14942a644df89922d0226bc0e700aa0c5c190836281d3003400880fc800b15942b78004812b0c740138031012a03a2152c2a505d9134e07081748983258409089b8893f002c24ec0490171126e1c8817c892f0b7c05a83c086131424184447b8a2a2c62120c4c31645054e0a9824088ef00b423b44758a1e177a236c04b09290fce243889c87bb0a5414b8688875326f44e1812112d50dde24484870ebd0ce62628bf88647013458142f989160e945b782f3899e0dcc27242598a6e096213ecae704d3129c54f426790920fbc41e422185ae0b9a0e7c7d708761f920dbc4e50f0a0d0a0d9c0b3045106be17383c0835b151426d81ad094104560d982b104422c442f285830bce167c2f48599099a06dc1d081cf0a5608742a280ed082a045413e8497093e0a54179850f17ba122c2df83a50b9609a41338465061a0e340d783f30af215b2179cadb04e7106c40241b38562088458885e90b3206dc1d081b305e60c8c17c85bf08c60dd400f864504e50c8e0e78ada85f30bcc0d984210ff90bce1588221162217942c18323036e06cc36381cf05db132454f42218442105416ac41b100d08860d987ff084221ea0dbc45f08da08840db42818a8a06ac25f84a084430ac458885e50b06073c10e80ed082a0c8c110827d05021be435c8295034e083c264873d15be170442941b7856211b458885e50b06117c0d983230d6e2d340db427385622c442f485990bce14ac10e854508a6143c5ae8bdd0b7e118c2e6809104d2099c1bb82d5007106de1588b110bce167c0db82730e7506de4258bd10e7506ce0e7852b0366146c1c88adb153e129c2648ae705da10940d585530bd2179c2cc859f036e085c13dc6cf08421aa210bc463074a0b7c1f483b8836f1b4421086aa8367073c56d82b108da2c442f285830bd216e422f81cf0a56151419182f90a3a0f741f4833907de0ea4264827b042e143c5ae84bb091616fc56f82010bbe0dcc1ba81b703662fcc28287d70c860bcc3f242178caa194c42086fb087a2ff410b885a86732c442f48599099a214c3f48b990d72114c2df846309920ce45fa8ade87bb2c442f3859f074a214c21087ea874b143c5bc42f985622c442f285830646179c2cf81cf0a5608741ee83a504f60be45e88295167e1bea17cc72105f21cfa139c4c5056214ac10e82650a260a5424e857b0b3e08e453d827288db117c42a84210fd9117e20f803488330dcc1ba87dc881f0dd438f43dd8a562154429873d0a1e09945ee43ab86e60dbc39343a98d460be435d422d8a1e08b21d2c6bb17a21a021d1c31d07810e1e16f83c086d7143c260846485c30a5c14a868684f70aec1d14255893610120e7c291039e0aa415382550a260ea413d839106d5095615382a905220ac410e852b093a167c2bd84f7070e0954170851b074a09ee158821d075606ac13d85b10b1213342f687570e9e10ac2a943ab8d061a1c0768b9f16210b8614882a70552073c17083a98d0206ac2d884cd0e810956148852b0562087427b8387093a167c2bd82550a360dac1d2c265047616ac29f436b854e0aa4148852b06d606ac34284210cfd0dae2d882ed099a1364198873485f30dd42df4255852214ac158821d09ee0e1c15382a9039e0b8412a8681066206ac17642e185520a44158821d0a5612742cf857b039e099413982390906056456882b105c21aec5e886bc85c30bdc0ad885c84ab1cb412a868084b30be41f34255835613642d841cf883e073a128c1ab099a16c2111c04b009209d2110c4db1691085e1cb853704b208841ee4035806a0af40e787a1039e00d4156879d1622085c11141cf839e0e9211ec4e1163907e620c887a839f094414f8035056e07e426484c5039e108c403847b0d4d073e25483a10a3a087c146825502b2147426284b90a5600d41568511075617a42cc8575047a14d458c806911121c140d48203039d08f61b5880483f3094414f8adb006a0ab41d4840f03f2094405b8265006a0adc15685110756179c2bd823d0476056414c82e105822b521d4c251053e00d415b82ad0432103c3ab87551622304c0da8ade84b3116412c42518752094410e8035055a132426282e1064616242f68b110846201a128c3a9043a14ac01a840f0576094426d81ad167e044408a440f806a0af45a543ab8a560eaa1d4c035055a1f4458885e90b32103c2f3857b0752144414882a708da1c62207c511098a1f343d7848b0b9d0ea601a82ad0fa22c442f3859f0af614445a5871904ca08645e88273016e08f453d87cc84a31ba412886dc86d7117c4038c050976177a116c48b081d00d6116836b006a08b414f84810c4e18a458783a9002e1e842928adb066a1e743cc8425099a085c2a6446d84ca2cba116c22d07490fb6024821484ab087c12a80a916c908b601a829f045a13245c7854a845b00d41f6829f15b608b21e5c29f15b508b601a83a1053e30641e580350902) (ReplayFast.packedGroup 6 0x79c05180d301aa23dc04a89028147075c4788907031200740138af302ee23cc018845d08b6017c2a9801711aa028c23b8261026623ea0f3c90116b622ac04588c9120e0c3c0eb88f10312007401880270966129447a855b0b42079c2fe83490aa62354064820c8693163445541d783ae05b20ecc8f7120e14e41a541d7869223dc48382e908ae11742bc89030a720d2c0ec81d71156049447c434b8ab608e21a4c24902d9068e0d18a2a861b115c22d830c857f066422b845b16d905b6283845708b613ec175834b05cd02660cc816d01320d2422b845b05ce013415f434991ba043c455409982da026416483491152049447243498222043c458434788ae116c02882e68133026415fcbb300e105b615f816d068e2ecc5e44347868e229409282c911950d1e0908123059222c213cc82310c9064e4968347125105b613c82bf00e6066425584b1120a0ba41b389010692116412b88c905d2240448284b10a0e101c090844711561404283816d0ca20f9c057819284f3066422b845b174204ac13c434b863a0ef213cc19908ae116c13c830d863a0b9a13cc2bf00e6066425584b10a0e115c27d827906ca0ef42ac42799202240c15f827903321404283845708b2095c47f8347061a064c05783e311aa0f2441388290696241c243882a8697141c22b845b09f60ef45e3430d857e232409088aa857f01cc0cc84ab0962115c22d8579057e0ba4186812b1206240413c8b9511560b9c092833f063e0c4c47c890706ca23fc5df834711ee14e43f042799202240c03984ab096200cc01b827911aa0d942b088fe861b0ba40548579005201cc25584b108ae116422d8931125a0d9c225830d010a095c494834705ce2e1c18f88bb126a006419f812506f2247c2ca8bbf16ae2452174c45708b62e8205dc2e900a202ea15fc19908ae116c5d082be82db21940b642bf884a12c42838407033215e403984ab08b20d9c12b82bf06121114223892a86131f6c20d882e857f0d241a5892684f314042838033006e0f8a081c103174d07de1158b88833306644668bb3055a23f40fb88b304f2041447341f783ee0ab625284fb0592152a0fbc11b11f907be01882be83cb1b0c03487f4833307940f788b3013206620f7c11311fa047c0f7419388ba116c010838882ef064c0fb817683df0b2448d41e5822e23f20ccc10b0242239c27a88b282db2ecc0cc85b902da115c22c81e5054e12341f98309122e096c48641e588ba2ecc22b8167033216e40b68459091a0fcc48b825b121a05e42b1804503ca0b24468419982da142427d82ad17661a4c0cc82c703de093c2d7876d05261c522d7c4570f4605b428484fb049e16fa156c5af0b720ab40b684ab096611645d986930f4a0fcc48782030dca07ec55f890b0b6e07922dfc5dd0e2916e622b84a508b213ec1f9848d124a0af42a545b788ae1e8c5d982a70d26056c38a456388b211740c9817884a7094c31142bf8046117422d805f0152005a13ccb95007614ca0f7c4b30a120b04163828682db0fcc28482c509660afc14384ab059616e40fd82cd0b5e11644868921121e241c492816d03de1bac372861504f2098447788db015e2b5c02c85b687e7158c22b845904720fcc45043118b7e0c44187892a8b7f24bc49945b988b211740ca416d8c6619c40b686168b6f046445e45b181de03cc56b45af88b2115c24645ab8fe2117c40e458d8b1a044c08088c68333115c22e81988b4322ac47a81c711e1163657988c883cb129425981e5121e13ec284824f122e242c4908231038a1a222bcc3b30af116261ba86d48ac711642b14579863a0ba22bac4271101158e2b1848b090a228a2b1c45708b2226c44f41d788ae11740eb81998332058a2adc907177223d22a9c0af177514d6191852786420e0a27fc4ff035906a60d4864e8a431d9c3b084870ec513fe01a885889ef00d40d644f389462f5a277c38f07f5128626c84f688fb0c5c190836088cf087c2934399873210bc21a887a873321c4215886886170e441cc42e3888204fa0f6c03703d90a3e11182d084e3087c2904239903210840d640b7816e279a0e6c5e50b06179c2bd85e90aea166426181ab04360a4c28b815b04821c740e682390aa608fc233830b031a09c2140c3810a9a2aa413f41ad912a20240d686d309920aa454f842310ad06b644c84cd035a1f4c0d582970b621e7a0d6c281053e06b410f82b9051106b614782b90eb20a0414f8ae50e121e7c448816d0ac605ec25081ad0da60a6453142d7833a058a147c2b9051e222c140829f0ac612840d686d305120a2c282821f095e11f43ac815b0532293a147c281053e2b940d686610cbe0ae4144821f0ac60a2414584ff0a0a089c25484af037e2f8c17182d7002d06f611281bd051d09562f085a1071a10d412a8af0894322642508709056a1e7a250c29f15ca0a0607b828110f911ee0ad8972835b06b456e888a835b0a7425084c9153e215c44c879f0a622d343ac82190a82202428b8453036a07ac0ac847b0b5a06b42ad44a1894221f4330865f073d1286404841705da215a1c5c4c90a950e2602c80168503106c40441ad91320aa42648a9f10ae0e2c43e81ad15761f4a0d6c4ef112a13340d685e90a6a2b4a0d6c895071213cc2a0859905021b4c15484c915b6222c25d81ad09421c240d3820f03ca)) (q (ReplayFast.packedGroup 6 0x6d431f8295004e010c01082a909922ed40da863f056603543348239097612bc0d38bf3040206c431084db03221714291852d0b0e05ac3374043804217fc01380430042080c11c40438362008431080210bfe00840ec8041019e011410a802502b6044c14c8a3e804306c406a8027019e010c0208021004a011406d827502060854110829f029a199c2fc861d040609945358a3d039625f20a6c0270a1e05340b78203176217c20b7c045008609d401080250c3e17ec0ad8265148e07244b8414d8082033c0228215004e0ccc2f3859f008609d415a852516ba187c2fd826502dd040e06d8115004e0ad40d884c905522fcc5da8201036a08bc5ae810281b7079c14f80db099207da06dc1e7004e136c0d88525008a011c06a8495053e07bc02080cf042a18b406d8021004a143c25d848b148a2dc44c38a79046205320f7c62d0402082c01382030be5079e022804701aa125429281b1004e008c012822f03de0804101820b03ce17d42f8850f09160acc0c88bd3046208cc4e7422f8a4a009c31e82470c3d07be06a85250362009c0f782a9045e040c30e8247852a0642117c045008e035424a8525004e136c011850f0976122c5ae84e716e20acc2e186190b1e015c23241ef804e033c0208045042a07bc0f385650be907be022804701aa125401381ef0206187415982f683df00942458b5d148a0acc0ad86188363009c26d8023004a0a9c10681ef03b6098c0d88525044218b406d85f30a1e12ec245820316e1088601382b5022a18f42fa8c11020506c60f7820d004e136c2ff862f03be18fa089c021004a25bc01189c70592044c508419184362cfa0b7c50f004a05bc51e84610a79009e01381b1019e1844266820d0bde088415181908443033c013820d0bde184426681b10a3a008c0128aaf032318140c88606841b008c01282ab0ae22fca0d8c51d019e008c0128291155e181430381150c25009e0678611019e009c0d8860a84170aa45f941b1819e06c4306841b0c11009e0678603019e035430784bb099a145c0118021004a0114023820b0bde0aa40f182010c261254013852509162dc402bc23100ad082e06780d50c1e056c013c0cf01aa183c25d851708a615040118025004e01140238613092a14942458b6308ca273c52c85ad074e08ba0fbc1b5176907be01180250a3a0a6c55741e781aa17e20efc2970321033e06781df0c92117c32040cf8846033a0b7c021004a009c5248989038e29b2067c1df019e196431281150c6a06ec30d80cf022a18d406a865302de17dc5af865683bf146c06c41d981aa19a20ebc4310941033e067864c81b3010c0118027008e075a067c0d90ce6011402380d5092a19d40ec80cf045619d40218021004e0114318827504ca2a0c1a0898a819f011402380d5092a079c06c86750cd6143c33984bd03b20104010862303be176c2cc85a706d60a9c3318385019e0dd44ce8601038e13aa0f3c6750a5618c20efc6230a3a008c013853b0a7a0fa413183bf0a16094a0ecc043008200940138045008e120c24583b70785075e1dd8b61078106c61c88023004e146c1e0419988a62b3a0c9c15b16ed05de0e48a4282df0a740674101928a26ec08089b082db0b1c33a865b0086011c20183a516e6008c010802513a627344a581c7055218020a6c1cb0be1040e06a863a81b7035431540d98cb6117c33a40d58a320ce2067c1b109922ed205dc31304410266271830f0415025659a851d178101ae1d783b50a19015e11a89e0805305bc060400783320c340cc82e9000e0254014811b117100a604a8029011e066422b845b000e0b9c189831f0602014417583a102da015c08d8105023a22d445488b1005e05d4125817680af0254014819908ae116c00382e706260c7c180805300a200fc17583a102da009c5cb8057031e062408d88ad049222ba02bc3c500d60f4422b845d00ae006406a824902ca22bc115853901b501ae50b88d680af036404783d115d6166c1fa8057176e0b140eb405783de015c08d88b480af0f441e483c700ae04c408d88a680af12c425583650a0e101c4628193061100a60038095023622da003c09503320ba40038b5b019d001e0cc816d0052001c5ca402983b2066417482bf0052092402b80bf17120e8404a88cf06220f440a38199004e2344082845911da237c469801d031200ac5c683c507921724474405780520254123810503ed00a604a8105020602540a682bf03320ba418883d111de23b447588e3013204740c7823911ca138c12588e111be01ac00e800b00ae02ec45f83a100520bf45c94103812a053415f81d903320ba418883d108ae117405f8b890742040c0f3816703be07de08e88e483cf041404a41d9868e0662081c095028e066401388d103ae041447688df0206234a0ebc1050131065628b859682ef035445e88b9115a036422681891719053606c80d71225035600e80191159033e04788c2814700d439e409991da23bc29c88e2812b0ab40cc80991182115c22d8b6d05d2241c0eb88f103120074018802708b21174480830f012a15e448180a311ea156c0ec809101aa15ac06788d5014e2b5c02b85a1032a23cc0fb814c81ab02442ca85791206112c1be833f16b622aa051c0950af2240c480890708960b2c47b8539035902564838901061e23245ad88ab0116) (ReplayFast.packedGroup 6 0x7560f081d481a70eb406982e6846b0ddc245875c84670d240d64231802e076416e4089846202244ed823514a108c604482330462272a044ca4b13aa08dc53e408181020222042c085134e03344dc403984b60c0c5178a2d12ce28744f682d30682062c066803884bb0afc346425b805e00ac4fc41b18e620dcc207408d88b212342ad4081811a0202044c081012202244b340198036007400c893e833b0c5c2ec418789f606c206bc0d7150227dc12f8a6681af035c4f9825b13e1035e12e826114bd034e22d882c81a3124c246819d17f500b6015802c811f023c4df40cb81a2032a064c187031e2912047c9b709c62712016c02f005a27ba045c36d010f0de40d6408581a6034406489e881030204043808f130102064af808b143101fe040807f0116021449b407f92ce01fc4d04081810e023c04089388197035c06589a886f31224603436d8692122c20c436b889a20921a5c32508010be615f86a0814b275405289aa85d71bb417586f285ef113c2268a9a8307071c13d40a5936602944f140c188922792052c0a50181060617c82f682ff06040c1818d02fe29820c1c18114b6060c53741818302063c0c58a5c823313dc42a40ff8202046407f434984720dd41b987e0863f0ae424041f18212043449e410192120402000c1f10001031e063813a82a305440b04319896212ac1b241a3806e0c640d142a3809e0fb2006c00d063d0a8615082a2867701a44bb833b12e90bf619f82fc8053014405c802885fb0bf436343478dfe10d4380433f867e10ac21786c0867f1b3421386c4867304ec09f807b0885086610d8218857f0dd415f42a385461a7a197c32f129a042c4ad432f821e04844da431f801608a2189c84d0d6e09443c3421984321daa188c5d716ed0c3605983018a1a11fc07e42fd886a1b0a17cc2f9085610bc3a242f98e9a10d43a342f78eb61d4c213874a82ef29540bb81c5039626120bbc17712f50bbe3ec88310e5e064c35842eb8e0e0dc437b42e9888604b406a42cb8e360ac438842bf86e21aca012c0250b662a9210ac04d00a6085215bc0410f621f42020c0410f5e0dcc3d342b5838e2642159c79b0562224a151c679056a1a2a150c2a105450abe15987d50f420abc38542b385661ba415a876a85670acc15886e084f310a413c42ab885610dc359427984f2135443f42a38d260abc33e42a185660ac433b429d8a3a087c1518aaa85130cac20242678a1a0ee416f800681b70a6434f402381b6008c144826f04ce1d4a144c26f01b61caa13ac22701de0a22137c2b91595099e209875a849f143c2c7859f08ca14f40ac826302d5036e14f8adb01b506d60da8ab0829f1b642c486ae829b0994295853e81b7099c0a680db053e132440e8a9f0046221420b886281b7053406d87a503ea056428b84c9053e12ec24584650b1e170c3d0814f0efe1b941ba84d109c9036e0a680db02b207d6264829f17962b541608b0081b714ac13280db029a093c295826503ea0564011826e83eb008c56a88830402083c0fa870284df036c441414d829a1abc01186cd08261b520a6c14d04cf204c0118881082622320a6c14d04a706b40ccc421103905360a68199049f225c209881a8333122c12085990bb62f443d084130efd05360118883110a122c12085990bb62f443cb4023833208ac14f8adb04a60e4426f8a9f094e12e42068b2900460adc240816715b6093c0a6880b032622320a6cadb0842204c40e82990842206c3bf82650299093e36a84210d5d008e01186d90dae1b6c36a86af0d2619f4245837517a213445bd4023849e0a6421088970e16223401181ac84a72aec14f8adb0332094c42f88610d7e218c14c814d04ca1e2a129c41f09fd093e409881b103a1bd414c8022829f0adc0a74199849e13fc2108198849f0a7c125c391153e129c07b840c8333119c395409980a22c1203ac21b033100a61d183bc800b107c27b4003831a0262000c17f000a157c03a8001000600a2124c0e507660ff202ac14b02920152117c20312c908b605c801102c10886037807100162caa0f5c4bd06e206da0afc4c7036a0a845b3815f03d50306066825d018215a41374021804216c20f6c02103d9083601084d6841700841ce41f780422fb20f7c021173507a60108afc83cf008443b4065804201920f1c021073d076e010832e83b300841c940178042005a02ac02100a9070e0e481c512ed06c62838387000d06a60ff8bbc8183033406041a7898608b20cac50f05dd05be01a856c82db130c0ca416b8a3a093a0b2c51d08e9053628984f08227144c5c84103874a099a06dc50f16c5036601e8037006600fc27c84fd0a360db206ac4a3094e0d92067c44b146902561af835d096d01ae072806b0129015e237806d03ba1672023c04d0096124a022c4bb0a520fbc17c4043801e004c07e404186ea0dc43dc40278992078c0f4815102c9009628b8b1a8047122c0d440218042008c2a382a701b205b2011c0d5004219ac33a850f0ce6122c25d80cf0c2a13440228047092a008c0138623004a180410582010596139c2e1858f08ca015c53f823713ad00960678041004a01140e1820302b60854522402781aa008433586750a1e19cc24584bb019e18542688023004a08340ed860104c618c4101852b16e1008602180210362188415484c9176a)))) (q (q (ReplayFast.packedGroup 6 0x7144bc430397162a7a10ac21516a50b6e59482a184be0a7608e8125089625a2146ca97089e28a2113c22309e907a620380cf095a0a820adc8790e9a1fec0ad8311019907663e3841b0f5d04e632e837a81df2a7c254851b15b6110c077829d155a07a4146813907720ef411380bb0172026406a40ef81e603bc54f851b088604dc09a8acb0902005c0ec82db077a0354180c09902e90bfe07b81e285cb09443ba40758a8a01d2158c0bb008603f45d0807901a9096e0a78896819f0ac4067424584b60912126c24d089a113c54642a1979a0df2067c2a1019e28e2158c4450892111c51942a1889a113c54c428396ce04dc57f425b888a1124510424d9442112c50f424594461134549423789da1f52117c70d03221b7a02ecb3100de11bc02e8366841310542108801100607ee3d681150ee907de44687cd022a1e620f0c6c708361a9a0dcc80b036f106c43f41b3901601a436a419f912e1f4408a879c831f105421087fe8317206c1b7883a8313266c4f28107141905fe0bf884f08261fba0bfc411083a20020b9c5e70af617a42cc815b154a125c11f4031806200dc1b141718f920ac43c9416f8996159a0a7c14f00d60dcc3f14021858e00820a7c37500d504be0fb835a820304543c140d188aa096a064c189031e05fc1268a3c81670f4c0d98306815f146c1d340a7897e08ba048c2ff015d023e0c580c8811b12f40db40038122000a035c83906e2202a01dc2a900e1008601d82c90042019615e82a91662023a01dc021016600ec05382c90a920ecc1da83f700ca09140358459011a034418140a781660a9c59a406587a60db201dc0b300420c845a88bbd06fe00ec04b8441027a0f64053806501ba0ed403540f581760d82059c2c90165027e190809f070502ce01082b2811f04ec1ea814080ef13e45904047835a05bc27f402f810601dc2198208804300bc1fb83f9071e00840998129026a00c414885470a920a7c15482a7166205d40c383c1008e03c421d85d1035e082c06184ad011e11a40dc8319128e07c409782ea808f0fe40ba818716620fdc02f8133025203ac1f480fd002202cc291853701ea120c0238385020201ec18c894703e20784097c2030541040618c8947046601040d8821b0a2614ec2ea858304fe06ac0a782b104b903d659880f500f607041a8808e81eb023c061c0970a4d00be2a38021025e04a40808133026a00c41918549053e0aa41538b31018603c41cb843b0ba2082c29a8c01096a12b401781fb02e22e0c0b98be7077e08da061c05f025203f406180f5064a067c0278491092614dc05940f59662023a061c32317790086164802080671054210841f0fcd008601082bd01ca0e8a010c02101ea00cc15e843b087a0dfc2e884ad096a2a1c0fe84df00de0c644a383a9088e0aba019c021064613d415e843d08760dfc0a180c3033e023a010c5470042061c1c782bd00662c54153830c80430af401040af896212ac1b34021804200ce1e983d9028500862a3828305ca00cc06180af079e00840cf830085cb0c8c14181430a920a7c15482a7008614cc172808f064a067c248804f060e2bdc2388494860303f402c808e85070a0c1c78187057a0dfc22081430a8e02bc1ec8b15054e0c02141c535057a110419081430186100a010c2830042143219fc4e118162f5217ec2fd067e1b520dcc1b902ab05540fd43c58cda2cdc2ba888c8197032c1e2436d854e0af41b643f390161fec21a87f487db128c25481fa87cf1a9410186f08607041408d830312b10f465c2813c86070c0c4a943af875e044408e8a00875f288c0828a06874b0f441d783a5022226b21e8c3af074a26ea1e4ca77152a138c54743a787162cc212fc25f074d0eb65e7834087470a9c0ba8b8902750ace1d682b312a204844d642b3821e042c49e4237928e0b7418c82b7073a121411b82b286330e8c18c89be83c30abc1ba81e10dea0ac4373408f83e20b74271808f0747045c1d1427184ea09c405c43c795662bec14543c5902e20421e1c0a901f90efe1928b8109190ede1b88088867b2a2c19e8994875f048c1d2810b13f90eb608b8105023624ea08fc11f12b1007e00f801d14ad0e9e4b38125143d00f601f803d08010e9608b811d020a26c2066c97f023a04944af4001819a00021bbc37704870474121437787260b66088812512a10b4e169811d024a259a169c393020a281212fc11d0236263a0f8c2d30236045c4a0400184be0002080c0e5168500be18e82d8805700bc01589ea81ff03fc08081f117fe26b2130c05316a9090e08d810512ad01ae035824306ed023e047826105a6138c18cc12112cd0bfe17f83188747046c4a4439f93a2042450142d385a626da0d7c391066a06ba122c51f08ae0ecc122847083bb283c0888a9083a7074c0ee84b6873b106441a841906e22012122c0e5015a0914035439392c6043c4fe43898712046c08e8994871325b40928a24870f13d41a0437d894e2c2a1bcc4a318110d061bc83410246049449e4379823a045c08d89448683258c09089ba8197122c244880c810b032c0424039810200e450c42dd86820b721bbc0e5154d0db65c4813e8683045c08d894e8607138c4ae42dd92da04844e242d38242257a130c08f024225b212dc1ab11b1055656c847902aa143211bc37308e5078636f83750dc1) (q (ReplayFast.packedGroup 6 0x7c418c8401035e046427180df05ba300459681548107225c21f829d06fe053c0d98959020a259a03cc41b0f8d01ae3e2811d0fa900c616180fb0061000604180008063039c1a5814b019201ac01880f9169e09841f28317063a08340948079037a040c164827481f30324035803102962d3c13083e5041a04a403d80790616056c18e81ad07d2157407c415b859208dc0d08b4f063a06b4167855d00da0fcc1e2848b02b60a5c17e837906fa11f20adc33d152101ae16480c907d22d3c1f2831d035a157413e827902b601d40ae848b00d62a7208ec4390f71046644b8871087220da064cb45019103ee1908b50804f009c53840c9859204ac096842501ce0fa4167834b169e00f41f2819d063a032422182e90bc603ec13a8481051606fc081c1db046103ee19f81ad01f3067c0fb82af02ba122c07c8a0a81930f94164812b03d1023e04780c9149a061453740f990fe03b43ea4063894e12b403140c9831a0322077c4fb0a12141c13340dd8ea20fbc3a2409980a201241c1405d86920fc41f7884306e6207a026c04d07e20fac3a4404d8e720fbc3a140278aa2293c0c1898c802f009c0268adb035a00d400b80dd04f20f1407782ed153e0fcc17e84a300ba026415c831f1596059c0c98180813306b41f982370372106c04c40dd84fa0bfc0234017804e06b401a8adb009a037401185410a4a005c07c8849107e2e6442a8853071a0ebc2dd84530a1e058c24580eb034503e61d78adb035a008c17681e101d62ca4033829901f209bc3ab40f98b7613342f485e5034e168c0814017835a008c292803515b6078c07d80f9066a09f400b8b9910aa214c11285bb0a1e122c3c4851502ca099439e40dd81ba011c13e83af1652047408c41a384aa179c142851502ca16b42e68c0f0e79040e43788790206201208ec125023a25aa0d0c399112d05ae1a3870a8233288c08b806713be040602c83c281df20fc42c84351091019e511811b13250136013804d00ce0ae45564067804606b401a8adb084a0bfc09b80ef02322e640b18852809b009c0d68adb084a01340808047153e146c03384b90372149403a85bb0246056e13988788247179c2cf85e90b32122c0b2850b042d01d616a887a80cf03740d68adb153e12e403387d510fe03b4091406783c201d4033815b099a16ec2f481f7034e02820adc7d105c2028203ac52500ea13342dd85e903ee2f8401740758fa221c443d87570da222243dd838d052606ac03a857303a104060f48046809b04d4013842501ba06b456d8101088604dc074815b17b62ca425184a7008e07dc0cf81a10682122c2858389009a0b5c1b4816b03460d920adc1ad006a2b6c0ad87bf09fe046441f8853108a1cf442485450b76114c59c821b071a2bb20adc0dd15b606b454f8b2903c206841ca82b107762b841688201005e106c0ad41a18a360fec1dc80a90561066e0fb819f02c7143c24584cd0b7614542f482630b4e2da4168412390ea1f5443f875b10162234294838d065601d42d2840482070e34144410181ba10fc0d68b2906fe067c017825f056e053c1b8810081c70e042a640dd85da011a066c6a7057e1b42050c2430725026608a879080af067c0fb848b071100be3d7880b022a1dda013c02f004e09141d78449088a048a017c027005e091402b81250441015e2248445024a25a2017c027167a033a013c0990886009c0178057026a0d7c1ae81d301c5015e0178027058202642218adb014204ec02b8a9f01aa02ec5c283ba815f0bb403840a1805e093415080270137016404d806c80af03741d2402f804e2b6c0d0809908860d5c20a8421005e0e240c7880109161ff2017c0a100ad009e04c8027019a09340178135082a107c071811d022202bc08189fe805f00bc0f9813a824704444ff402f864a09342218345026e0b441468415083e0474091802f033616f413481031381009e01380cd970a04c41d24027813207cc168844306b20d5c1a783450276009c0b181c5082a107c210810305da0c0c59e818f07ce0332081c103109d071650d8a21038a28a20b1c09908860d640f9813b089a047408d81171322089c4ee402795b6066c0ea802716fa058c56580e8804f2b6c5a6802683ab016404e81d5158109a656d82ed01de03a40b1420982ba09ea0f9c2b9041100be0e2844b134200bc50941c593462854017c1f3030a071401741c98392294c15a8a7483a7074c59842278152016407e80a9165213d4141849c844325ac226899e83d309a42c0409983d2026411383a501c6088414ec3911599089e04c83610b02103427e8503074a2f04028804908160e0a0f4c0990716132426f8b4d09fa10342568361074a038c05f804900c5038e126829d05a5026604c81e905b60d845f5834101c62b9c21f837e83d3026426f8b4d01c6089c1a04099813207a416dc2db04990856170869d05321c6a0f4c09909be2d341a882d104262ea41c3409986c2026416881e9042a0dfc21f807b156e0c545a941e9871613f40be837e81330d840f48beb026e2b9c04c41e98716132427e82c1026e07a2192c36b064a286204cc34101322d0a1b0c33106fd0d4609b80ce864b112c50d4311967a0d02026c04d08d9062e0a7818a851b0a34225844d144d0bde4cc844f12d1072e17b8a37089628ea0e4c1c91306072c52041c98392) (ReplayFast.packedGroup 6 0xfbc40d8373008a204c56d82c90632006c4cc811b1465006e072824906961572001c529000e0fbc014842d09b2153421080030bce167c02b8768800714a4289800707de00a426c842d0a9a179c2cf853b0906015c210839109be146c00c829504360644001837f159a006c130801d15a22b6c16382bd170605442a1822e803b086c14a85e50b061084289801d035605cc13f880f020a144200ec2090d55006e2948513000e0fbc01484d9085a15342f3859f0a7e09ac136857b0722146c00c8af907f60bec05a8b89047e006c13e81e90256093200dc01d058e0b24040832505ee046c0e3802b060a1552001c529052a064410d851307de1364216854d0bce167c29f826d0a76120c2bd84210722137c28d837f159a01742628ad115b611ac0ac8b83058e0b2412b823f003602d41d482b303e20c64098802d000501761f780cb101e065440a404d8f5204543b84029800e10540148007003210843f1805b0f4d00a600c83cb05720a7c240804d0052059c035824b05dd01360038023085e0f2c00c805d0e6e0134399815d0e69017615c829f1832001c1f28023085e006402e844310420fac05b405d85720a7c60c83e509020f2c00c8abb01ee2c3c0b3806f06fe03fc16682cf011201740e482f90d69015e289814c8033024400c800700ae02bc3a4849b08be1ce202bc095011e001c06380cd082a015c3e140cd882a21aa063c0c707960ae414f806b063e059c20a87f30326219a063c4150d8102560668006811f001c04a80070936107c423404b80961eaa00cc091011e037c0038019082a038c21786830ea2037414b80c70e2d038e14c8295082a10bc36586990d920fbc1e5820881bf02440478007085e0064210841510020fbc06384150842063c35282e50f59031e1e584150842063c0ae87fc803310bc21f849b0032037c14880e3009a0854063815d08422b6c39240e385320a54210869481bf126c1f2843f085e107c210840b1752037c1f78a9313ce0b2408b8a3881bf126c3f7408f811e001c06dc421082a200a06ac3dd01b502be20a87448143105420f873a812b10544364091800e024404a8007066210fc050849b047a02bc066c3450936107c21081ce815f0f9415480af0193107c2108720818f107c3a140af885e02bc1f78a93052a107c21087a8815f14bc20f87c1048e1bf2050c0f708150256003808f01230aa41768032811f001c24d808d883e10843f8406b96522ccc03540198572006203fc06f093e01c2034c07f023601a203fc07f13f502160428117020a26ba042c9fb021626e2041c4c1022e046c4a1407f821e2582039c13f17120aca035c06f00e22cc40058049018d01a6082895480cf2e240ba804918010186109828e80bf1ab408a868c80b71f8408a876e80af04543c6404b8fee04543b940078096008c003404b800e09bc025800700521d1c3618299053e0ae41e5831f00b621bc0b381e508f5012e003804b00521b443ab829f05720f2c18f805b0f76059c5bb88068097012c02b8007099a0a7c15c83cb063e06b402d816703c2017c57885e90b32106c39188050916090202fc74d0ff6064c43c404b800e00a615c8ab90052012c10884f50369015e003804181ee00ea00cc0f715d1001e023800703b2001c3ea851b0032126c57c806b05be1ee426f81ad0fa21a6c2dd84bf0bd216443d78041065201a41a14007800e06e40038025835a045400bc791083600ba003c51b00322be416f800707220ef405a849b09be015c33286d5052e1e8410e80250eb60a9c0f4801704f900963d088971072133c36a81ad0a36144c1328025047622342be84c50b22169c017825b03660ca4046405789be146c00c8af905be126c0d68115070206b428d819f0f1e1e0c3478ac70bd216642c885a708c607dc262802f00d20ca40f540178256005a01ec50101dd00c609d8359027d006600c803100770ae414f8aac806300c40ff83e500320a9429982b9053e2b2c5bf834080532c040fa8aff07962d1a00cc3e503fe00c400c8291005200ec12182d88053006414881ff04c200c427a81ad15b62c9402b4019803200a402f83e503fe00c401e803b0142039422182bd0a920aa415380b917122e74008800b067204ec0e08094807700ec057405f806207fc01e83d116b60db41bb403d874a00ec159402987ca146c0ff8261035a00c41f4849b081207a4293842515de160415482a7057a1524193806301060acc292838101c609240728b89045a17a409d84710b2601cc01488070da21eec19d402982ba0e741a68834803300a4018803d088604dc09a813103fe09840d4801916fe03945ed81ed01a900660d481ff09ea01fc1a280e907ca146c130894706320d0415482a7058a0b1c2a48161010a07c400c805f15a20b74047830f09c604e202fc0910086126426e806107ae0cfc157403d83fe00c427a803d00ce0ea41538b7e807b07fc27a81a90062068413c803d16fe02a45ed80fd00be13ca01ec27906820aa416382bd05fa30340f8820302d500a60ff83e50936149c0d6803109be14cc01480eb084a04dc01e8b7f17b60a9c25c84c504be066c12d403d86820c6415382b704b6033439885250356086c140402983fe0f9426f85330936149c078803d03de0e4428d803104fa2b9c10582a7058e0af42a484b5095a2dfc01483a90782))) (q (q (ReplayFast.packedGroup 6 0xb0c13882cf0296002c0098b89016a051403e83ed02f2014c173800f0222049402b8958801f007c246837f004e0f24007842101b6006c218805a801f007c246837f0372021c04581dc801b00141648147000600dc1f4800d084a11041e983cd025600ec01e804702fe006420a80450a4a16a41b9856e801b00dc00282c915b6000c0068051029605242018b0d007e08340948040801b00dc00282c915b60b0c16782cd0296000c04f8033071e0fdc26f8a9f0a3601c425483c105ce02ec0078013002a059c014835b011214141438043065e0034025806f088e0122014cadb05ce004c0938557007600a2019c005006e027c1648adb059a05240018403161a011418b804f00ee0e2c0b48033007213dc18483b70fd101461c783f7153e146c5a884a3094e03d41e0403d87ee146c01483c0806f001400184ef006e04ac0204037800613bc00282c90586013c1ef8031006e152c2548033008e00f401d404f824e010601d8064807b0c7c07980a3050d00c627c84fd07c100b61ef80370a6e2d640f3400d801a043c0858942801b255409089ae800b000c002800d007a00c41bb802d00b22cd2016c09d00622e2402083df005a04f2020c09d171211041a980990172002c1cd8ac100820f8a018cb89009e0af409d80310185013e5c4804f012e00b45ec8099070602e405f831b07360f8c27c83b8809f2e2415e813a807b003401e82b3074a0aa4598403d800a00341d28003057a00f40a0400d800a0c04002800d0621010627c838a801b0af40028003053e00345c481750152026407e84410aed003614f80e90a8e000c0028b3d057a0b140068021173a08e40598060801b0a7c2a3800c807b11041bf400d80062c1c032400580060014006803d06ee0e945c482c102760b8c02e403d801a01045bf803d06810106002800d000600f41a08b89175205d4028838f15b60bb428d82a307720b9c05d804307c614142c5403d81360012006c2c7000b0014006834104be0ddc5628ba905a22a7c15d82b9026e04cc279801c801b00140018041001a151c5bf80e5173a02e415e80ab060e01ca006c04117120a440028003058a0af42a3854905520a7c032838f007a0ee4027806902760b8c00685370092108420a806d00fe01d444286cb0f961e54128823880ff2a8c0cb80d70ee901d60e580910a72046c4cc406d889e112c4b4810f13fd01260d68075033e0864132816f0d1e1e443c1876b0f3612fc19680ed01a100361c78b89076202b41f18aa7001a08a412b804902ae2d6403e404f871e0ee401e8175008603a4028804f02c20b9c046853717cd019601980468083001400182b30082151c0108b9d04720b1415e829f008a0e3c03083d3061901864a38083075202543b287a48083000c277829f000a0c640018045008e033c20f841506e611044104005800a01041d28059017a2e8c05f405985da01fa002c041000601940024045808a107c20a884c808b07e442a40058082000c16282bd00760aa4598814102760f6c5c483fb010a011c0bf800501421054132878680830164020804516520bb4191806c808b010402c8003165213241c5804509f20364047813700c201b2020c003052202c415e82a9053e151c59885331586040405280410646061c183404180060e6c1fd80470032107c20a8040814b050c0a080c5158501161e582b9008a0b4411183c6814714140f34091946614e451b408d871e147c18640898a6e04ba020c3130f790076020801c80df015c0c4839f0112070c046405780ae0072016c3550059012e0c4804b00de028c04880d505561a62051c04b053201ba049ca09021a265a045c48d0466007415b811500ae086c049809501160e740b6825c812b067c2158170812705dc1e4869081230a5414b808c811f016407481e7018a03f2046c6890d0a10ac341404585a2088c02285328103148416582350e2501d60d6875b0e1e045438c406f80960e7c0528109023d01ae14a82990d15000653e89f514e600044d240418466010415b8525052a064408a82eb0dc501160228b0080af0a5414c805680bb2cc4107809280af1a6c10a83730d2d012e50289db020e263a022c15317bd00060008a648083062c12d4039814606b200ec01d0e6100b618a83828053146c56d80d2803f063c03a401d83622c5a00dc421082a1eb200cc415083e2142001c0070006006421084150fe5006600380410006108402587f88007001c00c800307fd0066003802900320074221801a803b001c00183ef0192000c00380290032137c1c88acd06fe0eac00f82c9003a28cc08d82f6803f09f40f4812b04bd007613084df07420b1c16482c506322e245bf80e5049208b4204819d003e00e4082811b12b1000e0038003003a107c21087ee803b001c001808d000e0fbc001802903ae179c2cf841f00ae10843b84003800e0074001802b882a1084400401d800e006400184430052006e06d841507de1084294842d06fe1ffc1b98045153216a43fe801b022e0302001c0410722137c00c8007159a0dfc014800304720d240cc801d08421eca00ec52f099e10b42a685eb0a9e17942c185e90b4e0a5410d84210c8e1ab432581cd04a206ac25f881104fe0bcc2748adb01d604142418207040a0b24162806908a22b242bf40038722137c00c8007159a0dfc01480030842) (ReplayFast.packedGroup 4 0x93a008c7f100221bbc3f7800103760132008c00100221fb43f7848b05ea1faa008c77100221ea408a87ee802300443f6829b043e1dc429883330bd2179c2d380a70d46057c3f58bc3049e1fba008c7ed0e421dc408987ee801f1474091400d835a00d400687bf04de0002006c277008d002e1158000801306b4002c43d0372045421e8277002d000e02f86948003000c000843d0ba22a1400282cf058e002413e8ba8801312c41d683410426018a002c001000617442538a85087a0014093814905922a7c2a58031175a01da002c0010006174425884a7150a00145bf800906822a7c19180628013000c0008a8516fe10f421d837f150e0e5c01082a904722b340cf8319088e0ea2002c5d1066e12d421e843b06fe2a1c5428397019e011c13e83fb0a360af45c4806715f20f7c01682568003003400280e101720024008800317560e3c2698b89059a0b3c16182c90002110412c814500f6137c56d817b02ce12340d2805507ee0bc41ef4001800a003426982c901c20b0c1388003017202ac16682cf00222eac1c78b89055a016426f8a9f0a362b6c286837f094612a429b848d001604b40fe817b003a077406b8001012601ac040400b800a0b2456d8003001a2eac1c7851b01c202e405582ad0a1a14dc00884df02ce0dfc54f805909a6)) (q (ReplayFast.packedGroup 3 0xc00582a7002200bc006827d000a001a006c0250011002e005801b03b1002e00882a70722137c0be82b70025002600c800d0012002c00082a704fa06da004c01900461f540048006803310840054013872209f40f4849b159a04ac1bf825e8017002c40984c517b60002005c0230f6a000440d84bb0006122c153800b100616ac26f81e90d5e03ac0d582970efe14ac2da80130b09002e20a880a800706b4015800b091e2d34005848f08ce08e412984cd035a10843d9877d03be000a008c00d0842107c008401783f62002002c43d035a001403c40158f3210843bc400f8a4a003c2dd40138b3e163c28e82170a16) (ReplayFast.packedGroup 1 0x104de002415380030022002c08a800508421dec5a6868d097e105400b827d15b610940078014800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15642 : (runProg 6 (evenMask 217) (s15642,get4 s15642 0) p15642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h96 h102 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s15642 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5684 u102 102) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,Z7304,Z1182,Z1182⟩,(R (R Z2293 u112 112) u124 124),(R Z4186 u127 127)⟩,⟨⟨(R u4 Z339 4),(R Z5827 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1473,Z7699,Z1473,Z1473⟩,Z2665,Z5078⟩,⟨⟨(R u14 Z654 14),Z6326,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1818,(R u121 Z2936 121),(R Z5285 u112 112)⟩,⟨⟨(R u4 Z978 4),Z6823,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3586,(R Z5456 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5709,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1270 121),Z7448,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u46 (R u14 Z2363 14) 46),(R Z4302 u124 124)⟩,⟨⟨(R u68 Z379 68),(R (R Z5865 u120 120) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1531,(R u53 Z2736 53),(R Z5127 u102 102)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z6562,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,(R u68 Z1862 68),(R u121 Z2981 121),(R Z5353 u102 102)⟩,⟨⟨(R u68 Z1015 68),Z6940,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2136,Z3733,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5755,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1316,Z7507,Z1316,Z1316⟩,(R u79 Z2445 79),(R Z4474 u102 102)⟩,⟨⟨(R Z514 u15 15),Z6042,(R Z514 u15 15),(R Z514 u15 15)⟩,(R u128 (R u96 Z1641 96) 128),(R u53 Z2759 53),Z5157⟩,⟨⟨(R u79 Z755 79),Z6736,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u46 Z1942 46),(R u57 (R u53 Z3116 53) 57),(R Z5378 u120 120)⟩,⟨⟨Z1070,Z7077,Z1070,Z1070⟩,(R Z2187 u110 110),Z3827,(R Z5548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5785 u120 120) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1358,Z7586,Z1358,Z1358⟩,Z2576,(R (R Z4664 u112 112) u124 124)⟩,⟨⟨(R u68 Z583 68),Z6246,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1729,(R u117 Z2848 117),(R (R Z5215 u91 91) u112 112)⟩,⟨⟨Z911,Z6782,Z911,Z911⟩,Z2024,Z3388,(R Z5407 u127 127)⟩,⟨⟨Z1121,Z7135,Z1121,Z1121⟩,Z2238,Z3880,(R (R Z5660 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5690 u102 102) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1203 u32 32),Z7364,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2344 u110 110) u125 125),(R Z4206 u102 102)⟩,⟨⟨(R u4 Z346 4),(R (R Z5839 u112 112) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1496 u125 125),Z7739,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2671,(R Z5087 u127 127)⟩,⟨⟨(R u14 Z658 14),Z6362,(R u14 Z658 14),(R u14 Z658 14)⟩,(R u4 Z1831 4),(R u121 Z2943 121),(R (R Z5295 u112 112) u124 124)⟩,⟨⟨(R u4 Z986 4),Z6831,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u57 Z2086 57),Z3596,(R (R Z5466 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5720,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1282 u91 91),Z7456,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2403,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u65 Z418 65),Z5966,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u126 (R u96 Z1541 96) 126),(R u117 Z2741 117),(R Z5132 u102 102)⟩,⟨⟨(R u79 Z733 79),Z6642,(R u79 Z733 79),(R u79 Z733 79)⟩,(R u53 Z1874 53),(R u57 Z3002 57),(R (R Z5360 u102 102) u124 124)⟩,⟨⟨(R u53 Z1027 53),Z7042,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u46 Z2149 46),Z3758,(R Z5522 u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5761 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1328,Z7514,Z1328,Z1328⟩,(R u46 Z2458 46),(R (R Z4502 u102 102) u124 124)⟩,⟨⟨(R u4 Z548 4),Z6110,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u128 (R u96 Z1648 96) 128),(R u126 (R u117 Z2788 117) 126),(R Z5168 u120 120)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6742,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z1986,(R u128 (R u126 Z3199 126) 128),(R Z5387 u124 124)⟩,⟨⟨Z1090,Z7085,Z1090,Z1090⟩,Z2198,Z3833,(R Z5562 u120 120)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z5792 u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1404,Z7600,Z1404,Z1404⟩,Z2602,(R Z4682 u124 124)⟩,⟨⟨(R u68 Z592 68),Z6266,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1762,(R Z2883 u64 64),(R Z5228 u112 112)⟩,⟨⟨Z916,Z6788,Z916,Z916⟩,Z2028,Z3428,(R (R Z5419 u91 91) u102 102)⟩,⟨⟨Z1126,Z7191,Z1126,Z1126⟩,Z2242,Z3884,(R (R Z5665 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5695 u102 102) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1219 96),Z7399,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u46 Z2349 46),(R Z4238 u120 120)⟩,⟨⟨(R u4 Z353 4),(R (R Z5844 u112 112) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1500,Z7757,Z1500,Z1500⟩,(R Z2715 u120 120),(R (R Z5098 u91 91) u120 120)⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z6513,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,(R u4 Z1838 4),(R u57 Z2949 57),(R (R Z5323 u91 91) u120 120)⟩,⟨⟨(R u68 Z999 68),Z6843,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u121 Z2115 121),Z3675,(R (R Z5481 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5726,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1299,Z7469,Z1299,Z1299⟩,Z2409,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u65 Z430 65),Z5990,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1566,(R u117 Z2747 117),Z5140⟩,⟨⟨(R u79 Z744 79),Z6678,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u117 Z1911 117),(R u57 Z3012 57),(R Z5366 u112 112)⟩,⟨⟨(R u117 Z1053 117),Z7058,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2171,Z3778,(R (R Z5528 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5767 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1337,Z7525,Z1337,Z1337⟩,(R Z2479 u64 64),(R Z4528 u112 112)⟩,⟨⟨(R u4 Z557 4),Z6162,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u96 Z1653 96),(R u53 Z2810 53),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6764,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2007,(R Z3234 u64 64),(R Z5394 u124 124)⟩,⟨⟨Z1101,Z7112,Z1101,Z1101⟩,Z2220,Z3854,(R (R Z5568 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z5798 u112 112) u120 120),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1419 u32 32),Z7643,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2611,(R Z4708 u127 127)⟩,⟨⟨(R u79 Z638 79),Z6294,(R u79 Z638 79),(R u79 Z638 79)⟩,Z1796,(R u57 Z2922 57),(R Z5250 u102 102)⟩,⟨⟨Z944,Z6795,Z944,Z944⟩,Z2033,Z3503,(R (R Z5444 u91 91) u102 102)⟩,⟨⟨Z1135,Z7221,Z1135,Z1135⟩,Z2254,Z4126,(R (R Z5671 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5702 u102 102) u120 120) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1239 57),Z7428,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u46 (R u14 Z2355 14) 46),Z4258⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u14 Z1517 14),Z7834,(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u53 Z2726 53),Z5107⟩,⟨⟨(R u14 Z666 14),Z6534,(R u14 Z666 14),(R u14 Z666 14)⟩,(R u68 Z1854 68),(R u126 (R u121 Z2977 121) 126),(R Z5333 u112 112)⟩,⟨⟨(R u68 Z1008 68),Z6869,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 Z2123 121),Z3719,(R (R Z5488 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5737 u112 112) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1310,Z7480,Z1310,Z1310⟩,Z2418,(R Z4396 u112 112)⟩,⟨⟨(R Z487 u78 78),Z6010,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u96 (R u79 Z1582 79) 96),Z2753,(R Z5150 u112 112)⟩,⟨⟨(R u79 Z751 79),Z6725,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1925,Z3072,Z5373⟩,⟨⟨(R u117 Z1062 117),Z7071,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2183 u110 110),Z3789,(R Z5535 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5773 u112 112) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1343,Z7544,Z1343,Z1343⟩,(R u121 (R u117 Z2544 117) 121),(R Z4578 u124 124)⟩,⟨⟨(R u4 Z564 4),Z6214,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u65 Z1692 65),(R u53 Z2820 53),(R (R Z5189 u120 120) u127 127)⟩,⟨⟨Z864,Z6773,Z864,Z864⟩,Z2012,Z3355,(R (R Z5400 u112 112) u124 124)⟩,⟨⟨Z1114,Z7128,Z1114,Z1114⟩,Z2225,Z3861,(R Z5655 u102 102)⟩⟩,⟨⟨⟨(R u79 Z322 79),(R Z5817 u112 112),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1450,Z7650,Z1450,Z1450⟩,Z2648,Z5059⟩,⟨⟨Z644,Z6310,Z644,Z644⟩,Z1808,(R u121 Z2930 121),(R Z5270 u112 112)⟩,⟨⟨(R Z967 u91 91),Z6801,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2052,Z3550,(R (R Z5448 u91 91) u102 102)⟩,⟨⟨Z1176,Z7272,Z1176,Z1176⟩,Z2272,Z4166,(R (R Z5679 u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5686 u102 102) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1186,Z7337,Z1186,Z1186⟩,(R (R Z2294 u112 112) u124 124),Z4190⟩,⟨⟨(R u4 Z340 4),(R (R Z5834 u120 120) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1479,Z7710,Z1479,Z1479⟩,Z2666,Z5080⟩,⟨⟨(R u14 Z655 14),Z6330,(R u14 Z655 14),(R u14 Z655 14)⟩,(R u4 Z1822 4),(R u121 Z2937 121),(R Z5291 u127 127)⟩,⟨⟨(R u4 Z980 4),Z6824,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2081 u112 112) u120 120),Z3591,(R (R Z5457 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5717,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1271 121),Z7450,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u46 (R u14 Z2366 14) 46),(R Z4310 u127 127)⟩,⟨⟨Z387,(R (R Z5867 u124 124) u127 127),Z387,Z387⟩,(R u126 Z1533 126),(R u117 Z2737 117),(R Z5128 u102 102)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z6581,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,(R u68 Z1863 68),Z2999,(R (R Z5356 u102 102) u112 112)⟩,⟨⟨(R u68 Z1016 68),Z6941,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2138,Z3735,(R (R Z5498 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5757 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1320,Z7509,Z1320,Z1320⟩,(R (R Z2448 u112 112) u127 127),(R Z4476 u102 102)⟩,⟨⟨(R u79 Z526 79),Z6078,(R u79 Z526 79),(R u79 Z526 79)⟩,(R u128 (R u96 Z1642 96) 128),(R u53 Z2760 53),(R Z5158 u112 112)⟩,⟨⟨(R u79 Z756 79),Z6737,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1947,(R u57 (R u53 Z3122 53) 57),(R Z5379 u124 124)⟩,⟨⟨Z1076,Z7079,Z1076,Z1076⟩,(R Z2188 u110 110),Z3828,Z5551⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5787 u124 124) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1394,Z7588,Z1394,Z1394⟩,Z2581,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u68 Z586 68),Z6250,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1734,Z2878,(R (R Z5218 u91 91) u120 120)⟩,⟨⟨Z913,Z6783,Z913,Z913⟩,Z2025,Z3422,(R Z5411 u127 127)⟩,⟨⟨Z1123,Z7139,Z1123,Z1123⟩,Z2239,Z3881,(R (R Z5662 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5692 u102 102) u112 112) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1207 u32 32),Z7368,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2345 u110 110) u125 125),Z4214⟩,⟨⟨(R u4 Z347 4),(R (R Z5840 u112 112) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1497 u125 125),Z7746,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2677,(R Z5088 u91 91)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z6394,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,(R u4 Z1834 4),(R u121 Z2944 121),(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u4 Z987 4),Z6837,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u57 Z2089 57),Z3613,(R (R Z5472 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5722 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1288,Z7461,Z1288,Z1288⟩,Z2404,(R Z4346 u91 91)⟩,⟨⟨(R u65 Z421 65),Z5970,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u126 Z1544 126),(R u117 Z2742 117),(R (R Z5134 u102 102) u120 120)⟩,⟨⟨(R u79 Z735 79),Z6654,(R u79 Z735 79),(R u79 Z735 79)⟩,(R u53 Z1879 53),(R u57 Z3003 57),(R (R Z5362 u102 102) u127 127)⟩,⟨⟨(R u53 Z1032 53),Z7047,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2160,Z3762,(R Z5523 u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5762,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1331,Z7516,Z1331,Z1331⟩,(R u46 Z2465 46),(R (R Z4503 u102 102) u124 124)⟩,⟨⟨(R u4 Z551 4),Z6130,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u128 (R u96 Z1650 96) 128),(R u53 Z2807 53),(R Z5169 u124 124)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6743,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z1995,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z5389 u127 127)⟩,⟨⟨Z1093,Z7089,Z1093,Z1093⟩,Z2212,Z3835,(R Z5563 u124 124)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z5793 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1409,Z7633,Z1409,Z1409⟩,Z2607,(R Z4690 u127 127)⟩,⟨⟨Z599,Z6270,Z599,Z599⟩,(R Z1763 u102 102),(R Z2885 u64 64),(R Z5234 u127 127)⟩,⟨⟨Z917,Z6790,Z917,Z917⟩,Z2029,Z3491,(R (R Z5424 u91 91) u112 112)⟩,⟨⟨Z1127,Z7195,Z1127,Z1127⟩,Z2243,Z3885,(R Z5666 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5697 u102 102) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1222 96),Z7405,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u46 Z2350 46),(R Z4242 u124 124)⟩,⟨⟨(R u68 Z361 68),(R (R Z5846 u112 112) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1505,Z7760,Z1505,Z1505⟩,(R (R Z2717 u120 120) u124 124),(R (R Z5101 u91 91) u127 127)⟩,⟨⟨(R u14 Z663 14),Z6514,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u68 Z1848 68),(R u57 Z2950 57),(R (R Z5324 u91 91) u124 124)⟩,⟨⟨(R u68 Z1002 68),Z6845,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u121 Z2117 121),Z3684,(R (R Z5484 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5731 u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1300,Z7474,Z1300,Z1300⟩,Z2412,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u65 Z431 65),Z5998,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1568,(R u117 Z2748 117),(R Z5141 u112 112)⟩,⟨⟨(R u79 Z745 79),Z6682,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u117 Z1913 117),(R u57 Z3013 57),Z5367⟩,⟨⟨(R u117 Z1056 117),Z7062,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2177,Z3780,(R (R Z5529 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5768 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1338,Z7526,Z1338,Z1338⟩,(R u57 (R u53 Z2512 53) 57),Z4566⟩,⟨⟨(R u4 Z560 4),Z6170,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u1 Z1663 1),(R u53 Z2817 53),(R (R Z5175 u112 112) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6767,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2008,Z3337,(R Z5396 u127 127)⟩,⟨⟨Z1105,Z7113,Z1105,Z1105⟩,Z2221,Z3858,(R (R Z5569 u112 112) u124 124)⟩⟩,⟨⟨⟨Z281,(R (R Z5799 u112 112) u124 124),Z281,Z281⟩,⟨(R Z1420 u32 32),Z7646,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2634,(R (R Z4718 u120 120) u127 127)⟩,⟨⟨(R u79 Z639 79),Z6298,(R u79 Z639 79),(R u79 Z639 79)⟩,Z1802,(R u57 Z2926 57),(R (R Z5251 u102 102) u112 112)⟩,⟨⟨Z956,Z6796,Z956,Z956⟩,Z2038,Z3530,(R (R Z5445 u91 91) u102 102)⟩,⟨⟨Z1137,Z7242,Z1137,Z1137⟩,Z2264,(R Z4130 u91 91),(R Z5672 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5704 u102 102) u120 120) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1242 57),Z7429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u46 (R u14 Z2357 14) 46),Z4274⟩,⟨⟨(R u68 Z372 68),(R Z5856 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1527 96),Z7835,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u53 Z2728 53),(R Z5108 u112 112)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z6538,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,(R u68 Z1857 68),(R u126 (R u121 Z2978 121) 126),(R Z5336 u120 120)⟩,⟨⟨(R u68 Z1010 68),Z6871,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u121 Z2125 121),Z3729,(R (R Z5489 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5749 u120 120) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1311,Z7481,Z1311,Z1311⟩,Z2438,Z4398⟩,⟨⟨(R Z488 u78 78),Z6018,(R Z488 u78 78),(R Z488 u78 78)⟩,(R u96 (R u79 Z1587 79) 96),(R u53 Z2754 53),Z5151⟩,⟨⟨(R u79 Z752 79),Z6732,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u46 Z1935 46),(R Z3073 u64 64),Z5374⟩,⟨⟨(R u117 Z1064 117),Z7072,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2184 u110 110),Z3806,(R Z5538 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5774,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1346,Z7567,Z1346,Z1346⟩,(R u121 (R u117 Z2550 117) 121),(R Z4586 u127 127)⟩,⟨⟨(R u4 Z566 4),Z6226,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u65 Z1700 65),(R u53 Z2821 53),(R (R Z5191 u124 124) u127 127)⟩,⟨⟨Z882,Z6776,Z882,Z882⟩,Z2013,Z3357,(R (R Z5402 u112 112) u127 127)⟩,⟨⟨Z1116,Z7131,Z1116,Z1116⟩,Z2228,Z3862,(R (R Z5656 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u79 Z327 79),(R (R Z5819 u112 112) u120 120),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1469,Z7673,Z1469,Z1469⟩,Z2660,(R Z5066 u112 112)⟩,⟨⟨Z645,Z6314,Z645,Z645⟩,Z1813,(R u121 Z2932 121),Z5271⟩,⟨⟨(R Z969 u91 91),Z6803,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2055,Z3566,(R (R (R Z5450 u91 91) u102 102) u120 120)⟩,⟨⟨Z1177,Z7296,Z1177,Z1177⟩,(R (R Z2289 u112 112) u124 124),(R Z4174 u120 120),(R (R Z5680 u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5687 u102 102) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1195,Z7356,Z1195,Z1195⟩,Z2321,(R Z4194 u91 91)⟩,⟨⟨(R u4 Z341 4),(R (R Z5836 u124 124) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1485,Z7733,Z1485,Z1485⟩,Z2667,(R Z5081 u112 112)⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z6338,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,(R u4 Z1825 4),(R u121 Z2938 121),(R Z5292 u112 112)⟩,⟨⟨(R u4 Z982 4),Z6826,(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R Z2082 u102 102) u112 112) u120 120),Z3593,(R Z5459 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5718 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1279 121),Z7451,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2401,(R Z4330 u91 91)⟩,⟨⟨(R u1 Z398 1),Z5958,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1535 126),(R u117 Z2738 117),(R Z5130 u102 102)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z6594,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,(R u68 Z1864 68),(R u57 Z3000 57),(R Z5357 u102 102)⟩,⟨⟨Z1018,Z6995,Z1018,Z1018⟩,Z2140,Z3737,(R (R (R Z5505 u91 91) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5758 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1322,Z7510,Z1322,Z1322⟩,(R u46 Z2455 46),(R Z4483 u102 102)⟩,⟨⟨(R u79 Z532 79),Z6090,(R u79 Z532 79),(R u79 Z532 79)⟩,(R u128 (R u96 Z1645 96) 128),(R u126 (R u117 Z2784 117) 126),(R Z5164 u127 127)⟩,⟨⟨(R u79 Z757 79),Z6738,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1977,(R u57 (R u53 Z3123 53) 57),Z5382⟩,⟨⟨Z1087,Z7080,Z1087,Z1087⟩,Z2189,Z3829,(R Z5552 u112 112)⟩⟩,⟨⟨⟨Z225,(R Z5789 u112 112),Z225,Z225⟩,⟨Z1398,Z7591,Z1398,Z1398⟩,Z2582,(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u68 Z587 68),Z6254,(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1760 u102 102),(R Z2880 u64 64),(R (R Z5221 u91 91) u127 127)⟩,⟨⟨Z914,Z6784,Z914,Z914⟩,Z2026,Z3425,(R (R Z5414 u120 120) u127 127)⟩,⟨⟨Z1124,Z7160,Z1124,Z1124⟩,Z2240,Z3882,(R Z5663 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5693 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1208 u32 32),Z7385,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2346 u110 110) u125 125),Z4222⟩,⟨⟨(R u4 Z351 4),(R (R Z5842 u112 112) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1498 u125 125),Z7754,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2713 u120 120) u124 124),(R (R Z5090 u91 91) u102 102)⟩,⟨⟨(R u14 Z660 14),Z6442,(R u14 Z660 14),(R u14 Z660 14)⟩,(R u4 Z1836 4),(R (R u121 Z2945 121) u125 125),(R (R Z5315 u91 91) u102 102)⟩,⟨⟨(R u4 Z989 4),Z6839,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u57 Z2095 57),Z3620,(R Z5473 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5724 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1290,Z7462,Z1290,Z1290⟩,Z2406,(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u65 Z422 65),Z5974,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1553,(R u117 Z2744 117),(R (R Z5135 u102 102) u124 124)⟩,⟨⟨(R u79 Z740 79),Z6662,(R u79 Z740 79),(R u79 Z740 79)⟩,(R u53 Z1885 53),(R u57 Z3010 57),Z5363⟩,⟨⟨(R u53 Z1038 53),Z7053,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2164,Z3775,(R Z5524 u102 102)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5764 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1335,Z7520,Z1335,Z1335⟩,(R u46 Z2467 46),(R (R Z4510 u102 102) u127 127)⟩,⟨⟨(R u4 Z554 4),Z6138,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u128 (R u96 Z1651 96) 128),(R u53 Z2808 53),(R Z5171 u127 127)⟩,⟨⟨(R u1 Z814 1),Z6745,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2001,(R Z3232 u64 64),(R Z5390 u112 112)⟩,⟨⟨Z1098,Z7090,Z1098,Z1098⟩,Z2216,Z3837,(R Z5566 u112 112)⟩⟩,⟨⟨⟨(R (R Z276 u78 78) u102 102),(R Z5795 u127 127),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1410,Z7635,Z1410,Z1410⟩,Z2608,(R Z4692 u127 127)⟩,⟨⟨(R u14 Z609 14),Z6274,(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1764 u102 102),(R u57 Z2920 57),(R Z5247 u102 102)⟩,⟨⟨Z935,Z6791,Z935,Z935⟩,Z2030,Z3496,(R (R Z5430 u91 91) u127 127)⟩,⟨⟨Z1128,Z7196,Z1128,Z1128⟩,Z2245,Z3886,(R (R Z5668 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5698 u102 102) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1231 u120 120),Z7406,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u46 (R u14 Z2352 14) 46),(R Z4250 u127 127)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u14 Z1506 14),Z7766,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R (R Z2718 u120 120) u124 124),(R Z5103 u102 102)⟩,⟨⟨(R u14 Z664 14),Z6522,(R u14 Z664 14),(R u14 Z664 14)⟩,(R u68 Z1851 68),(R u57 Z2954 57),(R (R Z5326 u91 91) u127 127)⟩,⟨⟨(R u68 Z1004 68),Z6846,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u121 Z2119 121),Z3691,(R (R Z5485 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5732 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1302,Z7476,Z1302,Z1302⟩,Z2413,Z4382⟩,⟨⟨Z440,Z6002,Z440,Z440⟩,Z1571,(R u117 Z2751 117),(R Z5144 u120 120)⟩,⟨⟨(R u79 Z746 79),Z6702,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u117 Z1914 117),(R u57 Z3014 57),(R Z5369 u120 120)⟩,⟨⟨(R u117 Z1058 117),Z7065,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2178,Z3784,(R (R Z5531 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5770 u112 112) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1339,Z7528,Z1339,Z1339⟩,(R u57 (R u53 Z2518 53) 57),Z4568⟩,⟨⟨(R u4 Z561 4),Z6174,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u1 Z1668 1),(R u53 Z2818 53),(R (R Z5177 u112 112) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6768,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2010,Z3351,(R Z5397 u112 112)⟩,⟨⟨Z1108,Z7122,Z1108,Z1108⟩,Z2222,Z3859,(R (R Z5571 u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R (R Z5801 u112 112) u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1444 u91 91) u124 124),Z7647,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2635,(R (R Z4726 u124 124) u127 127)⟩,⟨⟨(R u79 Z640 79),Z6302,(R u79 Z640 79),(R u79 Z640 79)⟩,Z1803,(R u57 Z2927 57),(R (R Z5257 u102 102) u127 127)⟩,⟨⟨(R Z964 u91 91),Z6798,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2044,Z3531,(R (R Z5446 u91 91) u102 102)⟩,⟨⟨Z1151,Z7251,Z1151,Z1151⟩,Z2268,Z4134,(R (R Z5673 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5706 u102 102) u124 124) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1248 57),Z7438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u46 Z2359 46),Z4290⟩,⟨⟨(R u68 Z373 68),(R (R Z5859 u120 120) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1528 96),Z7840,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u53 Z2729 53),(R Z5111 u120 120)⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z6549,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,(R u68 Z1859 68),(R u126 (R u121 Z2979 121) 126),(R Z5337 u124 124)⟩,⟨⟨(R u68 Z1012 68),Z6872,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u121 Z2126 121),Z3730,(R (R (R Z5490 u91 91) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5753,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1312,Z7501,Z1312,Z1312⟩,(R u79 Z2440 79),(R Z4406 u120 120)⟩,⟨⟨(R Z491 u78 78),Z6022,(R Z491 u78 78),(R Z491 u78 78)⟩,(R u128 (R u96 Z1636 96) 128),(R u53 Z2756 53),(R Z5153 u120 120)⟩,⟨⟨(R u79 Z753 79),Z6733,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1937,(R Z3074 u64 64),(R Z5375 u112 112)⟩,⟨⟨(R u117 Z1067 117),Z7073,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2185 u110 110),Z3823,Z5543⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5775 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1347,Z7576,Z1347,Z1347⟩,(R u121 (R u117 Z2551 117) 121),(R (R Z4659 u112 112) u120 120)⟩,⟨⟨(R u68 Z574 68),Z6234,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1706,(R u117 Z2844 117),(R Z5201 u112 112)⟩,⟨⟨Z885,Z6777,Z885,Z885⟩,Z2018,Z3359,Z5403⟩,⟨⟨Z1118,Z7132,Z1118,Z1118⟩,Z2236,Z3866,(R Z5657 u102 102)⟩⟩,⟨⟨⟨Z330,(R (R Z5820 u112 112) u124 124),Z330,Z330⟩,⟨Z1470,Z7691,Z1470,Z1470⟩,Z2661,(R Z5072 u127 127)⟩,⟨⟨(R Z650 u78 78),Z6318,(R Z650 u78 78),(R Z650 u78 78)⟩,Z1814,(R u121 Z2933 121),(R Z5274 u124 124)⟩,⟨⟨(R u4 Z973 4),Z6818,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2056,Z3568,(R (R (R Z5451 u91 91) u102 102) u124 124)⟩,⟨⟨Z1179,Z7297,Z1179,Z1179⟩,(R Z2290 u112 112),(R Z4175 u120 120),(R Z5681 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1198,Z7359,Z1198,Z1198⟩,(R (R Z2342 u110 110) u125 125),Z4198⟩,⟨⟨(R u4 Z345 4),(R Z5838 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1495 u125 125),Z7736,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2668,(R Z5084 u120 120)⟩,⟨⟨(R u14 Z657 14),Z6342,(R u14 Z657 14),(R u14 Z657 14)⟩,(R u4 Z1827 4),(R u121 Z2942 121),(R (R Z5294 u112 112) u120 120)⟩,⟨⟨(R u4 Z984 4),Z6827,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2083,Z3594,(R Z5465 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5719,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1280 121),Z7455,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2402,(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u65 Z415 65),Z5962,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u126 (R u96 Z1539 96) 126),(R u117 Z2740 117),(R (R Z5131 u102 102) u112 112)⟩,⟨⟨(R u79 Z732 79),Z6630,(R u79 Z732 79),(R u79 Z732 79)⟩,Z1871,(R u57 Z3001 57),(R (R Z5359 u102 102) u120 120)⟩,⟨⟨Z1023,Z7038,Z1023,Z1023⟩,Z2145,Z3756,(R Z5521 u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5760 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1326,Z7512,Z1326,Z1326⟩,(R u46 Z2456 46),(R (R Z4501 u102 102) u124 124)⟩,⟨⟨(R Z543 u91 91),Z6106,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u128 (R u96 Z1647 96) 128),(R u117 Z2786 117),(R Z5165 u112 112)⟩,⟨⟨Z758,Z6739,Z758,Z758⟩,Z1984,(R u128 (R u126 Z3197 126) 128),(R Z5383 u112 112)⟩,⟨⟨Z1088,Z7083,Z1088,Z1088⟩,Z2194,Z3830,(R Z5559 u112 112)⟩⟩,⟨⟨⟨Z228,Z5790,Z228,Z228⟩,⟨Z1403,Z7599,Z1403,Z1403⟩,Z2585,(R Z4678 u120 120)⟩,⟨⟨(R u68 Z590 68),Z6262,(R u68 Z590 68),(R u68 Z590 68)⟩,(R Z1761 u102 102),(R Z2881 u64 64),(R Z5223 u102 102)⟩,⟨⟨Z915,Z6787,Z915,Z915⟩,Z2027,Z3427,(R (R Z5416 u124 124) u127 127)⟩,⟨⟨Z1125,Z7164,Z1125,Z1125⟩,Z2241,Z3883,(R Z5664 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5694 u102 102) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1210 96),Z7386,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R Z2347 u125 125),Z4230⟩,⟨⟨(R u4 Z352 4),(R (R Z5843 u112 112) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1499 u125 125),Z7756,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2714 u120 120) u124 124),(R (R Z5095 u91 91) u112 112)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z6486,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,(R u4 Z1837 4),(R u57 Z2948 57),(R (R Z5320 u91 91) u112 112)⟩,⟨⟨(R u4 Z990 4),Z6842,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u121 Z2112 121),Z3641,(R (R Z5474 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5725 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1291,Z7468,Z1291,Z1291⟩,Z2407,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u65 Z424 65),Z5986,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1564,(R u117 Z2745 117),(R (R Z5137 u102 102) u127 127)⟩,⟨⟨(R u79 Z742 79),Z6666,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u117 Z1909 117),(R u57 Z3011 57),Z5365⟩,⟨⟨(R u53 Z1041 53),Z7057,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2166,Z3776,(R (R Z5525 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5765 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1336,Z7522,Z1336,Z1336⟩,(R u46 Z2469 46),Z4520⟩,⟨⟨(R u4 Z555 4),Z6150,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u128 (R u96 Z1652 96) 128),(R u53 Z2809 53),(R Z5172 u112 112)⟩,⟨⟨(R u65 Z840 65),Z6746,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2005,(R Z3233 u64 64),(R Z5393 u120 120)⟩,⟨⟨Z1099,Z7093,Z1099,Z1099⟩,Z2219,Z3841,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u102 102),(R Z5796 u112 112),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1415 u32 32),Z7641,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2610,(R Z4698 u124 124)⟩,⟨⟨(R u79 Z637 79),Z6286,(R u79 Z637 79),(R u79 Z637 79)⟩,Z1782,(R u57 Z2921 57),(R Z5248 u102 102)⟩,⟨⟨Z938,Z6794,Z938,Z938⟩,Z2032,Z3501,(R (R Z5443 u91 91) u102 102)⟩,⟨⟨Z1134,Z7220,Z1134,Z1134⟩,Z2248,Z4122,(R (R Z5669 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5699 u102 102) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,Z7424,Z1235,Z1235⟩,(R u46 Z2353 46),(R Z4252 u127 127)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u14 Z1508 14),Z7782,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u53 Z2725 53),Z5104⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z6526,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,(R u68 Z1853 68),(R u57 Z2955 57),Z5332⟩,⟨⟨(R u68 Z1006 68),Z6850,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u121 Z2121 121),Z3710,(R (R Z5487 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5734 u112 112) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1305,Z7477,Z1305,Z1305⟩,Z2415,(R Z4394 u112 112)⟩,⟨⟨(R u14 Z459 14),Z6006,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u96 Z1581 96),(R (R u117 Z2752 117) u125 125),Z5149⟩,⟨⟨(R u79 Z747 79),Z6716,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u117 Z1917 117),(R u121 Z3039 121),(R Z5370 u124 124)⟩,⟨⟨(R u117 Z1059 117),Z7070,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2182,Z3787,Z5534⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5771 u112 112) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1340,Z7540,Z1340,Z1340⟩,(R u121 (R u117 Z2538 117) 121),(R Z4574 u120 120)⟩,⟨⟨(R u4 Z563 4),Z6206,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u65 Z1689 65),(R u53 Z2819 53),(R Z5182 u127 127)⟩,⟨⟨(R u65 Z854 65),Z6769,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2011,Z3353,(R (R Z5399 u112 112) u120 120)⟩,⟨⟨Z1113,Z7126,Z1113,Z1113⟩,Z2223,Z3860,(R Z5653 u102 102)⟩⟩,⟨⟨⟨(R Z306 u15 15),(R Z5806 u127 127),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1447,Z7649,Z1447,Z1447⟩,Z2647,(R Z5058 u91 91)⟩,⟨⟨(R u79 Z641 79),Z6306,(R u79 Z641 79),(R u79 Z641 79)⟩,Z1805,(R u57 Z2929 57),(R Z5261 u112 112)⟩,⟨⟨Z966,Z6800,Z966,Z966⟩,Z2047,Z3540,(R (R (R Z5447 u91 91) u102 102) u112 112)⟩,⟨⟨Z1161,Z7259,Z1161,Z1161⟩,Z2270,Z4150,(R (R Z5677 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5708,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1268 121),Z7447,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u46 (R u14 Z2361 14) 46),(R Z4298 u120 120)⟩,⟨⟨(R u68 Z378 68),(R (R Z5861 u124 124) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u126 (R u96 Z1530 96) 126),(R u53 Z2732 53),(R Z5114 u127 127)⟩,⟨⟨(R u14 Z669 14),Z6558,(R u14 Z669 14),(R u14 Z669 14)⟩,(R u68 Z1860 68),(R u121 Z2980 121),(R Z5352 u102 102)⟩,⟨⟨(R u68 Z1013 68),Z6875,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u121 Z2128 121),Z3732,(R (R (R Z5491 u91 91) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5754 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1313,Z7502,Z1313,Z1313⟩,(R u79 Z2442 79),(R Z4410 u124 124)⟩,⟨⟨(R Z492 u78 78),Z6038,(R Z492 u78 78),(R Z492 u78 78)⟩,(R u128 (R u96 Z1639 96) 128),(R u53 Z2757 53),(R Z5156 u127 127)⟩,⟨⟨(R u79 Z754 79),Z6734,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u46 Z1939 46),(R Z3075 u64 64),Z5376⟩,⟨⟨(R u117 Z1069 117),Z7076,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2186,Z3826,(R Z5544 u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5778 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1349,Z7582,Z1349,Z1349⟩,Z2560,(R (R Z4662 u112 112) u124 124)⟩,⟨⟨(R u68 Z581 68),Z6238,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1712,(R u117 Z2845 117),(R (R Z5210 u91 91) u102 102)⟩,⟨⟨Z908,Z6781,Z908,Z908⟩,Z2023,Z3385,(R Z5404 u120 120)⟩,⟨⟨Z1119,Z7134,Z1119,Z1119⟩,Z2237,Z3875,(R Z5658 u102 102)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5822 u112 112) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1472,Z7695,Z1472,Z1472⟩,Z2663,(R Z5076 u102 102)⟩,⟨⟨(R u14 Z653 14),Z6322,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1815,(R u121 Z2934 121),(R Z5278 u112 112)⟩,⟨⟨(R u4 Z976 4),Z6819,(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R (R Z2077 u102 102) u112 112) u120 120),Z3585,(R (R (R Z5453 u91 91) u102 102) u127 127)⟩,⟨⟨Z1180,Z7302,Z1180,Z1180⟩,(R (R Z2291 u112 112) u124 124),(R Z4178 u124 124),(R (R Z5683 u102 102) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15642 ok15642)
