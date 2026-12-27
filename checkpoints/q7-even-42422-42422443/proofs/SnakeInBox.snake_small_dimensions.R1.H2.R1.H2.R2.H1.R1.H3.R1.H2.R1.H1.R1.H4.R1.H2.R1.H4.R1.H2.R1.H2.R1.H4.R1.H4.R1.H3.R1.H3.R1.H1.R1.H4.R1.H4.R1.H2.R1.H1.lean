import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s36760 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7674584212968361459744) (lf 90117)) (node (lf 15503515811) (lf 1035922479140667420) (lf 15503515811) (lf 15503515811)) (node (lf 17248526521) (lf 1022435872064864268) (lf 17248526521) (lf 17248526521)) (node (lf 108807751488355205353373736) (lf 7674728317161321299980) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1646725) (lf 3375485) (lf 828752498369429540) (lf 1646725)) (node (lf 8707709976289488486564) (lf 136351119769646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270279) (lf 124804905369626) (lf 14564270279) (lf 14564270279)) (node (lf 141303419347121) (lf 1153018271159943182) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731956877) (lf 15435874311) (lf 936849884542795832) (lf 9731956877)) (node (lf 1466515) (lf 16107143280) (lf 1466515) (lf 1466515)) (node (lf 114912791167120) (lf 891816086956720188) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303956299993) (lf 6936723450620822208532) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7969822190145161576596) (lf 113258623926350) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 927843786141843514) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 666609717644263436) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 6936768487716607623190) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204357) (lf 3260753) (lf 792721502327144480) (lf 1204357)) (node (lf 12416524455) (lf 1080966172666970140) (lf 12416524455) (lf 12416524455)) (node (lf 5570601027) (lf 936826794463068174) (lf 5570601027) (lf 5570601027)) (node (lf 1859755) (lf 7010429358823966933006) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 1089564) (lf 792724800862027814) (lf 11476770955)) (node (lf 97318524510375) (lf 117660227125306) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827885064449117683724) (lf 1022413883442593828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 111830139851395718072385586) (lf 7969885230639977381902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570224147) (lf 17046683655) (lf 7969930291925018607676) (lf 5570224147)) (node (lf 103916265447589) (lf 1116987273641558060) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 124807321288766) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 828743702276407316) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537050976269) (lf 1035945571099918422) (lf 33537050976269) (lf 33537050976269)) (node (lf 855787295844221098) (lf 125352647884876) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401054597152) (lf 7674539165976971395084) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277083) (lf 8191291199919214952470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3514795) (lf 846764697855688736) (lf 303109)) (node (lf 11745452171) (lf 1080989262411497500) (lf 11745452171) (lf 11745452171)) (node (lf 56630151028807) (lf 1022421578950361108) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 6125012664882062114830) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 136347495137287) (lf 828759095439196208) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 17046683724) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 1022424878693253158) (lf 131405666967751) (lf 131405666967751)) (node (lf 2040053) (lf 5903651739295679725588) (lf 2040053) (lf 2040053))) (node (node (lf 12147925139) (lf 810743599364210734) (lf 140750239891518) (lf 12147925139)) (node (lf 16577454265) (lf 1080959575597514798) (lf 16577454265) (lf 16577454265)) (node (lf 122609976533143) (lf 124808529248336) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310257855) (lf 7674737328758622568468) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013838499) (lf 1117018059967332357) (lf 12013838499) (lf 12013838499)) (node (lf 11658617006051033448476) (lf 1080990361923141728) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1062975421309026468) (lf 7231862344203410636812) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260711) (lf 7010510430214329516058) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3285391) (lf 8191291205416773091360) (lf 204807)) (node (lf 103915728511147) (lf 11543511084) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466154191170060422) (lf 1022424877619511318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718439) (lf 7305649321597894688782) (lf 17114718439) (lf 17114718439))) (node (node (lf 783705509597364358) (lf 12483354682) (lf 1153030368069730352) (lf 783705509597364358)) (node (lf 11879686313) (lf 15301640288) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 140749300326448) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 6789122476433113088020) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 1116991671687872519) (lf 140750776762438) (lf 2214797333)) (node (lf 1107989973884518550) (lf 9150548929844295155764) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900403601495359512) (lf 7231763265011608305676) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3514795) (lf 6936696430122569564182) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 11543085084) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 1144050653250683000) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 6936804511016068513804) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 846761399320805402) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 6494001599448057430048) (lf 90119)) (node (lf 2751782949) (lf 1144008871808172060) (lf 2751782949) (lf 2751782949)) (node (lf 12416589985) (lf 1022398488803180558) (lf 12416589985) (lf 12416589985)) (node (lf 909387) (lf 1153030365653811212) (lf 909387) (lf 909387))) (node (node (lf 1384601) (lf 3473789) (lf 1153024869706203172) (lf 1384601)) (node (lf 8707709976289488437388) (lf 12080218164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972891882211819716) (lf 1022413883174158368) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1153054011731837104) (lf 8191183109130111352846) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715085) (lf 16107044871) (lf 1153043562746331192) (lf 10805715085)) (node (lf 33538930286629) (lf 17046683772) (lf 33538930286629) (lf 33538930286629)) (node (lf 131955422724240) (lf 1022435875286089788) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303956054201) (lf 6789194534027151147028) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627475) (lf 1035941173053407310) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 1144016568389992506) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 6124994649384040972300) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 7674674279463350894614) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3178841) (lf 7231952427191074488352) (lf 1335431)) (node (lf 828759099802173604) (lf 963883575726948380) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1017924579749298371) (lf 124804100063246) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7584194661) (lf 666610817155891214) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 98964972404764) (lf 1153022670817132582) (lf 13624270987)) (node (lf 105015240155279) (lf 131953878499386) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523139655) (lf 1022421580024102948) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023651) (lf 8191291195521168441358) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 837764097616855084) (lf 8191327249606954909756) (lf 12013707411)) (node (lf 103915996881045) (lf 9371972904725949218860) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1022439174357893188) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975096895) (lf 7674692292762348781588) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 53328528777241) (lf 117656670666838) (lf 53328528777241) (lf 53328528777241)) (node (lf 855786745484361882) (lf 8486466157483194499150) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 811043) (lf 6125039685380314759180) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 6125039693076896153626) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3457381) (lf 7969849211738563002400) (lf 1351813)) (node (lf 1417261) (lf 1117019159478976540) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 1022431474555158548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523751535) (lf 6125039686479826386958) (lf 8523751535) (lf 8523751535))) (node (node (lf 774698310208405636) (lf 11543830572) (lf 7674692308155511570480) (lf 774698310208405636)) (node (lf 62125695688745) (lf 126457662455886) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967695) (lf 1022435873809694758) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007221) (lf 6789095454835348815892) (lf 2007221) (lf 2007221))) (node (node (lf 1252013892092182534) (lf 963865986695086126) (lf 936856481612562500) (lf 1252013892092182534)) (node (lf 12819259559) (lf 1144009971320455214) (lf 12819259559) (lf 12819259559)) (node (lf 999917878962077846) (lf 124809066119256) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1153061708849987774) (lf 8191291198819703324692) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1351717) (lf 1144039658604183652) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 139646433460320) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 1153011673955860492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 7674638252865355120666) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3482023) (lf 1153040262600785952) (lf 598033)) (node (lf 103915460059277) (lf 136350985551916) (lf 103915460059277) (lf 103915460059277)) (node (lf 4899528773) (lf 1022439171270885398) (lf 4899528773) (lf 4899528773)) (node (lf 17114718383) (lf 7305658328797149446158) (lf 17114718383) (lf 17114718383))) (node (node (lf 927837190347636870) (lf 14362001413) (lf 8191327243009885143088) (lf 927837190347636870)) (node (lf 132503030833297) (lf 1015904) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418185) (lf 1022420481854636088) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 7674566191972782178324) (lf 2023655) (lf 2023655))) (node (node (lf 5972959257) (lf 963872583764852794) (lf 1153043564356943952) (lf 5972959257)) (node (lf 1405154423310975000) (lf 8855464075059188760628) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16711885015) (lf 5682263784414951669772) (lf 16711885015) (lf 16711885015)) (node (lf 3227913) (lf 7969714098252183502870) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855876) (lf 622620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 1022401787203895308) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243881) (lf 7969822179145682452492) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473723) (lf 7969876230037792391194) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 7969741125347505913888) (lf 155659)) (node (lf 3288670245) (lf 98962489376796) (lf 3288670245) (lf 3288670245)) (node (lf 855787295642878112) (lf 1022407284896333838) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1958125) (lf 1153035863212032012) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 3383707) (lf 936838889426518052) (lf 1138699)) (node (lf 26941189349391) (lf 125356405981236) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695947) (lf 1022424878290599968) (lf 1695947) (lf 1695947)) (node (lf 1153054011597390000) (lf 846754802251038734) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14027071633) (lf 16643981319) (lf 1153025970828460092) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 810742499248603180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777813) (lf 124807187071036) (lf 1777813) (lf 1777813)) (node (lf 1121531563521802424) (lf 7969786154746709934100) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888236557) (lf 1117005966346223694) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550600218) (lf 963883575726948428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690018385) (lf 7674521151578461880332) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 7674692293861860409366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3293529) (lf 828750299346173984) (lf 1597579)) (node (lf 3959808043) (lf 1080977167783411740) (lf 3959808043) (lf 3959808043)) (node (lf 97926681079912863791333380) (lf 720657310883774484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501029) (lf 6493929531958414721038) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155085) (lf 113258757996572) (lf 1153035864956862502) (lf 1155085)) (node (lf 105015105904783) (lf 13825065036) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534087) (lf 1022431475628900388) (lf 52232104534087) (lf 52232104534087)) (node (lf 2007157) (lf 1153043559927758862) (lf 2007157) (lf 2007157))) (node (node (lf 801725406134829203) (lf 94566926254124) (lf 140750105673788) (lf 801725406134829203)) (node (lf 9002839869819446395028) (lf 6862999539014284247086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1022435875957178438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 1153024868632461332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1297089471455625232) (lf 126452897726560) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 1080977167783559246) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 7010483400919983849484) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 7010483408616565243930) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3178857) (lf 7674728328156437577760) (lf 319495)) (node (lf 33538393350157) (lf 136347764326428) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211393167559) (lf 140747421278228) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927759) (lf 7010483402019495477262) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863553039) (lf 11678048302) (lf 1153024870511509552) (lf 43433863553039)) (node (lf 91882494582086001678942224) (lf 139651802185806) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131406606491791) (lf 846773493613166640) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121147479) (lf 7305604288900155785236) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 837768495663366196) (lf 140750642544708) (lf 14429659287)) (node (lf 16577454247) (lf 837768495059386420) (lf 16577454247) (lf 16577454247)) (node (lf 1777753) (lf 17181728872) (lf 1777753) (lf 1777753)) (node (lf 17249067249) (lf 1153043560330412052) (lf 17249067249) (lf 17249067249))) (node (node (lf 88253503491431971867082756) (lf 1117019159478976517) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 174826577149998) (lf 1080989263216902244) (lf 174826577149998) (lf 174826577149998)) (node (lf 131407143297191) (lf 8191102043237306908684) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 7010591495007622332442) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 6789194542823244169252) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 102266258800686) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 1022413882771505178) (lf 5436416069) (lf 5436416069)) (node (lf 62129454063665) (lf 1153012773601722382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 786437) (lf 7305757431078695960632) (lf 3288473615)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 936849884207251512) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528306077785) (lf 1153009475469443092) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416393367) (lf 8926265420) (lf 140752387375198) (lf 12416393367)) (node (lf 1515701) (lf 9150666023434607001652) (lf 1515701) (lf 1515701)) (node (lf 1117012018962432152) (lf 6493920523659648335884) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 15301640220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248542909) (lf 1022413881831981068) (lf 17248542909) (lf 17248542909)) (node (lf 62129454227529) (lf 7674692288364302270476) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244351) (lf 1153035864151556122) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3440975) (lf 6936768493214165762080) (lf 548883)) (node (lf 7046832169) (lf 1116991671687872540) (lf 7046832169) (lf 7046832169)) (node (lf 1153025970560958624) (lf 846754801915494414) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1958115) (lf 5903624714399380570126) (lf 1958115) (lf 1958115))) (node (node (lf 5033271307) (lf 3506559) (lf 140748495061028) (lf 5033271307)) (node (lf 25841409253391) (lf 12080611380) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 1022439171941974048) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 1153025967741452302) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 1015815) (lf 882808888037507132) (lf 1543675923)) (node (lf 101716973740181) (lf 837764097012875308) (lf 101716973740181) (lf 101716973740181)) (node (lf 1613973) (lf 936853182742134846) (lf 1613973) (lf 1613973)) (node (lf 1040507) (lf 6936804515414115024916) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025421) (lf 1144027564110495822) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 1080981565829988428) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401457315920) (lf 6493947545257412608012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293463) (lf 7305793441184017317910) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7305757417884556427296) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 126450683084828) (lf 12550774955) (lf 12550774955)) (node (lf 15369576645) (lf 1022413882368851988) (lf 15369576645) (lf 15369576645)) (node (lf 8389500973) (lf 7305586271203111387150) (lf 8389500973) (lf 8389500973))) (node (node (lf 42333143965709) (lf 125353386082332) (lf 7231952435987167510576) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 15435874380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 140752723410980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566565) (lf 6789077440436839301140) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182728842672787832836) (lf 1080958476085460999) (lf 936853183077679166) (lf 10182728842672787832836)) (node (lf 12416606375) (lf 95663954690094) (lf 12416606375) (lf 12416606375)) (node (lf 135804250415303) (lf 1022435876628267088) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953183) (lf 1153025968144105492) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2886000675) (lf 1035953267547095140) (lf 2886000675) (lf 2886000675)) (node (lf 33538661785629) (lf 9372026966613175435342) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280612) (lf 8191075021639542636556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326245) (lf 1153009475872096282) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1368199) (lf 3342697) (lf 7674737335355692335136) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 102266124582956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023044291) (lf 1022407285433204758) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194343) (lf 8191075022739054264334) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961593105863934074886) (lf 12080701492) (lf 882802290967740464) (lf 9961593105863934074886)) (node (lf 132503030849709) (lf 131955757547606) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125297806) (lf 1022431476434206768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114800375) (lf 1153006176934510612) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 8191327255104513048646) (lf 1677910037)) (node (lf 1107989974287270054) (lf 1080962874132234292) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882073) (lf 6124958620587021942796) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 1153006177068728342) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1144050653720461432) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 1080990362728530022) (lf 12819325103) (lf 12819325103)) (node (lf 1071983720075411622) (lf 7231916387398939181068) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309873) (lf 7010609509406131847194) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3449251) (lf 792723701350400036) (lf 1646727)) (node (lf 130304812884133) (lf 11677728814) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094345) (lf 1022424877887946778) (lf 7047094345) (lf 7047094345)) (node (lf 141303419363537) (lf 7674638246268285353998) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435957261) (lf 15301640197) (lf 8191210153817619808312) (lf 5435957261)) (node (lf 12148170915) (lf 136354877866086) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 124806918635576) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13872496543863466164280) (lf 7231862348601457147924) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 136348368306252) (lf 14563877013) (lf 14563877013)) (node (lf 1515689) (lf 102261024456762) (lf 1515689) (lf 1515689)) (node (lf 14899822746) (lf 7231790286609372577804) (lf 14899822746) (lf 14899822746)) (node (lf 3162383) (lf 7231871356900223533078) (lf 3162383) (lf 3162383))) (node (node (lf 11745435815) (lf 1015836) (lf 11745435815) (lf 11745435815)) (node (lf 17248542897) (lf 1022421578413490188) (lf 17248542897) (lf 17248542897)) (node (lf 66528037642313) (lf 1153024868095590412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 6125057710773940551712) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 8191093047033168429088) (lf 155653)) (node (lf 15503581351) (lf 1080958476085461020) (lf 15503581351) (lf 15503581351)) (node (lf 12685025441) (lf 1022439170599796748) (lf 12685025441) (lf 12685025441)) (node (lf 909421) (lf 7969876222341210996748) (lf 909421) (lf 909421))) (node (node (lf 1253521) (lf 3391869) (lf 7674692301558441803812) (lf 1253521)) (node (lf 8707655931444491223180) (lf 11677958190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399365) (lf 140752723329050) (lf 14027399365) (lf 14027399365)) (node (lf 132507057660081) (lf 6936804512115580141582) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715087) (lf 15436144742) (lf 1153035866164822072) (lf 10805715087)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823360086160) (lf 936852083230507068) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905775325369) (lf 7010510426915794632724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 1026933971449659397) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 9150548933142830039098) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418639) (lf 1153002877862707212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 7231916392896497319958) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335429) (lf 3342673) (lf 1153018272367902752) (lf 1335429)) (node (lf 11879653541) (lf 1144016568389681180) (lf 11879653541) (lf 11879653541)) (node (lf 5570617411) (lf 1022431474152505358) (lf 5570617411) (lf 5570617411)) (node (lf 1663147) (lf 7231790287708884205582) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 229383) (lf 1153018272770555942) (lf 13624254603)) (node (lf 97318524510351) (lf 12483035194) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386380) (lf 1022418281489170468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 891790798524825614) (lf 2023669) (lf 2023669))) (node (node (lf 5570256915) (lf 17046757502) (lf 8191291220809935880252) (lf 5570256915)) (node (lf 103916265447573) (lf 1080958476085887020) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 1022425980218163268) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436586065690684) (lf 1153022669609173012) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020867438799962124) (lf 1080981567373705302) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 855787295844221082) (lf 1144046255204073548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 827491) (lf 7969687071156861091852) (lf 827491) (lf 827491)) (node (lf 3490077) (lf 1153035863883120662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 565253) (lf 3375461) (lf 1153024869437767712) (lf 565253)) (node (lf 12550758563) (lf 1117018059967332380) (lf 12550758563) (lf 12550758563)) (node (lf 56630687899719) (lf 1022424877485293588) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957302001836) (lf 6936669404126758780942) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 95117487743115) (lf 136348502523932) (lf 1153022671488221232) (lf 95117487743115)) (node (lf 26941189365801) (lf 117661569302606) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858267791) (lf 1022425978204897318) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114357) (lf 6051225691885624573972) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147957909) (lf 837765197128482862) (lf 7674737355146901635140) (lf 12147957909)) (node (lf 12416508055) (lf 95665833902126) (lf 12416508055) (lf 12416508055)) (node (lf 135804653068439) (lf 140751447810128) (lf 135804653068439) (lf 135804653068439)) (node (lf 140203773386943) (lf 7969885233938512265236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476983971) (lf 1117018060839911524) (lf 11476983971) (lf 11476983971)) (node (lf 12685107381) (lf 126452159529056) (lf 12685107381) (lf 12685107381)) (node (lf 1099004218327990436) (lf 7674584201973245181964) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309863) (lf 1153012774407028762) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204805) (lf 3375473) (lf 936836690403262496) (lf 204805)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466157489772093574) (lf 1022425977131155478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911055) (lf 8191093037137563779086) (lf 16040911055) (lf 16040911055))) (node (node (lf 927820697673220230) (lf 1089612) (lf 7969930285327948841008) (lf 927820697673220230)) (node (lf 132503030833321) (lf 15435874400) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434573) (lf 140752723509296) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783959) (lf 6936696429023057936404) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 98964972994612) (lf 8191327260602071187536) (lf 3825410069)) (node (lf 1515577) (lf 1080962874132398132) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 7305550241306580729868) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3383707) (lf 7010483406417541988374) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 11677319196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 1022395190134030348) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 7010591487311040937996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309881) (lf 1153024869035114522) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 6789149504627947126816) (lf 155655)) (node (lf 3288670247) (lf 1080959575597105180) (lf 3288670247) (lf 3288670247)) (node (lf 17248493745) (lf 1022399588314824718) (lf 17248493745) (lf 17248493745)) (node (lf 909355) (lf 7969930265536739541004) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3506557) (lf 8191210142822503530532) (lf 1646745)) (node (lf 1433647) (lf 113261777895476) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1022418281220735008) (lf 1663051) (lf 1663051)) (node (lf 1085498367919390896) (lf 828740403741523982) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456909) (lf 16107233392) (lf 140749837238328) (lf 11879456909)) (node (lf 33538930286613) (lf 9371729710346070769708) (lf 33538930286613) (lf 33538930286613)) (node (lf 1522263958621798418) (lf 999902478013808700) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 1153058410315284696) (lf 6936768486617095995412) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627467) (lf 1080977169192976462) (lf 12550627467) (lf 12550627467)) (node (lf 34638576050203) (lf 9371972912422530613306) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587343) (lf 6493929530858903093260) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 7969822184643240591382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3211609) (lf 7674674284960909033504) (lf 1597575)) (node (lf 1400875) (lf 113256140750876) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 140752723230734) (lf 1613893) (lf 1613893)) (node (lf 8389533805) (lf 1153002877996924942) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 98959536390151) (lf 1153024869840420902) (lf 11476885643)) (node (lf 131403519221903) (lf 136351925076026) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784583) (lf 1022424878559035428) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023603) (lf 1153035863346249742) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 94566926090284) (lf 1153040264479834172) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 8855473077860397006892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 124807723941956) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 7969840197942238478356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53328528777233) (lf 1144031962157006934) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548349) (lf 8855401038958056620110) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 6493974574551758274586) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3359079) (lf 8191210140623480274976) (lf 1613957)) (node (lf 26941055131661) (lf 126452159528988) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217785703672605851654) (lf 1022435872601735188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 94567463469188) (lf 11677319173) (lf 7969840213335401267248) (lf 94567463469188)) (node (lf 62125695688721) (lf 131955220676686) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609439694991) (lf 124805710676006) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023543) (lf 6936669407425293664276) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 95666437881902) (lf 1153035866970128452) (lf 10256777027746147745798)) (node (lf 12819259543) (lf 7600896326860307644468) (lf 12819259543) (lf 12819259543)) (node (lf 1108007568621101206) (lf 140752723837016) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1148553160883421374) (lf 936830093333495828) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29140078338083) (lf 1144039658738401380) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916332548268) (lf 9150621013826612281444) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563847118798918) (lf 6936723446222775697420) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506477) (lf 7969786158045244817434) (lf 3506477) (lf 3506477)))) (node (node (node (lf 335897) (lf 3506545) (lf 1153043561135718432) (lf 335897)) (node (lf 103915728511141) (lf 11543740460) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 124804636934166) (lf 5436416071) (lf 5436416071)) (node (lf 16040714415) (lf 7674593210272011567118) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 14362386518) (lf 1153040263674527792) (lf 1187857)) (node (lf 16174686377) (lf 17046683744) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 1022421581366280248) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023639) (lf 7969714097152671875092) (lf 2023639) (lf 2023639))) (node (node (lf 5973155865) (lf 1116994971095728186) (lf 140751447851088) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 9150611980239078457396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384921) (lf 5903624713299868942348) (lf 14564384921) (lf 14564384921)) (node (lf 3260681) (lf 720658410730946582) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 13825064988) (lf 1368103) (lf 1368103)) (node (lf 12819341497) (lf 1022405085738827788) (lf 12819341497) (lf 12819341497)) (node (lf 66527500755017) (lf 8191183108030599725068) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522875) (lf 891797395594592282) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 747685506053357600) (lf 286731)) (node (lf 3825541157) (lf 1026919677798285340) (lf 3825541157) (lf 3825541157)) (node (lf 1153025970829459632) (lf 1022408384407977998) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1941731) (lf 1153040261258608652) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 3408255) (lf 1153035864822644772) (lf 1006739467)) (node (lf 34637904994343) (lf 126455917625396) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 1022425977802244128) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 1153024868229808142) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 16644104312) (lf 7674728343549600366652) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449541) (lf 140750105632828) (lf 16443449541) (lf 16443449541)) (node (lf 1153058410315055288) (lf 8191147083631627206676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537319477275) (lf 113258624155726) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178115550791936065562) (lf 1026933971449659468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690018337) (lf 1153003977374351372) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 846759200297549846) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1153022670414479392) (lf 1335443)) (node (lf 3959775267) (lf 1117005965339246620) (lf 3959775267) (lf 3959775267)) (node (lf 11953940559313576148996) (lf 1022405086275698708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693645) (lf 6789077437138304417806) (lf 7315693645) (lf 7315693645))) (node (node (lf 15944059559947) (lf 117656804573212) (lf 1153040263003439142) (lf 15944059559947)) (node (lf 105015105872015) (lf 14362001484) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 1022435873675477028) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389599349) (lf 140747018665998) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 1026915281966759980) (lf 891817186803892286) (lf 1220629)) (node (lf 9002857884217955877012) (lf 810743598760230958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1022439174492110918) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544365527102) (lf 7231979442191768993812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10625756950164750401552) (lf 131950321729632) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 33539064438813) (lf 1144027563506270286) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 7674566195271317061658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3211625) (lf 7969876233336327274528) (lf 581639)) (node (lf 33538124849165) (lf 139646433460252) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023060679) (lf 140752723279892) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735119) (lf 7305631307199385174030) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961448974183116652550) (lf 12080021509) (lf 1153025970023153712) (lf 9961448974183116652550)) (node (lf 11216124826914795094032) (lf 14362083414) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781650092566125297862) (lf 1022420481317765168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 7674539170375017906196) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429642899) (lf 927840488210939956) (lf 8191291226307494019142) (lf 14429642899)) (node (lf 16577454231) (lf 9371783757939645825076) (lf 16577454231) (lf 16577454231)) (node (lf 53332287348809) (lf 5534662810227242549260) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018097) (lf 140747421319188) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274378863047984037892) (lf 126452763689062) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 174830805049402) (lf 1117018060235931748) (lf 174830805049402) (lf 174830805049402)) (node (lf 135805189808295) (lf 1153012773467504652) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 7674674281662374150170) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3375481) (lf 6936768495413189017636) (lf 1187975)) (node (lf 130304812916909) (lf 11677564974) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286981) (lf 1022418280818081818) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992464) (lf 6789194530728616263694) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 1089632) (lf 7674692312553558081592) (lf 5435957263)) (node (lf 3959857203) (lf 15301836900) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 1022431476971077688) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306077753) (lf 6125057704176870785044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563877015) (lf 125353251864652) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 1080962874937835572) (lf 12416622761) (lf 12416622761)) (node (lf 1827019) (lf 6789068428839538032652) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 7010501420816051503126) (lf 3244301) (lf 3244301))) (node (node (lf 10847144904496058220550) (lf 15435874332) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819308705) (lf 1022418279878557708) (lf 12819308705) (lf 12819308705)) (node (lf 62129454227497) (lf 7969840193544191967244) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309887) (lf 1153040262198132762) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3457359) (lf 7674638256163890004000) (lf 548899)) (node (lf 7046897705) (lf 98964368424988) (lf 7046897705) (lf 7046897705)) (node (lf 1153024871049330848) (lf 1022420479036063758) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1958091) (lf 6051198666989325418510) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3539327) (lf 6789194543922755797030) (lf 1812062219)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 124805308022816) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 7305793436785970806798) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 1106044) (lf 1153029269363392572) (lf 1812111379)) (node (lf 103915996995749) (lf 9371783753541599313964) (lf 103915996995749) (lf 103915996995749)) (node (lf 2007189) (lf 1022431477373730878) (lf 2007189) (lf 2007189)) (node (lf 1007675) (lf 7674674278363839266836) (lf 1007675) (lf 1007675))) (node (node (lf 18143888187405) (lf 117656804655190) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648923) (lf 125351037239372) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738332016672) (lf 6789095450437302304780) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326231) (lf 7969885235038023893014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3408225) (lf 7674692299359418548256) (lf 1089541)) (node (lf 11611234443) (lf 131948912312348) (lf 11611234443) (lf 11611234443)) (node (lf 1026930679425286276) (lf 1022418280415428628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315497005) (lf 7674521152677973508110) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 126452763508764) (lf 7305739412282139934768) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 16107044940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 1022413883576811558) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566517) (lf 6936651393026784149524) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 1116987274514333740) (lf 1153035866567475262) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 927837187193028654) (lf 12416606359) (lf 12416606359)) (node (lf 119311441649815) (lf 999913473130086480) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887647) (lf 7305793440084505690132) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 87650737709102135901454371) (lf 1035953267681312868) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810925) (lf 8486529212276024311894) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 720652913172807692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 6936714446720102334490) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3359083) (lf 8191246169420499304480) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 11543347244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023109831) (lf 1022413882503069718) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114734831) (lf 720654012684435470) (lf 17114734831) (lf 17114734831))) (node (node (lf 96216999387275) (lf 12482723845) (lf 1153029268558086192) (lf 96216999387275)) (node (lf 11879702697) (lf 136353804124246) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 1022435874480783408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130791) (lf 6051252713483388846100) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 1026919677798285319) (lf 972886378143219782) (lf 2214797335)) (node (lf 1107989974287270038) (lf 927840485727911988) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769417) (lf 6493893502061884063756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 6125039690877872898070) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 139646433460229) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1117019159747559526) (lf 17114325179) (lf 17114325179)) (node (lf 1108012517094375590) (lf 7674638245168773726220) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424565) (lf 7231970438291049119770) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187973) (lf 3473785) (lf 1153018272636338212) (lf 1187973)) (node (lf 130303739076749) (lf 125356003328046) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047159881) (lf 1022425977399590938) (lf 7047159881) (lf 7047159881)) (node (lf 141303419363505) (lf 7969786151448175050766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 15301910628) (lf 7674728341350577111096) (lf 3288604689)) (node (lf 12148170899) (lf 15436054630) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 140752723574840) (lf 132505178595529) (lf 132505178595529)) (node (lf 13872496543863466033208) (lf 7674584206371291693076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 8926494796) (lf 12416458905) (lf 12416458905)) (node (lf 1515673) (lf 1080966172667117626) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 7674512144379207122956) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 15503532199) (lf 17046683676) (lf 15503532199) (lf 15503532199)) (node (lf 17248542881) (lf 1022424876948422668) (lf 17248542881) (lf 17248542881)) (node (lf 66528037642281) (lf 8191210129628363997196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 6493992592248802672672) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 738678306798600224) (lf 286725)) (node (lf 8486285992611741450374) (lf 1116987273641295900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248526513) (lf 124803965845516) (lf 17248526513) (lf 17248526513)) (node (lf 893003) (lf 8191237151226128269324) (lf 893003) (lf 893003))) (node (node (lf 1384593) (lf 3416479) (lf 8191201135623248773156) (lf 1384593)) (node (lf 8707709976289488486540) (lf 139649654702126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270277) (lf 1022407286104293408) (lf 14564270277) (lf 14564270277)) (node (lf 141303419117745) (lf 7305739393590442262542) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456911) (lf 16107044869) (lf 972878681561825336) (lf 11879456911)) (node (lf 12550824083) (lf 16644014200) (lf 12550824083) (lf 12550824083)) (node (lf 131955422773392) (lf 1022431477239513148) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303956283609) (lf 7674593213570546450452) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 32437539397651) (lf 1026933973664432206) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622809) (lf 1080966172667281466) (lf 16711622809) (lf 16711622809)) (node (lf 1576312652513853518) (lf 5682272791614206427148) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3178773) (lf 7674638250666331865110) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3342675) (lf 6936804522011184791584) (lf 1138823)) (node (lf 12416524453) (lf 113254932774940) (lf 12416524453) (lf 12416524453)) (node (lf 13356277955) (lf 1022435872199081998) (lf 13356277955) (lf 13356277955)) (node (lf 1071986468854513834) (lf 7305577264003856629774) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10403045515) (lf 1105948) (lf 7969822193439333613606) (lf 10403045515)) (node (lf 105015240155303) (lf 125356808634426) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531337228) (lf 846766896543399972) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007267) (lf 1153030365788028942) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 783720902088310828) (lf 936852083566051388) (lf 10134659219)) (node (lf 101716973625493) (lf 94566322274348) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 1022431477776384068) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050675347516) (lf 7010609506107596963860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020865789331144716) (lf 1117010364258517078) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855787295844155546) (lf 963883576398102606) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 843875) (lf 693631315408535564) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 1153040261929697302) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3391845) (lf 7305766425083811184672) (lf 1155205)) (node (lf 12550758539) (lf 1144039658134208540) (lf 12550758539) (lf 12550758539)) (node (lf 56630151012419) (lf 1022425976996937748) (lf 56630151012419) (lf 56630151012419)) (node (lf 1957999) (lf 7010456380421731205134) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 9060712476) (lf 7231970450385677025328) (lf 774698310208405636)) (node (lf 26941189365777) (lf 13825212494) (lf 26941189365777) (lf 26941189365777)) (node (lf 131406606508239) (lf 936839988602601510) (lf 131406606508239) (lf 131406606508239)) (node (lf 2007269) (lf 6125012668180596998164) (lf 2007269) (lf 2007269))) (node (node (lf 810731505810817156) (lf 95666437718062) (lf 891820485338775620) (lf 810731505810817156)) (node (lf 16577405095) (lf 1144009971320225838) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 140752723771472) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708850118878) (lf 8191246162823429537812) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12013887651) (lf 1117018059967332359) (lf 12013887651) (lf 12013887651)) (node (lf 12685107373) (lf 131949717749856) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 7969732107153134878732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 6789194537325686030362) (lf 3326247) (lf 3326247)))) (node (node (node (lf 204817) (lf 3408241) (lf 1153035864554209312) (lf 204817)) (node (lf 103915460059301) (lf 126455380754476) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466157489704943750) (lf 1022431474689376278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 738668411193950222) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 13825515598) (lf 936845486496284720) (lf 7600842263877932630150)) (node (lf 11879686289) (lf 16107044960) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 140749300523056) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089207) (lf 7010483405318030360596) (lf 2089207) (lf 2089207))) (node (node (lf 5972893717) (lf 102263507484730) (lf 972891875701358672) (lf 5972893717)) (node (lf 66524279119913) (lf 98964368785460) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987383320) (lf 7674485122781442850828) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 12080021532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 1022398488668962828) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642343) (lf 7231952416195958210572) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 7969849208440028119066) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286727) (lf 3293511) (lf 6936723457217891975200) (lf 286727)) (node (lf 3825541159) (lf 95665833492508) (lf 3825541159) (lf 3825541159)) (node (lf 17248493729) (lf 1022401787338113038) (lf 17248493729) (lf 17248493729)) (node (lf 614443) (lf 8191291194421656813580) (lf 614443) (lf 614443))) (node (node (lf 1646761) (lf 3539325) (lf 7674728330355460833316) (lf 1646761)) (node (lf 26941189349415) (lf 117659824472116) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 846764697520144416) (lf 5302231115) (lf 5302231115)) (node (lf 9445818464107209818288) (lf 1153022669206519822) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940557) (lf 16643981317) (lf 7674701321951836094524) (lf 14026940557)) (node (lf 31339638464533) (lf 6862999537914772619308) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777861) (lf 1022439173821022268) (lf 1777861) (lf 1777861)) (node (lf 1153058410315284664) (lf 7231916391796985692180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102264984453258) (lf 1080977169327194190) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665770) (lf 1080966173472718906) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699579599) (lf 6936651388628737638412) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293461) (lf 828744801788035094) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3227993) (lf 7969822190140798730272) (lf 1204363)) (node (lf 3154485291) (lf 1026933971449659420) (lf 3154485291) (lf 3154485291)) (node (lf 55530505183301) (lf 1022399588717477908) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584194637) (lf 6051207674188580175886) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 98965106622492) (lf 1153025969352065062) (lf 13624369291)) (node (lf 105015105904807) (lf 12483264570) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523106831) (lf 1022425978070679588) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 8191327224318187470862) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 927836090164428844) (lf 999902478349353020) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 9150620983040286703660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 140752723673156) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902529118) (lf 8191201126827155750932) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297054836503805968) (lf 125353386082400) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 33539064504365) (lf 9150548944137946316878) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 6789122472035066576908) (lf 1892579) (lf 1892579)) (node (lf 3391779) (lf 6789122479731647971354) (lf 3391779) (lf 3391779)))) (node (node (node (lf 122887) (lf 3424615) (lf 1153025968949411872) (lf 122887)) (node (lf 33538393350181) (lf 1117024657037197340) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821732469624815622) (lf 1022439171136667668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 6789122473134578204686) (lf 7584210991) (lf 7584210991))) (node (node (lf 94567664820356) (lf 11678031918) (lf 8191201142220318539824) (lf 94567664820356)) (node (lf 62125695672337) (lf 136353267253326) (lf 62125695672337) (lf 62125695672337)) (node (lf 131406606491847) (lf 140752723427366) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523817079) (lf 7010456383720266088468) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047977019793414) (lf 1026916381478387758) (lf 972885278631592004) (lf 1252047977019793414)) (node (lf 12013854871) (lf 837768493180338228) (lf 12013854871) (lf 12013854871)) (node (lf 1108004270018969750) (lf 124809468772446) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304358969585) (lf 1153035863748902932) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 29140078370853) (lf 1080990363332509798) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 1035953266943115364) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 7010510422517748121612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 1153018271965249562) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598041) (lf 3424627) (lf 140748226625568) (lf 598041)) (node (lf 97318390243469) (lf 139649520484396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286983) (lf 140752723296278) (lf 5973286983) (lf 5973286983)) (node (lf 9372026984762097385646) (lf 8191102044336818536462) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1140973581) (lf 14362001415) (lf 1153043562209460272) (lf 1140973581)) (node (lf 16174686353) (lf 126459138850916) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 1022424879901212728) (lf 53331750395921) (lf 53331750395921)) (node (lf 2039929) (lf 8191075026037589147668) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1144016568860000314) (lf 1153043564893814872) (lf 10268893333)) (node (lf 1405189058262794264) (lf 8855473082258443518004) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711885001) (lf 6051198665889813790732) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 1153009475603660822) (lf 3293449) (lf 3293449))) (node (node (lf 56628003266595) (lf 14362001436) (lf 56628003266595) (lf 56628003266595)) (node (lf 12819341489) (lf 1022407284762116108) (lf 12819341489) (lf 12819341489)) (node (lf 66527500754985) (lf 1153022669072302092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309885) (lf 7969930273233320935450) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 1153012774809681952) (lf 548875)) (node (lf 7046766629) (lf 1035926877187244060) (lf 7046766629) (lf 7046766629)) (node (lf 1153025970829459616) (lf 1022413881966198798) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1941707) (lf 1153043559793541132) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3441023) (lf 1153040262869221412) (lf 1812045835)) (node (lf 26941189316623) (lf 131953475846196) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663171) (lf 1022431475360464928) (lf 1663171) (lf 1663171)) (node (lf 1007733) (lf 7969849201842958352398) (lf 1007733) (lf 1007733))) (node (node (lf 7674638256168252850316) (lf 1015813) (lf 7969876248729490063420) (lf 7674638256168252850316)) (node (lf 93091568025196665124454420) (lf 837764095133827116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443449493) (lf 140752723607612) (lf 16443449493) (lf 16443449493)) (node (lf 1153058410180837560) (lf 792714905257377812) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 15944730714125) (lf 113258758373454) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124557991190806554) (lf 1117005965339246668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689952801) (lf 5903651734897633214476) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 1153024868766679062) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3277151) (lf 7010609512704666730528) (lf 1597587)) (node (lf 11745468587) (lf 1035945568885194780) (lf 11745468587) (lf 11745468587)) (node (lf 11953940561512800755716) (lf 1022407285298987028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693613) (lf 6936651389728249266190) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957888523) (lf 9060483100) (lf 140748629278758) (lf 24740957888523)) (node (lf 7010555477762724118670) (lf 786508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 1022439172210409508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131109) (lf 5903633724897170210836) (lf 8121131109) (lf 8121131109))) (node (node (lf 29139004497941) (lf 1035922481221517356) (lf 7969930293024530235454) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 837765196524503086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 124807858159686) (lf 135804653084887) (lf 135804653084887)) (node (lf 115457101795695841518534718) (lf 7674701299961603538964) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805772432) (lf 8926494816) (lf 10805772432) (lf 10805772432)) (node (lf 68723570860077) (lf 8855464089352839921742) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 7674566187574735667212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 7969714100451206758426) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3260777) (lf 8191237162221244547104) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 95669054717996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118211393151171) (lf 1022401787874983958) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735087) (lf 7674566188674247294990) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593089371192508422) (lf 12080685108) (lf 7305793455477668479024) (lf 9961593089371192508422)) (node (lf 11216124826914660876304) (lf 125358687682646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191291231262545068174) (lf 1022424879364341808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800663) (lf 7969687075554907602964) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 963869285229969460) (lf 936857581124190278) (lf 963853893275631750)) (node (lf 16577257623) (lf 927840484519936052) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 5903597691702104670220) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304291852528) (lf 5903651740395191353366) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 88255274414891845003001860) (lf 131950321827952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 174830805049390) (lf 9372063007504822370404) (lf 174830805049390) (lf 174830805049390)) (node (lf 1108016365720846534) (lf 6789194529629104635916) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244337) (lf 7969822186842263846938) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3408249) (lf 7674638258362913259556) (lf 1253511)) (node (lf 130304007577741) (lf 113261375242286) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 846761398985261082) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992432) (lf 6936768483318561112078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 786439) (lf 846777891995222072) (lf 2214731789)) (node (lf 1482931) (lf 139653278580836) (lf 1482931) (lf 1482931)) (node (lf 101553310987325458780586000) (lf 1022435875017654328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 66527500640313) (lf 6493992585651732906004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780629) (lf 126452763508812) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1144013269855338548) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 6936642381429482881036) (lf 1826971) (lf 1826971)) (node (lf 3260685) (lf 7674584207470803320854) (lf 3260685) (lf 3260685))) (node (node (lf 10847144907794660253702) (lf 16107044892) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17248542905) (lf 846753702403866636) (lf 17248542905) (lf 17248542905)) (node (lf 66527500738633) (lf 8191201122429109239820) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 1153043560733065242) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7969786161343779700768) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1144013269854748700) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 1022424877082640398) (lf 4765294659) (lf 4765294659)) (node (lf 1958059) (lf 6124985643284297842702) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 95666437472263) (lf 6936768496512700645414) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 12482871354) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124497688531386436) (lf 140752723378208) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 882783599270068238) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 17046683653) (lf 7674737350748855124028) (lf 1812127763)) (node (lf 103915996995733) (lf 927836086473424940) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443285653) (lf 1022435875420307518) (lf 16443285653) (lf 16443285653)) (node (lf 1711436586065756268) (lf 7969822183543728963604) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537319477269) (lf 1026938371845161046) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399583387) (lf 131948912312396) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457315872) (lf 6936669403027247153164) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3473761) (lf 7969840204539308245024) (lf 106501)) (node (lf 11745452195) (lf 8322285596) (lf 11745452195) (lf 11745452195)) (node (lf 1630279) (lf 846758100450377748) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 8191029986742780477454) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 126452897726492) (lf 7674674293757002055728) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 16643981388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300559) (lf 1022418281623388198) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 7674521155976508391444) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836931263069331460) (lf 94566926483500) (lf 8191327250706466537534) (lf 10182836931263069331460)) (node (lf 12819308711) (lf 8486430111093989425198) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415255) (lf 1022439175163199568) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358756543) (lf 7674728321559367811092) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 1080989263820882020) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810909) (lf 1035953265466703968) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260036) (lf 1153009474932572172) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211559) (lf 6789149501329412243482) (lf 3211559) (lf 3211559)))) (node (node (node (lf 57349) (lf 3391851) (lf 891800694129475616) (lf 57349)) (node (lf 90673421238059478307602444) (lf 113261241024556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7896134315035445444742) (lf 1022418280549646358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 1153009475066789902) (lf 16175194319) (lf 16175194319))) (node (node (lf 113811198713999) (lf 12483338298) (lf 7674737344151785357360) (lf 113811198713999)) (node (lf 11879702673) (lf 14362312790) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 1022439173015715888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 6125039689778361270292) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410071) (lf 1035926879268028468) (lf 1153040265150922822) (lf 3825410071)) (node (lf 1107986675349635222) (lf 8855364995867386429492) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769369) (lf 6936615359831718608908) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 6493974572352735019030) (lf 3326211) (lf 3326211))) (node (node (lf 125905692598437) (lf 139646903238780) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564847) (lf 9372063008604333998182) (lf 1564847) (lf 1564847)) (node (lf 9076870067985174806694) (lf 8191147079233580695564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 7674692296060883664922) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253509) (lf 3187075) (lf 6936804524210208047140) (lf 1253509)) (node (lf 130304812884109) (lf 126455514972206) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490512069) (lf 1022431474957811738) (lf 13490512069) (lf 13490512069)) (node (lf 132507191877809) (lf 8191147080333092323342) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 15435874309) (lf 7674737348549831868472) (lf 5436088337)) (node (lf 1532083) (lf 139653412798566) (lf 1532083) (lf 1532083)) (node (lf 132505178595473) (lf 882808887701962812) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872496543862660726840) (lf 8191093040436098662420) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563942553) (lf 139646903238732) (lf 14563942553) (lf 14563942553)) (node (lf 2039993) (lf 927843784262795322) (lf 2039993) (lf 2039993)) (node (lf 53332690001999) (lf 7969660049559096819724) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 7674593214670058078230) (lf 3244303) (lf 3244303))) (node (node (lf 11745419427) (lf 810742494416699420) (lf 11745419427) (lf 11745419427)) (node (lf 12685090993) (lf 1022425976460066828) (lf 12685090993) (lf 12685090993)) (node (lf 108807456308923179341512744) (lf 1153025967607234572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 6789140497428692369440) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 1153011675298037792) (lf 548869)) (node (lf 1384489) (lf 94566321848348) (lf 1384489) (lf 1384489)) (node (lf 17248526497) (lf 140752723214348) (lf 17248526497) (lf 17248526497)) (node (lf 892971) (lf 882782499758440460) (lf 892971) (lf 892971))) (node (node (lf 1646737) (lf 3441021) (lf 846766896878944292) (lf 1646737)) (node (lf 8707709974640019669132) (lf 102266661453876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 1022408385615937568) (lf 14564335817) (lf 14564335817)) (node (lf 1153054011731837136) (lf 7969822180245194080270) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14026940559) (lf 16107217008) (lf 1153040264211398712) (lf 14026940559)) (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (node (lf 1080978823360086160) (lf 972880880249536572) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905641107641) (lf 1153012774004375572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1270030489893355530) (lf 1035941172919189582) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1531963) (lf 102262903668794) (lf 1531963) (lf 1531963)) (node (lf 14967038159) (lf 5903633720499123699724) (lf 14967038159) (lf 14967038159)) (node (lf 3195157) (lf 1153018271696814102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3424599) (lf 7010591498306157215776) (lf 1204359)) (node (lf 12416589993) (lf 6443073564) (lf 12416589993) (lf 12416589993)) (node (lf 13624729795) (lf 1022439170734014478) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 8191020979543525720078) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 95666437472284) (lf 828753597881057318) (lf 11476787339)) (node (lf 97318524477583) (lf 126456320278586) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1022420480512458788) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7969930266636251168782) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 810742499852582956) (lf 1153035866433257532) (lf 10403094675)) (node (lf 134702591025317) (lf 8855464070661142249516) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 1022435875822960708) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089087) (lf 7231970434992514236436) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 1318945) (lf 1318945)) (node (lf 846779546229620890) (lf 8412679181188222074958) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 811075) (lf 1153006176397639692) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 140747555536918) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1220741) (lf 3424613) (lf 7674701306558673305632) (lf 1220741)) (node (lf 6862972516324592599178) (lf 1080990361923141660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630687948871) (lf 936830092997951508) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211047) (lf 1153006176531857422) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174300680324) (lf 11543814188) (lf 7305757426680649449520) (lf 79174300680324)) (node (lf 62125695688749) (lf 125358150811726) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945487) (lf 1022431475763118118) (lf 122609573945487) (lf 122609573945487)) (node (lf 16443547829) (lf 6493947549655459119124) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 927837189676056622) (lf 7969930296323065118788) (lf 1237015)) (node (lf 16577405079) (lf 1080959576402952238) (lf 16577405079) (lf 16577405079)) (node (lf 1108007568621101254) (lf 1022439175700070488) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153061708850118846) (lf 7969930269934786052116) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8338730055520019054755) (lf 125353252061284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 1144046255204073568) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 8191093036038052151308) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 6936768489915630878746) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3457393) (lf 972865487422292000) (lf 335889)) (node (lf 95119232770189) (lf 131952938975276) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 1022435872735952918) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 1153011674090078222) (lf 17114718415) (lf 17114718415))) (node (node (lf 927837190414786694) (lf 13825531982) (lf 1153035865627951152) (lf 927837190414786694)) (node (lf 16174686381) (lf 16643981408) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434513) (lf 846777891659677752) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 7231844334202947633172) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 927843786745823290) (lf 1153040265822011472) (lf 3825475609)) (node (lf 66524279119897) (lf 8486529193584326639668) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564384969) (lf 1152999579327774732) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 7674566193072293806102) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 12482723868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866543) (lf 1022399588180606988) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243913) (lf 7674674273965792755724) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 1153025968546758682) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 7674593220167616217120) (lf 548871)) (node (lf 7046766631) (lf 98961147199516) (lf 7046766631) (lf 7046766631)) (node (lf 17248428193) (lf 1022405085873045518) (lf 17248428193) (lf 17248428193)) (node (lf 109412288176133264657432618) (lf 936825695286984716) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7674737337554715590692) (lf 7379454317793767374980)) (node (lf 34637904994347) (lf 12080382004) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893198019) (lf 1022420480244023328) (lf 13893198019) (lf 13893198019)) (node (lf 1153054011731607728) (lf 7674692289463813898254) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11879587985) (lf 16644087928) (lf 8191210156016643063868) (lf 11879587985)) (node (lf 33538661720085) (lf 8855247897879028072492) (lf 33538661720085) (lf 33538661720085)) (node (lf 2007257) (lf 103361073143868) (lf 2007257) (lf 2007257)) (node (lf 9445854497302812229816) (lf 7674638249566820237332) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143888236565) (lf 1117005966212005966) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665754) (lf 1144016568390221882) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652943757518) (lf 7010438364923710062604) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326229) (lf 1153022669743390742) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3277145) (lf 8191183119025716002848) (lf 1335435)) (node (lf 3959791659) (lf 1035941170838618140) (lf 3959791659) (lf 3959791659)) (node (lf 11953832472922519257092) (lf 1022401787740766228) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584194605) (lf 6124994650483552600078) (lf 7584194605) (lf 7584194605))) (node (node (lf 7453250302387237781643) (lf 9060319260) (lf 936839988938145830) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 139650460008506) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784527) (lf 936838889090973732) (lf 52232238784527) (lf 52232238784527)) (node (lf 135256306630834) (lf 1153040261392826382) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 12013756563) (lf 963864887183458348) (lf 1153043563014766652) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1144008871808827436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 1022431477910601798) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 846758100785922068) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 126452763508832) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 33539064504349) (lf 963883578277150798) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 6936696424625011425292) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 6936696432321592819738) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3457383) (lf 7305793446681575456800) (lf 188423)) (node (lf 26941055082509) (lf 131949717749788) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768226848774) (lf 124804502716436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735143) (lf 6936696425724523053070) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 11677319175) (lf 846773493948710960) (lf 1171471)) (node (lf 11215841098488869093392) (lf 13825441870) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609439662223) (lf 1022418282294476848) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147495) (lf 7231817312605183361044) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 1144009971790233646) (lf 1153040265016705092) (lf 118207768879251)) (node (lf 12819161239) (lf 8855274923874838855732) (lf 12819161239) (lf 12819161239)) (node (lf 1108007568553853078) (lf 140752723886174) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249067257) (lf 1153040261795479572) (lf 17249067257) (lf 17249067257))) (node (node (lf 55528894341157) (lf 1080990363466727526) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 9371981942711529554020) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 7231871351402665394188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 6936804518712649908250) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3473779) (lf 747687705076613156) (lf 598057)) (node (lf 130304007577765) (lf 98967723868206) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 1022405086678351898) (lf 7047028807) (lf 7047028807)) (node (lf 1974385) (lf 747675610448707598) (lf 1974385) (lf 1974385))) (node (node (lf 2214731791) (lf 14362402902) (lf 140749300367408) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 131956697071716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843418129) (lf 1022425979412856888) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528440295481) (lf 720657311219318804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805780631) (lf 113258623778892) (lf 140751984722008) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 9150620987438333214772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711884953) (lf 6124985642184786214924) (lf 16711884953) (lf 16711884953)) (node (lf 3326217) (lf 6125057705276382412822) (lf 3326217) (lf 3326217))) (node (node (lf 10846892702916925472774) (lf 786460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12819341473) (lf 1022408384273760268) (lf 12819341473) (lf 12819341473)) (node (lf 66528037642341) (lf 7010609501709550452748) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162431) (lf 936833391868379162) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3408207) (lf 6789194540624220913696) (lf 286739)) (node (lf 3825606697) (lf 1080962874132037660) (lf 3825606697) (lf 3825606697)) (node (lf 1153025970829394080) (lf 1022418280012775438) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 1941675) (lf 140746884448268) (lf 1941675) (lf 1941675))) (node (node (lf 2885787659) (lf 3473791) (lf 1153043561404153892) (lf 2885787659)) (node (lf 34637904994319) (lf 136351522422836) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663115) (lf 1022435873407041568) (lf 1663115) (lf 1663115)) (node (lf 958563) (lf 855762001505796110) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1089660) (lf 8191237177614407335996) (lf 1204243)) (node (lf 101716973740197) (lf 8855274919476792344620) (lf 101716973740197) (lf 101716973740197)) (node (lf 2007237) (lf 1022424880303865918) (lf 2007237) (lf 2007237)) (node (lf 1024123) (lf 1153018271562596372) (lf 1024123) (lf 1024123))) (node (node (lf 33537051025429) (lf 1144027563976278094) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559979) (lf 1144027563506122828) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287299617) (lf 6125012663782550487052) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3318163) (lf 7231970441589584003104) (lf 1597603)) (node (lf 11611234467) (lf 125351037239324) (lf 11611234467) (lf 11611234467)) (node (lf 15369543875) (lf 1022408384810631188) (lf 15369543875) (lf 15369543875)) (node (lf 8389501005) (lf 7231799294908138962958) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143932939) (lf 125351036682247) (lf 6936804530807277813808) (lf 42333143932939)) (node (lf 8781505959783715651750) (lf 15301640268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364581849158054887438) (lf 124805576458276) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8121131061) (lf 6493929535256949604372) (lf 8121131061) (lf 8121131061))) (node (node (lf 83417800140907063963435012) (lf 1080958477495304236) (lf 8191291221909447508030) (lf 83417800140907063963435012)) (node (lf 12819308723) (lf 927837185985052718) (lf 12819308723) (lf 12819308723)) (node (lf 122610110881943) (lf 140752723689542) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358953199) (lf 8191210134026410508308) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2617548835) (lf 139646903238752) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 8855473096552094679118) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280644) (lf 7969714092754625363980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 720660609754202138) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3309929) (lf 882793494874718240) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 98967589650476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127007486173379) (lf 1022405086409916438) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449731119) (lf 7969714093854136991758) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 12080021511) (lf 7674728336952530599984) (lf 81605370723237347941498886)) (node (lf 11879702701) (lf 126458199326806) (lf 11879702701) (lf 11879702701)) (node (lf 8781587041621250719886) (lf 936845486160740400) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986798679) (lf 693635713455046676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 98964972765236) (lf 1153035867104346182) (lf 1253401)) (node (lf 855785096216887446) (lf 98962489573428) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348761) (lf 6051171644292049518604) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 6936669408524805292054) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499043) (lf 1144046255673950320) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564859) (lf 1144039658134405220) (lf 1564859) (lf 1564859)) (node (lf 1108016365720846502) (lf 6936768482219049484300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260721) (lf 1153022670011826202) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3424633) (lf 8191147092427720228900) (lf 1384583)) (node (lf 103915460010125) (lf 117659421818926) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973352521) (lf 1022420479841370138) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510795824) (lf 7305703364793423233038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 1106016) (lf 1153024871048380472) (lf 3288473613)) (node (lf 12550840499) (lf 131956831289446) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1022439173552586808) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466164312) (lf 6936714443421567451156) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 131950321729612) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 927843783054819386) (lf 16711622837) (lf 16711622837)) (node (lf 1663131) (lf 7010429357724455305228) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 6789149499130388987926) (lf 3293453) (lf 3293453))) (node (node (lf 11342766243) (lf 16643981340) (lf 11342766243) (lf 11342766243)) (node (lf 12819243169) (lf 1022420478901846028) (lf 12819243169) (lf 12819243169)) (node (lf 66527500738601) (lf 846753702739410956) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 140747823972378) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 8191147090228696973344) (lf 1138821)) (node (lf 11879653543) (lf 102261024309276) (lf 11879653543) (lf 11879653543)) (node (lf 5033730115) (lf 1022425976594284558) (lf 5033730115) (lf 5033730115)) (node (lf 1859787) (lf 6936642382528994508814) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 229381) (lf 8191147093527231856678) (lf 10403029131)) (node (lf 91277957880799342247591950) (lf 113262180548666) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12248998395249496195084) (lf 1022408385884373028) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974899) (lf 1153029266276384782) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 17046741118) (lf 1153030368875036732) (lf 3422740499)) (node (lf 99517816152213) (lf 1080958476085723180) (lf 99517816152213) (lf 99517816152213)) (node (lf 134154915709076) (lf 1022439173955239998) (lf 134154915709076) (lf 134154915709076)) (node (lf 14020088513050675347516) (lf 8191183112428646236180) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477261) (lf 1035945570965700694) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911211163) (lf 139646433230924) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 7010456379322219577356) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244315) (lf 891795196571336726) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3490145) (lf 8191201133424225517600) (lf 172037)) (node (lf 12550791339) (lf 1035953265466703900) (lf 12550791339) (lf 12550791339)) (node (lf 47834058006599) (lf 1022420479438716948) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177901) (lf 1153003977508569102) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000833945388945089052676) (lf 131948911755271) (lf 8191183127821809025072) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 1015884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945543) (lf 846767996055027750) (lf 122609573945543) (lf 122609573945543)) (node (lf 16712114405) (lf 1153003977911222292) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268876947) (lf 1144008872278605868) (lf 1153043563148984382) (lf 10268876947)) (node (lf 12819308695) (lf 8855401021365870575662) (lf 12819308695) (lf 12819308695)) (node (lf 135804653068487) (lf 999913474740699216) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310388959) (lf 8191237155624174780436) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11476967587) (lf 1080989263955099748) (lf 11476967587) (lf 11476967587)) (node (lf 68723570745373) (lf 1080989262411497568) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820260004) (lf 6936714439023520940044) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227943) (lf 6936723453919357091866) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3457387) (lf 7969930276531855818784) (lf 139271)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 846759199962005526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 6936714440123032567822) (lf 16175194287) (lf 16175194287))) (node (node (lf 113811198697611) (lf 12482723847) (lf 891809490222497840) (lf 113811198697611)) (node (lf 16174686383) (lf 139652339056726) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 124806381764656) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 6493974571253223391252) (lf 2040055) (lf 2040055))) (node (node (lf 5972893719) (lf 1116991672560844852) (lf 1153043563685855302) (lf 5972893719)) (node (lf 1107989974287171734) (lf 927840487606960180) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691792317210438467608) (lf 7010402336126691033100) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 6789122477532624715798) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 139646433460231) (lf 125906229502117) (lf 125906229502117)) (node (lf 2089151) (lf 1117024657305698416) (lf 2089151) (lf 2089151)) (node (lf 62129454243941) (lf 1153018271025725452) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227961) (lf 7969840201240773361690) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384581) (lf 3219847) (lf 7674674287159932289060) (lf 1384581)) (node (lf 6936768500368374268044) (lf 131953073193006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399367) (lf 1022435873004388378) (lf 14027399367) (lf 14027399367)) (node (lf 141303419347153) (lf 792711606722494478) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5436219409) (lf 15436128358) (lf 8191291218610912624696) (lf 5436219409)) (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (node (lf 131955422773448) (lf 1022424880169648188) (lf 131955422773448) (lf 131955422773448)) (node (lf 13872496542763149099064) (lf 6789149498030877360148) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 963883579015348302) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 8855364999165921312826) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 8191020978444014092300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 6789194535126662774806) (lf 3260687) (lf 3260687))) (node (node (lf 127005338427555) (lf 94564442800156) (lf 127005338427555) (lf 127005338427555)) (node (lf 12685090977) (lf 1022431474018287628) (lf 12685090977) (lf 12685090977)) (node (lf 108807751456828358694338600) (lf 7305793435686459179020) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 6936714450018637217824) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p36760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498c44152f5808a01241d592f3252a25441dd8928a5e70b9c14451f38e2e47ca978c16323d9223e448888f24514bbe35c86310e3f1c5c38f52ed8b5a4b9a975c2e704720a0a3e4c8690f914ba68448f31061a43da8c3c19518dd3ea67d58edf032a36aa390c7170e413b7611891869b533ea46d481951db94b9e36d92d09dff3ef477f818f20154b961308624853b07ac160829ca5c73bc46de81951f7149a632c8688a3e71c7c8f99268903721a440d4d9d8fca36bc0ca8fae8fcb063c0cd8d9c8ec71d8c3f2522b8e2e48ac38f52e1913648a296fc37d08314b76022804905b208d414152c78d864b1a96dc61d0d194b1e023804905ea4b1a96cc20919954ac69588070a5af0df41eb8358a5ab196c3a352d38c3a0a0a968c6590bad4b3e023804b0a3e15442cc52cb86fa1b7c386484d8b564b2a40cc84d10f22062966c2fd06b14b2e35f85bca59315a42a3484990d22122963c37d0661035602680d4a58b193c2e5482189f206c441088610f551da6438876900e14b0e27c881f903e01c2945c07125160742960c6b90c62168c198832f03920eac2dc871f257f211c43c8886a57b05c404742a5854a081295dc8290f2321f43c852b9835e4a6e94d8794a56f20ac3c3c87f0f0d4ad658992b387622c6a958c7710ecd20b64168871255f1ea40d952ad85a6034c955c7d9106e1e02954c11902954a9e169836d254b1f7c3ea52a388c21372950c05700b20d82436c87910da1a8294fc87110594a763d2877990fa1de294dc8710f514a661be870e8ee321fc3b8529780ae01641ae5295876a0ec449352938222023a948c1a708354a3e2b7870ea51b01c40e9928b8f621d9a944c5650ed701c43b5882e903f207c3b45287905a207e438881e8f6721c43d949cb9392272c0475285820e023a941c17f011d4a062b4854aa4ff0bb4175808ea4fb0b6493dc65f057514c60ae816b0a6149e61b08359025605c40aa48278dc219843a3481790f2209a307c64b09c6183c40b84b4a4ef05fc11392758226023a939c7f70fd549c616b82b6a4df0b5c15d484f90d2213a936c6e524d70f7c3a35269911e1f94397c7190e5e1a7c1c65267a35e2202932c81124c7221441d52618da6497e327872ca4bb0414071525b847e485a92cc4470b95495e31d80bb235949562a08360a3f70bf48fd479d90fa1e72929c7ab24a31dac038485d8f521f7e43887de902f21744428816a49f20c43f1c8370fc54936324872c90bf217c307524b8cb61d12924c63f248f124491752458cbe0ada921c6e30e8949061d48303060a488691085788ebf1d7c441523f89c619da3b1c76311021c7a91ec23f07b20e9291dc23f0c491cce38c8732a473021c04581b4a46f116c8bb51c98ca61cca41fc65d23911d863b0883ea46b0bf48fd9174a3d701c48f5836ea44f18e4913872ca4671bac2a7523187ca45d2917c65d0c4948b6249848f007148ae8ff92298e321b4c327872e8b9f16942e75227a3fe1c8a912c21d0b7d488e2d685b10409216e3b1885b0c1d1c9639288158c1e2204448885a8f97205442087caa443125c24a8038a43f08e48cac2fd232948762ef85cca43747f444a52198b5e16c401c521787ae0bf41d452158daa160c396481390d2204a909c62f09c6123405d84a2a42319d4907c883110a2192906d17910c5482e32492098e321cba903d04d1e72066c6fe5205847e0aea901c5ab0c824722900c2c70ced47fe8f9888ea3fb21e4426517ba2f6183a8fdc61d232947e61738280a3ef181c3068677052212e28fac62b0e3b1c5c38e472d8e321cb28f9c89111011f3e43487cea3e31b7c8f7c37d0e2147b61b6807123d71f843b5c8610ed547a6212845e866b012410e81bd03c90cae19586a70669031602282710189479e3c3887f0f4d479607a81aca3c704a435751e185ee0e828efc6eb02a9477617a835aa3b7011c17a8301028945de3749176898311fc2608502a3b314d435751d7a3ae405c10d9020a3af085c10c9030a0cf4754833847920bd475623d847720c5474e0238177011d17462d685d10c4947460de81e2a39f1b2419751cb8b5616bc21d505d843e08741405057a396415c2389062a09f413c82e846920ad413e2378475209d47360e18246a39711e423a9050a39308e43124ff9841608447fc5013a392404c1049004a393083c10a8ff88193011413d80c8a38f086410a8ffaa38b0164110808ea387049c0a251c1842e0da28dfc12702ee05128dec53f0d5d46ee23f84bf0a0d46e6836867120c946de0938325028946d602280c4a1a70fcc204840d21a51ec643f87b0900b21f440251b38db20e1633483e10e8d0e0e1c18385011d46c633584dca35f22443f241f785fe0de40fb83588a0b465c2cc44ff89fe021c28251ad89c246ae24684a2a3530bf41d491a78c4615e28d2c239078a0e928c4c63b231146062d186bd0c6a46028d1c5ab0b7946863ca88710ef9467e37586aea33b0e04197519b890a1c2a8ccc2fd0d5d465e8bc8838a32b0f5c1d051938b0e45f28c8c6bb0c720eec38f518f85fa0e828c6c7190e621ccc34986030e3d462e44987e7910a1f9a8c4c0bb04b5461e179838ca30b0bf48c1c23f074146060e785baa2ff13842cc517d892215e28bdc88510b945e6448888ea2ef16b433282030bb945d6372874aa2e715f424684470969) (ReplayFast.packedGroup 6 0x4de29cec6390e394e4e1ec9392a68f1aec9a3539b8db24e6636183810e1d4e5e30e9362a72b077c2df4b1f8c722c7a8fbc65723ed4e4e11f9362a7230ef49c7c6bb0e414e3623c80fd24a7494c0d6538b8ed21df29c4c6b326014676361919c971b188c1424b73a7122dcc1d78b8ca7130ef41db8b4ea70f021404481b4a70b021c21d5383a54a0b529c0c0830a114dfe17b832ea6fb0fe43a5537b84f218929bcc3e10e954dde3c38764a6eb077c9b9c6410b894dc63358624a6df08e41d0481f85ee1aba27bc4790436207c27b536d8c621ae438e536b814e03a29b4c0a123694d9e44587a303454d969af859ca6c70f0c8f053618dc219843a2518387b2460a9afc83b10721d7c8bc871d0c061cb29aec43d0ba94d6e2a886f6a6b347fc38f5357838207829aac10705754d4e212845ca6a34c0427092d7a5ae222a9a7c6610dc212042ea534d8cc21b842ea534b8256477a9a4c43d09a54d1e1de871ea68b10bc4018070a68721bc37b9341908221ca99fc0a501c14cf6360856d0e1d4cee3af8874a58b1234962533989be12d299bc6b50bc21be299ac7c30ecd4cce0bb8144871f0bcc1c75331814a03a2997d1e302894cb683690690dea40ca8dbc7670f860b4a8b8d1b722e14cae10d820d10cd4ca63ac877aa64f052c3c8875ca64b1b148d15323814a038a990c12b03194c7e36c8744a6230b7416d808ea60318dc38e486989c221a297dc10701cd490e3339242a5e704440da52eb8a6615c296bc7610b314b1638b8231076e1c92960c21723d94ab611181e8a5530b94170808ea4f31d9c3e182d4a4b3155437b439584620e52913c10501cd47de116883689ab186c26a515da16617248ae51b7a2121bd48b65173884a118276ec5e10ded224607892ac910b1c5c960460f891a183a43fc65723ed21f638b92268153015405448798b564c02249c025092521de18092fa90e34a8493c45bd8b5616f2437c6d724b121a6328917290cf169498847e5833a1f92430c71b1db9217e02792a890b3169496248578c7e4bca42ac63f25d50a9602c82a490970bf496b484782ee46da1c8c71b072116de2d185b6826f00fc09b45cb8b4a172a0e9c04103a5075602081d483a301040e84431808610c2217c043085d10ce0218432818300f406040bd807a02f205fc03d017d052e027814a829b013c0a64149809e052209dc03f0275034e02680d281af013406b40d9809a03620f8c05103e107ce02881f283df01440f7413d807e04f221ac043086907d602881f4827300fc09c444b80a6112a226c053089911260298448889f014c22747318e321cc22e6c5a50b9906ee44281ba902322144084845910a2112420c89110951ffe43087fe8f8321843e047b590c21ed23bac8610ee9202e43088548faf21843eb477f90c21dfa404c86110151d6e438875a8ffb21c43fe47bf90e21efa3cac8710f291e2643887888fef21c440447cd8fee1f323d1c8410f4520de434885e906721a4433482590f221da3edc8790fb51fd643c88468a171fd428548038fea200a411c7f510b1203e3fa88328ff71fd441147f38fea203a3f7c83710ad1fb641b87f28fb320dc3f647c3906e1f623ddc8370f851ede41b87b68eb321fc3ac47ad90fe1fea3abc87d0ead1dbe43e87ee8edb21f43dd46a190de1a82285c8250a1506ee3d681ba80e31dbc03847678eda01c23b2c76700e11d763b28070803b1d7400e475b8eb600723acc7590039487632385a52439472638c91c8871b1c6c1c643958e360e521c7c71b071d0e4e38d83928e471c5c39147358e321cd22dcc5a30b7116ee2d185baa61b015498650ad8c7e42b292ec05524b94b462d692d0a4fb08d493e51df80ae477a062c10b018948962d59224a3d3016c8f452158ca648528e8c21d23a146fe02391bea387011c8e140c9821a0322102c0590409118602d846088cb016c232445f80b6117a22ec05b08b9118e02d846283c701240f140cb808a032a063c045018d071e2d881c6885316bc2144145808e0512072c05501c903a602a80e88bbb16b42ee415580ae0552073c05501cd038602a80e081c7015407140cd808a03322dfc5ab0b7d170e2d585c28bb716b42ed45d98b5a17622ebc5ad0bad17562d685d483c301240f041e9809207a20f2c04903c9079e02481e68877012c21d51918e2e46422e0c5ab0b8117162d585c4a61f0154987504580924112426c63d10994b7631f92dca447016491151cb8096472a8d9c74f23653726128824d1b911d5e3ab801c8153038405380a90c494c7687790eb0dea430a98dc4610b5e1aba98cc6af02624c4a98bc6210d5d4c5682191270b2e44aa989c6210c3e02bc90c53118c9e1732987c107097a4c3605480e2a61708fc1f182baa613015402c82b8a5cf16b410192e6a60f2b3c2c18adca60b1afc38553038c6a073c12b53018b6218840f28282a51f123427084b8a3371b0494750ad85d24bda74cce99052a42b22dec6bf233616f297fcfcd0322377a951cf23031e3f5a38ac6dd0d8215a438744938062124c95147138e261a8c38a52fd8d821aba97dd2a1006604ac1028360a5f31b7c1bf870ca007400c776830d205d411603b802903c93d167a48e27095a3d12728d0451ca212b482352f78cba13f434652e18cba13ec34347eb8fd61fdc97047638e2e1d8a931c5a11107)) (q (ReplayFast.packedGroup 6 0x511c0298ea500a239c42a28eb30ba6547461586a70d8a0d0c19a8e8d1cce258475785130a2a3a7ca918e2a8a8b54740288e7100a63a9402b8c2b06aa0d341a18e8d12b614ec2a28eaf0d8a0cd473389611d65256e74680511ce2014c75291731d3e54ac36283351cce3acc4b085b51d5e256c28a9528aa57014c75291731d1a0144738931b011a120499e8eaf2a5654be19a95192a5b19048d1552b9d663a7c73385c31389258636286c1138a1bd474f89610a3a54a61868e2aaa4f04940a2551d8d9201447388c2b2a39271637a85b5138954963ff882eaa470c342da895aaa43124426c45458a8a1abaa8fc7a9036154761aa9446aa37477ca235519837a0782a8bc10b2369545617e86e906b5544e181824307412cde27584e5166d3eee7dd8dbf032a3bdaa5ec6b5297953fe36c94feaa2337d4842824f2199543e20a868508215436341867d0c49542e36094e8a96b52d44395509844a07a29e3c2f7278d541e2d586bf27e954163bf87a0aa074d643964691a4fe1a3e34886110d1d21be2d2886ea79b196c9e6550182de0552a7fc3db29e953f638e94fba6761bdaa7cc5cb0dee10f42a88546a51b085494654f78b121d2aa7ac74f0e8d53ce21e84df09a54d0e32585a50bca4d0aa78c66722e953be4208880a9db22244198672a9d70f6c9d0445b88b61b9c2a352af8ed24abaa74c6df2331539e24684b4a9cb17bc37b54e38d824fd2a70c7532595537e11c83c5232953761e4832ca9b708141ac54d985ea1bac1ad54d78ee602f2a6ac0f7059e02f43b887d2908b211437b54d38dee4d042e554d1a412182c1c654cf888e48542c18897103612d2a66c66724d5532e3729450a993192431684eb0ce5531e117838ca98b1ba435754c385020a1c17280c6a98318ac39154bf8bde16e442286f8a97b17bc2db4845908a21d2a5dc3b70e4552e62ef85b6a96f16ac97e54b5a2f21cb2a59c6bb07621c7a906d20d0e5952c635d871ca72b19049ca54afa41a19caa56c4ff0a12041c26e54ab829e152aa54c36b292204eaa53c0ef0359529618681d0a94704b435754a1813a0404063549f8fe61e0aa4ec16d028a1b248ef91db0d5d07fe0ff949b8cca0adaa4cd4890eb9512e0b9944aa92f046409d54958606090c1d35493826e0da4a48c7e30f19523e32085bea91b17240f8844f29171fcc3e254898eda07bc14580e0a90f00f407c875ca90b03d401e804f02321d943c39480a90700cc017818ca903066c09c547f8ee21eb40608435049216cc0f4547d8236063c09c547b80de01ac033882d905a157a26dc7f30f35135626a84daa8f319843a542d18ece1f0c16854778b2e45b2946c051008206dc94681f10eda1ebc3ae85f103a551d60448570a8e7044c2845471810615c2a37c149002e07baa36c6e50e9151ae0be8570a51b01042f385df251951a604680850a0d519e2ef8430a42318ac908546588de1da2a31c2f52835518637486650406175a1afc2130082013c0ae925086af0d7c3558356a8bf059408c945d8a56052aa2dc36b0bc20752a2cc5710d821b6c35745138a261abaa2bc159023204e4a2b80d48d43213c35054578f121df2a2ac12f0d5d514e08c8138a8a30bd4357544f838207923dbc1c10d5d1dde036806900de07443db878d0eee513609b80110179511603680690026005ca22544b8a760552a24c34706761abaa23c34d0d5d511605e93d70271510e08d8195027120d63bf8834a88312fc2a0845ca87f027c063543d8f6e1e32a1dc791029550e63b8877aa86f04dca1ad3e7029550ce1808038a863503c3be542f810614023cfc11d030e052c3ca879e83eb1eec0fa542d813a0404071472fa2f246bc397542b8d5a1aa41ae5429a412509e8c5838ca84b0284a11c10d018d508611181e4a423484438e541fa45a4f92a0ec22503c5506e36f8358a833056ca09811d0efa1e540a552c3a4a201c43cb87f302960064224512988ee165c07e92c2a24344a489085952079505e364851e8d3f1a7c1c6541581e203bc80d541381360352a08c0fd01e6392aa07c79502913be601f804300823be2711c03f0086388aa06c655046247caa05c4771a8150263b394078fde18028b9c47d22e550164128894a80706dc0e8540184da078a9ffcc4f061e32da9fec73327f7465c2cf53f9877e4fde31c8722a7eb0bf48cf43a584720e929f9c08703694fc68ff8722a7df1b7c97e53ed8aea4f6a9f5c10901994fa608180e6a7cf1e1c3c953e58cc618929f1c1c923114f8608080cc8e6b195439a43138fb60c4a5ccc4e117314f7e17e835aa7bb1acc39053db85fa0f5c1d153cb85fa0f949e593cca7b318743a353d78eea1e2a9e9d25127a54f563668730a7a720bc2b053d184060d829e7c6370e452dfe095815496f72dfc2708b7aa79b1b941f28746a79718741d453c9839210ac2e253c78d921aba9e2c6630dce116c2ea53c3839e1af42dc53c186e24efe17a91cea77b0ec443052998dbe4a629b7c3c526dd4eee3728384a7731b3c43653b785fe08129dac60707254ece1be8714a7630bd41bb832ca75f08d414253ad846a0aea58fc637163d4a66360929896bb18c431c8b2696b32d642708b5ca62f0bdc98b91e0a7570e6c35753a9a45a18929d3c71d23fe1cc29d2c6e70d5d4e8e36391a2a7431d3c36c8748a73f027401c53798cd2) (q (ReplayFast.packedGroup 6 0x58d2b36c0532b61585eb0b8dd6acd703f40c78161022e165cae856698a765166a2c8460accf05f4088960eaccb1d743c89663822e0522b30c5210295558eab1875cacbf558c3c2565d82b2045c019841d2cbe525c18381e50b6610ccb2e87f8acbf045c3c2965d8f225172b2dc4c701c559260a595e989b61132a2fd5e91bad0c5e18b9649216d1ffe20e945f0ffe10caa62c033040a0c04a6256598b2e164c86490cd08fe12fc22e4317862e41cc10a90ceac970654b184317862e0d14b2543178602081c0198cd3062e1abcb2bc6c503c95956868840d2031594e0f0952d03c9594638490d0ac9f0654b26d6451bad592e84e820f219d592610d90ceac8f009c01084832525591608480c6ac871c1ca515641826e58fe8f381acac7b04248da563b81c639d2b1cc6a3068e0cbab1bc49b2c6b031c6eb563381f2126c05f56298dea58a2b18c095017d58be371858d2bd558a6b1490b6ac5b11ac22452b982b64ae40a5562b8a1a4312b14c40d21a1589e0ae821b02920db4b12c7e30f312dae0ac95d316d5588e049962181da0352b0fc63d0d115876a518154ac3706b442e836c86a70d2c1a986aeac33120422e41b38f4e06cab0bd4a11ce958560928154866f0d0419b86aeac271454a245611a342504a491c923123e023aa32c05328c9583e0108027011d0c9e00f8025011d0c5e19383170d5d51363b8944ca923524409e560d809e494ab05d4a32bc5582636e86db08c1581e029841d2689581618b81e4ac07198c2eb560186464ccaa3ec16128f957fe19191beabfb02840518624abf714dcaf755f9807e06cc3d387a90f0e1da40058138abef12bc06a55f58536034aa8cc21d2a3157ce25680d4ab6300fcad855f1883a172422540c18126126c06055ef82e62dfa264c0450212023a25ec4bd09921892af6c4870a111e863d08775017d57ae333874aa487163492142a385460aac31255e9810e031aaf3c11b061a04daaf2c24f01810976106836884ab0954303825cabc705cc29b8154abc31d9caefc7e306d157763dd81f2a61b132c98655db84260da2aecc4cf08b9575e2679322abab15a4360851eaba74f9c09c4007901249440038448aa6303eca9855d1835e479c09c55cf88fa133c9a955cd854e081401780e4ab97010c23992509ad3026c06947e58fca35a40c98d74ab9327ec4f383cf13c556aead5819f03262fa2ae3c6210b5616c468f80c7010a042c0f28280ab8b14ac635559dab7a064cace55c39a92164c6a655c1814a4862a9ad535146d50660779418ab7b31fc2cb8c7cab4734440c98c809a3f1884ade4d1d9a3e164c68e4ce9ab46328c674830f187556fe0778c22ab7b0a1ca108284ab7719c464a55b986ee5582adbc6a50856147aadac293059d566e0ac8b6b823205225b4c5ab0b5a2d9e5b38b6b0bca2da2accd5991a5611c46a052d9ab364b6465b5403861e500aad9c16902c2312aad8d2510f1604e2ad7c101013a0382ad6c3070616549c6275565aaca06b2ad5cc7703222fdaad4c049008a0a1aad0d2510dea5682ad3c0f52b4b025405e54218b5616c4a10556d8d5a1aa41ac4b718b5616b437a956c96df2dc45b755a3ab4630fc1848c34ab470c2c1868ca6ab431f841b5559f9916323c1858c32ab3b34142cb8d08ab3708541078c9eab3311e423a8d24a51706dc9455597ab2e06740c98c2eab2f30fc0c78c76ab2356443b2559581ea03f45ff55938ed21d943b9944d8f0e5132ac8c7870279560eac18bf7033630faac1c19d2b05563e0d49554ab1b009403980c6976f186430f84d3176e3132ac5c3252ac156266a085971a91561e1b89560ab0b01440268c12ab07067c5f255478ce2551a65dccbb19be082c6654cbb8432083c65d554989025522ac0d57f192e32642c88c94aaff55fc69c85931a7955fe2cb85951a8d55f66258597189155ee3cb814a976f16b46278c49187230dc3388c45095617245db55799922063c63c5577992a063c63e5575988a14ac6165573948e3542ab8c2951851291e2d585ad148d54f60a592bb0abd291ea9e8a472adf17942f78a3eaadb2dbc5b58b718bbe2dc2ab5c0ed24a155a68e180751d3d549e0b69526aacf1de406955658f4a558e3c88148aac316ac2d89446aabf16ac2d68a390bc228da5e0d55f177a17bc5e0555f8bc217945df489180a20a54448555d8986117aaadc5b51921556619a942aaaaf056c0a547ff8ffe1e5aaaac0fb24f1554e029804f18c55546063802d0289553e35485ad0b5e15342a584bf08bd55366a88d4b0dea33ea523c5ab0b5a291c2f08a40aa97131ca1655498b5a16bc2998460aa8f0a5416848ad8ee202f2454c8a9115a023aaa2cd4b1a8a165c64e5543890610eaaa0c43b0a3d4a5e35486ad252d3a7e0238e9eaa7f32dc627830d19f154f62d585ad149b290c52685df149154ee0388803086954e62d585ad142e28542ef8a12aa6f120ca9947eb879e1fac43055359472177c51d5533821a1422a98c7692a3d54ae0b49335a66a0b3aa94c335056d548e0868500aa3b160c5625447844a07929cacc8b190a0c34619524f9a66351c2958c689d3f049c04f92189d1b22244408833235e4ed43394e678c921b349044e3f8d8e4e522a2c04f0a8a38fa3b5c76b0abd25861b6924f0ac1256e3088617057515160288e711856014c75285450ba6) (ReplayFast.packedGroup 6 0x599c08896472196023c862815f08ce11fc86790c70a56107414487f9029d0a2606481251f02045ca1d414f819200cc21985b30b6a41cc0a081e481930c5c08b802d004e008478590cf2caa0324865847b051204ac7e38563029e05bca1a90c90222023c23f90c700a659bcad85435829e0a240958fc71e1600b4b278289029e05bc2b190cf0192432c23d96551e160c5c08b802d004e0084ad8813900a60134004878b218e39d43ba8103011e11f486296332c99053e2b182890192432cb2a8f0b2032053c864859702563f1c0c781172ba1501e02992ae829f3c2c144812b1f8e40640c78563219e0324865847b2caa0c5c08b9407090656c40138021006a014c02690c71cea130c083845d029e023aa03c5630512433c06490cb08f659547858317022e009c01080352b62014c02690c71cea147c23f84c3020e1a8c0479441295611729f9c0fd01de03d48648e752a96375a2b1d3f3218e03ac14490cf0192432c23d96551e16045c01380210ac6023cb39817102de42dc80c86f501fa03bc07a8435219239d46eb85252a9643322b1c56327e6431c144812b1f8e433c06490cb08f65954785802d0906431420e945f01d603b4a218e750f0a038c40284a7098e112429290cc8ac7158c86453f381d60a240169407029e583c23f84512192038c9f95407851204ac7e380c921963c2c01a9407203259ac07790c91cea11fc261845ca80f0a24075802d02de583c23f90c901f259323ffc541256d0a2686780c9219611ecb2a8f0b062e045c01a8f81009e0a24ad887ff0a42149c29590cd218e4adea2b847f219203e40798dd71cea20c6267942c8fff50d409c44bda16e1bd421ac139256e1582144cf81009e433c06490cb08f65954785803f062e045c21a90c70a560a2480c87ff218a12f407593268fff032486590cf08f63c2cb2e90730b6a1ffa25ed0cf0192432c23d9655062e00d425e90c92c8e120c0bd90b70dea142421d85610cde16cca038830897b00b4b1a90cf0192432c027847b2caa0c5c08b943b290d0a2686790cb08f60a2221acf81005a12f4043847f08fa432486296370ac603248658f0b009e433c23d9655007e0c5c01992510eca1e2c3d69497086a0c1c2d985b503ca41ca2b1c0f92c2d12f67c0804f219e0324865847b2caa3c2c25e85210512158c80c4289807e0c5c016818f03365a247e38dd721920a242cb876a8ac712f42908f81009e433c06490cb08f65954785803f062e045c013802102961e5c3cd9251101e03acb34808e897b3e0425e8035009e433c06490cb08f65954785803f062e00b401380210f2e1e6c928880f01d6023ca2b90cd0a4e158c8649689203259a60bd90b72cc71bd42b0456388f603f42c890190ac605ec37a90b6a8af117425f95d921924fce0798e74897b3e04b2a9662819359548678f0b007e0c5c08b93f3203203248638481097a432407e847928ae59ccb3a8f80a8af433c25e90c908f24fcc80c80fd0192431c24096551e1600fc18b803528ae117425396771f0204ac7e396691cea01349c59412acef03f4b3b5685862e045cb3ac04f2ac5515e07e853b0a663e04866859528ad59a680c80fd1e1600fc18b84cf219a165445192aea8af013c95744bd8192431c240802d006a12f408384c308be518407244bd9e164fcc80c80c9218e1204b2a8027004239d425e808f20323c2c0b98f81005a5a2408b8b6a897b334c25e8f81021a375c04980ef006a00b4b448481022e515c253845d0a42574eae99556897b020c2408035086304b4b3440c9a7e64064b2a90cf1e160c5c08b802d00a611bc21890c9090e5a240648f8102e65a14b0740c9805a3c2c9f9901908624324b4484872caa045c01380210066334cb3a80eb01ea03bc0478dd7029239d40bf8793216e1e1c09b8307061a41cc06481e104ce12f4b45c4870a0159d678590cf08de014cb2a9674ad13066ca118dd6ad074344b32c7050e02528a218d3f3203210c40b996651f0110c6785803f00a6433c23783172caa4fcc80c80fd0eca1eb4928878b022e00b401996832c1e1214862841d2c6e10c42d985b52cca41cc7c081e502560c1c7e3818f026d59960298317219e11bcb2a8f0b007e5992b41c0872d055a1e0c781aead07014c18b90cf08de595478593f3203203f408b96831f0259ccad8568380a60c5c867846f2caa3c2c01f93f32032599607e9664a7e759548678317004e00840be9667219211e4b418f81009e5a1c86393f30992023c6eb80eb0206521c73a8779095a024c06a53f382fa4fcab0bc0f32c2d5a1eb418f81009e433cb3390c908f205f4b2a8f0b007e0c5c0138021006a334c24084c9011e375c0758103290e494473a87790f16024ca218fc7025e5164afb90cca8b312040be853328b15a0e0be803519a604b4b4190c7090259a2b41d0cf2cce432423c817d2caa3c2c18b8117004e00840299683218a1214b39808f2d0b03acad8568380a604ac7e38479007e0c5cb3f8dd72d03065404a80f9256258cab3fc17d2cfb04240da5667890e599ab21ccd3090214ecb3d96430ae159ee381853d0ae159567858163216e0584b2a565facbe04dab3cc4c301c5576e18695daacef013cb3ac03f062e5992144c0eb287d09fe13f8617051159ce013812b1f8e063c0ca90191bae05bc2645671805a04ac7e3966f832a)))) (q (q (ReplayFast.packedGroup 6 0x1e4406a801102910af60439470856b0af430e82b4a8bf199c33486611679516e2d2864710b5514e11a82d712b60a1244dc89b0e6550ee1ee835aa86b1afc8f853f38d76540a96ac2f7078646728dac3fb06b5458e1ef813ea2b31bac2a650cd876a287a73ac2fd07ae39d2865c629297143260819322a18f0dc48ee50c58d4e0d6a84ec40f0d153e0604f91b49ceb0df41ad4b6b8c5652ca3ffc6b32a051e7611d80ae8a273ab48b184ad22b112f632c85d48863061c3ce8784862f04645b542898da21554359934283eb0564a29414f8a82055209fc75125a9032666980c9011a02240a78f81027e14840fa90cb2d0615c20fac28908da07d48634289827e0a240a78f81024a3c2c0648317022e10c486380530a4a433473a81392b621e349f987e320320de485b836d2c52433a218c13f006a0324046852108c207ec064808d006a04fc29084610dd2515a09fd0cf027e431c0fa8289029e3e040928f0b0192045c21890cb1cea144c11284bc8a27144c8628e750862432c09f90c703ea0a240a78f81024a3c2c01f80c9010a023418b8117006a04e421a878b0f1e1bd440790b70abe088484e805124a21ffc8668591219210ec2848517256f18f42df4e75829e3e040928f0b02564adc7e34513829e3e040a98431029e3e04092842b027e431c064808d006a144c73a94570d46147a73ac4312196053c7c081251e160324110821d216e41cc1958b618dea0c345b04513806a0324046813f218e053c7c08cd30a2510c609f90c7029e3e040648089011a00d466984308a27582436094a283eb053c7c0812d01920224046803519a6433c23d84752196431429d85712c12144a09fc13f08de433a09fc14f1f02049478580c9010a59c40a78f81024a3c2c064813f213a088485b821d20e60c34867828902563f1c18b95e70f0a1e2c3c688050f6a1f8c73a90cd03ea0324042802d094e12ccb1d4e75829e3e040928f0b007e0c5c0298289019204fc84e821d20e6088485b812b1f8e579c3c5925127e650ea0fac44f0892006ca2d413f827e39d40648085005a038c070828b094e0c5c86785c9089e07d440647078492079a09fc707094e04fa95bc18f287504fe0a78f8102563f1c0298289024a3c2c01f80c9062e50d480c80ef0ed21df409f47078e0e113c2e490ce8e0f053c7c0805305120494785803f0192021418b802d100a1d7407696348513053c7c081251e1604ac7e380c9011202140468317005a334c036806502ca058c86590b70442590cb3d8225213a431ca519073219e17240db87070ae2148429b90cd051239d404d84b301aa527c227428981c60384253828b2919053e0648089011a334c0a78521256e05640ae815f1e1642dc86582890ae14ade0a780c9011a148404492b7219615c4a2f870121a1517ea2f90b7029e1484064808d01124adc86585710dda0c5c08b8cd32ac6087483995d323c63c2c18694a8aba7053c29080c9011a022495b90cb0d8215c2ab1d45f028e558c097835caac703240a78521011a022495b90cb0ae21b040a38cd323c60c04098545f829e1484064808d01124adc86596510ae1515e22e960308c14ade0a78521009e03240468317022e00d42958527218e433422e92b7097e432423b94571f8e049c785803f2ac54ae604992b8a8af053c29390cd0a56431c01a80c9011a148422e95d91cea129c95b81172862504a0a7c14f28774064a1ad38701914ae607680be84cf099c312479f883a58b20a7c04f062e045c0ad814f1f8e049c785803f0f3e432407e945f264d1e7e0a78fc7024e3c2c0ad8117005a5a24ae9414f82b6045caab87971012053c73a943525724324a1d806928ae129c26190c7089200543cf54ab836e07baa2bc0c9010a00b4071543b809e056c08b95570f2e1e4c3c3831728764314021925108ea433aa1dc51928fa3c2a95cc04f02b6045caab8797286a0c5c07e92b90b2e432cb15804308e24942a1ac0c9010a00b4a1a414f81920214016814f286b0644b1a413f810a0234381850121910326064813f28ad053e04d815b0f3d04feaf9814f203252ac73a80ef019204947c0815b024e3f1c0278317022e00d409f90c70a32431402184732b961d743cb8779286904fe0a79019295639d4077943b219203240928f8102b6013c18b811728ba11b43cb92512b9600f48628dd7021a04faaf9c14f203252ac73a80ef2876432406481251f02056c0278317022e11fc2438483218e432c862945d2b961e5aa55d43b2192041ca5594a11bad52ae064943b219257cc865813f218a04947c0814f2032056c0938fc7009e0c5c08b803501ea0644a5581af2b961e5c0a5945d0a42596486355f3804e00840bc8487011d52ae09f90c5008603240928f81029e40640ad804f062e1ea43d587692b96119c86581792c1d04fea1d90c90192120c09f960ea87750ec02190c50a320322a1dc0c928be053c80c80fd024a3e040ad96848e07026caf9414f8192009c0ba814f21921c0cb0784c91bae50eca2fc479219d50ee0938fc7024a3e040818e75012a00f4075804f062e50ec86395f30efa1da40af94578a22432aa1dc1271f8e04947c0803d009e0c5c08b80350a22432c0af875d0ef21e44a1ad4130296129c290845c8e07021c064856382ea06d2144c7030e0e478a0a7c0c902ea04947c080270042) (ReplayFast.packedGroup 6 0x5bd2bafc657091a216abaed29b02995d6e30e8284aeb318f48d157578c7e0a0abaad4332ea712542bc57518c721ffaba7c2d705055d362f08866ae9718fc142573785ce18fc93e82352e6d5bae2d296eaae9317849e157478c9e173aba2c3cf2e4921de43b812b06f20d6aba1c2f304620e4a5dec5ef17795a461d89690ae8308d416b949aae7f18a441b55cd843e5732b9ec10301c55cee10f82eea2c71a942d591d106592d6e372916296af2d6c5ab57398b120fa2a19c2ff28655cdea168284ae6b44ac89886f521ed2d6e5b184e316b55cceb3d96c10d195cc637186ae86370c6c357572f8b1215e2b96c18f1e555cae33494f6ae53162caf554f78dc653dab93c65b22e95c9632a9208ae471ba49685721843a0812a8ed51d15a55c7e324862b26b128de51e936d146d5c7632487fead235a44430523b8cbe48eab4ec65f2d395c6e0c5818924315c661ce8624973718dc5cd56c789ca192cb63565f82320564b2f4d9583423652b8bc5e115ed2c9e59385e116555c56419883cae2736bc81d849b206d5c460de82829f97063c7e5570f82a604c29dcc5a527715c36afe80caae17187c35742fb85f20beab84c6630ba9488601782ff244207f40df861b09225aaa361c6df0d860ddc388570788f21da2b82c6db0ba95c0e2468836ae031f5c3cb52c58c6e195c96245dd80b2016c2ee47c183de1f043cb4bdf8c8e2f7a40fc43d0b9d1b1e363881eadff07ac2e756fd837a0812b7dc6470bca1b3c2e656f98dc6151a304c6410b8113be27780f50cee182425156f7823604dab7ac5e50d9e1be2b64c2fd2d9148d61f29234adbb1694b6e56f389c6574ab78d45503194ec636193b0853b1ba414e56efac9a1a2ab76c5a50ca220dab75c65110b50bc6178818307255ba632596deadcf19ac2488624adcb080c1ac56e38cd6134ab70c6290bde19ca3f6c7ed0f315b7e2718672adbb1b5c43656db83d60d8c1ac45d78cc21b842eb56d983d60d8c9a056d78092011413f43e98cd20fa48ba56d5806200d40c64ba18c5a18a45d056d387564612b68c0bb0c760962b67c63b106d5b360cb8facad9708e417b83c7074d48fe325923e97bf179433a4bd997be2f465e885e117b12f6e2f78bdaad930f941d4861d24615b1e4198676ad8b3f4c6f38191205552fe31494bead87530c04f8286ad83042c06656bf8c9a19d28c2c3e323095af6b5c9018ad773eac0cc8daaad73375c0c88fc6ad6f088410256b58cd248c27c0c10d1f015ace4208862ad630adc15a866b2645526e101949aa7a31ba49e856af8bca2f3ab56c28529424eb2b55c2b724ba0afab54d22504095a9e1028356a6831b3c32385e50b9a4d0437c5241a34e4902b52c09f01955a8e17396a18c7e1a3214ec6590d160a749685221847a07f40e345b98c621ae42dc42fb85f648823e3c6330b46073c11683b910b61f1c8c4569f8cbe08d416c863f056e0cd4140568f9102182cb47569d846a18fc312483f8c7e124441f569b8c221a8c3a35699805e08dca6147cd877608b4163919126061f344465359a6b24822b4bd4b324ce4ef2a63c2f3075a531aafcc1612bf125860b58960a83f16b4a0f400788da001aae8c1612ba15166aa49458886b059421a560788d2581aa49c16329254d0e36b9342a25305a4894531b80b64c6a307c62d0c1d54962369524a58705ac961566788f6599aa62d22329891ffe36687fead0f056cb4355c78c26571aa42c15b2909529e0b394a6a93b0494a4e54cf8ca6533ab4ac4830a0121e630988788ffb11ec3fe565182c65942949c057252553761b894dcabcf058caf3470381e61c0aaf2c0f72bc957de07995f6abe311d4af8545d82be5172060c0f30181500e1049402ab9b0414ae6548182c25202a52c21329494cde3679336837716a40dd5615898e4beaa0bc141282d58161129604ab4f05b4b0a54bd8c5252f268fc6131a3d559e0c895a6a8c70ddca31486f8ca221baa20c47f288150061119400a82b03cca0a541181fe5042995c6d326552c7e3158b1e96bb18ac5ae539b8e9e4e6a433c6d310cd217e0ac885e90b31b4c42c42a5843e0a92425c6df1095211e02388468fa303c416995670fa159ce08096728a8b01342a254798dc251e29bac6c726e94d4e23e9352a3d311f48f451d180924742b49c2d9275d5a46939888d0e415a3e8d7838cad1b1b943a3568983860812301c6030c0e50a2b42c7530d7e4b2a92ad17704064952941c227250554960af841d0a5610cca928560ad0711dc07f875cacf7043406656778d8a170ab3ac47f097e118a28ec51d0d5d59ce04e942d0cd60382961c6f506d9001e029852b2586001c001957aa74707849d181e283a706dc0e956718d7e16fa06bc01501ad59be08384c7264559ae30a84d8acd319ac26b5667843605ac3b4565d8c7e1a2a3fec16b0dea1592217c0430ffa1da4007842eacb3042c7c05655820a4cfaa22c61d0c4613723bbd4450eed5946186813cac9f1efc0f7564d8c2218741405647821a590eafe80c6815b02b40558624ac771b1495b563782221422b1ac09f284558ae01b81e2ac53131cb0bc1070a0158262bc95f3831200e2949c16f25250a8e15195d9820a02a2ae9c48d0939558e9078676a9bb0bd4a6e551f8b5e16b435494b98a8e52a623f845ea91b03bca8f5431a8260474a1854718ef2)) (q (ReplayFast.packedGroup 6 0x26344c580388d8f537c533445b960615ec485890715ca160456591930312062c90c86c715ee116c28793f48d8f242c5818ae50b022b2c8c9818b120e062490c89f50c9e0bf49fa86eb0d8e22048bc9229079a614c9f78afeb0a717342f086c515dd4ca614c8bb196062b642bf8ae4973b2b642c18aca96c74ca406a42ff8dd60bfc357429987be0a6455447c78b22411a14cc7c730a653dc30c86450c3a613cb17972b26621b8c2bd947915ee2b2c53f89f50b4a2c0427f8abb0e2e2d8c25986c71112213cb8182990b9e0bf436792fd15fd1b1e9b6939115de1b1c54a4b638c6e1234270871728f22bdc2d289f527424d8c57f8a9527120ef44448e8f23ee0f1453347c7b0a653dc30c86450c3a58bcb958b41176228ec5e28b9d0e2e12349fa936329be1b145b18b230f8e2efac29d85315ca15f456c5853959615eca7844c1818e033431f95fc897711fc260850309761892c28c15902b63b02c06c2f73019613eb97861b29ed6136333984b87be45d2953c217254d495617e820324b64f4492a8359309305c45bf40d780e21da43f9877d01ae112ac23c3b5045e0f3cc22c6550d35610e33384dcb03f1604566573f88fe1182b85c3c9303d509eb858578a3e708042ec48158b465cfa2c6c58d07d11d8e2d18631102a4bba252c7630725127e2528605093d1a6e8f998430d36509ac21d2090d2647cac20c827040960fe315871ea9a30bcca685271846a49c28d3c30304860ea2813d1a7242d378e6f18191204d60f617e86c906e20f0c1965367a6ce46427b9c24f1ee560ee3729728a68f18dc9a352718cd249c2c1cc09f007160de1ee82b7262205441bd8356af13054c1b0568f839e4622301c6032f125a3c38f58358d9201240238330a26b165489a56df87be431a3adc7890eb6018409b528b80a24a2aa69cb5b1601218e2d196f910c65b7a328c6d1088e1944a6952598da24962b6fc64b2dbd5a4e31f9692adf31c6cb7c5833837e091aa7cc6cf29f160c686d85b520f560be21e934cb05b178442c582b879e2a0aa69c5e129a55b7e2f796deb053197426955df84b603dc12b4799abbe1e62410c16901fa2082c13ca9f272629d2c12c45509a5217642e8368968f19643328b468e670f3c3995823891615e234fc7330e62182c34f58218bbe2be2c0fc371082560763248732b0370f7caf556db8bbe5f32b20c11b02c259022e6c887104a222442786cf0d621a9c35185cd2db61be2c0cc3e1027d605e0c1917cb02b0f7ca3c58138d4e1a8cb72581180a60144ba3580f81fa5782925c751249560361e183a2b01707acbb158098cbe0b7c34558078d9e18ac2f294fca9df18acb7d94ef0e39601654182c714d5593eb2787d497a717942ef8bd28b7b1afc32d86d90b79600ebb784eb0a0960060529320afff134cbfec48108c14c1636e8710a4ef0b9cba545bd8c7a587c98285bd0d0e49dc38657fba7ae07d2a36c3df28d95fe62bf97f78daa4932bfac6df0e215fce272862b0b32220c38e470f86fa1b7c38757f18d9a1cb22dfc6c50b7d5fbe2148483295951be22884d4a517082494547bf8f2a1efca3757ed8126034abf5c2712cb15fa61359518ad0f12140258055020a4a0a94ec0ef2d0e4a746b457e782ea470a9bbc16502364ddabf2c02d2fc7020c0a257e18aaa4d42bbfd1910776073cbbf8886afbf1794be75371847e4dc2beec5b9257e4db23e1c7c3059d5f6e41e8598a5634ac4ab357d9a3ce04f2bebc1192b615d2631a9748a2c71ab48b152c384364b0aa53c193294d5ebe31e97ae8d8f16ac363574187ba5d02ba3c6d32e8d2e863158ba0a78718d49e1560583825812a4cc051293113be07d84eeafab16b432c868b2bfa0b9ca8b57d38bde5f3a932d2650b315f4641997cf8c96139433957cd8c8e19cabe5cafb0bca2c02a1bc119286d5f26118838ca47f18b491f56e18c961394b7057c7a57e1c72be2c2d92cb95f0e212843aaf831b14a9657bf8cba135a900c4e524015ef62728676af7713ac3168676af7315ecbce57b78c9219cabdac0f524a55ece0cf859eaf631604a73c4e129cd5ebe32c868aaf5b05fc20853a98cba4ea2a9ec15f2a795eaea5084d8ae0718dcb8157a98a160072bd3c71b0caa08c441b57a58aba494a9e4d3c923115e8e38d822f0c5e20daa72c6b529c92e4e27284eb17252d562758b54af4316048e456a381f6494ab26c63f2c992c3eb518b0f075e280ab51c3ad0766285ab26c2e704fe593414094252d455e7e33593acaf3b15542cc579b846a197c16c82b6a35702ec31d91aaa6ef4ddc09d57998bca21ba8bfc58122fd5e5e2c084e50b315e566f0902503223f3abc9c23505712cce1d78b3288a71b9c229854684df097c1378624af2306646de578f8cb21762bc6ca9f278a2a9abc5c3b92da308b416396d0af13180c9ac53a58b5a4e92bc3c6590dce1752bc2c58b22f95e0e31f8688af031d8c1c6577f8fb60c42937c66924dd5df611391d2aef7020c177577988aa10a2bbbc17b03690c4e1898886a6bb12349ae84b4aeeb1624a3c577381e249e2b7cc2312ebd52f62c496f8908b17bc42294bcad9f1c6c117848d2d9d5dc62f285caaedf1b3492657098dd25c22bb6c09f2c895dae17986cd28515da60c78f4ea8530f3c32a823128515d9e056818caecb47441ab576385ea0dc41ac5761adb6) (q (ReplayFast.packedGroup 6 0x184c31095a90c32023c174965d03b60a028b1c5b519652cbe6a88d2d0b6a32e258dd55b193528268b18b2f14120edc58d5163a2c62e3c1df8a22a2c70ed41d98a5293b7276c589c19b032230ba442c5ab0b6261e2264cc89049a323a1eac3d5110a132458991f906e22f548b18d10a3f30f5444284c90c4247e41b88bd51a22465495951f987aa1324310861306e20b9c5ea9187aac20a02589c3d509922c4c5eac6190c260ff4200868896270f5444284c90c421ab42d58d11230e558465b8b132ad20e9c8fc92b317aa2dd2959d2b3256947e6310861323f14ace1dd83b516a52c4e44283d52ac232dc68886210c2630141438253165e2c4c8ca92b2a30f0dc41ea5163aac24ffc5ba4d21a6764cda675cbeb1912093c6424ca983c60c841424b49852a321a4efd3c30feb1fd4443919093b7461c619455d843e488a1eac4c907aa2d242ae840713b5157626483d51692277c2ae86210d5a16ac30986a5065a46541408b7530da2e3a5a4c6a90d5a2d241fb835893bf0f5426486190c26277c1fd8688948b05bc0da49df87aa157444284c90d52188435686130d4a0d6c4ed8407065a0a04a938ce9162628741df8d1093b71864309868887ab157444286a90d5a276c4ef824907aa0c1c52283ca98831aa435683ed17af2d241ac43d593be276c2ae888507aa0fb41f884c90492620430c86132e650f5626486a90d5a0d645a483d49717084c10b8ca087ab092467c8cdf196e326c69081672382093c3ee8c050ede4f84c3883d4969316b42d88b4893bf15744ef8a6d0d4a537454d49df8aba22144ef83070d521ab4522c3d7148a0d6a594c2df30cd277e59489de96930bac16f820496531ab435483cd06b60c1c2ae8885148b549ca9f49df93b6221426489df05ce2912585cca919d60c346204a458c32184c34483f11a41277e18383cb13b7157426486a90c421ab42d586a5065a465452282eb05ce0b7c9118359079a276c35686a90992291416f82eb24460d641fc83cd05ce18848ca855d13be1a942ae86ad065a2dd45a983b51a29291631091950d4a1574356832d0b56184c1408411079a0f744ed8a9b13bf16ac4ef8b8f17aa5f1a4efc5ab23220eec4408ca7235e073ca638b8a93b72ca45978b1316162c6c31896968abb2214264866f0d52186435685ab0c2616c42ae942103ca079c19a820704920d641ae8cf90d12337c1f883fb1a22326cc4b81670faa1f7cad683688abb13242d585b131261ab4352988b065e626c0249297110a132433786190c42184c67c86890d16337c6889163042e05b40929219148a2f5c4ed89df17922f845a48249050a076cc4c809d08ce3524614855d2ee52d2644286a90d5a16ac8e88b2f06b209441ee8c0516920274ab84bd783925f72522c5ab148a2f5ac45c4c90d52186435685ab0c2661ec1e491d131161a22c4dc4c90d4a5382c4cc4870d5a1a94197817903b5625e10b80fb05a96256911942a910b132435294e11109076e02486210c260a140ed810d011d62462d685af0a76118264fcc9f0b6a3302c44d22306b12216c488884948b6224522589384460b9c0f15891b122178458358918b5a2bf2c47c6f523d9458e2d5942b22c60cd2152c6a90d5a16b42d8835b054a50aaaadd55b19096216310861305060b641719222b0db2f5459797c7875a329a264c4c916112f565eb81cf165d22162d58af4899316ac57a8b032f8e2f5426485ad0bbe2bf2264c6a5259647c435486ad0b561324522988f310a221450e953f30da0cd4c458d10b11f1aa4356835b22c60fc450e986d1a2162162b495a689931a9496591f1252e1aa435684c91936623c68883f106b662142d885af031e066c6408c05013e04ac0228038b11f0674c42c511189d132635292cb23e24a5c35486210d5a101c20783fb232a34441ac83bf076e132458d4bd597aa2c0abe3cb0306fa2f565ea98848b6f5f1c2db588d8792078ac45c3f106b1458e1b886a90c421ab430985ad0b620d6ca1583dd07e2458c82e8204b11318842d583ab076e46545c558878aa21a9428f58858eaa3542c41c3f106b50c4617983b10621620665c8ce3049e301ab57ccb919f60c3462952118c8e2f7635c921097ab16b45ea85ef0bbe2f725eac5ab0b5a5abc5ea587f8ce2338ac3ec6a90d5a0aa41538358b0f716ac2d8826b30f3088c0f155bb993656ec64452b199222fec63c80f502c24ac2c3bc011290161d66568d350b6a348aae0c12b2b8161ce08182ba899305f43108613050a41742b684c8b0e330a4690829719bd61be6148d210536332aab8d571199561b61dd83b11412537c51157478b565d1ac35c6170c3a1a2298bc6c9262d61a607a8161033606b2c33c65f26155d1e36293f4a50b121c9425097a12e43b41278e14a437498490d9746b0cb00dc100845eacd71844b355863980e314c0cd8c9ca33f0eec1df88a886270c4c38f486fa866467a40cc869103221bac30c6370d661794a769300b00f3aac2599156a2bf1accc034eb1a2d2457c2568eb0b0871244c21585f8dc6614aa67c48d299d61767088ff1032a3d3276ec6cf1db95fc632997f0b0b74984c2cc8930ebe4db2be8c63124c2177cbe888968bbb198437085dcb0af120424384d2b0ab0ef4c1f5329806a117222dc13b002e075214ccb0115520a6422d9328b0a7015c02d854e931b) (ReplayFast.packedGroup 6 0x307402687650f62282c6558331061a04dc00b81d5142a62841b54cc18b6216bc02298389417089c69287b5007e1f8c0808ced02c6074460e804d0eca1dc43d5878b00ae04cc30c86210b56184c2d885af0092627466a9045060e04dc08b8011023600e463c809f17f602f412491d11a561a2c66082b90ce20a545055045820204ccc4e8cd5009a33b40b1803f0b5616c419a81e7198234ac124954683a3089c69287b50f561e2c3f18057020233b40b1803f0b5616c4b2f8cd503a232ac02495c118f2046c09b830706160cd40f38cff198234ac1248277314e2fec3b8904483a31eac3c5965f19aa089c69287b50fc6015c0808ced02c600fc18695e7026e31e400580172b821d9402287b117f6093c0e8565f820233b4099989d1956579c63c987d2ca91ed607f80fd19aa628c64847ab844e34943da87ab01fe03ccc4d8cd5183a3304aaec21f29270a9c91147ab807e089c69287e3020233b40b1925100a23304005810119da16ac3d5833519560c3445547e388ce11dc235989f1a4d1eae1839492844f089c63c811b020233b43d583070fc54ad60b985370ae11f8ea8b94928f57089c63c811b020233b40b187ab026e1e343f1951706d1411604a80f701791eae1138c79020233b4a8b8163026600fc35486ad0b5616b42d885af0d4a0c341858cab19fe0124c4e81e5208a079c19a827719aa0234695824919822fec07b80512b4a1dcc3b49465256a348caae9318844f040467681330f563244b2f830d061632ac67f989d080e089ab2fc7ab1922576cb2f8c60abb7044452247ab820233b40b181330f5603ec07a80ef19aa2fec60e989d008a5fac02a966f2b8233a46948c61315a50daa8bc21b1a551eae0808ced02c606b40808ced0f521eac3eb92b91956576c1839516abb704046768133313a335410b8163007e16ac2d685b10b5e079c19a81e51a560924660808d28ca0b3c691829508be130c60e5517820233b409992b91956627466a82170f521f7c0b18368a5731ea43ef81632bb5089e35486190c261a94695870d0d12291a080c22719aa62d464881610202545c3d492b91a55545e07d81aca573089c66a8219316a324407d8161314a00fc3ca8769256a62c2113c2273176040695c8101033658d45fd4227a57262a43c385ab0b62089c5fd8045013e5004bf58cab19fe0c3c2048c9102c204dc08b81192432015c6304227b1521dc4c498227183a024c05e8249110a62ac6554227b126545cc548227195610246488161289a62ae12998b8b12703d4c5d5517860e5584655830f31715076154933ea5734ae464898a90ee231e4a8b8bfb032a50742048cd4a83b03dca0e95a4aa2f31e4c49840919aa62aca8b811b31521e1c0cb8137060e0c3cab08caab15705ec080810d008a62a43d8816502b2349c6308487238a4a4c660822519560ffc67f824d2805624e64892b998f262a4958c78728f90406c5487b1007e62ac660805131364ae466a820b316a32440b0989305160a5460e95af020262d4c558cc12572335410580512b3200fc5fd941d2561040695c8cd53156330401f805131521ec4c4d820b316a32440b09893052a307402a828b0f0e16c42d7933f014a01ec080803917f6045ca4058939a4a62bcacc91b6aa2f0ffc67f541d8b5616c4124824f283a32aa95cd8bb316e3074a8b8bfb012662a43d898ab1982626c02895991a4a1dc401f81613126066c65592b904121da43d4877d01aa13840d7551787fa16c42d59401195662ac66098a90f621e1c67f830f28060924a8b809f18f2046c0cb813702c262ee2048c90b16f62a43d898ab1982626c3c38055044e32ac2048c9102c262dc022809d2432045cc4c8cff061e067409b58b7b1563304c5487b13136089c6558bfb316e62e61fe8cfe844f015411398a90ee216ac2d880492ac2078ca008321060e09245fd8cff03425134ad2815918f2570463058b784a6500ac4dcd250b5616c407f80f301f2335460e8bfb31325004c4d8cff19560924a0158abab3234941109223315603fc0798cd5054e3072c55d8ab068631840ac98a5007e49443cb959ab16b103469658ab8442488c14585ab0b6262ac3cb877f316a33541538c1d2fda2feca008cab042a34aac5ac2191a5562a63c998ab315162ce08181b4b16331842d685af08ce34ac2378d2308c2148442f58af8ce234aac54ccc10f7a62a419f8d2b041e62bc0f781b72b0e32aac57cd171a5a0a4c2058cd4b1531e4cc5458ad8a4216b42d785270a5e349cbfe8d22b1570d0cc54d59b18c1629e028820f0ec96296028804f19820d0c63058a3881e34b2c50c5e11a554ad623392b508de627ec488d22b13b1ab4352987b065e5082c4dc09d2a2d626604e80c4b12761ec4428cff0492067c05e5621812616b42d795f72c42349425384b32952348ac45ccf9196e0c24688586d81de03ec60a58678bc2177c57f57d18b025f42be3c18f24a55dce33a920f307d5cce35486a50e1956b602385b10b5e029409380388627063c1894b8f83362fb2529c7a5035928765118b7516a60edc50e4a2394460ef41d78b8e9447294c1d88a22aad355a469754c7a98e324aa05d40b08f611e469c540ba8163522ab8c5ab0b5e550aab4cd410b92331aa63cc870b92326a95ac47508f6349a959c5ad0b5e11842c3845ea3f3348c2da8cac83b7))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9a514c6872ae516de08085b7108a28a2517cd41095a34d2516c159286d28a62d684a723d2324c2568c428b6f16dc51481012ae2040406786190c3e324426b8d350c3216ac30985ad145e28b42ef85e1146228cc3a98686992316ac2d78a4988fa10ea514c5b7019e040430c861f0b5616b421e8a29188655c426b8d41145e28b42ef8a49146131e60ac97d68f031eec3c04c43aae23252514c43d0b6e033c30c861f09be135c62181010a1a10f463c8c97087a1aa462b854d0a5628a263cc5ad145e16ac51686a90d4a326ca6385e114660d0c3884c438c3e10f430c80cf09be135c2db8a2509be28ac52484eb146116de08085b7108a31bc6219571192a03cc02685ab0b5e143428c8c97186610ec8ea8165193600fc0cb8087191e0334124827704e232248e395bb24f1310e5f5851913b530feaa68aff175f3544c3f8d44975b2eb40cb819517ed2eb65f28199187d2e9e3548619174d2ea6ab8804b0c32187c35685ad00b647a48b9931309b214642a08130974f101c1f78746974b14aca9e4a498c32184c345840f0d0d211652481008b6f15d462180cf0202186430f85ad2ae213648f485b7108a34f42568d328b6f040428685ad23d21aa42a38c6118c655c42d58ba717522e9463c85b70bbe2eb45d545b78202143435485ad23d2151c2d58ba7175e1ae42db4bad8b5a2ea42d58ba70ea62eb435a85e1175e16de31885b698f335146a785911a95318e9278c790a4a149c6314c799a6214bc6334c6182de2dfa621c575019e040435486190c3e16b464c957109b232548f484af1926143464b95810a8e14945d24c1d8b5616bc04f9385018d2fee02b812b19812ed60888a5182fa06d2524c5ab0b5e48e421d485d8a320402422c4af096634ba1b5d439017907462409890828f1aa402b805b0a9904fe02a939e820307446948100826f1a14a3941018202310c4228c91028e2b9c1b58147108a324409b813f07aa34b4524885d19da545c2ba8c790eaa064c0c8866f0d0a33fc5fd8cd507e2508ca508d17012230743e8c2970fa129262bd85ad14924984449875f0b562944521436b86d6349242ec147027e0f5409b857b0b5616b442e8a4914864984449875f14a34db4528485d826e15d463c88451922064c6558d2c828f0404621851118c2348c0a38101188604fc09b86a91a4e2ed4263858f0a9a2174a934bb59a4e3184691814700aa040462186190c262ed469584890d161bd4082977d19d931864228c91026e186430992b32a9211fc6938d2b1a4a165c5e086f50d161a1c2058cec828f21146488c1d01de04dc0808c43028e129c2c395a718c2056ca18857518f1547e2438570828f10f409f81370202310c2c7814718c2549c29b8d2710bb21741b88cec828f040462186a9028e50ee288854c976b04fca1d4845826e040462186190c3e16ac30985ad02ea06d491c810f0222040c9598cd51a4a307426b8d231a561a2c33884ad15ee619c5da413f9a5a04dc2c485ad0b5e162c2328d230d5216ac39e951f2a8e2bb45718ad70d6a15543688845027e2bdaaa3c5ad026e16242c585af08ca348ca8f85ab2a8e628456a55478b5a16bc2328d232a3e16ac22398a1158d547e57c8adb088e2b325e0c5ab0b5a2f02a1dc6ed0eaa34b2822c125243134a635291f09957100467f4a0b824a578a42ec6f51a550dae28885971a4d04de6948101188604dc1b585111a4e164c648883582ea4bca2c2c6a90d5a1a94a13436b9a5204dc0e88d270b0a040462186a90d5a1a94a13963517f61ed41b58c1c8f6b0154ad645858a4214941138d2286d734a42d685af06d6547c5d284650966348a1b5cd29094e588441a8584844f16b42d7973e83a304042888c42826f04dc6928d290202310c2c88226826f0404621836b19221aa40e88c790a2204dc3da854b15a51ed66928d290202310c02386190c3e015cae08c1d09b212bc56241d18202310c6928d29008e060c2888d270f6a074441487790f22282c6308057024a217490c809d012257dc60e4a0b823a62b40a5485d82ea011c02b812531664c4a3dac15f02d63184676810118860dc4a93436b8202310c1b58169044d0dae69280fd0202310c0d887a9253e0744113c5111a4d074669284770abe04de694810118861484c5695a718c104060808ced02c6074409b822719aa282c5fd87b519563244abc80fb2c6a34941b58d290b2a21740d8436b83a204dc655957914162fec6489635044e335407d810119da1ed40b190451a4e57ec630811906d604ea822c133310d32ae11381010d521ab465593870f560d62655c3fb1a59282e0e88137033606846488cff07de04040e88137044e066c648956d0fc74e1c3d5c6190c42488c3d583dd30e51eae35486ad036a05bca1d422783a204dc1138bfb03360684648840319fd089ec5181d1026e3244abc819d2fd633fa0e8c10119da04cc10b821319aa62746554137844e34940808ced02c6074463081190f562fec3da813706d603fc1528cd48f6b040467685ab0b620c1c186830b195633fc13b81e68f5707446308119044e34940808ced02c616ac07c836b026e0c1c186955919550dae08c804f1a4a04046768163007e16b42d787850f161e44928846708d6348cb30846083a3089c692810119da058c099803f0d5a16b435287e30f561f843c587b503a2) (ReplayFast.packedGroup 6 0x13e4ab083211a2206742d585b10b5e500421d8cbb08fa51ec1a185b689f3019c197810125b22db465b828b04220d0c66f8c6b2aba566c6148797253a1dfc64097ed183a30120d7cd49042a32ca09ec1010a3204f4625832f2b6602c43838a49020255c469c80fd2816230463f81af183a30020d7c13d065e0404ab895b3189634e407e8707007e352469894650f5213e40cd81ae89f304f4080957128160cbc2d6957f09f230042b291730a82146463394852af91596058836309f22dc409e8c01020255c4a058a491a620cbc08095711a7203f42d585af0876146404595b32afa1d94038819b290a23043b887f32b62319cade801100322dfc05f852109c258b227cc32f020255c409e8d3901fa02c4a0585ab0b5e1464ad9957d0876021c23e8a49118250fcade413d820255c419787fd065e04f42cb80b1020255c4a058707149205a42d585af09f200fc3b280710f0e1fcc21d808713a22304ade8565287e2ffa2b2cd2f2902521400c8c65089a0d0cab44529b0ee02fa27cc32f027a0404ab885192af904f605881012ae2502c3838a49027a0cbc0b483630b5616bc21d85190116211427c8b710ed21dac3d485210a522f94aba8b7f162606ba294ca4902d20d8c5b892890ed6022c46085210a52557c0cd8bfd0a562dfc5f3452997d22c4caaf44f9820255c4a0580b10e0e16bc2d58519108a308c21d808b010e292409e832f02d20d8c30c861f183a528406384d7005a13e401f88c10ed631ec290852b02aa315227cc1690b5631146178c09095a1c0c3be8783253e1da43fd855f0aca01044c184f90a521bc4a5f4c2394920cbc0b481012ae22744624803f0ed52ea60c8963096e300fc020803d19fe2f92524cc1b0686554a4e8c521065e05a408095711a5e014c2958c6502e22dfc63e88c10a323122460c18f138121160809571065e1ff607589392b2a027406347079922040209ec1010b5616bc524832f02d20404ab89589027a30146a080fd281634d4029803d0eca1e1c05885190ed6313c29085b7290205c408b8154827b34d4029832f020255c46a080fd2b1205a4a058519189e00fc3fe40b1820255c4a05832f0b5616bc5b8813d01621c1c6a48d41180a562407e8519189e10ec01f847d1a6a014c3fec76b0eca16dc3c38bfb28fa3202383c101027a02c41978b712ae2502c2d585af0a321c1c67a8cf317e630ec2cb80fd007e10ec23e8cef00a61dac3b2852b0f0e3174a3e8bfb18e51c1e08095710a32211409e80b10d521a94388832f16e2502c3fe804d0e0e23042cb8bff2942308a3fec1010a3255c419789d11a72312c60080fd183a1ff43b292b12b79274608085192ae20cbc0d386f515ce165cabe8bff183a5284abb95bd1272270608d95b0908b1aa435287110c3216ac30985ad007e2114625989d0dea1a2c4e04707820204f405886a90d4a1c44026870711833004a508c248ffb0cbc080876500e21e1c40787fd18963004a3e8c1d18fd04f609e8219043608546678cd5194504f667c82170426337c66a8cb6816302c419780f5020255c4a05813d11821464afc8c4e91830cbc080819b0a32313a09ec32f020204f4460819b0a3230ea460c1012ae204f4058832f01ea00f45b8940b1922501c677413d81621aa43528711020204f4383851918951c1e37a8ae6827b02c419780f5007a1aa4352871116e20404ab8940b0336324409e86f511824aba09ec13d1a6102c61978b71020255c4a0585ad2afe562442e957d016233d410d813d1a6245cc2a0948518cd04f610d832f033603d401e85ab0b62014ca3287650ee61e1ca40813d2ca200441838cb30e0e02f2058c32f020255c4ac4885d2afa55fc5b8940b0b2e33cc10d8575065e066c08095712afe03d405885ad2b7a274469791e9099e2ea24e8c11b2cd927064e898671381348e10c8211042e32dcac58cf89a2f0f74b0a42218c3218842d685b1044208148e2833d02264d5267fcbed2b162fca676c0572089330e23b84f5250e157a655c0fb01ea2fc260dc05300a2330a5b8c16916df059c67a4b6d840e488c96c493981fa56fa422c03f008230d22dbcd492b8a34d2197c9390b6e21140808b6d080e0cba5b6d5710c32184c84e432f881a103c354850d0d4a1c4428c86ad0d4a0cbc5b78ce916d22db46274b6f8b5616c49c381e496db344466f86210c260a0465b93e1049a30140d089fc96d316b45b48b6f30ce17bc5b645b7927221142db81010a321434ab88c25181230a435486190d5a184c3528407081e103460d832f0d16305c388830b16e1280e08e953c927304042db8c0f2ae2146464d8c9508f230cca508beb01f224e4501816302ca322cb438c96940732ac642955d190e06dc0288c9b042a01043b287871406510c6374a03aaba321c08280a5293124e664a94a117d603e46198c9b08f232ac64282150082015402586190c42184c64495bb0d1633ac14189391406570462b815924f1280e5f589db14053306aae86a90d5a0d82655cc9b1956322cab886a90d4a143464b87110dea330466ac5193139330630c86132b761a2c57f4cab993655c464a85ab0b620894ab0958b03c60c1c1908c330a1a325c0b294a1007e323c12484790c42184c5f5828501f20684a2698a72926321a422c8451939310e1e29182978361fc6a84b6f8b5a2dbc5b44a339782)) (q (ReplayFast.packedGroup 6 0x474232816d18de005c02280eb0b5616c40328c0f01e2026c6449401190a24e4033805b044e11fc42e84f8927316c42d59401016210ac58d855d24b62a944f883b7191e0346138967a80cf02c40b68c93083a326c02f80670086321ca6381b7003a1d643f987bd2be203440f8484582da005c4229635192921160b680eb01e603fc6078c89283a330209fc01702da02c421585ab0b6204fc0328c0f01e23224a008b1b0b562bca3fdc4bf0ff504fe00b813f08cb00b4a11413f82da005c07586a90d5a01a664a80f301fe303c644955d1305019602285b10b5e04fa00bc465108a005c07b816d191203ac2b189ba802f0a9423280ed02da005caae8409181d005e1528939108a13e4113816d00ca01a403380b113a2102464b8c87298e324c20e852b089a592440680172bb92746152816d0812315a27cc6a909f2153249cc46501ee03e40b68c950f5e3362422c46501f221146a280f902da325407b840f19b121160758a51090e119407b80ed02da03ac6078c89108a131c283868519392116422816d2aba531c64d8c9300aa315c24380eb016210ac35485ab0b5a32642a7852f1776267caad9283044662740bc92848a53149c50144f988fe553a232c4f917fa16b42d7852918062744113893908c9274627c8bfd0a52300caa4816d17d616b42d7923908be553c49cc4cf17fe03cc5f1452989f22ff40b68beb01d61aa42bd852914a2152a294c6a90d5a16b43529239263513e65f380b1083a13e45f28119127214bc5b0852917c612cc4e845298a5e02c420e806500d203ac99184a70a512d862bd8584937756dc058493982da2fac49c8bff01fe2fc44dd817b054924e6601816d17d624e45f192392c5124e627c8be702da2fac07980f117fe2fc449c89bb180a2f9435486ad0d4a022c0bd817d2a9e62745f983310e2230045b08bec937705b45f580eb036924e60b68beb01d614ac5288c008f5f102415244f982da2fac197c0eb0ac505b603480b101ea03bc27c832f2b2a2f8caae8c0517de21145fe841d0b9205b45f3893917d204743d789bb089a136caab49bb908a2ff4295851118011ebe19780f502da2f9c034959501de2f8c27c955d17de30144228bfd0b921ebc058841d00aa03ac5f287c10a563004243885c927302c44228bfd083a1ed4b378be5180614bc3e0d5e910bd05b607a832f09f2565460280ef17c655745f7884517fa17243d780552b8205b23d7c0b10b5616b402489bb137105b619780f509f203bc5f1955d17de5654602884517fa172402a80b10d52188435685ab0b5a2fa43d7804702da24e45fb83a7154e0e245fc82a92b4e58542a3928504461f024ddc5b517d924e619780f509f203bc5f1955d17de5654602884517fa1724058987b17da16d42d585ad15d91ebe07a832f09f203bc5f1955d17de5654602884517fa172405885ab0b5a1ebcc3d87c197da16d457647af97d22f940c786210d5a1a945fb83a70f5e2fe419f989d065a33a44f247af8712279a197c4f901fa03ac31086ad0b5616c4352804528020cbc49c98991962015404e955d1a0a331c3d78b7118fa0e9c4dd8ced0f820ccc6248d1b061e0e245434b718b6216aca008cb11d3e3124a0182492cb126ee19784f91272557407586a90d5a260e1b0809d0f811ebe07e832f0b6213e42d59401196224e4aae8cc7036e02743d7806701d65222197c5b109f216aca0080ef01621aa4352832f185230442da8983137630945b88b8f06861c4460b86f515e12e3e6128c1f0d5216ac605854d0a562b525b8c0ef065e26ec4c18c1f016213e461485b10b56500460885b5182617245b8840b18552dc66128c290d5216ac2d686a50e22305c37a8bca937703bc1978983183e02c427c8c290b6216aca008c110b6a011407585ad090e2e3c5b88c130b9226ec42e4b8f890e02c4077832f1306307c20e84f9185216c42d59401182216d4022806901d6015c0b9808f043e304c2e48b8f100210ca5c7c1b700ce57725b8c05910b9274603280690a51260e27c80ef065e11fca9986851855217694182a4908b130c3fd47fd816210ac8fc85c9193d1fee2d685af29511f0615480e08a5314a40a54783883a11222b2c7c1029114a63cb8809089113e607d80fd30da32ac66c832f813a508a0d9c2070432086c10a8783199d04063b887870a5102c6080850d016106be07a947d27ae2ea209ec46f24a102c619785ab0b5a16c4058813d040e21740d98d49035e086410a820f19b63324a0087fb0aca08120d9c85d027a081c05881012ae2502c19786190c4216ac30985ad0b6216bc27c8215036610ec23e8707067a08141a187fd2ac2078ca0083212d591ff661a8cb118b232b42cb811917491c1e2d585b11976500496c41b3827a13e4107885d01620404ab8832f0e0e331c2cb81b28e0f0cbc42e813d09f20854058820704321e0c3fd806706861c1a3fdd58330f62e3c61a47838c4216ac30985b1194232a4ab047078b5a16c4102828b2aba159461a8bed18b23044bf686f1a342566a2b2c5ab0b62078cc3d95b92d26291a0d9c06b00ce081c2d585b1186e2fbc96c956103c60c1c124819b036513e642e813d00d6019c10380b1020255c419785ab0b62562462784f92ac2078c1838321049234440ce8565180a06cea2681b28acb2174627832f016204f408095712b12) (q (ReplayFast.packedGroup 6 0x844928941232222243e488130776227431b8047008a00ec02488a7017646246b682550c1a04d410c84a3129613b48db476390aa231c5b888fb00fa01ec03f8081233e08b432a88e30e3201f403d807f01024bbc3b188891092237405d8499230222a246ed2ef11121f24471822d0c6e096c0e788d490af126412d485596e218fc471863711ba250c49a8855070e4bd4a064855808a012442a83ab10ad215649a89430caa2374471863726b21b3436a86d310aa25a44d2899f05fa16b49f74855808e0114024804b10aa57544b549358d721aec49a494391ba238c01089410d7618fc31b80450092215417392f512860a0c179822b2f01237601088dd079e233246ec95911b9257636a857f2a052566022804910a9254e32c9704927b08c4c22469b876a1a6a49bc6b30d76257a49ac8e512b124ae2bf872c92532594a6f892a924f0f3c9de48eba49a22ee8ff91f4909b08fc1f1949a8b1b01240258bfc804300842c6804700965754360884d13521b5445d8897106623ac4da8927127a4b744ea86490c5224a42ef8986925319cc275897a924f225c4248021258e258c9e1946113a6177ca7089d491d7213402580492cee271a45dc07f00fa01ec04085cd00421634930872d13a6192497389d4909b0084360804b008e5754963884d125223ac31588bb0e3a1c8c35d83ab124e256411a86412b5124a642680210096011caea92c711764bbc1d59185171e4a5449448bb80fe01f403d80810b9a1634440917924c251842c68935133e4b74bfb89cc909b0084360804b008e5754963807f00fa01ec04085cd0b1a18e4a3088bb24c2267c4ae86d52fee46441dd872d139a2224445860b109a21243e48761137225d48c081cf04b6126c96789ae9177012c01092c70092224c3af9191117659dc4ac48bb8c72008496386b925de5b4c45d48eb8042012402588eb109a1714320893692a3013c63c46db8db61c2a498c6b92601243e324862b2a0523ae4de89329177464438f83b512a100860108c490b1a01f403d807f01021734a30897524c261644bd40219892243c01085e10d6a16343668047009623ac45d86c91262274c9c4851f110e154441286fb06c6260a498c6c900fa011c0258081278a308a45dc0211892243c2f088eb126201f403d80450092012c03f808112a62f8c96e88bb124e25749e288a90ae2255405d85551c0616d46e24be38bde17844d9d46115ed22ee4879389110245e444487c9189200842f0858d0d9a01f403d807f01021734a30872d126a182c0e783bb231222ea4abc04f264d254e624890f004217844c348eb9892243c01089310bc2261c2f0858d271222048bc8c2f11d518ce61791ff27110086498858d121e1b34624863313660084617892d13262f8cbee86c9039e254a319c58d0e4e01ec04092dd0a121d54022804b1c2e454424d916a804324c42c6890f0d9a312403e807b00fe02042e6863312ae4b744d992610e620f3401089d3126a2f8cbee86c9039e2572010c07d008e00840258081246e15c428f86a702aa4f424d9d85918b224f24abc07f00fa01ec04085cd0b1a3124a308af730b62752498cc49121e1ad42c686cd00fa01ec023804b00fe02044da93011112221c4408849104a45e463386f70aa2147c3648957278624c496e85cd249a26ca633cc49121e1784a3089ae98cb45fc8cb97f098b3225c44a8849104a1ad4023804b27861bdc2a8851f0d92258a62ad25b05fa48dc10186e910e118ce31986490bde13aca57976e97c71b34023804b0d664e245f18886989713aca764c4980960124b3b89c312e6271c9c4888122f201f403d807f010217342c6926128c226e2617c5812fe1261ea3089d2923f1604329950291d751844c348e58092012c36288a18c7a17122c6c58d123d1ac612890768b1b46cc48780470096312445091b3185e23cc28f86b10d8a23ec48b86310e3a221c412858d11d6155436894e511c9312645091b300fa02042c68570985f01f4023804b01021a8c6174c458aaa1b4437d49bda5ba26f2472d819120d228648b91b3008e012c622851f121e239447986b10d8a2284471930111f618dc44488131066495cbe988c725ba241a622c07d01025ce42b84c379dd636dc0ca8fb4985f1b8c611c5710a3d30767fe830f2049304e10a84752909302e80090630b6a41425fec6bf26e52fe66ba8ee303223b2a5f3c1671e392eee371854a93070bd4c1a48ff8b16038a1b5c09301da0dacbf645cd9306023c2bd83e9064e583c4918bbb0922011c025857b11c623cc2bc89170afe23ac0c692372baa0f8cba388ff121e23ec369864f27121acc2f088870b9a2f8e412935b0a3d2eee472858111e52ea63758ba58d9251425c7c2d72dad2dc617a83713069260e2bd83e91306248a4e8c05900aa188c30d82be9307260c4e88b6191de160c47349d180b6015c2bd92329307016c02a857b092246c24b0c1052e75017e23e97c280bb0174007800d0016002402f830f03421d6ca6b4939807a0134ab5485da94a50f4af348458ce211e48db446582b65592113d29b035904fe28a86ae80d30c347974017802e31b40b6801718ae1aa4356840d2369005e00b80eb14a203ac3528017016210ac2b1851e80cf1bd44b04065816210ac3528a510a3d005e00b816d01d61aa4356806902da005c09f884518de) (ReplayFast.packedGroup 6 0x267e15e95ec932f19a4330820493274eecc20498f803e121c93a498b82ba05224c3c3bd26cd1d6e01f875a904311dc41044ef8c5a13ba024c4770091238e0be88e2820303d40804465823a119209ac71702692616020928a8ca31ad432849838d765dfa42ec0ab10b90c46271831093030ff462042ff8b620bfa4bec6bb30a925ee35994ee92f3041cb3c478388d21e0a4b0c2a712c125de1f18c5480bb094c02e4975841252aa4b9c589177525c60778d6892df1b94b6f496d8b16610a4b5c3e124e125a607697ec92970f844a5496786025c3a4b2c6c926fd258e36494dc865b1b2419643338d920cca4afc58930bd256638b970292ab1aecb48400782be001a4a7c0432c0d253631696f2929708d4937442f86525fa2022c2172a61005624d842f0ee602fc0048015008925260ac81190a5e1124abd40498b2201224a3d1992de10e363af87e705e652cc303838c928b476c09f49438c22185426b494180ea24fe03981b4927b2ea42c7493b80b6015c2b486dd0a9924de0b481670df524d6351854c92673e742568fa0925b016402a805707ba0d5c20582b49253016c02a90611cb212b482d485d803e090caf944cb85ea4fba1a5c34b0d5d09e61328279099506de0db885c89971344265862486631b241984917831e579a483c03f01f65f1a472d22709a25762168c20b009e057c23d928d05a1238e91c857091ab058c0cd92b923c92026341864288931dfc40480d5002a1122466c41d08d210ca40ac49b2bc91fb6238804301fa059c3b2437f86fe506a392c1490fda0f4235ec6dd2591195e1ab93b706b518269fd981c826f121c09b45c188e211e48a2458d807e00f46b54503803e5c6c35744b78c96206c271935c885b13ac40d982f0623123432584b484af18bc11682c704ad096e1d6822f05e6073c35e86351112221c44088490f921f6c8d7918104ae577c12d8311062a0e4c23a8217032a058c4e0428f9e62066c6fc40e582be052a040c4eb09c62df203fc3e30cbe01f611f82b680f7007c941870c809718f4b38404982ca149c2af92bb10bd011e00f805725790116021849b08e24d1200fcb71003d00ee308861d050d008e3e488890e45008603d8eb2803f011401d802100fa0a3c0118047003e2512011c0490096170cb4d85c0803f008c03f802100fa00ec1478827040a007c03dd141053642d2023c07d00760a3c4138081008a25d42ef8972803f0a3c00f807b0042238c0728e97004601fc010807d00760a3c4138205003e01ec47180e511aa011c0248e6f1cca38a4149830f061a39fc74883fd1d150a3e1ef803a80fb0114472807d12ed020602288e512ed01f601d874f008a25e402280490096020403e85ef08590206022862b12f501f603e804511aa25ec4b897cf10ca1d7c8c88b6b125101f6471896f008b00ec47188d511ca0084024804b00fa264c4a3898b0d7618dc32680810e9e26044c784eb26020114444892d106619cc2f7860913090206471807d11ca262c04084eb13010206471807d132618dc46a86bb11ca00844a3807b0102140c01d801f01ca008c03f8045125a12dc16096d707560f144b382f304625e041e682970526209c14744b780fa238c4c988d50b1a21943af84b68b1b01f44718021128e23944c5864d132618dc33b404591c6008403e894711ca262c32689930c6e235435d871700f602042818045009601fc124822d07760b1c1778ddb21ae335c24c872480fb008403e88cc896f18dca58407d80fa2394483407d922e18b446a87170d761c74271862d0cae123403d808111ca238c281803b003e008407288d5004601fc4448881103620cc33b807d096e308421e975f269a0a34147c2051cd501f6271862d008e012414b8291052a5d7c6628d19188e32bc19e830d19e100ee47188d511ca00ec010807d00f601fc040894f13ba275c4cb864d0e2e1aec31589b709ca25f42469301111220ccbe7867712660b1c14789d9127e25b42c68231102a272a499c03b0042253c024804b0bde27242e0897d0c8248fc163893e91c700ec49288e2851f00ec010894f05820b1c147893e925f0f6cc1d428f808a0124147492b8db253d2492c58b309923ee1868ffa888f1394223915691e71b941f292cc91cb2d6c01d88e380fa01ec03f8081124523768688ddf04a641ea463c19b031e3662431c62910c522a617e836080d301a487a830f1e41229e11681cf0772462244ec6c92995215e0ca8fcc90ab0c3c1868de0807700ec48b47f585e650a2034c30900d11d8e1d884ed879e24f2147c3c504fd00ee471803b0c5619bc393807b008a012402580810a1223cc27587630eaa424c708828f11124e2498089310e4624dc4e1825326ea24ea147c07b010200ec3378509008a23cc27587270ec61d54708804b2296126402490931a861924276862b0e32008441988370ce619dc2da9677138625341478e668ec723cc01d864909da5fe4275862b0042011c02595d512924b1c4aa86bb23ea22244408833235e19dc49382c712d2537c49744ed89d618ac01080490096225c44988330ebe19dc498872305820eacb3b96d7129a0b1c499442dacee25ca01dc03b120d095636a892a826b0eec31b85a3039e1fd48c0919111121f2442b8836807723945b8885511c600843b18941124a25348c881cf111221248c093c3085a)))) (q (q (ReplayFast.packedGroup 6 0x36ae6d580f92035356e6ad8e4b01da36aa6b2cd6524824082927c4eb09ca2ac2920c0f901e63552810cdb501da39526b2c0f501fa03bc6b24f5da03640847ae847912a13ae60b3815b1d7148b60778eaa9cf35054a088e78977b17945de4b93972a17bc5c9521982c25f640d651fd842a4a226adc0f501de356a75fc62b0d665dca08ac0dd022937160ae8ebe966f05746e2436f82c652441b74a318cde2cdc5188b38a2b703c472a4f3d88d6456a23ec05b08fa023a75ecd7b1d7a3cf401e804f02b611d492951f982c206b271cc04d1c7147561278b7aa38f03c407b8d54a38b0e043aa4a5381aa1de452951b59ea6459c7d351b18b62184c35693a3066104f6029813ca34311d44a85001820e40028cfc47b2b41465eb328154817b1dc400480bc915b02444564e1d85260a5c70e47ed8f0e1fb28c1d5332a6e121c28f4221823a08827b5ceef12a23daa8bfc4013105459e2b8852122af217c9f381f4a297120429d914582e615c2854c0432689429e3c8959a9f6b15a4bfa477388e25a02381c4ad0e06527c3c140bf81f21d743b487790ee6588c27080be9b6f36dc0cc8fb4a1431b2418f86aea1371f6484d82190416429a84dc7d92136083c86047d9841a086c10b90a08f1b42a410590c2889f086cb8343c18a56517426d844e8713065cb7b83890f1a1f641e0479982b21e64acd514193ee02ec53447e597f2067c3f24b9595fe13ac2728b949b3b1b9c2a64d6b832e06646b54bf99b3a2fe2008c295002142d60c8818f1b0539de158936a9ac7398473b824f1ac53dde10582171eed4276bfd80bca127057ca1842ab89660aaa82dce81095a4382752ceb1095e12ac7524cefa1ce3844755913b30ba33ba6e4c213042e41ea4d2c4710029237646e8dc91349215e42b8ddea08b1da43be9622a003120c2844fb1885200e27d0c5e529f116f63a685bc9f3b1b242d686e928a13cb611a8f1d8b561904312469b845e1a6a12dc8891092096c9e1431b8d920c6a776d74115013b9631c984697c7159c28f494980aa2f8a155c0ed12910aa6913858f05560aa43a34ecd82ba0464185813a9d9706fc0f04e97843600fc0b194649d2305940b4816b1dc13a2e30f861909ad39fe01680e09cdf029405582ba88b7058c186845a9cd700fcac94e65809e51c406a80010eb9397e0869694905b05a44164e29a9465402704c495092e2772701c0892ef537d6019802d048d37961ef84189b3f3b347d8819b1b3d371e72a900f052a406a6e2c16302ce3ad26e0c5971fe1355e0ca81911dc93526082808e9a7340cc8838597220534be6bf8deb061a371a696c103020a1062695c66309ad349e02b805906ad34967a8818f20d501160b3804499eb1414c0e49af935e33d259ec64d0c96191c59e4d1b8342067c77646b1aa221ac412682531bb91ac63588dc6967751dc8b44a319682138c59d4a2b89d613845184a279476289c2718a2a9a3337d4796819b207d34160278119264d2e161298b7b8b6a298a177c087011a0bba5bcc6dd25012dde0408b7b170902060408b7909ca2dda67fcfcd1fe219c47fb4cf5a106093c6f849b5936a397c1278d5c99e716542c9916699e3010c020803d1b8133be14b836a99db069c2ce4cd799aa2b44575857d15bd3356a8e85810afe2b0a664c5b508ea5022663c2b1261e1892662c65d2a41330627593fa99670ebc3fa4955879e2552658d1d1066132be2cf88830e4532b617a837706611b462ef93c28a471b448fe88252772172c29186f69957078c196471587061c52654c665047e0f8c101925b12ee5aac15fc0a5057d327e0459380992718b427597cc917722ecbfc475b8c9e21f2232c32103c1004e07a819108c9003e14980f50416535416780132c9d002e007800d001600240cd875b29ad324601e80f724a1319608195d6926f1604632438d87620e3227bc0fd0df61bdc49b84f68f7f185430d95fd2c89006e006801b00e2200c2194187823a061a281c6cd0da62be41eb87bf0da61b2c3668af905fa240c3608502908b0f0c98b47bfa9be212c17e925b234e0ea4c0682050c2e2a4ca8c821f2ce22bb43df8af715f629943e68a7c8f7f1d4cc35456585ea0cb2069c2191089004610587bf0efa034c00880130ac9202e24885872c6a5eaa39ac3cf0e6918063f0880b0c01321e0b595e098f70764b5441fb83f65c8a011c637077e008c8c44c798176204c3e493c9093d31ae2cc97150ce51e064b8878103dd319e16396be98b310dc0a0803898ab051401981e0989300f40218e071bca1bd47014c4787b64e5ca7f4c418c564fc4bfc4c239b26384c2958e088943027c0c643c7807a010c246862d09c612820efc64104720f1cb6581df2d8516ee31892ef257e010402186b90b7530869c580d4844305744c596252381007e00f822097fb007c6764be3803e4a125ddc01f2b8121be00f886e971f007c9204b7d803e60da2dec01f0b791a4600f869096e3007c9d449dd803e50ca4ecc01f2ea90bee00f82fa93af007c94949d5803e58224e9c01f2505273600f941e9397007c9884879803e21e24e4c01f2631271e00f93129387007c95449c1803e49fa4dec01f245926e600f9218936f007c8e24039803e00e2047c01f011d0e0e00f8382936b09441268d56935f09441268dc293530a1411d8239031926966fc824f2111) (ReplayFast.packedGroup 6 0x5814944873d2c160d5a725c4051c953e365e68bbd0c56498c3914d81831e06446c04e4b8792143c725874f0a1a5f041f890050ae202347c650058a1e392c28697c107e202247c6c6e50e96304c7c64e4b8a1a143c288873d0e72392c045808d090e12042b69083080e0f24200840510f215442ba97292c164012725c58b0cde4084283874f05792c4e8278c8b1c9630ca4edc9db16262faa810c3c920412c4e5898be5031e2fa2810c4070aea118c286850f0a2215443a7952d0ae210042028173200b2d543378f75250a2e54927927522be2b8a7b5cb5512963dd480592849bcf3dac8108081200a23ec1868de6a23b04fc18e900ea2032af42f78ab6943f284451e83b1143d40868108f6aa1f7552474550f393d213ac4f750b78e9e238a857c6bb2fe542460b391ea850f184c3108286a10715c424297c0a0ff51acbd68570a0eb184c3108284a0b3055437294a29d733ca40c78fdc8ca327cc4f889ed13d619444fb4b8d8c2a2e32526c6112eb528ae13e9642944f19bc5264427a69e109a1b7ceb906dd28963378a27145613945124dbb9dde36ec0ca8fb6949b55bc52644638902118a82bc26526f540c67ba88d4a053063c70050219f66404e0ca8db4a01f05e499746ff8dca51e49bc86568baf08d49b544278bae4d3421385d08dfb1bf434986fe9f330bd41984f8d8c224b4a5e7c5a30b4a2f3a13dc27b26993e26362948e9e4341cc85b830d1e153a3e1f293de84f714cca3c426784f6099a155cf29223a44947c891231d1e37c423782aa9df729641d88a6a972b2e545734b938b562e4cc378a309d7b11d423791429d6b05840b38f209c7305840b38f1a9b8f05cc2b8808d090a0dac019815486d7595cb2940d79b223dac8318dc72056416472a8e3922b6403c01f816308de172406b424b84960a441b54c1d983a3b6c77083091dc538068fc91e728f936ae7008dab1e520c348414e69a20242441868f4a9c97058cad848fb9dbe23ec80b4e39a0c2395425990589c0336ac18583091df52f6e78790bd061a41d25e9c62b29da38025e6cbd317b62f32460c1611181380635d983e9b87059cb0d4daba0fe3c6c18790f29b23014c028804d1cd135e601f8043007a35e2609d653289e4a4a19cc3390d5e188494e4b6b9b564aa25aacbcb0b8245542349148965b056c0b38f8c963b014c71c49518a660af48dd45e988d611c47cc436fa4e23ad40ae8ee0802b493c55a400b9c02002c8108e4b002a086c87d40818cde2d5c2728b54801708643388c131d7a370c6c8836f061a093c00585f92501003e28785110cde51e4b3b83630aa21b941f491752bd6186427f86af06722cb46d58081001e17a45e58ebd26622542040cba104fe2e4c0408a3116d613942ca84eb0d622c725b5c66f16d52cb68098f5c935f17bc596400fa272439470790af135e003a5b5cae716ae1adc37f887b10ea20cc3af8c6716d62c927aed2a920ae3d747b54f83a05240948188ffd170a36b2700ce011f113dfe8d08f829c03056c0b38f7f0ce23e326ecce011bb13d6e028804f1eb536ae07d8daaa55336ac07f80f71b6923566098f4b1c1e23548484d6d807e010401e8d6c99d7010477a4ca1963633ac5314bf1816209fc5f88cd319be2e14650508da016418c7bad08d15e217945764e3b89024baa4a8c161172617a471d89511eea0c3c7c8529d8576488a2e0c46b0b812f2e2f885f90bce2f2a942d0e522aa3d2c7f7906301f646840299271118142362f7982090c72b9c55a8aa314f22b144318ae09f13056c0b38f88a08f1b9432b500b810228c4927908d15ce2ad44318ac49373085c105900a89d313c42748ab4826304c44dc4f6788ba4d321c4cf67205605748158fb320763ba4823928507114a6e1778e030ae14a26a8c97c1066938be0278e2e9ebb3d749444f7b809e3dea73cc0fb1cf13dae7b58ee8a2b7456c73c4eb982c23ae294ac15b2eba06b2937c211042e3ff28adc0ff22b5468610c8211042e4a3484050dfaca600dc0de94569c03381c3388e00a1b3144477450d5a34249ba6c5cd8b21b211a486f4d8b88ea11bc86a401589be46847258951002a362a7c1d28d20f100564a880151f054a4e2d886aea51b081ca97909aa34311c423c90d8a0f3084c10d9078a11b2adc2758ae09eeb3dd484891a121193dae76f86711ddd3d7626f8f6b0ce23d72790cf090ce23c8287dc0fd1efe41c48608fc5009e085423c88c0a00b405c338903086df084c186836e9bcf19c48024c139f123c6c88090fb20fe304c6f34427884e11726e1c1671b854a2e02085b508ea54ea6e1cf751df6370c8469091009e046407a8475043656c2944d05712a23d9a7bdc05300a23dea717c051009a38ba943c213043640123dbd42104461edcb294c1d983a4a16185830d1ffd33ceb1194131b312cee6798b3aa50700ec3a54e3b92a24a040268e3aa50300fcac8527f8436467a5f3ce9117cd49d69278ae8972719bc5c98bbd977a2b9a916c0fd245949c60b1816102b23d7a671cce30d5d435e3c587752c95408678790e521ae42f48108f849e2b03f487345e98bf617cc2f48bca92e33acc4b88ff69b23383c70090211b21352602a8d489e1b03ac6b28055011d392e7878f151ae23c247258f0ca4df439423a90d6a043086c8d04e4b82ce086c23a80149b5736ac07a80fd1bb5)) (q (ReplayFast.packedGroup 6 0x29ba77ac3b7076629aa768d1db06b53ac601780c69d4b041c99f43818702106a725c8c72045360e75298071d6101ee5c383af16c9002e005807b28d9331e66380a8851f0a3c8214d5b9c961bfa4cfd2e3216a267c76c4cef99de356a6bdc19f033a360a216c42d0322063c6b94b1d9af63b4c58e8fb29af73b4458e81911af53b468098ee886130c247904ec19eea00548b54e799eea385c0cd8f5280f715d403d4e4b9b2a066c6584e0181de03d46b34de78336377a6ecd0231cba3db400890149b8f027c1cd818c9b6b41946d2ce1103363d326a1c18f033a3f8a5fcc15902c63e3a5c9ca9914ae0ed4543446388c63ea24a7c6ff19fe2e4c0c78bf88613253c78483091de92d265a48c0e99df03ec8e34c6b91ba278259ec195032e37e2512c8271ae1267e0cd8da69073056c0b38f8e8f333e9c7c386711f45166e73c915a884f3c3c5ed879921790aa687390b122063e8c755829181e2003a03dc29100f619bc4cf851116790a46471807b8a1e1444213857b001619bc36c856d0ade162c27f829100f628946d282a91b6a35948328c6b1fe101ee39b807b19dd0a468d9800b0aa2069c0da810f0212040c6e38a250cde13fc4f789eb13d227e44f1859b0c5a1c5c41c8eab1a86439c148975e9b8f19bc27f800b002a61726dad58d13865b026d2c00b06fa106a6c0c193031e3cba677c6ff19fe064c0c78f30884f33bc21381790ae24d3c81095a71b02002c1f683fd1ae1145628a911c9b2b377c70b86711c213606677800b0cde109c4cf8baf0a2a1b9488e4d71a776411a59ec00b0aa2162c59e4d6b80f201d42b84cb199623c5a677c4270cde267c00585510b16238c59ec015145e2cf2658cf530ce23d32635ce011e99109e288842680f7042cac6807a974f270c1e5495b84e25b023b9d83121dd12161098772884f5e1400584270db21b041fe870c884f002c33784ff175e002c4ad8ba70d82109c242896f0795121633784ff0af61544a7f86110cc200542869325172612125d3c00b0d821b649c38ba7070a0fbc1ff8427104e411a5fccf170ce23d4a4adc3df12b528be8328f4d031e3fc24adc6d900161d1c333866912b6039c1be8d2c92b7002c36c87470cde199c27f856f0ada256c00a92df138609c451788a4972733fc37f818f1e99256e33786d90e8e199c27f8249036a043c084801519dd231e78b818f1f991bfe8dc902280170f7c00594f10b16002a242c9f913de27cc4f8862b0c8e177c635400f82ba0042005c00f00161d3c15e80cc801f1214ad3896f001d121600793c1090a1d3c810800f001610048d8889c890b003c24291cb113919466589762801f144400743899b020e2476b44638ca2231c0c88d708713066c6d242ab9fc23cbc0ca8df6801f0f7c85b86ff12b61d3c81082bd0cde267c005947908c62e4c0bf840b0ae20fa491a9175090a184430d8619264a07a428794490af24c8c007900b05560e248464b9392b619bc85b86ff0e9e002c20883e925352cf659e89ef13da15f44f546ff8e9e256c810800b07e210041e586ff2bde5b224adc74f0aa215ec4ad857511c61cdc59e496192c20d5a59ec9f913de27ac4fb89e90d664d424adc73900160f2c200850f0aea256c7474a2f945e2c746bd81911da52c760c7819b1b4128be7d98db5032a43624add60b0c42485a4a8d51926ae0d62098c6ad0261253e790830f061641c246ac26304ea174200ad24f002a138c562486387e21d2a3dbc04f16390be617c83308dc3014c0278f64874b010c01e8dd8865709cc972403b9efe468483882152181002e3a782bd001650fc195874f204219bc28785110016460c28694a1074a16b42d586a90076252c2c5873d24462e4c7ba8d40874b002c3a782bd018e028c2bc800b0e9e0af406380a30476528419585510af61cf439d83a50c4a3c74313827512b6162c85b841102fe218c8058571269e2cf47ba8c6a86571d3c15e800b287e0caa213c17320b10cae337874f078a10041e484070a1a143c005827726e609f41348271057a14448c194a1018e00b424b85790e76162c31295e3084e55247b542fb945e30a201dd58d0af2509c30a862301460beca6180c7010a304a005c03b302a19bc3a7803b00161edc4cf88d5269e15c40bf86610dc216b4288873d2e5215cc512826f1b560cac4f248d58016144401d934f0e9e51ac3f2c5750e6d1ede39e800b00764d3c3a7907e8e6f1f945fc8d6b1b2a3b02005c03b0e9e0f241f88405078a002a328c8c71d8d10b66cd819b1d9104de768894f1d9d002ea3c934f0ae205cc0bf946b20421b84286850f0a2219bc2a8934d2f82437c4a88b6b28f215ec37097290aea04dca308863201623542cc800b220220f441d842d0ebe2a2c4be8ace826f19bc27f91d71bce3d7201dce4b0a224f047258137200a0fe4328803b22e919467258d1f0cde1d3c4cf850d2f8204dc810900507f240c416b90b7057a143c28885510f6e371c39b826f0922118c073900b055642341c48650a06308e49b791e10d56513c94150059c9604dc1ef8a4d22e90e260ce819f1af504de28697c11c96143c288874f200a102c16b840f0e761ce439e81370ae615d42c58389065662741374389874a092468f87b72016582c8188c1d01020e22810c08d28e940167259075113a392c13f850d2f82143c39c90750d5e) (q (ReplayFast.packedGroup 6 0x2ef631c8bbc961b0efc586506fb0562ab282cc4571f612cd636694b50df12cce1b891be941b28345998b34a017571c04f8d1e978f2e5c5e34ffd8c6e1ffa7e0c08b285d332610a8cc8846f08dc01c4fa9a8925fd23b1c6370ec53e9e4f889f70bc227ca7d1cf3721f20c348454f418cf23d027c6cad124ae29b27a8c63f245d3d3630a861b0d193c0e5198d509c8b4f84065967b01461362720cf511c2a066c8354ddd9e26066c6ee4bb99fea38540ca8f5097472e8c2708bb89ab339046ac4dcd84320844105906e9ab3373414982971ab137366e68d5e9c8338740ca8e219c420a4c14b8e409c43391414a8fc09c3b387478182951c413c1e71582951e0d3a7674e847508d23a8a7a0c67f0c493c6e02f97af23d13c1631c8f049e2b121c3454f05845e1292760c65d09b93aae10386569d3303ec07a8ddc9c73121cb144d35816211d42348d34835f126c0d74da5a1be490a5f7c1f906ad2fa63a7931e913749cc44d4be580aa016c26a4bcb840200e25e0c2e305d2023a5a1caa9079e29fa39ad18b0e691fae3f58b42977b18c453145339576138456542db839259c20dbcbf317d22f945f681b717dd035e06b82db30f616ac2d683fd080a100cb998d5117962f0405880430b5616b42908cb919f632746a88d45042a059c0b68bbd09d6165478a85331a9d356e243947289d313a47914d2d88aa00e25cbcd5b1ffa13945cb434b9d56369216dce3901ae0ff4202840307da0b6c2b3856b12b634b46b285690ad6159c25385110a1a143c9e285872a4218448d1834a9a5b015469689cb267e464a16dc0d707da10141fe8e991a5a497491382db1e093a6606b895b07da100c2028e390a423a6429b85351d82145400a8db49d33359474c801520ca15442888f4d1b4a4864183907e9e0b159c2b583269d8300548328fa3245a4a52755c5951ea2066c70a4e998dc61d2273ccfa720da440c7fb4e718c56558ca604e3981ae2f06243866f28e50746324864715f9035e0e883f10802035c35486ad06b6035c0e883f10cde1aa430c85370e9615a43aa41d181ae1aa45d784870a2219bca998bc1016216ac2d686a5075615440e88d51180e06cc23a8e391f1a447464e4e3998da521462941d18cde2ebc24386190c3e14dc0e894ac944f16ac2d68a271aa1379e0c88c949ab713ac7fe4d379d320a4c14b8e7096ab3ce46fe81951fcd215e42b8f1693b343f47a0830d211d176e08395ec8a731074234844c89d3066c6f643a59bce3c5a18dc18f1e35052e42f814b023a3b1a13dc579092e2762097c4eb14b5035e06b856b25e604bc2b480d7090e1444337953309be13fc13d831a86973dd4290906d1f5239e429d91b486374f147ba906d1cf227cc4f489f9210627da13dc4ff0a1a143c24393252cee0d2c30886150636161c13d434babda021424393252cee54b4308861526ae4764357827b8a7252b2097c56901ae19bc3aa83f12c5e13fa06bc0d70ad213a48a585370a7a14342b5850f0756154409781a714a24e1c08183ef09aa528c357951b05fa2ea417f85db056a594cb3b900b1f1a45aa097c0d709d214f4287834b2892106206bc56909d2452c29b85110a1a143c33787550802101c1f8962f29ee5cacb98827b309e184499882fd069a468c5aa8ba9025e166c1e5900b213636441d2824901ae38e43b487a90faa3c147ba98691c1d13a6288850d0a1e15a48aa84e9294259fc37f8d372d4a04bcbe0905923b214e437384d51d8113a62b491550f321444286856b0ace143c2908d95074a013c65881591ab62944075810307fe0fbc42f87930f2e1e443c3877f1b8e0c1c01d875d21aa13a47558969052e44ea8aac5670a1e19bc3aa83f10dc658bc2c4827b309e153c22f93ab2da945460ca8cfe9ab732c46ad9166a2875f2c5825139a0c6063c7f7444990be11243cb511d87fe1c3278ac0530eca01c43d687f31e2941c610a821b21360cd48384fa99c2e45848a88eb30f06024ca4f80d49e2b1074a33844c9a6f253c6588d3701f63c5269bc7990a423ea25e4c22702952f0e08e955696cb2484c0889008fd72f245c38b650fd62f0a299c5331a6d440ea0c8eb2a20327741ad50fb855e0d5a86fc3f12c5d269607c89a49043165c4104be782c22f9a405c80b2325319e3178c66a1b305bcc5950d78c565f3a080c19b020142de1f19254855f029c1574dc782b2525a097c12f1b8d42d687d90049d7b11e475e4e8f8dca3a3a83cc21720f142c60ba967c841303f492041d38412074a232c22508c92eee02a8bba891f123cbbc42d180820b42189c6bb062542be11a974ea11b00fc9bb40d381fe034a841c64730c141fe4fd89eb13de160483f4ffd9766138c5cf4efd9dfa093c6bf4399873210627b9cffd049e36b26c7cf731b1d41fe4f589f913de42bc4f250598d5e51546e35031a02e058c76f50138222141a167c29701b303c406c92ab059d401630f861909b13fc62a7848108bd00ee946803a9f53217c3c887a523f137668118e5d01e237620c3c09b030d370e10b8dc29b9b0a546e64f8f8d821c3274ece9d08de3a6a7bfc0f921ad3ad623c85fe9c733ad471c4f6ba4de3fec1099016855f0abc8e64f358b5e16b430f86192ffd3c3e3088617056d3c167878f352b6a3c127b2c62b2e393d7601f92f09e43483433b4f099536295c54c8a871dca) (ReplayFast.packedGroup 6 0x11cc23d91489fb311cc8894e35809e013471a4f25a06a3f640c78f249be73f7c6f981951e55488e9118ee302ca40f288ac47708e24452911c16902c23caa75cceb9207540e6b968fde9b1b3aec7ab81951b1940bead58c8e9ff306446f94ee19be23f740c8903a96af3d5c72182911f7d215676481931dc101a61848de11f7621545ab80689f673f7479481951be1215642a824f1f753ebe0cb8ede9b43064c0cf8da09dd33ebc72790370e0640e276bd0191ff240dc7ff928b20812f1e7278f61201a004480c4b97972e2f1a769ced7032606747694ed79f66065c7744d819dae36026f5d02f033637aa8f4d5270a22152a812c053009a3a127e7c4770ed53c667e78f19031e4092793ce1f031e390a5afc5930b2240ea5abc30d14c616d4793408181022d5a5accb4b16bd1af6aea91e90d7902060408b58a427146c90952199e463f5c0ca8dec998333047f1521382ea4cba6ebcf0b1bae06547e34cc1967a3cc25d5c5512fe92e662bf8cc12ff12e465cc8b9109d62eaa5ccc4e517314836117871b2dd545b68b68f4f1c2615d40ca8ff2a40315f4272979ca24717948fa920f21ad40fe8918597207d47fe0c18578a3d7073c01151e789c2499492b51d7880a1a1a44dc3cf11365f228e9c4e1299d47361638e70a397192c90051c7891a18b441b50bf8aaa457a83bc6cd0d6623aa586c3b716193c4e7f9976920d12d4685f9077061a3c4a598c65510f9283650683bd076e2cc21c1c38325f2466c04740d9852a0362588cb1916222d4258cc3b9075e0ef458c47118aa21c4280bc0cb2fca03326ccd6bb0326067c6cc4dd59baa3f140c890169c8b19747224bcb8dd25c24b018457179546e631c91f6a16f1ba485b4b21a7ee4f749e78b208ccb1994b8242598c5e0b1c11682588f975e2c3e5921297b3410c6fc81911fc52f365e68bd896230ebc1d98b108def1acc37b4b838d9a1b545c151b585060f2a75fd7f109cf47fc9ee44a98d9a5c92220c5a50e2e18ac35985e50d9e60fc75f8889110e213c41988252df6172c33996f50dee082c22084e7095205ac3b388370f7608c411981ee895722048bc9261111220cc42786d30b9612acbdb47c38f86200239ac3af0e692d2e1de83b7169546863629758a33b1d3c94c45ef8bde4f0a4e8c497092a274401c5125a2563e54293912e886f1b1421b97589feb1b5497786311112221ca81884f104a3fd287ac6e904065d8a867c6590dd2597423f84bca183197c16f87532c3d427e28c8330a10f02ec09981a49feb17847fa982ca103179475f50618c561acc324983f2a062224443884f104a179442c8ff58a4a1bda7f0c6c123e13776334807c885b10b46ee4fb7845e4f8a7c9c3f1133d3d26a6283569ddf47447cc4ed79dae064c0cb8eee9daf3b5c0ce8fb69b033f846c09040978319745e097829b63565c6474d9f8cbe0b64b5048619e62410c0c78fe28e6b0f3c39a88609aef4bfc8114c9986fa349a626cc99189a066c6014bc1ab1a2f04b604d579b3e355c6d8818f1aed34966928ff49bbb3b846d681951f5935fe6ee901e9a3738347a4819b20c1346668c8d1b1b7206746bf4f2f99fe1bfc0c88d94838f090c18181c6939715bc2b689ca938715b44e140a3a87e031c05185789c130a5c14d909e9bef15e470494269bdf3f6479281951bdd01a67f090f5219e3e4c8438069044137866f08f19032a3f3a242d0f5224a3e4c7f091191bee3cbc0ae8484a0e341e48389081042243028a8ccb122a236528c5c3a90795141e372875107be57ac28351759a4e4402592d069164a3fca5a6c20d042e428a3d0c2e72f05061e04d80f3169a061c27087a0a0e308648384d75807e00f46ba50f1842e086487a4dbf844a07826d5cc1d0b2e36aa283c08b0106141a42acd7510aa36fa299d24f0a652cee59d90f09b8337047dc4e119b7a165c7084e539e5a08d4a944b3b9676394a878cb3b20d13a0e029804d21e2133c741516b837e61e28b0c0950136359a151d30f0d0619f4151515b9f72164c7fa515581361f4289dd6a9066926de4db94568c2b185430d868a97270eb45c94099aa32026288ec65d2c3e550a6afc0f701e2357a881c46d08f644ca87ec29304164cd2832ca4d2cb93bee30b861d0d15394e835859120c92e1e029804d1ca52d3607681872a0a504a592cfa50026384a176c65d05be0bb499f9520875b3bec1d683bb15592c563a99398947b33545754a1f947a287c1df83b71629287e59283b3170d01ee50f807b143e0edc1de8b4c973718c45cd50cd86e25d942b24e039c06104251eca3d219a27fa5a7c411169e105a862c3b709d9404604281e49ceb1b7c73a4f8b95462bac5748a611dca29e27afc26d0821129635d82f3094939960af8f5e800751c4732875d0efa000ca074f5f82d63d7a007ce7b203a395c8168f69001e40425c0c16702b63e2a5bac4fb09fa474a02fc05f2f5e45ca1cac3cf07292d3e1be8754962f1a8c8624b0f961e2c5c1dc8b4e96a70ebc5c04a2394462d4c1db8b74974719ac7964a2196e6285c52783b114412e5e5cb8ba2a1f3080c1ab4b4396862c0a04ccecb0571025e04c8097106d39ee87c80fb01de39ea87cd01d01e2395a529c0ef14a5437e0b5927e85df0bbca3950d586e210420e2d833048e0714196508f9f3a1182845d0a70f4941fe9cc86ab2339)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262c7b44495828a01d482c803881b721e43aa863f2a4e398493e865f046a42bc984969d261a09e406d84949cc31d54a9396a711f318fca938fbf06ad16ee47c85bb122937c61f8827f24ee14640df836a9b0f37c40c88fdc98932bfc58186cd20710aa66db8cef05525af471a8eeb21e249e4624890c855336b46cc8d871316085c7d7408ba162405c730841b04d209f485e9099011616b4596858f0dce14541544eb3805e00ccbf180c6965b16b424893e4855342c4a5095270b1e153427f85ad2a4e15cc28d85d105523d54266c01515c9022e73090b1217a405c20d827d04d209dc20c83dd2a4e022cc4a84a70922189426684c5294242c42cd95272176144428c851b0b8a41c46c484892216020c99786cb20721bfc3cc8cff1eea2cb4a188eb2a21752842a2958d018e023c0178157040a3764154910b15ce23c4a98931ca21734e42cb903b22dd42f680b90b1083609a420c83dd2132405ca9390bd312a433c32c92492a465a8285ed0172a4e022cc4a92489cc3405c3aa8e6107e2442c84c90bca217405ca93958d04d218fc2d68659249234b4afe84958b1e125479150bda02e1d54a50927d2a4e146c85e80831e92051285ec755202e528493e9527018e00bcb5350bb824e1282730ce612133021404495509cc318fc73085ad0cb2590c04181450a361ba48f14e61a1621044a9383dd01161244c4a8f51284a3bea045c58f2a4e1baca1d9527245a42648ed808b0106398280dcd811eea406a85cc0d7001542ce0878562a0db385c83681911fed3f7e13883ca9b6f3f7c6db819f0326368a6f4d02d032237a2611d0a518462b6a73cc6f50aaa39e26d3ca4d2165264e4c9836097b3369c5ec50b3a2a22c3c66050a5a2822af284cc2050dd60d7263fcc9718fe06446005085a70e106a7dcc1092eed3d667dc8e5d2c223d62831c1752a4e3b4282fc1290066347c13f851d06d5414e152905184ea042a61ccc391912063c638404588ee165c47a8044a07f40fc823504f82aa00cc09694daa07f02247684de19ca6546215dc94b05760904b1e44d7949a2e3426b4d739ae6378281ed5ab194140ee7ba8aff0dde40e65818a7f152a32cc5544edfa4463b7a818c51b23b60ce41b0502baa4e45fa6e2d1271b8a434280dcb7310c14056c3597569e6f3cdc0cd904aa01f3544aa28a329e332c344304dc58ce244c242ac8551e312fe65fc8dc4a013084c10d90989faf442c7a9830d2131369e6d397911f71369e0c9819f1b4d37b68198fd7032237b2791c6eb220113a67918ffb09d25fac87b44e989d240ca791d033033a3c8a7fdd2a320653fe6b1a8d7a9eab4cbc80781571ea93ca67948df1033640ea7f4cd512d5e2da27eccd43032e3ee26bdc28f1af636f40d08ef09fa711fc24185470d462f8a7e4cae700f65cd27a7c19b1e9d3f1670881911b813dc610689569db3064c76c4f599eda217c7784d7d89ca2d2a4abc15d12ad30de6be8c369b77165cbb48ff287130e246dd40d99cba036480a48919cba224480a4f559a72376415485971d5e43ac7d2829121653b2634786890cba140275bc191265939ce5868cc09c5b185c96d4d858cba59ac3464703a17a42ec7e28e730e0642e26a9ceb7061a3dc205acd53016a093c3e88e2c9aa7354c8aa8d84930b40c44c24d939eb206446c94d9b9fe60644709410b8216590a6b9cd73033206847644d739ae6065c6cd4d879b0e067c0c98d849b0f361c0cc8f549f7f070cb884fafae020b527d6d13b05053eaea938b789efb49f49b4927a9ef318fcb774f6f8dea589a78fc49b19853c0688a8fd89b5b3c047b78dac89f33f0427c932e9e03064c0cf8d9a96af063c5ab4ebb9d763c0470f82911e15215642a819d2d9937ae6f58f1e9edf06647d64f439c0a49e42cb819300863fa279fd1b701ee03c46ae4f3ba25a421488b86b116f53cce37586569e5726ecafe4ecf82d6058c7954e23807e010c7118f3322aa3b3a5a9c16316a53bfe7b58daf1ffe093c93c4ed799e233bc71787691dae1f54b5c82d505a626d414a8dcb03223efa775c47b08e644626edcddb1f92064480d4b5fa2422d7c81f400f9cca06a40074ee7842e3bfa76fcb19222a3f3c2cb8e059c0a3e14773927891f73eac47d901d211a3b7a771c3f12315381680c8e051dc53b6e0268da89dab082c10b90a49c0b00fc93c4cdd9c0a066c79f45e985aa49e43ea846b08e217a43ca885f1e75336666c859519b93b16337904f24f232247a04ea38b2e11ac7a14ea18a3e1a8c353917e9b530a5c8db4b59a3da4bc45a9c15d1d752d2e5a58b5316b135be6b78da89a5b09a413e862497cb2f9469684d49cc3031c018845e9b2f00fc0208eda9b133bac889916508ea451a40ac053009a40947508e611d362714751400980a2013c0048f6f1b123df440a8f789afb365c6be81911da9365e0cd818f1b4535be6cb8d6f03223b126cbc19b031e365a77fc20b1dfd3b9e01f80431dcd3e167d78faa9da73b4c75c4ef79dee417c23990509def11dc2389052930b40247fd88fb13093bae23b914c86373f4c18d902a9d23417c37a906297cf2f9c7488eea884f109c7c24b19a07240f2588c03f00823bda586cb1116322c32732c1691cc93f7e81e8ff91fbd48b601b803308be489e04581449dd740b40b181671dd54536238847922994526a528e60a227) (ReplayFast.packedGroup 6 0x591c61b8463085a0e2423d821700cd0016337858f0a420024008853717ce011420883cb04920014a168c3708c610b45b58b1d08ee085c16a87d5253e598c1c440058796092429b8be70a8219bc290859b000a30dc231842d163a11dc10b82d50faa4a7c2af85970b1a2e1c93c4005879609dc2cd82490a6e26ec5f385410cde14847c4907112ce054403785172a36001418d808b05aa1f543ef836d06d239a44ec86f51d2e3d1a045d0e321ca43742368066800b36442cd8be70116030c93c803f008200146cb8e1d1c363bcc3c08ec2818711e423b8f3c81172f9c061808b007e33aa061d0671309022e0648fcf011501be2cd8be71df2362440a925124f220bc47d808b0abe165c18d8bdb2bc101162c7853717ce150429083f110aa1cdc769942d282201140658b0d019a00bc58c808503c20d3c5888d9100de3b9c109907280df11dc7e78dab2bc1011676994110a6e26ec2a0866f0a4209241a98517069e36447698d810fb2362470280671632022c7a1807a8023163c0048011008a38ec0378411079618fc2b9850f0a1a030ca1685d713b60a0c8ec969d2eb2070480880e6818710441e5824906de19bc290859b0f6e030c231842d163a35e410b85e8818710441e5927d0f6e166c31f82490a6a0dbc337852104ee3be4bea8eab0186109c93c8ebd22723d2a061cef90f6e17a42e087030eba57843c8814b1aa501be022800907e23b4c2b983dd0b1e004471d8737285a5044286850f2b1a21541e6856706de15ec4b382ff1f6201bc58680cd1b6202148ec81e106922c3442a836f178e3c2475d8b57061101be39b80a1285a1edca08866f049218fc0618281064e0774103905d03f636042e08e0500de2b9c03d87eb0dde1bcc5cd93dd274e22045e78b4517662e24b7c8b9e80df1edc0378ebb0b76063c93c8fc680df2d2c0c9819d09c204da022c0090b1e01140378f1b22b103262cb808b2aaa3a8c23c846b031e3faa045cfcb1e2101be7508410808b0fc439b942d1da6504442a86eb0a9a3c6c28f86a70d8a0d7419a8ef91ef236048388d89161a38d458c86f516b100462b58180801315d40459527001200449c3923902ea158c0a292f301d6040c01a8033025201bc2c3946b0a32146c06494c506ae0d741f786e908c2135c1b585c30089032628c84910b0e05d40a28033006a549c145866b2cd24acc23092130ba60dac15a979307de2c34898908911ba3e5406490ab05a244aa06dc1750d2101be0088175028a00b401a856300e6002404595270b1e01bc1ee8f2280df05d40a28129005a00d42b18073270e549c79198950dd621bc1f7851d06ba1b1482f9519008b2c3484488dd22622dec88d40118012106c1e584190116011428c851b07ba0924a93801100de036c1a483510d5e16c42d686130c423eb206dc4cf09a237b4a1585d904f24dcc81d906c80df039c037808510f100466bb8cef1892036c253801106920d4435785ad0b563dd46a840119bda085c06c88391b2607fc00894311f8507fe72381911acd036e27f8f2e808b002420c83dd0012106c1e5808b0c7e106c022808d010a3b22022c51b10f20114037865d098e5a82037c58f01ce1bac041932e808b405467788790a3614642b985110cde0924a93826520ae492432c858f0a421bac17f932f09f208140ab8e2f008a036c0ff82d5312e01bc76a8f77041634e45018fbc83ff1f543ca814d1b25036e77b89b924f2010c01e8db2808b4bfc6ec400980120fec9c381750eaa051497985630206011477d927a808b549c28d8f4880131d54337808b2a4e01140468077010a02241038145006a00cc01680db07962c3420896bd205e14442b985190a3636dc73281ff052a00247a082ad04510a5681780e1048e0a544378f4108b3163c23097be83ff5d640f340db808a02240a28129022e00b410380850eaa19bc0459527049218fc06d83f103fe42bc14180e10c42144428c851b19de4cbc6788495274a08a42c785d308b1125667880892a4e02140a2802d01c233bc08b8035040e01dc04687550cde21bc2c7846108b3129c15482d50faa1e541598e6517023982159c2d50faa1e543db927902923a7416791031f2d0aa63db8cef1b160aa47328b8120390aa63b4875d0efa1e4467981491c6107fea93821d06ad036e1248089028a045c01680852a4e4ebcae38a4d0152144428c8db71cca0aa2022c7550116036c1e58b0d082215cc28c851b2eb207a414a804480130a2c6788f0103fe0acc0044295a05e1ba435783492e450116b5e845919e2549c2888db71cca40bc3aa866f008a0a2c77581ff056600241588f40801333c45b582d3236e1f4c3b8800883ff33bc71a91b6808b5af422c8cf12a4e14446db8e650eaa19bc0ff84a7052a19fc7758495009e3a0c7b080451f2112565b596bd08b23bfc8948d86852b1974817866f0c4a125427e8cc71dd65a24b5e8cef19e238d48db9279136a0a5476b80bb1b95125632e868a83ff07fc2c74459842e084483e41ff8a4233c4a9385111b6e399481796bd05fe1bac102932f09f2020c5b580e71dd6426c71a8eff0ed6165c6c340db8eaa022c6f8841110f21d5431f80db08b249f411a90af03fe5a7498797af03c911663aa80db11f2196443c863f2a4e15cc28c851b0c4a08ec69383570dd2531488084951f6211642c74e61a05a)) (q (ReplayFast.packedGroup 6 0x9967398cc116aa514c0c0ca2303022832100c2010aea0014022899f17b20f2c28c851b02ee0de443c932f0dd23cbc83697c115ee619c57742018aea0014022899f17b20f2c1f585190ae6146c0bb952709fe0de426284c710f2415c81893ad18924dcc37480db9eea41b2022c575000a011491c977707fe01cc0888e2d2e96036c73940458aea0014022800907962c3420b902f00d3146c19b4045800a00249998035004e00b428d8379008a21e4716886f2492163a022c37910f22dd402240098aea267a002c0050b1609a4004942d05a20fec39c873b05760424522858b0b1242c491c946b270e0d6c82386a7269a4d4c28f4009800a162c13482650aea16242b982d1080e0fec39c873b04022c348319239202651ac6b98fb300d20022100c27f1ca609fc91c93870402540415580351ecd0806823835706b608049a686a726a6594a168c00504d216249c383df104e5a34334873f1ae20aae0b7904e84d300142c585890ae609a4a1682ab0832104439c873b079634b44a585ad05a2549c81f42d193761ab4810988885570f7c00242698ae609942ba80050b1616242bd82690e721cec39e8411055613fc2888b6b0796146428d82ad002a376c1688c7d1bce2ffa168d6c520ae4cbc67881571b120b3c48892c0859f3a4416786f51c1e06447f742cf9c1606447f642ad95fe2a545728b0115762b6456586b72fc10aae002858b0aea099427f8b1d0b16052c61b842d172a0a5637a83888297162c2c4800b029509e639e841084d33794002426596b600120fdc46908e634c2034cdd70ce20aaa004caff161e37cc37a82aa800b07ec2ba8069000a48e40d380090af61d5420983cd04ca09a40848a5103c232c467f81971b8909a63aa8cc122a22dca132c4df2a663304511807b0c122dca105cd9d1a56163a0fdc009000a01a42ba81fb07de101c91c83cb041609940848277148a031c0188f8908762c5c28f4265800a15d4203800900d248640fd820b0af645b4114d15115fe1bd470b8ff7032a3d4a105d23928d6294406b85870212052cc2e41fba47258da0f0caff16e65cd20a5c53315c901a6002806927d618fc0348005021200240a58a4529424e1c34783fb1efa07041ab41dd877a0edc54341c19d625f54102414b821206d403a9239270e052cb3d94230c7e00bc01680a12a462dc414085ab03c9052e08481b500ea294491c83cb0c7e09a4a11802f005a548c4dd8b7081171f448aa80931b4501a62ba866f000a48e49c38009011635cc0e08b0d1bae35d410b814b1f6603fc0ee8103148a29445a98df308ee01a414591b7009e3632034c1fb01c201a401781e083f72eb463b406981c200c4073865d1ae602a431e82ab08761bd40348a9683bb2c346eb8fb301fe35cc10b8d750cde082c0fd804d1d9e37cc23b8da903ba37ba0fdcb0d0416375c7d980ff1ae6085c6ba866f247251ac29b850d16a638d40fd8def1b5245542388fda8417387c6ae81951c8507ee58681dd87f633020a5c1c1011615d40029239001215ecb148b0d25e605f46f98d7324724e1c4eb8b5309be375c10b8d750cde069c71a8cc107f60aac37a847b15ce167c41d875f02960a2c79f414b9ae637cc15586f51bde052c977906f17c107060459065000a4e1c045827f24ee06fc0f285b32d2615d433781a7001215ec26f92f302fa052c511807b141a19549fe8181879e41bc1de8a86829735cc6eb8df3055643c437a92c308f6180209bc3fb0f41022e2ba8005270e002420383ef079621e42b9808b026e099482b92490cb2163c3479239270e275c79941378ae6022c9c388790c7e0a0c30e8e2d25e60444054863f050638b41248fc1094e486442b8dc916aa0b3c6b38e2b032a391a064cd5f1fca3e5ca188e9481873f04979404590de163a002c5750012030c002800d8eaa267a002c00901861cdc00283cb0cba118c4ed87370922161c253824920ae020427d84c7097e33bc4cf842d042e19bc16a87d50f6600346b6873707e20e246ab9667186e15c42868157008a0b3c74e40c3800a002406180c9098a0434b3d813704ee28ac3aa8fe88193030c06483cb026f1d5420d40c98186001400480c9083609dc134827d1fd25b9c4a78c4881931d54061c0050922161c004866f0cba030c27d84c709fa12fcb3d9425018e1304124863f1e3a00bc01686a5016230e4ab88f2b008640842b895e303ca055c00b803b1a6a0112061c0050cba161c253800901864f841e58b0d0b3621540088ed3042e36c442a93e10cde032c066970d005e00b404182bd0c7a079c0aa8b191b022c4471a90df22523072061c00501031974b2e40058aea0014004899f018613fc06180050832106c00483cd075615ec1e58277145e3fa42b98b9701022ddc5ca8d2d0d9a1adc39a82f307ba19b45188603168d030e0028009133e001420d83cb04ee50b4124866f0b1e148400480c31cbe0434a918be31df25a2c233847f0d8a41c45f388151c9649e4aaa8e7b01e2396c0338e4c81871a3c002c5750009022e31f865f2f363784857406f8f0e3b32002c0050ea900460088f8503260674763404585aa49e43ea87b3001b014c026800d204a45247124011a0323c2c0c78fc6800b163c2908009000a19e47e080111c7614d4b458e390baa0214086873707e20f2c9d685371e65004633c867f1376) (q (ReplayFast.packedGroup 6 0x36dc3aa85890b162c3427f8ee1172a13342aa8b908143102ca9390b30a22405c6db8e650d0a0bac16f867b0d021d44586902f1dc21894aec82091d9638d478485190b7e02842cb90371f063ffc82092872e264a2a050cae9154629e455a876315d50056002809908160024a9382e7002a1d5439d9052802b00141738009008a15d42888099081642cc2b98d1f0af6146428d87550b12162c39d84ff04de4dcc15680152d8a3b841678da118162bc204cc0090aea011404c9017000a42cc5ec409980120014172856305ae0264173826304ea09b40228511058215ec063958d1d6600b499981450a32146c20a8c9f0b8a0f347e481e1262a34e4aa28ba1141a042c32687431446607444b88330cee19d429989cd207502660048045000a0b942b180818aea2f62022c3cb000a101400483ed07fa549c1708a25000a0b9c004840508060b5c1398511008a020480788e481030114002840500123f7c20185750a3209ac1fe95270a222c946f685451aca33c40b58d8920da4024c474045800a10140048fdf080615d4173851904e609ac28d85c504c20b5c27f8b2d20da3dd46244009800a0114b608009000a043c522840f08120fdc9c38a25000a0b5c022826d010200240878a4529422944201840f08120fdc9c392391fd21efca99827504da0d5c04c96990409026646a820a8103001400880458aea00240028403081e39cc00280090812043c522840f07ee4e1c51280050012100c16b84090aea043c522840f07ee4e1c13293e901c2133c01797092d4d002600280090aea020402287e50b161d4439d84ff1da602646d890512d81026613e8b7281030024034c5750041011600280090fca15d40088755004321847ec8ed91de1004617396c0801300141e5840504e20022002c005008a3ee400895272666405c01a8033005a04a4a5080c7010e0434010806907ea02042c4858b0dca252c22e8361269a5ada040d333005a571c013803502ee1d5430a851b265e21bc374845880d34ccc01690172b8e3ee40348416804301140028fb9002246fc999802d018e04340439099294204a40198035202e549c20083eb04ee04bc28d85110a324dcc34780212e820aecbcf845f068a0802010c1171892531437f879906c2056c37481491eea1e5c010877f12e100462ba8045000a15ec1bc80d9010216242c58b5b285a02840a584010e760044586967b1e4a3ae4127804d052e09a491181c101322c440698d8084d3002c156414b84d2028602280810b1650b45ad858901b215d4002894b0142100400884ff1da6052c0e0c015038109f66be807a83832bfc5b98f25049e2c6414b8b410aaa2cfa050c081008a162c5ad858901b215d42bd841704fa02844a782ac810307043aa808104d3036413441c1808a02049f080d9000a0dec2ba866f04d210040088b0d0ae659ec7928eb90b36360410c847905fe488c0e0863d2a122c4476d824f9e4e393a0e0d3e12cf63bec93d8f25002215ecbea868b0c8a19742c781c1049e0b420e0c6eb06f20d0c0e082050a9a021cc3242ff9d723c94337850d1c76388cbdf858f0a4214dc71a8ee91e4e45546d498511ead0b465418a55150a5d4454042698796105a040c0810eaa020406c8575008a15ec20b83ab04fa0284134894f15fe2d0ca50979f16062c0475f8aca8577528415a4269a09a3ce40c78fe68143043427f95ed098a26ecb23408181b200142b982690802020432f8f2d2d3d02061348005080215ec022857501b215cc050863f0cde0dec1bc95af01023de4bea965d2ac219742c7852112ce1bacb7e82bb0a2e3c6c16842bb80223b4c07f82491b02086416a87d508f20aec7118361029e364476f876900f628345a581a9049e3942168d4490a990206200837b06f2143471d80810b1e1bac29b8f79097a0aecb7e836085771a9ca96960484d315ec00280450aea03642b9868f014318fc1bd8379021a508c017809101420274193927b08ce11fc24190cf2d6e36441348401230e3d02134c66f0492105c3d083ab04ee191477c8e4b1a6e3734134958f112109a65738b390fd63ff45a2424f9c4238741498297031e392206cc0050aea0fd41f580d91e3108062a6858e81b315d400283eb0ae60cfc02283dd2b5e0cf4008834107be0fd41248201049e3b4c4308c4900f6283427282c91e0e350c06c424fa84613fc05084c52c063c7480d42018d1e0dec1bc810d284600bc193964d09f6121c23f84832ca624d42c7412f87be09a2022c005008a1034200812f237e05dc28d851904021ce499785ab2ac256ac83a8ca0840301140028401081a04bc8df87550a32144428d933302ee0fd41bc820105760d1412786eb0b1d093e33785111b6e549c253906518aa2c34b5e8ee105a220847ff8daf1eb6093c5b58db72d7a3c047708821206e3d84806804302be43f2168d10d104240d215dd05f265e2c348174201a666009ca938b750b1e1bac27c412f880210343f24045800a01140979527266600cc094820107e609a2100c045000a04bc99981290066549c100826986f21b944c94201a37e0fac5ec412f825e01142c580050aea267c91c83f307fe404c3728da70e8d04be5ad8045800a15d40228201270e5ddc1f983ff0222040c1329333006609a45868dbf224e2374533812f14c109a6019827f20be511c35185192a59) (ReplayFast.packedGroup 6 0x1d5400286c9019a032c0188ba9010e04f415e863d2a8100be148800d001e0eac1f893e12cf6166c2ba8005019a032c018802d005e392c7fd8217175228bc2a28083000a0c1c2bd858f057a05542538099002a36ec7898ef11eb2154c846402f800a2ea400286c9027a0af43088246801b00140178575113a0032017c57501d200ba123c5730c4a091c28f402f800a15d4154800f0522267c20084050ae60a847a0802f0cbe0adc312863d1ddd00be5b58463085a00143378d57060e0a545d2854306aa35bc149825d02ae2f9c0aa802d005d0a5614a8004854300142ba899f080a003c36485731e820a845d28543027a163c4a1805f2296147a150c0050aea0aa44cf800f08020a4414ad1dd0d560cc43758357027a18f48e842478c7a550c34741c19b3641a2007c291001e18740e041c3880a267a007c00f037f2274002414195fe155456c40e98ea2267a053d83305f2091a007c00507860a440df8323293a003c87d800f000a1b240df831d0a221abca4e832307860a441d580a7080a1d541ab86eb038601642ba8623000a163c07482411df6146425f81411f61097610b82d3254a0da2074c4a7038619bc677824700620244074824f1baa3e74102808d040e11843e8808b1c66001c74240e98386091c048803119de07fc25381c30c2e1b241838f9d040a5aa40468207087616ec23083690f6e1f74af0877901aa3a72053d49d000a10641ab821f0542070c7ce8204801f001436481bf063a1444357949d06520c8c1e185750c3a185c14883ab060e0fb41f88351001e39dc05382b1098e133c14a824701d23dec8f98ded1e5e41b428c8af722ba33c486f400f800a1b2435783510a2252742ba857b30d6003c04c41ff82ce07fa0dfc005078615d430e861705220c1c006866f0552355c4cf8401080a10b42318217037e029c1578d6f05260a5416987d50fbe097459b8be7041714dc105429581d6596c5b541bf800a15d4154899f080a118c200842d042e0034337830719de06fc14582b505a61f543ef829506aa2e9214ac42d06de47020dfc0050aea0aa44cf840519de118c200842d042e0034337861d0c2e0c1c0df8ba50a86082c5f38355238235643f087d705a506fe00285750552267c200842d001a0a441d5857b23ba1aac365833103c22ea400286c9037e0a5461b41bf837e4084286975903c50aa62ba8f9285230f2400240a186a2003a002c0a1000909c65a6878c848b0ee454c41c18c2e5c32002c1c127b60012050c00501420f140e080cb048a485a04cc09915cd0706050800529be5a920a5cc7303222fca050c0a10d5a15d40028621074e0ea41f783f1016b301c64e81911905003e6bb8ded0382003c6ec40a18aea00149ed80a1270e15d4002814b234e0ffc05a952702ea051418283a9047e04a205ac0a1080e15d420180b5000a0ffc1d593872472052c8d391a50af6496c9e5812913ae454406ccaff16022c0c5338a7f0d9a2cc2050c575000a052c8d280b5014248f439b83a30d4e1aac182932f2666380a050c005016a02843aa840101b209c213ec51b265d09c605084010aea10b420284630296355c05a80050eaa1c9c8d2838724b63a3c47983d32a321fc46b687df04e242e461b92c3071109c610b80b50aea2bfc4848ae514ce2a5453f82c506ce1da4233855b256a30da050c0b5000a15d40a580a081b705ac7e28f6d002a413408e87248143267ca9391a7234a496c90b861701421064094821f06ad02864cf837b0a364cbc28c86e92346036c050426b9b325af2134ca4d04fe2e3490181e484cb37a47ea40b596b602d2074c0e911ca4bdc07040b5800a15d405a93da841336b4bca41ff82ba05ac7b4413da48e163a05ac1ff000a04f4a9380b50412163a05ac13d2a4e07fc00280b504130bf4375917e81932b7c2aa8aea8117022c74340b58cba129c09e95270aea00140ff83f1234e100420283c5080e0eac33783870af6496c90b82fd22fe04a41ab86170d461b2c0428089040e408491295190152051477d8cef0a32045c25f85bb03c2205415480c9049e02d47328b81205902d615980b50e4a08240a4424f9bc63f42064c0c9049e05741b380b514ad093e15980b513161c94104c797052e3a7492840c9819205740b38f6281930acc0648d8f0dea001c899413d8aea00140ff813d0b1e15cc1f891a70802485c17e8d2727ea259c375824522fe00e42a08517085104f62ba8005242e185c92d865d03fe101c2028401085a0fc41e2857b232608241058c3717ce1a2c23182171aae19bcb0a84bf071233bc37a92c3254e1f846ac82970fae546416a8d6d027a358a105cf152289082617e925b080e100421683f1234e0f141d5917f02521b2c8108c370712080637a81e083ff15d4002814b03fe48e49c3840307fe469c92d92170252275c71641ff829600142ba81ff07fa267c999830530d60ea20ffc005029615d48d3841905d60b7c4cf9527025107865408b0714d22cc458241c19b2607fc1488fc30322374a0bbd58317d6323c0d08c3282970f5c002412f877a0efc52b412986ae545410240d9aa4e3a3a050caff15de5c5c54a8aef14ce277c580409995ca2ba47b28aea808b1dbc1e8402f81c203a42c382bc802b37047f94009805e0094016823b16e100160028009008a02642ba80152166405c2b980a10a22)))) (q (q (ReplayFast.packedGroup 6 0x5ff4243861f19aa137402a81070d521a941c1420b8452019e2d685af1a5215a4bfe8247090e02c402186192c6a508cb3d95332a4604344ad8025005a024404e856f094e124c0478c3904162f0469a8207009a03c438495e300ce3082127ccd318e2064c6444247848e34a42b482651a52186479a824f189a33545f483d4849f34a41328f350b5a16bcbfe942d049e1c241338bfb00061d3c1ea4003aaa6019c00b80b10856566466a8d3d19ee34cc6a68c2718d212b410d800284cf09942c2424f84ca34a430c931f049e0f52132cd29045215a469482650e9e163ca5090b484cb4ecc11486a90d4a1c3469485750296528485a86a90c32163c1f58746849f3cd466a8d4e848f144469442298aea276a110cc85191e2fac5c28c9a84173034607818f181108260b58169191508065c58cce83ff187c2d885af031627520f0c27708c906fe600819f1a1106161f583a8829736c4acb8c6f032e30ca065d5ab205e2fac0cc8c6e810f01e403985088003003400080050d925274a2493be806304ac250400196b600145d4800d000a0004a50858f0ae619742608087021a5efc0038f9d04ce118401880ca81b747742b283570dd25c82040ce1903423552000c00d000a000417382df0102033686683710c7a1b248668565218e0d5c3748c7a81030034000857507f22f62000c00d000a000486a401b801a0014003c3710ac900060028ba9001a0014364801b0aea146428880070102033418f86af20ca5d648e88d891b6e0fd473282090ea22dac1358217060e3e742c784a7000206fc2678043007a23f47038dcf0b9237fa000c21706d21f743bc87e11c5e321cae58c91000203546b040cd87ea1592003c3d7000a006c066831f001a15d42888db701020fd473282090ea21464364826b0cde15cc3578f41042e0c1c5d483511f3a0f741b4858f2cea1f743f084a7098e3dec3bc87d719de0b54ae582493066024406a8e37000e3a6a066c00d01020fd42b280048103003404040c995ce26b42f089b0803700349e08004801b001400685b10b56006c0648a45270e04241e481e301b5032600d83ef001a1aa400280c90199036e2d580b108560f24201840701b32cbcc408a62819b003400d8005270e02c421583c907fe46c2064c32323b902d65fe861f0c420ba416c8575016a039c05740b58b0e569a050c6190c26082a045cc9d18a6063c0cd8c832fd6301a033c0671916057462b406782b6059c62e401b801a02c4021842b0d52186435685ab0b5a0eac00283070af60f24033808b07fa10141f6987b0e8e0cc41ea8c9d1aa233ec65c8b2f02da2f3423a900902ce006c5ae872303aa22043dc851122f2208caa692610bfd022e002806701421d5420083f1011600342c480c881430034354861924d6019c00283c9001a0eac2bd80a12cf615d405a40a18b5616b41ea8755175e354457f8af7179a2c9c366875a8117001400686a9218e019c00283c9001a0eac2bd83f107be16ac2d68d511eea0362033c00d0c32184c4c0868b011602842a08537001a03342908bd50cde00141e480b10856187c31085ab060e34d42ba967b13b631fc1948bfd194202bc0b6816925f60a2c0a58b8b00ce097466f40cd8b0e022e0068bd50116001405080c9ab4e0f2435486ad0b561942050c00d0d52022c863800481170034309861907da0fc4344400d800a2ea4006840707de022c41383ff000a4e1c9dd896f0dca0aaa04ccdc92bc1022e2ba800d080e0ffc201800505220eac36483070af648e4471808b21620c74ad381750ac61abc97986cb0142026406681411b2a429406485550c922b7443e8a5e819b3fcc7d29107044243aa050c0730d21022e006800508060ffc203857505220bd4471858f270e48e400286c90af60cc428f93eb011658dc8b682292431022e32e868f0d12447431e962a805f14cc2664015a7ce371a007c6b32245003600a840507e215d4002800d06520c74191800f05220eac28885730a32001436486af0e721d547a0949d005e4f8406680cb010e00c449e9193211e5efa017c0050e721d547a08ba919e22dac39c87550cde00142bd858f027a129c3138d89005e028412796c51baa036c04584cf04ca20847b986e11cca49e206dcf6b0432165c882408b811639944108edb1c9902862c78b6b000a0c1c2bd907903fe028426795e100a6013c4888f9b0dea3e7a050c1ff16d60c1cbdf843d1f3a0d5caf0890103d6486c490402f95ce2bac5748f9d0ffe193c57140158aea00140068329063a0c8c14883ab005e0fb44ad80050d92527428886af0a3225bc365857b014237b4592809903c20a2c16e896119e2080400a8e111f8a036c6b290a51eda3bdc80381850aaa084c4ab420189fe46ec25391931cf2308a0f0c57b01322c9436582ef03c23f1499640a18af60b7c6f68b25040241b2017c575000a0034194831d06460a441d586c9083200bc3a086ae805f527420c80050d9215ec28886af0a3200bc05094a101d23cbc06c40e9898e13fa050c419000a1b24183857b0a8a0264050859b1a7207fc6e485c31b1216ecaf040d987ba0362050d67b014100be01780e90d1d06fe1a886eb2bc2163c2678f7a81d3345c20c402f800a0c1c347967b1bda33bc6bb8cf1042e07fc2a2906d233e0702006c1bf001a256c002837105220034007802f0832) (ReplayFast.packedGroup 6 0xaaa110c0032b46567451941e583b6007c28886210c260ce420d958b05020794b3d80d883cb188430982810c321a242d58baf2a8a2efc5e28b23077e019a0edc01f0a22079400f81db0006003430c86130d161fec0fd840104120884b3d8575052a08240fd80b1008610ac31086ad0b563b8c19482e10402494c65042218802184c30c868b0cde02c4021842b0c3e188435282490792549c01d80172aa63b1493c960d18b50796001800d0671076e001800d016210ac523833919be326c691840119f2059c0ed95990ff634d20edc16d0162010c4519252803f26ec00f817d0c32184c0ed92f30d15076e0ed89bb003e0cf4050967f20e9076e00f8003001a101c19c40a18d5a16ac2d8832103cd007e4dd95491a6a0b3c00180b10856186435685ab0c2616c43528337003e473c13c803b1e2a1a2c05095530442079c0f290752042161ca91401f93760b3caa48d3500061864309817f14920d0478a868b0142007c65d82210522558411281da8443005c30986190d16000c05880430c421ab41998281000a59ec11082e924a50d06ac3833d80061884356861306660a040028a4719be344465b93ff049a27f219bc3390aea052a167c57513760cf4aa48d350006003435486190d5a184c35282cf066e1a2c05082771c72272219bc33900061d5452382bd2172313c66f8c9b19f2320410388bf02c6241a167c003001a0ce44dd85510af6186431086ad0c260cc4771828306823c5434584df2a460cdc2c582cf07a90d06356833100061d5452390b92a7e285a19ec003001a100419cc0030c32184c3449572866f186431086130506202ca91427984f21d52169c6210d5a184c1694327ab160c22045c003011655ca0d7cc05035e3202191c2a901b10c8614891ce863b02c46a089a5180909ae64e8d150326320a063c0030c32184c51440858d52186431086ad0c261a94ab08281018e4f84042826b07ea0d82168c003016216ac0268c25182e2714608421d857a08741ac41858c421ab430982b32b160c8caff828303090ace00186190c261a3461f4265b0f61ab41fe83310565000e00182651a5105e668680b10b5635346018b851969000e1be92970005019e0588ca70b6a3442001c2d106fa1ab4001831d065a2214694806702f2270a18ec0672a4e0c7218fc31f0436083c65e431f99f20834665431d85a20df415242478b5616b45098a15143654e49088a1680cf0df4168989d000633a43568331048e0b0403387530e9e0f542d585ad1426285450d9539142e193c5ee431b84264a02184c287060b02c42d58d151aa2301c5c28cb885ff3454629830f19710be65978a4085a334a412385110e12000c35691cf05a2121c2d585b105f2079c83a87532a650be6058842b1a52091c352870900061ab428891cf007616b42d795d52ffa0b443a98d290e12000c6748d35090e019c37680b1008657b42ed953301d6099c110909105764a0461d42d19a5214446948247016210ac30986190d1603fc001870900ce1ab42d585ad0b6216bc35291cf00765754bfe82ff03ca087460d86ad239e02c4215959905f2567c058804305a10bfe69482470e12000c35691cf0c261864345806719d20be65078a17142254e42758d4085df49e4128c24d04a22fb2174c16102b630b2172c5ab0b5a016445e87fd11710b86058842b0b56014cc3a88b685a70cc48da40039a52144400142d18576494a001c2471a5216b42d780030ad25ff424384df0756186430f82d10af61d4ca5642d18aa2019c2d582cf07aa002c3a68a3b1482293c2cc888325dd0b3e2d582cf0b5a498451f8a39146a292c2cc86d50d724d7a167c89311321d7c3b08599146d09de13b967a80070df435486a50e1a101400142c5816210ac08d88c116250aee0b082ba8007000c35486a506fa1c3435683f1057a08741bf42bd816210ac35485ab0b621a94c468c1280071aa4352837d0e1a1d3c15e837d0d5a0cc430985ad0b5e34a435486a50e1a15a4bfe862107aa0fc42ba8f35058a0f2c1418bfb2942000a162c2c500aa07fa162c6ad066203fc30986190d16019c37685ab0b5a48144f198712a6a54e49ca8b0b19b20a5c6e18c16857b0df435486a50e1a1d3c35686a90d4a0df4386862106623b8c30f85791a52188430982830ad2528469490b50b1d0aee0b38c3a8567188435683cb07da0ea206cc6210c260a0c058842b0b560362158c6190d4a460cb3d895b2f050abe133955d18350ab619695270549052608e81488557321458d84c914c5088614380b10b560882154c0b108561aa42d586a5044a0c8460942a1816216ac5fb8ca723aa344214ac16d191203dc5f54291816210ac30985b1044a4e8a07fc16d192a03fc64441fb83f602c2135c33d067108061008b8b0422328a104c20916de325a133c053009a307a0c2c1850795019e694806704cb091c20787090d5a4e1c1fd87ab2835091e35292ca80cf34a4288806684531d943d688cc841703c46074067848e019c0bb96350295019e69482290e12019c1058c4d13b6091c3568265066262743a785ad0b5e34a42b497fd0c32187c31085ab07aa335426e8ea507920fc48e882b684cb16b42d78d290ad25ff430c861f0c261d3c1ea8cd509ba015475281ff079610141f88e53215d08a6033820b189a091c30c931f07aa16b42d78d290ad2)) (q (ReplayFast.packedGroup 6 0x509a033c01f0c26005c03281430a22100410486a924960fc401d8295016210ac31085ab0506328403383c3040219bc05880430c3e18842bc87b524f602147c595c31a3a164c23a8cdb1db63092042c0b10086353465a8cf71a8e0b4437a8cc880cf1aa400f86ad2055019600f8017000618643098689193a14446a78d511a96164c519403b803e1ab435280170d523a7ca13401f8076007c0878064803f019c01d86210b56184c045828501422fc41508251003e1ab405083330c42021458683fb0741007e30c86130d12007a032c0650075027e30986190d16000c2d585ad175e0ce457f8d4f1aa234545e883b70531022e01d810901b1019e01d801700ce101c00180b100861aa430c86ad0c261a943a283390d120c8c1ea8d4f19c6314c6a88c0719f611d40d98a3301ee06540b185810afe320c3f18ccd00a21da4928877d0f2e588c42f8c2b177631b2033c0170c32184c1ff8109020a1a2c0a18a51056500ee04f808b02ee00ec00186ad0b5616b4057989d239e33a41438a13142a28644fe8a1b00ce17840d797dc815f00ec04f808b081605dc06389bb015e6274184408b807610144c0808a817b353c64e85931a95027e01d96c1002e00ec08282e7011b000c3548619016a01769be8754807702c402186210b56184c0bf803b050a05dc14a80a105222fc4150825114c6017423a81b303b616d43378bed186a0b540b087d3017a555202ec251196e313c60293ff042201740b087771cd502162d58a63000616b44fe8a05140217849ff403b8d5a05fc04291cf013e0284805817f013e028408286130c321a2c00b85ab0d5a02148e783350d4a1aa4058842b182602342d685af0196000c3aa896b2b5e401422f8bb72b0a566407f803b0296291c1628c80813f0214356817f239e0a4467486210c260a0400b80030c3259ec3458b6919be35346888d41196e313c1268595033a27fa042c0cb002e1aa430c8613010a5584082868b238a0fd43a5408582fe032c00186190c421ab4309828105220cccb3d816d0d1602140a58a471a22313c64093ff2c8102165fd809f010905fe06586a90d5a05fc15483f1043905fe06586130c32005c0a1868b020a1884356828308020cc416981ff1dc5050e00186a90c32218c3aa4105821a0362065c0170c32184c35280cb020a1a2400f80a1230641d2082c01701960ac4c31833881b3005c05140cb8c32184c34680b580063c0c6a78d450b2a327200fcd51000602c421586ad0b5616b4597833305fe2d9a00bc01f002e043c52287ae802f032c00f810502fe144400b814301b2221400185110ff60abc06c9421060e16ac2d89401041234d40588043016a1a1452382d7193633e42ae816d063e578205ac003144e553457f80b50549036616080d90d0a07920a1c0cb020a007c0bf80172b16102c0a1958b000602c421585ab144e0b9c17c4143acf60c12082c0cb02fe005c00f8003016210ac2d585b10aea06dc288820903f65084a008223110a505c0a189c72aba04146a4831f09120c742678a472d26039a0fdc6ad05590796356832d0006291cc458246836f032c063840b003d032e0018005002e007c35685ab0b6215d40659401065a102c13541af84a630120bfc17f003e005c09882c10d5a06bc342840b239e62746748246835f05fc00f80170d5a06bc0db91cf313a347c18241b7803e05fc4dd80af822602ba0d7c6a52cf60b9c8c1417f803e005c09880c702fe102cc4e417f816210acacc813100061ab42d585ad066605fc67488ab1432284c50a8b1b0bc205b415d8c4f196e0c6c67c417f8262102c063413180061ab42d585b1000a05dca008332802f007c201801f0006003400b83fd0a2261ec20280d9800602c421585ab2a9a2cbc52140af890e274a00bc01f002e15d413240178aea007cc3d8003001a036416c8b6d015e0344c4282e304921fec69a82af0162010c4dd898f02ae05cc0bf8017026206dc456876481b3101404540af8006003400f86190c2603642ba80af23ae291a06cc003001a186430991d701626264bf5987b0006291c1fe8c4f193635046408cb7185233e448b804d04261fb2057c0b1189e326c0d78d40803f007c057817525e6036400f80af0006186430985750d161d5420683fb02ea1aa430f972f2b4e3b420edc0030b5616b45319867135e2caa06cc01f015e05d4979801f015e144430986190d12000c5d78aff2a9a562c85880d8815f007c28881e503b6007c00186190b56184c1558279041219bc34587fb03f6082c133967b052a0b3c8e8950f07ba15d430f862128562ff4b0a80ae859f02c402185ab04020b845f882ef0541099e30986190d1619bc05880430856187c310824920ea0a04a118e9f013a099ca8783dd05d20b3c6448c0f01e23b12174c5ad040e5bf438342cf82da02c402195550ed2334c6678c71182a1ea4a53420b8c26186400181db03ca0aac13c868b0ff607ec3378209003e082cb3d824f8aea032a105c0b10086092483a94231d3e027412782671a4649e4aaa820a855707940ed801f000618842d586130b5a0d8cac5828105220aacb3d8bf10542094453182cf140e28145008d2126d90b3e3108613050216ac058842b0aea40f2155c0030c32188435686130d161d5439e83a10aea08845238d112b12287a148c6210c260a04058842b0b56) (q (ReplayFast.packedGroup 6 0x47c09087ad086660b435a86a0884f069c78b8e4b074a58d402490e6874f069c1d382871d02392c1d29635084e439a214d08b23f1109e2c9816908ee157c94f948c84d7397ca9b865d04d5105e0b7841725e6439a20bc2871e2e05bcb3e8ddf148a040c740841721860cfc1a183ff21a6428c15a90d1053606844f1441782de59f46ef8a4502063a040499239082e03e4213877d01a9109e1438f1702c605bcb3e8ddf148a040c2a280f9007e113c87744179d02129c257905b21da053c2a09328882b09fc5268b8d1ca5104e04d8e8087e30c9494443eb89365db46ef43d5897e4d4a1c1c1a7082d0c3e07a80ef0706377a134d0d1060e0c3c1348dbf20f50f4e2ba90ec874f0a1c1d343d181fa03d407790e71bbe552c74043c1898e120cb0b43a7a9420e921d1c5751f990e6607580fd01c6131c873438982d2059c0ad816121d6430c7c382671e2d0e0ea508e8084d704341354003a84659eca9995230c7e000a1bfc1510dd615ac2a5437b8d821b7c970838286df24cc71e436d9c2a36f42c98e1286d71bc4afa410b8c3615cc98f40a18142042a1b4d19b267a270200ac01510bd0d8638b91b886bb155467643538dd60d621a8c74f0d4e4b2a1a7c3c323290d0693088590af64d2219ec4dd2002134a19cc00b27350ba61ee82e8866f18b4b744333a5a2546495b4331ae12016c5e5432b8d661b34b8f432787920c8e9e0828712dd0c869308af6863f1b740ff431d8bca2f4a18dcdfd03323f9a189c37101b50c2631c871e8477464495f85ee846f08ec11b43058d6653f217fd619223d0bee32e84d885f3548426a86632ff90bbe4de982500710ba66cf82e5849a4c3c93e42e38c9a4732170cff900410b661ef93a085ab5b54ba942d3842e4e0c1b642d1850e267a167ccdd20a9032e43f80ca80130e6420d40038006002213ec00304f904f6001813c8003000c00042c580065c62085c00302150af6001950a8577000c4a242a380060a8a15cc00321410ace0018f408563000c92442af80063d42156c00317490aae00185148553000cbb342a580065872150c00306550a5600191968523000c714428780065272142c00326e109be001826e8507000ca2442818006251a09fc003027d09e60018ba884d7000c26042678006584a132c00327dd097e00184ba84a7000c4374251800648ea056c0030159093e00196e6849b000cb4e4247800620fa122c0030a39088e00193c68443000cafe421d80065152105c0032a19082600191988403000c44e40a9800602a20ffc00325f907ee00191bc83cf000c31241e580061aba0f1c62b2f6d076e00194e2835f1acc0d741bf83e60a7a0dbcaff2fe22b2a0d9d261159106bebb0897a830b1a4c8fa417f8cbe5f12097c12f048a29aa0bcc003099505de095934b0a8e05520b6c4912dc5052e1e18964828f193c2f094f882870bd41ae41318d9e0362082c6eb29f103fe53e83cf154d036632397708197086499a40c980063ea2063c02112b6267a040c0811c9d02fe36686d515b502f600193f4816b000ca7440b19e6e37ea057c0032755028613a96c0813f349c791408d87621292045c655113502262438fd2810b0d8c5fc406784be45aa026c04d017d01961de831280bb11b41e0403b8c721a6a00fc21308b5005e08c95d08007005c03a893f002e007c001805b00b2015c35485ab0b5a614c6b58c63134e266c4ce89a10bc2570ca63401f8076005c012801f2846017201dc017000616ac2d688c5118622e445e803b0d664db436785e10aa253ea02ec003001a093a01dc1470006016c02b85ab0b5a22cc46188b9117a17842db401f8006005c30c86ad0c26007c288803b000a00348e781310d160d0201dc05500b63a2c00185ab0b5a230c45c88bd007622c200fc05d002e01d401380770c32184c0a3801f0d1601944dd81450d5a16ac2d882e7081632aa032c05500b63a2c00185ad001a61ec45988bd116a22c445782e51031007e00b81470006016c02c85ad003e019400685750442531c4814065802e000c2d688c51166230c45e90bf116901760018017018e003402e851102620cda02ec00300b6015c2d585ad028e55144cd80c90b6d00ee2f082fa803f051c001805b00ae16ac2d689a3137e273cc3385b6802f00ec00f90b300ca00ec00b80030d521864033868500b9019e032803b002e023420586a90d5a0fe45eb406580ce019400f80170006022408283270109022630c86130d0e02d2033c03b080600ec1fe8065002e019c0448685028502260018085aa9a02f45734067800600ec1fe8065002e560457384052a990196288801e8077007c032817525e6007c032803b002e186430f86ad0b56184c2d8868b0a2215e49c397e700ce078c042832d081a027a042c1430309019e1e4907480cb007c03380852b1610441ef801f010a562c00185b10c2602c4215803b0c42019c14293a30a2216ac0f38307040e474403280170eaa19bc04482090c42184c14282950c32187c2bc87b52b0a0ae40458f8b014232246458b4904b9028600185ab0b5a164cae181bf1f4d022e05880431a9a33dc8cf8d468113005c31086ad03fe0e9a042c067052200ec3108613050a16ac5f882a104a2298c00b8179003e14440429195143d021605895c30b26458a033c01f002e1aa435686a500ce0ca415e80892386) (ReplayFast.packedGroup 6 0x1d4c1748a79124e49cc44693471569008e00d8ae529be2a8c4f78ae9076e008c57393dd15d1008e4f794df15462ba41db8ae7111221240118a8f1c7e258c57081c90c6216e427685e10063012c53c4023910246bc8bc8889109e221c1738ae715d21acc4f794df15460edc366863f0e3223dc18382f3124e53440028a79079a08d432f9741056e4eb457181eb03f2193c93093b92e9a173c570852d234260245698439020e0dfc047401b95ca298400d8aa300622b9c574806f15c2008c53c89ef077e1acc1848889109232a4571864f2e923fd4547827915a5008e5708a6113de0efc3598309110245e432a84a9079a008c54783c327820a1c866406f94c227bc57483bf15ce1c9c31c801b154623dc31e806f14f219543ff857b2e8e28f432e917d0922079c21b885c80df006c551863d009b0944594930f3011012ea308ae280632b9400d82bd1545008e11681351569006e00d86df0046012c01893b1195a0aac58a404bad0a006a018c01b14c22ba431c89ef07662b848e886b928c64bb41e6922b15c5008e00d83870796008c3a9837d2d0a4ab484281e880472a3c00d8a6115d218e447a804b15c2096ca59401b94c22ba431c89ef076608bc1c387270e322b9c3598f8b0612222455a80230392006c0188a8f011a060c2bc917d28c2122c56296ed15c500c635986c91f3a0bd413c8ae315a6193c7fa8ae106e2427c45040198aa24c1200bc8250a46041456940098012408c20b8f87002e43ac0af804f00623c5c0ba90b10ac64bcc6ef80eb21ce00f423b804d21a20ffc861806f028a045c00c406f860e0ca404c404d8012408c0188f170ac6040c740817525e6439c07590b11bbe105c7c3801721d6057c1d5804d03323f3428c90db07d601bc87685910a4e12bc661406f8012408c0188f172162377c1d5804d03320e8a026c009204600c478b90b11bbe158c0818e810126005c875817525e6439c23b803d082e3e1c0af89ef044e013403783252186086c877406f8012408c2b181031d0205d497990e72162377c20b8f872fce061c7e640318012408c9c3801721d6105c7c3803121a201bc6ef81a113de089c03f83070616430cbbb90d307e603ac0818e8101260dac85181bd2a3209a4526945324da572203fc13313ca28b483f855513ed01be01890d10012408c20b8f871f72430c08c898b00de1e4a018c0092046105c7c38119002e43ac1ff90c300333dbc87740178012408c20b8f8702fa005c86192f3036a439c08181091d02377c2888f170232006442b898b0f2e1dfcb1184af07a500660049023082e0c5c7c340178012408c2888f1702fa105c7c392391f720ffc6ef90d103420df48b34009802e3e1c004807f21d5005e00490eb00323f3400b90e7006257ec876859513dd005e00490eb002e144478b809d1bbe03d401891f902021e9a03fc5111e2e02746ef80f5006210a200bc00921d600647e685111e2e02746ef80f500620e2400b8e81014a59bc4bc90ed21c201fc7c381190a5e2f2203fc0191f9a005c74080a52cde43b400490eb0bb6041c0708487025605cc2e681f900fe063200bc09d1bbe00c400c8fcd001243ac1c48093002e3e1cafd812b289643b487084b314a5005e04e8ddf0126002487585111e2e137c07a803119ca3384286801703ea455c84e90db0f0a18ec24c877901aa25a42be91f72fb5027601880191f9a58d487389ef0b2a0f4a018c0191f9a002487583890a223c5c1d2819d0aea58d4a5090d121da439c74084af0b2a2b146c28ae501ae57bc7c3948d0f2a566a00cc30f001243ac28890291e2d002600c89ef00623f3404e80090032165c873811f04d60f048b0812113ed047e0188fcd03c206b478b811b0326027400c90db08e610d419f811f1f0e024404d852b1d0225e4870419383264a420d6c009074600644f7800907a2064c86880190712165c8738277070206b46ef4381a846000c016922684ef027400c89f70326069c1c0422784fe31aa0d6c183034e06b43d387712ace092446e841b1b7e52545c941e183260e0a04ec019001227bc2aa809d1e2e0f4481483a2813b00640048389050e3e1c1d18bc30f221e948f28ddf013a06b20c9c0190712064c0f08ddf01ea09dc4f7828713ee15547c3814d0712089a13bcf17001209dca3e83a284ef07846ef80f500320e24b1f41e183c2064c00c855113de27dc2cb90e7284600b4b00931c83c300642a889ef0b2e439c13582770a3e1b143b989f0813b03bc740809d0731064e0c980311f9a0484a5084128327377c0188fcd012a048600c8121276627b2090c0190d8227bc2cb90e71f9a00242a88521023e3c5c1438f870a56438436d9674823f006408d843128f900c62ba8008803300240d380190aea35da00cc0090aa20e24a508e8101de15d47e688c703264344006803121ce165c47885510062439c23b86ed2942151400c803321de1c4c0f091fd20f500c6a11802d003358043894009834e43b400c85210a4e3e1cad3811f1c960e94c2480090061047e876859313dd006687685930aa20e24569801921c2152423683a7105a157c07e80f501de20a48738ddf1d022014135942d21b6129c3c14019a1da164c21e89ef21da164c56985510712339467083a71f0e109c5bc8ae70a32152c86d86cb0dc61b9c2398aeb15c6157ca9e882b0032))))) (q (q (q (ReplayFast.packedGroup 6 0x27e436c89f70d661b8c4f6857b037b5f8400d411f84620232012c025023d06e60128368833f009411b4199804a0bba0c9c0250e29061e0128df68287009413d40d9804a272a047c025174d021e0128c5880f300941294077804a2df203ac0250b7901ce01289dc80b700944ea4039804a00e202cc025011d015e3a893cc80ab015489e8597226d01562c9913480571acc315871d110e20944448833109e169432385e512f6457c3678bdf2dea00a4022867302d6122cb4188370eda0a340dc81ee8053191c2f280d929e619ca013c6e530360fa43728acf14ea605456480270e9e2b32013c64d0d6618ac00b915f0e3a155444488871586213c4128fa0804b006c012805500b6009a012c199004a01d4039807700f200a446c88ef1236248c35d88ba8053061c02a805b010e00a426a8057028600aa02bc0570052021c02d805500b2360a0c3c05500b6021c01484d5004a2d844d5857d133101660a187548053006c02d805512360164013c5dd0052240c013802511de015c485808700b6111a02cc8a5004a006c4778057121601d4039807700f2248c6208575076e0ef41df81bd11c100a6012801b1236015c485805b00aa17744b681930e9e244a013c96d11cd009649d895f004a01d4039807700f2244c491802711c20f5c02c40278d9a229449688d1196609e446c402584f2021c452805b004e00940148055000a2f940c3402b80ae009c0128029005626544c6899920ee26420ccc0571215021e02b8086830f360c47340598dd6066202bc941030e015c02d80550cba124426e4057830e074402d805700b248cc5b0405980ee089c03c807500e6061c2808f0d03a2246c452805b00b2015402b81e111ce360c494836f033e14842a4850d0a2235e41678d1b1a323d142388401033604646f58f711ba1067e03a8079003615c4452805b00aa015c289836f0b2e38348a9819f0a563afc4d341e180e601e40c3850111ce016c02a81e0844f061c03980a283c31d4c6c141878aea061a0e8cb5b00ea01dc0398079124506f646496cb11b1061e0e8921703c20eac0de81d105fa061c5ad891b00ea01cc03b807904720e5c95089231206244c46486eb0c9e1acc31c88ef12ba006a0f0d3db03a106f60de81d1830e2d6c48d807500e601dc03c81d10756248c48188e103c21b4c0a188d919321aec17983cd0c0507460e881e1830e2d6c48d807500e601dc03c89231206238448988a5076e193c369807500e601dc03c93dd110245e493092090b9a0f3c46841d18286229403a8027028a563439b41bd80b2212a0d8c6491e4106b62bf97f90641069631496da833b1414396419985fa4a820c9c6b323ea222c3b081931342003c4bf41938aaa48048af89888287016402b86df06ee050a0c3c05b00b25e3a099d2d70e45048632597bc823f464c0c581890922161c32e863d03ce0a1442e824308aa0bbc7528ec0820b1b74a5b4101b00a2c02070d1730679029e4b280a6813b0efc17140998c96123427184b8809719ac9854045842e086c33a4031858a0aa200dc03115460bf400d8aeb04ca011200dc03115462ba400b857b003627bc0258ae324c2224c3af897d151e01fe1eb834f06e24e4c1e1814b04860a1c189404b80362ba400b857b13de012c56997f711261d7c4be8f9d151d012e0188aa3002e42dc53c86e900362ba417e89ef04f22a3c00294b715c21f34a6f8a6080632ba44f783b7009609940bc8a8f00620d4457540318d7627bc1db801b0c56005c2bd86492a0613b436980308097006c31580170af627bc57380051f3a08040e887ff15d5011600b89ef0077080400240238ad2002a00bc01714f227bc574802315460edc00d862b09da2bac1ef8023154627bc57483b7003618ac00b8a7909da2bac01d947915c500ee00d801714f219344f78ae900462a8c1db862b11ea23c42768aeb27421b9457395eb08822b1200bcae900462a8c00d862b0e2e005c530822f00762a3c8c8808d1102060ca30804515c500ee00d8ae907d22bac00b8a6100462a8c324803b079a012c87a8ae280970bd413283e915d61b4c00d8ae9002e29840118aa30c9200ec1e689ef076e2b9c8308ad312f61bacc05401787d2005c1e482d7003619bc1ee8b4f278242c42b1810328a5005e5748a8f0d76008c55182f313de0edc00d862b0e2e0fa4ba0801715d62b8c0c186d30c0625f41c58881008b608ca2d401795d21aec0118aa305e608d44f783b7003618ac1f4974115d62b8c0e886d312fa540c00b8ae706fa01142ef8ae10d7e19047da824f19a9011644091791112213c00d8ae913de008c55183b70c5612ac7468ac509be19ac2488340802f27bc574801b12fa222442788870d76008c55182f30e2e179400b4023a9be2ba400d89ef14c20efc0118aeb07b64e84a3c8ae715c6191c840897b05820b1c0f58ddd14f1008e01182bd15cd008e00d8ae913de29841df83870c5623dc359832b0e3e0f34444888b102620cc3d1802314f24e4c5478ab501762e3c0c18987034a058427781b1008a1e92011c9ef14c20efc00d862b0d661c7c44487c92da22ad200dcae500362d6c575401b95ca006c025802280df3eac35e404ba9be2a8c4f7804b15a61b54393875305d229e436f806f147a1cd41568a8e80df1d4c31f88f7215a0dea025c279151e537c57489ef1546) (ReplayFast.packedGroup 6 0x38e036806b02ae16a42d385a5006a00b40a98e7f024a038c1458c3d094e058c6738343068e32fc0f887c50fe6112c6808481136d0a9e2d485a503e50a56153965481d30a8c074428d9fe2152a114c287027e152a0ecc74f0295021e364975903b2021a0f1c581033a1a4c9a841b18c5a160c36a81b1242a225c41981e304321234325881b097203c425a843f00a6204c1e388930ebe0674498894d0aae08a20c2c889112e0614926402380464672125c48d0c9618b4409881b106620dc251928f04960482144c0a1098a13fa13dc53d0dbe547a13bc6290e3e221c3ed88890f92212417981cf045e277c4c185ef2bbe0c542f885f31eb909ae5569739154209ac8d98aaa84d74eec3a883e100362aa42aa826b0b16457ca3c8aa684d31acc2aa826884d71acc2aa8a9f04d315f49a8424387be5c9a11cc3af071d08de17a86c92b4e58e415241ef9cae164472c41d18afe4964a029260837b5b1c44441939d32407c07b8db882970df436f8f8e8263228c44f81bd13f627e40e88889110e22043e487cf106620948bc823713c218e40c989f50c9204c44f982390aa2090c0f789e3045a0b1c772867713ce11e437482fd027e09a44fb86b30d9a5dbc73386fb0bf60f341b18359029607ac4f2829f07760d9c25780f3208a0962134c239026227cc4fc81bd13f607bc4f186e9046e278477289e705fa04fc13492d513c909a64fc81bd13f6064c4fa81ef13c608dc4f08ee513ce0bf409889f30dd21f34a5b89f0848704c44f9819313ea27e411b89e103a222244198c6704d108e611c89f9032627d411b89e103de278c36189e50f9a50d44f841ef826207ba11cc9f9037a27ec0c989f503a222048bc89f72ede08e40de89fb032627d44fc81d1110245e44fb82432edd09a6a3089e2848704c44f981bd13f64f141214131837a27ec0c989f50c9227e411b89e10c7207444409179110e20944448833109e227c45186d324c209a44fb86b32dea17940988bdf0dee4cac0b58673059a11b429285910ed509a6134856904d21b740de89fb13f2064c4fa81d1110245e491483cd046e2784444884904d6279c42289e50da2541c4f8426b837a27ec4fc81d1110245e40c989f524c215ec2d28649046e278431c8889045e5e8c24586c313ca47fc0464269837a27ec4fc81d1110245e411c926084a715a40b98294832706f44fd825313e627e40e8888122f248a413489f903a222040de89fb0326278c32a825313e61b4c8bc8889109e5724930826b0b9e07ac42589f71f4e27e40e8888122f206f44fd801b185e15fc4f5802513d909ae2bd89f903a222040de89fb0326278c32a823713c218e4116871904a627cc2d2885b091610f425889eb1d8260a4752857884d309a44fc81d1110206f44fd8253111e27ca134c1bd13f6094c4f989f903a22224427886703d6064c42c86d3110245e44438825079a572417e884b13ee1acc37b92610df214941b1835313d9094eb9186e9037a27ec0c989e3046e27844fc8ee513ce094c111863d2a3216fa129c1bd13f608dc4f0819313c627e477289e72e4608b432a89f123a260f44f2813513d1064e0c981ee848727ac2c0801a847327b40f0c57f0035064e0de89fb0c9e1b4c4fc81d1110245e4444884f05be006c9308581245215ec4f583cd032605b421e85cf301207ac7874193837a27ec4fc81d1110245e400d92610afe27b42c089eb2326060c248823713c218e40c982b3045608fc4f3808d04f227920c9c1bd13f227ec0e8888122f2006c930857f13da16044f584fb09fa0b7c0c989f730d606f44fd89f903a222048bc9229079a498416f8889109e49140f081eb0c7a5d344f842378472278c11a8237048627d431f81e0848708e44f189f903a222048bc81bd13f6090c914974113e5090e11c89e3046a08dc12189f10c820782121c9f903a222240de89fb0c9208e44f182350c560f34a3089f305ae08dc394884f243a177c0f584ab056e19ac4f54239a9be279c4fc81d1110246bc8bc81bd13f6249c1e789e52e4a1b5413c89ec846f27e40e8888122f206f44fd926113e6537c4f382272e82278a113c6550e6507bea3089f283c3006c0de89fb0b02093c4f541d1803607444fa81bd13f6227c45189e912624e2498089f113ee1aec4f281e113da0bd408241e18afe5fe444b88330daa19242758b9929925eec0ce80fb02d2086423d925283a307444f49685271227da0e8d36d13e106f60de83ab13f20744a6f832313c20eec4f241d193f206f41d589e707620c8c4f241bd8dca0f7cb9481e113e607440de858913da07bc3a889f483df27ac00d81bd13f21d3c14489f683a327ac00d89f903a227843a5865b0cd227d44f184e505c50786a3c857b0cc227ac4fc81d113c206f43a8874f13ea27dc3598309111212dc4f441d1837a27e43a8874f13ea27dc00d862b0d661c7c444884f106607444f186e507be0c9c4f281e12bd651e44f597df13e507862bd81bd0ea227d432689f90e9e27dc359862b0e3e2224419801b113e228c4f490f32f762f4c0998caf05960b242fc97a483a306f43a789f70ea227d41f0823505ae25ac0f596fb293627ca0ded46d0b1627aca36857b13f207444f481e113da06f44fb86c10e16006c2a8800b26a227d435c807513e106f62bd89f90d6606f20f0c58928d907464f5946d13d2)) (q (ReplayFast.packedGroup 6 0x29149798103224e360c74996230efa1fdc3cf850d223500ce0b7815518c23f8c0b78043225e0494798967f046e00cc023c10314a100ce6fc80351d2600ccb1184a709660bfa019cdf91d2603b459e80330efa1dec023877121ee569420482491b7e2372023c789022e058c09c404380d205bc04a90f70aea02dc0218a0b2bc63cc401a8117025a058ca2c911f00a6011c893846b00c201240598df8809303e4ad840478a6e547c13d8f8e8087010c0238df901da03e407b8e93224e03a48684047816601a2021d12b008637e414385751fc63cc408d809521ee05ac05b8047223e014c23680ee808f15d47f1811b012a43dc0b580b71062011c2a2805d2b61010e04a90f7225605ac2ba80b71fc601a40b780e3223e1504023814f2b4e00d408b8f312882449c021849b22360124077c0612b61038e04a90f7225605ac236803d00a6038c928878b0aea3f8ca2182871e61038e0308095812a15d405bc069050e3cc47f18b3d016704245224095812a3a4c034833f22220d0c855829b13c6102415a4095a1b201a2038c5751fc501a6034813080db03f407a80ef224e37e4aa58e9280d30a1c034404788ee011ca20912680d7057c295911b226211bc01e804f00d6434404a88cd2a4a1fe440188050a721e0c2e385c90bda129c855806d00e102560279131223614ac0af806b21a21544237803d012a201441485612e6a17dc3ae80f50812410a04ac06b21a211bc01e85390f06171c2e485e10bc6129c85593d300db57340768e9280d711bc01e80f704321d943ae93d30f5a201446685e10a71018e07794a11d25018687b805d843644c2024c0530a8a573c88f404788da11cc88f84252235010e7bf9442803f169c2d4801f18be01ac61e811900c2013c0318d0700da03943c987590092169402184a700ba34042618c19012a026c02340438b4e16a400f8c5f00d630f408c8061009e1d640218cfd0092120c72f8bf50126585c60c4095803e317c0358c3d02320184024804f094e130c60c80ed012602ca036c5210092010c67e801f18be149c2958d0b07aa3402024c0491a0e018e021806280d7010c28c8cfc80c3010c67e803f00d501260308c8d1a06010c67e804900d7146461e4049808633f400f8c5f009e00fc08c80491a1601b4290852b00d6340460c935301e6129c04a80b38b52169c5b140958122024cb228bf480db0124685801f18be046401f8477009e16a42d385a510be1f043c98d010eb20244b228bf50126025460c8c6518e9012600f804918bd01ae0218cfd003e317c290852b2b9e3402030cd030b2e006a028d45d09b60142021c0430b4e168c09f40438086341c0308511187901863fc8791003e566c62f40518a5614e2021c043191a01446858593003501463fc80510aea31d2028c791003e317c0308148808704ac401878f0f5a20743fc88050086007c62f804f0b52169c2d28051187a04640fa8757012201ac63a806d17ea024c05b80b31832432408184a708963404aeb89791a16340c27a859114a2341a036c05110061e3c00f8c5f187a07d42d380430ff2013c2d481190eae01acbb68c7480d730f40ca809b02ad01463fc8043003e317c02785a90b4e014408b81270eae075463a4051808605d44018145003e317c02780610ac642cc0758cd100e2085c1088ce7064a3292023cbf52c6a31d200fc01f197e05940b38c3d007e038c67e816102e2007c65f805100d6341c03085a90b4e16940f987c50eda1eec3f9806d044a043466880471a0611dca43876717ea03ac079847d18323404a1684a70895011e2418113008d04360b0806d044a16a42d2801f197e07cc3b687a502ce30f401f80e319fa01440358d0700c25a0c681848313ae011c646810d30d22fd2036c06b1a0e01b423d8d0e80db16a42d2801f197e07cc3de87b10b4632940e9816102ce1f1441187bb187a00fc02880610ece343c2fe82cd00d9059e0718cfd02c20d1c19d824481c701ac6838473003e32fc2d485a501c620043dd81f302cb083c687416199ce007c65f820d0b5216940f9806b1a0e1f144118160803f01ac68385a70b460d0c1a6835519ce007c1228cfd08e610cc40087ef02c1007e1a18ce706aa0d340358d07277e007c42981619a1e16942d186f5043611ec2ff401f987a339c2d187870f62007c65283350d8a0792071c5a70b4610ca035c50d00d6143c141406b99ce143c67e80e30b52169403585a70b461ef43d6813f886604ae23a8d0e81c7086c687406d99a2102c689406b83e632fc1a6835503c9018e2868cfc80c30184646816102d2059c0ad8c3d1a0e339c1338c5e80c301ac2d485a50b460184683816502be05ac61e8c5f19ce0d0c65f81f30f7a1ec4a938307064a038a030c06300c201ac2d485a70b4a01b462f815902ba30f4673813f197e07cc3de87b1025631d408e875903ab026c04a8157983252845fa412b8b52168cbf38847025504fe0368c5f02ba339c0ac8c3d02ae0d1415d412b860e038e0ea8ca480db018c030806b0b52169c2d280e3183201b408b812b024a31d461e809b02c61d6467387bd068607cc65f406d80da01ac0ab85a90b4e1694a80944b23be1484680844d101a1eec0f9813e81c701b403581570b4e169408180e32a02512c8ef85211a02113440687bb054e04fe65f8343069a339c09f81631879) (q (ReplayFast.packedGroup 6 0x2cec6da834b0aa216346de8e5d1de212bcb118163159a2b4452e877d0e5218e42278304810f5954584906f0b020e74567820b05f5019e0088031002a070c39b40638cfa02dc105403180ce0054288801b00860004173812f00622cec2028b5e80630054021800100ce0b9c09780312cf61a14031804707da46a2033c03105ce006c28882792b4e019cb3d8685002a010c00082e706da07045ec90a522b60ff475b4067802a010c00082df05ce2cec20283f9019900c600d80150a22010c00082df05ce00c4202840b07f219ec340868516be02b409780b305ee4784196808700cd02ce05681c50aee079a018cb33002a010c000851116761a0c33e81270166543c2bb803081670054021800116761a0c33e80b3073e0aa205bcdf5055102ce59d8577041502a602187530831015602a90490f8e412a050c127217626a204ac36d0035024e3aa800281231acc44a8893104a1d7c9c484f6808f0f2c023407181ce1974054406d8ea6052a035c6c929c1001e1e4800680d31ad476e40618a0e51b202ec30110ed0106020848480a709fc79d405184de394a024c56d0ade0162021c37d0ea61b7c0dc4015881e0fdc00a810f081206d49c3816f14490056098840f021e2944204804907ee2c5c38784030ac64efc002938700a20d5c00a8b0d144601ec16b8181008644fc01f94830b02098c13a8205165a2d2a028d513230a04a2027c9d10af101260878a448087060402140479726000a021cfe7032e3ce201fcdfd03423ce2019c1dd0261005e36683cf09ce5c92003c00706e23d7a001c003002a010c8214015800600fc74980f301da03c48938df921a20054050867d05110056001803f1d2603c486880ed1bf203cc893802100663e5400b8f31224a59ec136840925d2005201fd4a1000637e407b90d101f2449c91c82a32c6d000e010912b0036000c8938591225e00cc7ca80171e6204640ac803f027204ec18380050092011c87b404980360084001931500663e5400b8f310232056401f81392256449c2c8912f1f722cf4038404780420d8c389403f80663e5400b8f31214e1e12001c0331f2a005c798800305c20c5a001c003007e447c23f81110a0100fe0018021225600cc7ca852b0186005c79880331f2a0b848ab4003807e00cc010912b1f2a000c88f852b094e3a4c00b8f3100a21122001c4a7007e3a4c010912b00663e5400b8f31023211fc25f912501ca1e5c3bf9623000637e201fc01b004244ac023912f0b22449c01f846708da014cb0b403f804244ac00d8047225e164489381070b26410c01991251f2a005c798811902b200fc027805d094e130c88f80610f06446c024875d0f220392030c0210066011c892912b1f2a005c798811902b200fc0278807100a1e1c41481390276158403490f706ca1d7202ec0171e6200cc7ca90c9285a3f8c59e91568093120c0354047804244ac023846708ee58a4893404780360084024911f00ba4c54010912b00663e5429580171e62056401f91311a0a011c030406b840e01840bd805880bb008489580331f2a131ca1696291bf2120c03540498036005c79880331f2a01248ab8049099e00840198f95002e3cc408c81590a42573c88d81390f161dd402e9127262a20c4b9e8df9012258ca02ec107012901260108049262a005c798883118ca0172024d66f08fe0122034c06d02065dda028c021225611ec8984047843210248684021804244bc0349127008e410c2ca801a808f011c010912f00d2449c0198f95002e3cc408c81591d2603cc257801b0b2a410c0be967d14a237e49c3810f0126588c3be877b0a1a1e243b8911b02760304238849b060e51fc46e40218aea00cc7ca80171e6200847f180171e6205f4028967d167901b600b94a1051d0086010831680933f8c00b80491e6101a600b8051176a0b82028c0171e6200cc18b8f94802f005c0288835224d0146028801700663e540348fe300da03ac0878103021200247498df90a2244ac0af84770166129c256911f26a6446c05b87930f2e1dc43bf893901820b0c6b440b780d23f8c288912b00663e540af8148816700cc8498f9480db158c00b40698a2200cc0348575224901a600b8519223642c46fc849b1566014600b817500a2146428892f3224e5db46fc80331f2a44ac0af911b0a4206d40818e9300d215d4897406981da16442578f1e80a3146488d8511225611cc0198f951fc6014489785290a2244ac028912f002e05d42c892f3224d01467f18051223e14fc0198f95023a146488d8511225611cc290801702ea09f436482b901ca07ec8448797063243dc197835e80a33f8c28c911b083a00cc7ca811d0a2244ac239815f0a42039402887930f361eb440784330ac21784898401780d2005c28c911a802f410c00b806d085602cc86880b701c643dc8988215041e42241f890aa81c7018c109908904da5b02059d04301f602cc05bc55100c600cc7ca904302b6013cae5879700364c54b1a8fe30006047423f945d223d02ce10c9130812b11fc280406380c62f6409840638aea005e821912f012a005a021c0f500c637e2019c2870066410c021912f0036165489382e1026102562c980698a2244aa02ecb3d1fc5014e261911e8093000c59e4033806644ac021912f2bb6449c2c88016806759fc6fc80330a76447c290816f0086) (ReplayFast.packedGroup 6 0xcdc05c80ca805f2b3c00d802f007e019c561806b11762b42035c1d90262002c37283db0446019c561801b007e19bc0928acd159e00148af94791591019e13c8a8b007e002c56781db2e8e537c5668ac70476297201fc03f00da2b2a01fc067159a2b2c13c8a8b026200445588acf272222243e4884900165d1ca6f8ac714ba5d24453803f1591019e5658ac3005e002c00d8acf00ae2b4466a813115620044980888122f2498412a8ac90caa00fe4268a74805f002c56786930d721aec3598ac715162b340ef82f714ba0c7c0178acb00ea4684568935319aa254c564864f00ce21f2017c00b159e1acc56686bb15160bdc18f8ac30d722b1c0ef8a5d003604c41df8c41188e2b42005cacf007e2d6c565800b0d761acc5458acd04f20ce2005c03f16b62b2c1ef801b159e47d4443888b104a1d840358ac30016467456692590bca2b2401797b928f101ae54f806b14ea2b3c01f8b5b159618ac1ef82791516057c08f406b959e00fc5ad8acb003646cc56686b323ea221c412806b24b25ce4561406b807e46cc5668b5b159617940ad403f95a204c454f8acf00d62a2c1d89391110204e453a803f029e15ec66a946100dd00fe54f8acf00d62a2c1d89391110204e453a83dd22f2221c4128889109e0bcc35d8acd000a1b3416a860302c61bac0b0872b28c22b2414681471f4200fc5638acb0aee18f436280f282c73354a3081b280d72a7c567806b159a04c435986cd076e1c844408f9d04f245e45648cd524bd057e0c1984e82b75184564406b80d6609c0368acb02622b3c31594bb02b609e466a406b959e01ac565862b00fe2a7c862813082b722048bc9261044e057c564414f80361b0436f806d06fa2b2c0ad8693029e2ac20adc06d159623ac0ad88bb0da622045618ac922f2076cc0e8a9f079e057a0b0cacd0d9a1acc0ad888122f249843968ac90caa057ea308a7482b74e749b6939114ba2b1c71f8a8a82b329dc6548ad682af4984449875f02a74e44098414f8c9213ac388819c800f001c4b14149a5de4cec03440298d9e00a200cc0192f2d05166259300827f213c41996fb17be07ac160807c827b0e3444983b10d3e499c8c6413b8cde1d5209cc231079e195439741378d8a0cca096d14315ba2bec5678819157d04ae0328afe82531554359826915724d0c55d4127876e04c2092c55500ca0502027c04f26620ea208ec1e52a5a4d5c2e1411b8bbe324c907893081b7129c4409179111220cc42788490a421924315920b278a2a9c2ef90cb10b2219c2dc86750f060a4ca4589748143160475f40798ea649a201ac6c500f100b601a802d02a645d2027c23f26d500fe0a985792442013a003c3c92782001c31f8b5b0c3a04f41e491fb05ce186c52690bb0af1001e1e4921f0792075c0718371000e036c09b83c905ce046c5c693c100da18fc050803f0af1046e173863f0442508c3454007a7825a4c1ee90b1000d046617e83e306b5045e2c98f4e821f0014b6440f38cbe03cc154857881fb05cc07e410d89c2194c0f141078c6e5a5a07ec6df054903e62f280f5a8c22a4a079c21d0af103c612d8af481870ef409840c18c561c744458761111220cc272857d02425f3cbf9859f043211ec2ab96a280cb04c403280050182003419140c1826201940068005160a19bc04983b700fe2aaa032c131018201945828b070c9219bc3aa862b01862a040798a69077e21f436980f081e70f74a6f82d72e822aacb858af9076e2a5c36993f281872c1c582862b018629a4a6f90c51555030e583866f0eaa2b9c58283bf013a0b1c620809309be002456d80d7002a2cea032cae7160a04c40328a6927f2222441983df0dca0fa4af580c280cb03045738b05026218ac486891128da612c01383e929be0c9c32284e515022aac0ee8a97026632bc17982311ce22f4c23d81ab03520234960806481832b9c58281310c560304583946d07be009c1f484e50afa2a0456d809d309e09e45348183152e537c08f8aaa81832b9c060981f278a2be4248866f0e4e1d5458281310dd609e454b83bd12fa024c444888101ae213c8d78547087a21647ba97471556011c4938ba3150103c6a308af881df123c01c40ed86e20bd437483dd2dc9033606685970b2a3ab2074c2f30d6e21b2073c26b14e10396334920481c7569c9e040cd9d52164c75340c38c5e2a048e58acc818315fc56d40b381660a5c5a840b39d12389c1868e62815b15fc2aa980280e34c3c083825100e1029e7048e6d052639f202cc37306ea0162043d1ad2f665302040c0050261019e1df813080870034098403f800204c2018d231132e23ca001c0312eda1034001801530d60fcc02183ff231e011a001c37d000a1034a3680312fce0ffc1f9801500061054a6f8093030200fa001c12f0005018e15a9673056d00c67dc83ff081a00c4001404387fe1034526978280630fcc20683ff27b600c400a8043149a49b40c0831a80870ffc9ed8b928063005420a8b928023004401880150086000416f82e705d6019c2bb965500c61014205867b0d021a1468c801b015a54840f380a71d9604bc7948595010230742578a8a80c70b7c0338577002200c400a82e71af6021c341867d058a018a043c2df002a010c000824300ce15dcb2a801b006200446bd8e4107da481c04383fd09d2151417382ed1aca)))) (q (q (ReplayFast.packedGroup 6 0xf7ca3c95eb14fe2bdc01793911576169444488810c6e1234b7c83610d8e2aa2005cb0104f22a5409883bd16064e44440917900160e1c0ed94df053200540db93c515ed002e0988b0104f22a549c88887104a2224427888116060ef435d86eb15520bcc09c8a7f001612448c993c50b0e060c57b80b914ce02245d18aff028e2bba005cb0104f22a5409883bd1606006c9c88881155204e453f91790016160493089b2812b1bac8ed8228811f1cdcb60841081131b042b491f0810b006c0428f9d02f2080415686cb16022bfc3598909120a2b645818bb1028204a40d6935f0b3202449b24085810a1b941ef972903b22bfc55d8b0115b209a4017408582622c0456c8a9516064e444409179035a095432a946114fd01ee329887c80a7218c9b04041a30a0f8c8c9818903161244142866b00823c3c0fe803903321154bf7402194e22abc52c8655058e00845a1837d015100f65578a9b14da1aec05c402194b22aacba88aac80270044009401595fe1acc366864f163e540a009c4050026052c095401380261bb40214013880a51b40098011802204c2009c021007a335c2488579003600840098405002a014a01ec0210026006c2028015007a014eaf78b7f193e2cea01ec4052b4e0054692813080270fb4202801500420ff41ab80131eda40cc835815d19ae124425385792fd60a546de8e5d2c461df43ca959b029a3bc4293851120d1004e00a8405003600f400980c70261004e2888b3b01a204c404a8b251b26004c8ad403d880a0ff441c83ed06ae2c5c00a801b00425fac14a85451c02014c21785110e1e0db428c812b007a45c466b8593220e129c75790951f4a453ca3882130eba11d48b7405382620054202801b2fd6014c6ad834a80a704c41b681171c8100861f6802107fa01042bc9753092e027a020c02107fa0fb41ab8b1729b21bac10f80af0a9e0f2c2bb82d704e609842e88f328043006c010857704f2054401091c3008202940c583cb011e0b5c17382a10112159c229946f0cd901063758151080a00549908281078a0e74ba3850f167605dc089820b1012097a010c405002a15e424b80c505a204c2001c8e300a6000c0ec858e8007014c2ba88e304ca014c0bc858b0922021436080fd0af605f40da8109020603ac9c392f30a221434180806d0dda0054001855101ba01041e683fb07de0d246b98e2f0042283403d8a1d144233d4278800904e23d747834041802a03746bc86df0d821bb41ab865725120cc4965879d080e2e4c6b98fbb1c6a375c7d98b53008211e496040dd9af21b7c14583dd2f3e0f2c4a88b931ae63eec71a8dd71f662d4c0698040810b0214471405391c6014c042c6c101fa39d2029c8e305b205f40da810325e60374b6a82f919ae0374b6a817d036a040c97982f92c32318447186ed021203ac9c38511002a000c0bc850d00a6101c1e58249007e0024884808505a5014e0bc80150006014c1fd80211b062d2a029c1790dbe1b041ab9289023a09fc5c9805281bb037447187010d82061a06ec8e302fa06d408492f30a2200542bc917d02163d3401f8bb9173a2c0a065c0df01dd000e1b88003026103060118b0881730ed4782404b85ba03740254087807e0374bcf406b8af645f49834027996604c2011c027106601ac5808023124a00bc03ac337157d008e0358b010036249401784e5010e2bcc01183df004e20cc40d8075150619348a1934d28f210f42bd84b50c0a04840808e3f0101021e0118b0507be1b9400d8027106601ac58096e12e5200ba013c01b010e01ac580802709ca00bc33387e90262030405c83cd125600ea060c131155a3bd41d78327153102e603a8a83155a08c41c881832f09021e0358b01004e1394497802e804f021c2bd87e9026202e455680c115ba15f4372802f00d62c0401394cc818301d4541827915320ebcba183df02bd02e6043857b10f61b941118a99157e01ac5808075150619341ed94eb2e5251e4582812d228600bc57d86b729f25acc19b408780ea2a0c0358b01010e2ab43728223153204c41ed9729005e2afc3e58099a9be29aa043c075150608c438d883d00d62c042cc859f0aa2069c0438b052f3a2b742c48973297a10f455f8131050e0264333880b1b4a346204cc02f09fe34ec30740878aa24672011c06b00462c0203ac1310cd246cc01dc03b309501bea30963b15f64cdc579406b8cde534a033d36d27f201ac55b404589c6123444488811026206c41991792ba6128c04c8311247e4724930829712d2527c29c403f805e192c337801b0b1e139401f88ed15ba23a456f87170c56335455984ff021a18cc69d812b030a0df4409881b1066256412590ff235a574c8d590d7247e011443f816b01ee11d499a403f805e006c272866f0afa00fc34a869709fe019c31586b90d761acc095837d21fe01bc5608af5026201d4432886b10221d7c3b0808680eb2a6c48e892121ae48fc71f8a6d23ce0b3486f406f89ca5fe40d88893156e2a243af813127f201ae71f8a5a80cf006c2be84e50c9619bc033403f803600bc2be84e50c9619bc27f8d3f1a7600fc033cb09157e5fe4316848d299e225c8b4883715f6206c419875510fe12d4541843d0cc900fe00d857d09ca34ec325862b23ea22ecbf988891242247456085570aa6204c40d88330182495c8d68959247e) (ReplayFast.packedGroup 6 0x140c340ab84f2012203ac183112e213c060807515f6219c0f580ab1506225c419806b0092464c55f802f066e5b3c53583dd018d02ae0608897109e01d457d885910ce206c44a806b009214840018b050d9a1c6448c891503da021c017844504f22afc54c801b091a138407485810972048c04d97a8810f01240c1919280eb060c0249193010e08c406083cf112e01ac024802f00ea2afc00d848d0b025e9c313881b0f9e033421e9339028d01d644b883300e9021e0248a83246e00bc8bb843d112e206c03580c1157e5ec400d406b8092030432a86530c9e2a0c017923715f5012606080490caa193c541946115f5018ea6f8aac8093012456e8003160a006c2aa802f018224dc55f4049826201ac0608003160a1b34024818300c61cb444c876115ba45f400d835d000101ae55f8add00062c1406080ad003501260358aad0092224c3f3889515ba03040018b050d9a1c6409880870d6e0bcc1d78cb304720e4c54183cd0c1608bc535974115f6148c07281170255021e02488990ec222544128817112e213c56e80c100062c143668919122a2a647ce8afb0c9e02ac42c8443010e006c2aa81d10dfa1a649958531033a603c2ce40ab809201ac7ce8afb0d9204c455688970f92000c58280e50bc22bcc71f80df14d63bd40e4822f23122afa037c2f3075a0e4a035d4df009201ac0438afb112e206c56e8003160a29ac03780ab0bc22bcc02b801b01ae00bc4348abe81af2b740018b05003615540608afb0c9e1b34041849103ce067426f8011020102ae0018b050182006c0e886b7011f01fc54c406f95f620cc4278003160a5e64072862f005e319c54183e30cd604fa035c08700fe01240988003160a2b7444a8a990d6e03046548a830caa2094366808f0df62cd42ac94df1532030432a88970f92000c5828719123229ac097806f15e617dc035406f94d62a64374806e811f2a640608ca91506195437488970f92000c582871912320d941b394df14d604bc0358af300df04dcbc58abe80d708b444b87c91092224c2d18635039e229c9e1918122f6577c2fa841f215101260608003160a1b340248aad010e49843968afb0caa32a4541404980de012404380c100062c14366974515060e1c930806b15f65d045c9406f85e62a64043806b8182000c58286cd2e8a2a0c93080ed15f5012656e80c100062c143669429242a2a0c017866b009201ac1e6808724c22bec374820322ee115c037408795ba0784060406b81820784035406f90e201cc05582be8093030456e9215005e000c58286cd00c61cc493083cd00922bea035c0c100064f5458240638af645f2024c0ed2e821ba41c38131008e0f2c026981321f20a1c148808e800704c403586df01820ab454c83af00062a0c3fa80630daa2b72001c3dd0d820df4098804923e203642b480030821012636f82ad0d82052c03583870796012412991f08093004c1ee86c100da0df40118bef23e2035c043804880c701ac179801b01821fd404586d30b02018c57d406b8dbe2ab417e81fe80c74f14017404d80c60fd4200804d14d608bc2058a9905e603041b1976b06f22a0c037887510e61f9c8bc839303060304a30801b15f630bc930802f232601aa037ca990d6e030436686f928c203740378ecb2a320472026c04d00c70df4582404d95320304bb58a83046a2a6435b836308165d0420a8afb00c607ac9a08061049e04b2020c66f0081002e026800a80df01bc0054147853a002a09bc1370015001e003800a828358ec005412dae6e002a094c66f025101e603c800a825705fc00540938cde024a038c071001501b6036800a81c319bc0704025804a002a092d0c100150476922800a802300440054119b052002a08bc2e50015044e8d0800a80030004005410fb012002a086ce450015042e25e800a8213331400541019df6002a02fc05f001503ce594800a81df0ac400540eb855e002a072c66f2285037e95b800a81bb19bcbe540d1af5e002a066d7870015031ebcd800a818b2d6c00540af849a002a054c2470015029632f800a8107197400540618c7e002a02bc63d0015015627e800a809f19bc321403b8d16002a01bc689001500c6347800a802b015c01881d907b600544f18037301a043a01bc031002a278c00581d907b61b9401b804f07560e6c00d806528f21d2c39380c10c5600ec391945f110e20940d7404f8dca0764018801513c600dc91a403b801e29f201bc223000900c68c286e5070a19a41ed84050802029492d8e6f2d6a1b94b95818911fe020c0aa8118802b00540548405246a15d400a80a9080a4f6a00ac0a9002a101c9f680a9002a101c91a401587ca002c00a80a905161b9401d80af2bd61d2c30e82fd07420ea402790b9080200c45bf806100aa006a018d4790dca57ac00d805528d200c401b94b880ab015414b80cd03de3952057c03b015e0764021403b8076544c18180a90dca45fa01dc6e511520764145803b28f25adc747403b81521cec01d8130815f10449ed858930910056011800b0262005400d862b0dca0f6c0ec8065000a1accaf5871d037a00ba054c14b01521b941ed80810e9102a637283db27b24d8a029c66100a500b6375802c80f3004403c40a587ce039204fc6b5028d02163498276802b1b94111400b810a09e43758b01152a04c4005858907d2)) (q (ReplayFast.packedGroup 6 0x1bac05e850f0a8e10f422a85cf00b607ac0fb81e9038d011e00182fd0dd602f40d780651096052c38281eb103e151a019c003272222242bd80470f920ef4019804d15ae0124b688ab88093009457688a71571011e813818903160cc2020c01b006a1604017857f070e0a2c02085c7278a011a020c01b002604c401a8051000615fc2c0802f047e124414280490af60f648d4804b272222244198727009e018cbdd82c12d625464335849100820384b3b406380822aca028c0030afe1604017823f09220a14024857b07b246a40c481830c4e4e4444388251112213c424801101e6047402b806300a22ae455b806d2e922af2031ca6514be298c03686eb013e29a2028c0032722222c3d1888910260ef405d81a30b2a128c24f860d085604d40fe80cb15a90126001860b0c92193c02b804d157247ac57640358006004c00d8131272222048bc888910361f241de9261006a0a2c11f804901e6033c028802f049e015c031860b19522994576968f1571018e930838704aa1cb402393c50a05014632997f100da4a3c55e404980061aec48794610a0500d60018013003604c49c8888122f2498444488330f9e1f241de86bb0e2e00d431586491882243c83b869d009200bc019804d013a096412b82c718ce1f3411684f3012e07340e58eb510a21de43b680d5037d013653293c514bd0126001907700ca4e4444587612f2e15447f040358006004c00d8131272222048bc8889102600d401797f100da29a492b8abc806b00d4001801302624e44440917924c200cc32a872d0d9a01b40018013272222048bc926115b64f1457c40358022000c009801b02624e44440917924c2222c3b08887104a1aec12a8655119e232c53e806d0dd208240028a81188a155492c850f06ce166406990e8806729f49e28a768027004c00180330026005e09894df025d004e00d800300262a5c00b803515224bbc4448881109e20cc8bc806d28c22a4c2ef81a52fa2498442c84df005e15ec21e816c806b004c54b86bf006a02d4543403580262a5c00d801728c22a4c3698003024a192401a8a57045e18ac3918c4110fa2204546857b0b0246bc082802f05e245f201ac37d002e000c092862b0d7e08d432087231882222c5468761049e00640174017800629bc036862b09da2a1c54484eb05c6537c52b40138d9a006c00193dd1112221c419882500262a1c00b8a6f006a18ac83b864901f219cc2c886f6806b000c0098a87002e29bc07a8003003604c4050802f00262a1c248801714de02bc52b8639002219ac1ee86ed000a0b549ee8887104a222442786b30c9e257454686eb2326027c73780351521004e00d800302624f7444388251112213c050802f0dda001435994df14ae18e40098a6f0caa257454693c50dd62a4c7d0809f0091004e1eb80030c72006c9ee8889109e028401786ed000a1acc46988d70e2e46143358ca900262a4c03e864f005607ac4ae974d151a01260128a90808f0564550403781ce2a72018c0031582041c54240238ca600ba00ec25b026e29ea004c13701e1000e0608003160a1b34035801d24120f34024801b185e09e40178a9923264f14248818315f60024556906f0cd6008c057801114d62e4c737822f00de1fa4424974915e6015c01b804d005a0632011c0c100062c14366806b003a4824004906f00921cb400d8c2f005e4f1457d849104f22a641e6857b004604ec0728047027619ac35b86eb046a014416b91e9056e5b647eb40098132000c01180310276030458286cd00d60074396857b0262012413c8a99003630bc01782490772024c0098041300a0022018c049018201ac0018b050d9a007439680bd003630bc01793c515f609e454c857b0dd602a40128a6b15e6143cba485e10a8e210c21e88410b95007600e8aad011e021c03a800300e22a0c0318a6b0022007455683d7060e0bf444b87cf00d60124375810100624654203840122fe04c400083592a4e07aca8c809b045a400c7d180b3019e4f8414f8d2f03363bf2043c087026201d400180711506018c5358011003a2ab41eb830705fa01243758005013608a48d483071d4a3e0405395190d6202cc20090968137006c03a801d155a22544128897109e01243758003160a026c060408780c629ac09883b9003a2ab40018b0501820f5c183807505fa22544128897109e0124375801b000a409c1148f81010e026e2c0802f278a009457d809f15e5021e89f910f080e02c2038c01d155a0bf46218a6b003a2ab46548afb00ea225c4248003160a01fc0798a992e922bcc02b8071021d01d600e8aad112e21240248003160a537c03f8a6b153217bcba38af280c7018c00ec13111261f9c060801d009209e454c82f3072a2a0c0018b0500d60f7435b8895104a225c42786eb075e0e4c1178a6b2e820b5c57d8027000a3e82013c0a500c2045c01d401d912e01ac00180c10e3201d40138087005e0074072946115062afc11891c6803b021c01780c10e32000c58286cd112a009c03a80ab01d2048c17988971036224c03580490dd6148448c8915157e006c2c0928f29ce026c21e84230216142c57d801d0bc217241198af3037607240a040ab81560122013c049004e02ae13c8a98804f03042d28afb28c22a0c0018b050d9a009a03ac04903061bac00180750b462bcc36280ab0262) (q (ReplayFast.packedGroup 6 0x10c029401595265dd454640138dca0f7cb94802f000603140ec80650d66006c2aa857d2fe5003600c8013018a0034017864b003613941ef81d900ca000c3158015003a0084553811f0306613c0948ad680430314006802f00360764032800f0005007600a8003006e29f41d8831c80330c1c0ec808107d1004e18383df03b20204a3c400d860e0f7c0ec808129e1001e3608fb5007d000600c8003024e004c13c801b00060064000862b09da004c3938717000e29dc47488ed007e04c433582f504ca3e74032809315ae003401540079882000a000c01304f2004c003801900260c1c00d80030e4e00045de806d06e23e7409883b7297616ec44488871102222c3e4884f104a45e43b087a316ca00742bd857f19aa45f452f8ab30046060c843401d800602fc930802115da2be456b81ab03521ae42aa8305188a17d42fb95e0800301b4000851902250006009801b0006006409883b7164222048bc801d11161d8444487c90d92147c21c8001034e009402c80230afe3e74010402380060edc0114025834e004400d810302220344010857b02123352010d2610b3a2be42aa8ad68003004c364851f0036000c00c8131076e2c84440813922f222243e480bf0022000401080250e5a194c017849100aa017c08c40258022006c2bf8cd514ee043402a81148043000c09883b700220c1c051805917ce00842bf802394be2acc7db8f988043064c6f5825d1afd007602b850d26490066009807f0026006c46d88df00060bd413c82651f3a2a840988aab17062a9c2bf86b30aaa49849af88eb26ca166444980910ebe474c03340138032009400180130d76006c0118721110245e4014802100661ba4036803512aa2954467801c806b29c45558655185e095401793c5154100cea3080188043000c620802115422554a308a768043000c31586bb0e42222c3b0888122f2222441993c50dce00bc2c097a12f2e1394090891f006615442cf91ef034e1afca3083cd0e4e000c010895514aa233c0428a7a8053000c00986bb0036008c39080190052255401a8c410072000c31593c5005e1604022946114e500d600d8003002600a44aa80230032018403c8035278a00bc2c08ebf1dd900d600c8003002600a44aa803500735d0453b403580c2006403c801b0006004c01482f30d76008c3908881235e45e490a8255005e182c1c98183005b02048be40298006004c35d801b00461c8444091790032171c0128a9d0052018403c8aab014200bc24893c5015e2a84538865504a900a6001863718822a84bc685810089008e00180c300250066012802317260064369864f0006004c35d801b0e42222444087c9109e20cc8bc9261245209542bd8581005e1244014802d2326060c01a8a5914e2010401c8617016d0106375888122f249842bd8887104a222442787c90da6193c00186110106036c7d08257154a0b6c032403994e208b40f38039087a173c1499303154a015cbdd8a9c8073137475284d2806b000c35d82f3285202e452a402d95421fd453b40298036006400180130d7600940118b930e4222048bc92610b0200bc2bd864f04aa00a45508a5f05e6605c05c40298036000c00980250032008c5c9864f0d761c84440917904aa49842c0802f005a12442bd8889109e1b4c014402d8922000c35d8721110245e491483cd24c215ec8d78889109e1b4c327822b047a09042bc818300de2a8401680030d761c84440917924c215ec2488579288a1bacc00854e805b1bac21e84550b9e01cc01c81eb2f1100a633586eb0052151c26e854f09a605ccc2b894903f201da014c66b087a11442e781eb00ed008e00c80030026055c00d857b0b0200bc8be81830036160401784910afe15ec00c80250006004c09896d5272222048bc922900462a840168029153900b61e680af01d6067c375805c8053000c275811b21062a9403286bf0ad203245bc40238006004c00d8131272222048d79179110e222401281dd0b0200bc24886d30b4a1aec38b82f32e8a0e4c436822b0c0e1834075857b0036160401784911066213c2bf82490006008c5398ab30cd602240148064804720cc409864f09d65eeca64811b0946127410c85e701ee10843e184328033009400180130d76006c55383b105e600642bd857f0b022b5c01784912326060c05c89550e42299453e888905ae02bc1ee8ba310665e7c55c980129922de47ba4019804a004c00d8003154e04f407f83cd07620bcc04588fd12021aec39088891102222c41991790ec2006453282d7046a008c36686d5004e2be456b862b06fa00b401a802f2f2e435c272812108f6167c10c80fb2a5500d616b866b232639bc0c64023800623ac39680ef0045006600180130d76009455383b100361c844458761110e209417988fd120202e40c1801900f623ac017806d23262be48be8ad7188a155492c800506ce0d942cc938d0b39006600186bb05e602e40c183b10e42222c3b089010d9a1b5457c8ad700da0df48c98085005e2bb435f80188067000c83b8064804b537c0018013003604c49c8888b0f4622048bc8887104a222442787c9077a00d42bd857f0b0200bc02080330c9e1b4c91483cd2352060c0128a7714be011cb688ab2808f297c11687c900060ef455988a701762b540d180570b2a1b1463c4025808e00948d4818b0922) (ReplayFast.packedGroup 5 0xd0002001403f8aaf05ea1b2400d8003000e2bf40048af51c7e29b45048639045e04c4a5d88890f9209e41328adf160e2b042aa918922be072406f4009801a0004002827915be001c57e807f155e0bd400d800304ca04c458383b70aaa0522003cf9d000b0004006800b15fa000c54d86bb003600249e2802f02624e441de88891102204c8d78007000a0dfc04a8ac10c6e3e348d694df2e822abc0078a85258a06540c8801f18a2101c6184007801a01b41be8006801f00340008a9b155e0bcc50e93b500210026000800d00162bf454d8adf001e00bc2c78013155e2874179800914da5d045428231002a22048d783930306050c00680010036000c1328b0704d22b0200ac003001a00040a98a9a801300340008a9b00064644006800100262abc0078249000200340058afd0dd22a6c4908003007e0022009c00f001a000454d801b0006537c5368131232222244098f8d1581003e006800100162bf43748a9b0006003c55794df12ee29b40988a85232222243e4820915821b144538af4801f000c007862b003600440c1800d00022a6c1d8802d06fa1b048be857b158213ac5d58132802300340008a9b05e60e1c0058afd000600f408f97411509003e006800115360bcc1c3800b15fa000c0078183007a5d04542811f0c6e2b02007c06d0059002e001800d00022a6c35d891d1242006c0058aaf143a0bcc00a8b07271e2224443888b10261f6c41287610026003c56f80110aaa496462280690bd617b41b38af500ae05040898ac1039210ac31b8269062a00bc04184910076079c26f822b0b42127c046818f2f69004e00680011536002c50e8003271e22048d78aaf05e6005c0099193030600f41c9822b01dd004e0988019005e005c008800d00022a6c0058003155e169435d8ac100264b140138a84803300bc006801500022a6c0058a1d00064e3c4408aaf05e629b401e8639241a060c24580810af1005e000800d002a003c5834015801a000454d800b143a0224001806d0d7660fc44587611112213c443800d00022abc179871715be5b74360800d00022b7c36b806d0c8e006c1be8ac1002613acbfa855101fa16641ab852d2dfd002e006800105fa002c1328b068017000c00680011536537c536919111121f244248131002e003cba48af500ae002c542822d0b7e4f8c5604013801a00041e683dd0061003e00d8003001a000454d86470c561aec2f28145158100360068201001e004c546400f818a00541ef81d900ca006c001962f001e00ba00ac00d07be07643728013002a25bc13c80e315ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36760 : (runProg 6 (evenMask 217) (s36760,get4 s36760 0) p36760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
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
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h106 h109 h110 h116
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s36760 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7405,(R u1 Z4 1)⟩,⟨(R u91 Z958 91),(R Z4763 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1645 96),Z6010,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2692,Z6857,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z167 68),Z3873,(R Z7520 u116 116),(R u68 Z167 68)⟩,⟨Z1124,(R (R Z4934 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u68 Z1853 68),(R Z6286 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2900,(R Z6981 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4103 u15 15) u79 79),(R Z7721 u116 116),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5052 u15 15) u79 79) u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6541,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3084,Z7097,Z3084,Z3084⟩⟩,⟨⟨Z595,(R Z4526 u112 112),Z595,Z595⟩,⟨(R u96 Z1433 96),(R Z5540 u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2409,(R Z6746 u116 116),Z2409,Z2409⟩,⟨Z3388,Z7228,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3692,(R Z7432 u116 116),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4822 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u1 Z1668 1),Z6077,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2748 117),Z6892,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z3974 u15 15) u78 78) u79 79),(R Z7576 u116 116),(R u65 Z207 65)⟩,⟨Z1156,(R (R Z4970 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1947,Z6354,Z1947,Z1947⟩,⟨(R u57 Z2929 57),Z7017,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4119 u15 15) u79 79),Z7754,(R u1 Z402 1)⟩,⟨Z1325,(R Z5135 u102 102),Z1325,Z1325⟩,⟨Z2189,(R Z6594 u116 116),Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7126 u116 116),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨(R Z1495 u125 125),(R (R Z5696 u102 102) u126 126),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6773,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3446,Z7280,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,(R Z7451 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4890 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1771,Z6134,Z1771,Z1771⟩,⟨(R u117 Z2786 117),Z6919,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z251,(R Z4039 u78 78),(R Z7641 u116 116),Z251⟩,⟨Z1182,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1182,Z1182⟩,⟨Z2009,Z6418,Z2009,Z2009⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7053,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4190,(R (R Z7796 u64 64) u116 116),(R u106 Z476 106)⟩,⟨(R u91 Z1374 91),(R Z5294 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2233,(R Z6666 u116 116),Z2233,Z2233⟩,⟨Z3256,Z7152,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z845 65),Z4681,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1521 u32 32),(R Z5843 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2609 u116 116),Z6798,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3503,Z7323,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,Z7476,(R u4 Z145 4)⟩,⟨Z1104,(R (R (R Z4914 u15 15) u79 79) u112 112),Z1104,Z1104⟩,⟨Z1815,Z6202,Z1815,Z1815⟩,⟨(R u117 Z2843 117),Z6952,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4068 u15 15) u79 79),(R Z7672 u64 64),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),(R (R (R Z5036 u15 15) u79 79) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2032,(R Z6489 u64 64),Z2032,Z2032⟩,⟨(R u121 Z3036 121),Z7071,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4303,(R (R Z7832 u64 64) u116 116),(R u4 Z557 4)⟩,⟨(R u91 Z1393 91),Z5387,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2266 u42 42),Z6723,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3337,Z7192,Z3337,Z3337⟩⟩,⟨⟨Z911,(R (R (R Z4733 u15 15) u78 78) u79 79),Z911,Z911⟩,⟨(R u96 Z1588 96),(R Z5872 u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2668,Z6829,Z2668,Z2668⟩,⟨Z3585,(R Z7360 u116 116),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7411,(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z4767 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1649 96),Z6030,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2728 53),(R Z6868 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3877,(R Z7530 u64 64),(R u68 Z171 68)⟩,⟨Z1128,(R (R (R Z4940 u15 15) u79 79) u102 102),Z1128,Z1128⟩,⟨(R Z1865 u116 116),Z6302,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2907 u116 116),Z6989,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4107 u15 15) u79 79),(R Z7731 u64 64),(R u68 Z371 68)⟩,⟨Z1299,(R (R (R Z5056 u15 15) u79 79) u126 126),Z1299,Z1299⟩,⟨(R (R Z2082 u102 102) u112 112),Z6550,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3097,Z7107,Z3097,Z3097⟩⟩,⟨⟨(R u109 Z644 109),Z4536,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1450,(R Z5571 u112 112),Z1450,Z1450⟩,⟨(R u109 Z2439 109),Z6751,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3415,Z7242,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z7436,(R u65 Z26 65)⟩,⟨(R Z1018 u116 116),(R Z4850 u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1706 u105 105),(R Z6094 u116 116),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2754 53),(R Z6899 u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3986 u78 78),(R Z7587 u64 64),(R u65 Z214 65)⟩,⟨Z1163,(R (R Z4975 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1978,Z6366,Z1978,Z1978⟩,⟨(R u121 Z2936 121),Z7024,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4134,Z7760,(R u65 Z421 65)⟩,⟨Z1331,Z5182,Z1331,Z1331⟩,⟨Z2197,Z6618,Z2197,Z2197⟩,⟨Z3230,Z7131,Z3230,Z3230⟩⟩,⟨⟨Z771,(R Z4614 u126 126),Z771,Z771⟩,⟨(R Z1499 u125 125),Z5720,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6780,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,Z7294,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,Z7456,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R Z4895 u78 78),Z1076,Z1076⟩,⟨Z1787,Z6146,Z1787,Z1787⟩,⟨(R u53 Z2808 53),Z6933,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4052 u15 15) u79 79),Z7646,(R Z277 u102 102)⟩,⟨Z1189,(R (R Z5007 u15 15) u79 79),Z1189,Z1189⟩,⟨Z2013,Z6430,Z2013,Z2013⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7057,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4218,(R Z7806 u116 116),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1378 91),(R Z5312 u126 126),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2237 u105 105),(R Z6682 u116 116),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3260 u125 125),Z7160,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z864,Z4690,Z864,Z864⟩,⟨(R u96 Z1537 96),(R (R Z5852 u112 112) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2623,(R Z6805 u64 64),Z2623,Z2623⟩,⟨Z3531,Z7337,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R Z7482 u64 64),(R u4 Z154 4)⟩,⟨Z1110,(R (R Z4918 u15 15) u79 79),Z1110,Z1110⟩,⟨(R u4 Z1822 4),Z6222,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2847 117),Z6964,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4085 u15 15) u79 79),Z7679,(R Z333 u79 79)⟩,⟨Z1224,(R (R (R (R Z5040 u15 15) u79 79) u112 112) u126 126),Z1224,Z1224⟩,⟨Z2042,Z6494,Z2042,Z2042⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7076,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4386,(R Z7841 u64 64),(R u4 Z564 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5404,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2271 106),Z6732,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3353,Z7197,Z3353,Z3353⟩⟩,⟨⟨Z916,(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),Z916,Z916⟩,⟨(R u91 Z1597 91),Z5966,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2673,Z6834,Z2673,Z2673⟩,⟨Z3594,Z7372,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7418,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z4792 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u96 Z1653 96),Z6046,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2737 117),(R Z6873 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,Z3881,(R Z7555 u116 116),Z175⟩,⟨Z1132,(R (R Z4946 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6318,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R Z2911 u116 116),(R Z6999 u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4111 u15 15) u79 79),(R Z7740 u64 64),(R u68 Z378 68)⟩,⟨Z1310,(R Z5086 u126 126),Z1310,Z1310⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6562 u116 116),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R Z3102 u116 116),Z7113,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z654,Z4544,Z654,Z654⟩,⟨Z1471,(R Z5654 u102 102),Z1471,Z1471⟩,⟨Z2459,Z6758,Z2459,Z2459⟩,⟨Z3422,Z7251,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,(R Z7442 u116 116),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z4855 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1735,Z6109,Z1735,Z1735⟩,⟨(R u53 Z2758 53),Z6905,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z228,(R Z4008 u78 78),(R Z7622 u64 64),Z228⟩,⟨Z1169,(R (R (R Z4991 u15 15) u79 79) u102 102),Z1169,Z1169⟩,⟨Z1988,Z6378,Z1988,Z1988⟩,⟨Z2946,(R Z7035 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z436 u105 105),(R Z4162 u112 112),(R (R Z7768 u64 64) u116 116),(R Z436 u105 105)⟩,⟨Z1338,Z5194,Z1338,Z1338⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,⟨(R Z3234 u64 64),(R Z7136 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4656 u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1507,(R Z5734 u112 112),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6784,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3793,Z7462,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z4901 u78 78) u126 126),Z1090,Z1090⟩,⟨Z1796,(R Z6165 u64 64),Z1796,Z1796⟩,⟨(R u53 Z2818 53),Z6937,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z291,(R (R Z4056 u15 15) u79 79),(R Z7651 u64 64),Z291⟩,⟨Z1205,(R (R Z5011 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2023,Z6453,Z2023,Z2023⟩,⟨(R u57 Z3002 57),Z7061,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4258,(R (R Z7817 u64 64) u116 116),(R u91 Z529 91)⟩,⟨(R u91 Z1385 91),(R Z5338 u126 126),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2242,(R (R Z6710 u64 64) u116 116),Z2242,Z2242⟩,⟨(R u96 Z3299 96),(R Z7171 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z885,Z4697,Z885,Z885⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5858 u126 126),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2658,Z6815,Z2658,Z2658⟩,⟨Z3545,Z7344,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,Z7501,(R u4 Z158 4)⟩,⟨Z1116,(R (R Z4923 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u4 Z1831 4),Z6246,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2878,(R Z6970 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4093 u15 15) u79 79) u112 112),Z7690,(R u4 Z340 4)⟩,⟨Z1235,(R (R Z5044 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2047,Z6509,Z2047,Z2047⟩,⟨Z3066,(R Z7081 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4486 u102 102) u112 112),(R (R Z7852 u64 64) u116 116),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5412,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2293 u112 112),Z6736,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3373,Z7203,Z3373,Z3373⟩⟩,⟨⟨Z940,(R (R (R Z4745 u15 15) u78 78) u79 79),Z940,Z940⟩,⟨(R u96 Z1636 96),Z5982,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2678,Z6842,Z2678,Z2678⟩,⟨Z3609,(R Z7387 u64 64),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3683,Z7424,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z4796 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u96 Z1657 96),Z6061,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u117 Z2742 117),Z6886,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3885,(R (R Z7566 u64 64) u116 116),(R u1 Z182 1)⟩,⟨Z1141,(R (R (R Z4950 u15 15) u79 79) u126 126),Z1141,Z1141⟩,⟨Z1931,Z6338,Z1931,Z1931⟩,⟨(R u57 Z2917 57),(R Z7008 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4115 u15 15) u79 79) u126 126),(R Z7746 u116 116),(R u1 Z389 1)⟩,⟨Z1317,(R Z5113 u126 126),Z1317,Z1317⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6577,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7118,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z660,Z4552,Z660,Z660⟩,⟨Z1476,(R Z5676 u102 102),Z1476,Z1476⟩,⟨(R (R Z2475 u46 46) u64 64),Z6767,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3428,Z7265,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z7446,(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z1752 106),Z6122,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2762 53),Z6910,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z243,(R Z4028 u78 78),Z7635,Z243⟩,⟨Z1178,(R (R (R Z4997 u15 15) u79 79) u102 102),Z1178,Z1178⟩,⟨Z2001,(R Z6398 u64 64),Z2001,Z2001⟩,⟨(R u57 Z2951 57),Z7042,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4175,(R Z7785 u116 116),(R Z462 u42 42)⟩,⟨(R u91 Z1369 91),(R (R Z5251 u102 102) u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2223,Z6654,Z2223,Z2223⟩,⟨Z3243,(R Z7144 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u1 Z823 1),Z4674,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1517,Z5749,Z1517,Z1517⟩,⟨Z2582,Z6790,Z2582,Z2582⟩,⟨Z3496,(R Z7306 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,Z7468,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R (R Z4907 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1805,Z6178,Z1805,Z1805⟩,⟨(R u117 Z2833 117),Z6943,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4060 u15 15) u79 79),(R Z7665 u116 116),(R Z306 u15 15)⟩,⟨Z1212,(R (R Z5025 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2027,Z6470,Z2027,Z2027⟩,⟨(R u121 Z3026 121),(R Z7067 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4290,Z7824,(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),(R Z5359 u102 102),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2252,Z6718,Z2252,Z2252⟩,⟨Z3319,(R Z7187 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z899,Z4726,Z899,Z899⟩,⟨(R u96 Z1581 96),(R Z5864 u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2662 u116 116),Z6821,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3550,Z7353,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R Z7510 u116 116),(R u68 Z163 68)⟩,⟨Z1120,(R (R (R Z4930 u15 15) u79 79) u112 112),Z1120,Z1120⟩,⟨(R u4 Z1837 4),Z6262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2893,Z6976,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4097 u15 15) u79 79),Z7702,(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R Z5048 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z6526 u116 116),Z2055,Z2055⟩,⟨(R Z3074 u64 64),Z7087,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4502 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5525 u102 102) u112 112),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6740,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3382,Z7219,Z3382,Z3382⟩⟩,⟨⟨(R u91 Z948 91),(R (R (R (R Z4749 u15 15) u78 78) u79 79) u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1641 96),Z5994,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2683,(R Z6847 u64 64),Z2683,Z2683⟩,⟨Z3632,Z7398,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7408,(R u1 Z5 1)⟩,⟨(R u91 Z961 91),(R Z4764 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1646 96),Z6018,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2721 53),Z6858,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3874,Z7525,(R u68 Z168 68)⟩,⟨Z1125,(R (R (R Z4935 u15 15) u79 79) u126 126),Z1125,Z1125⟩,⟨(R u68 Z1857 68),(R Z6290 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2901,Z6982,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4104 u15 15) u79 79),(R Z7722 u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5053 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u102 102),Z6545,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3088,Z7098,Z3088,Z3088⟩⟩,⟨⟨Z599,Z4529,Z599,Z599⟩,⟨(R u96 Z1438 96),Z5556,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2418,(R Z6747 u64 64),Z2418,Z2418⟩,⟨Z3390,Z7230,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7433 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4825 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u1 Z1674 1),Z6078,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2751 117),Z6893,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z3975 u15 15) u78 78) u79 79),(R Z7577 u64 64),(R u65 Z208 65)⟩,⟨Z1158,(R (R (R Z4972 u15 15) u79 79) u112 112),Z1158,Z1158⟩,⟨(R Z1948 u46 46),Z6358,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7020 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4120 u15 15) u79 79),Z7756,(R u1 Z405 1)⟩,⟨Z1326,(R Z5174 u112 112),Z1326,Z1326⟩,⟨Z2191,Z6602,Z2191,Z2191⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7127 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4608,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1496 u125 125),(R Z5704 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6774,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3456,(R Z7282 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,(R Z7452 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4891 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1773,Z6138,Z1773,Z1773⟩,⟨(R (R Z2805 u102 102) u126 126),Z6922,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨Z257,(R Z4040 u78 78),(R Z7642 u64 64),Z257⟩,⟨Z1183,(R (R Z5003 u15 15) u79 79),Z1183,Z1183⟩,⟨Z2010,Z6422,Z2010,Z2010⟩,⟨(R u121 Z2976 121),Z7054,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4198,Z7797,(R u106 Z482 106)⟩,⟨(R u91 Z1375 91),(R (R Z5296 u112 112) u126 126),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2234,(R Z6669 u64 64),Z2234,Z2234⟩,⟨Z3257,Z7153,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z849 65),Z4682,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1527 96),(R (R Z5845 u112 112) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2610 u116 116),Z6800,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3505,(R Z7331 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3826,(R Z7477 u116 116),(R u4 Z149 4)⟩,⟨Z1105,(R (R Z4915 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1816,Z6206,Z1816,Z1816⟩,⟨(R u117 Z2844 117),Z6956,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4074 u15 15) u79 79) u102 102),Z7673,(R Z329 u79 79)⟩,⟨Z1221,(R (R (R Z5037 u15 15) u79 79) u112 112),Z1221,Z1221⟩,⟨Z2033,(R Z6490 u64 64),Z2033,Z2033⟩,⟨(R u121 Z3037 121),Z7072,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4306 u126 126),Z7834,(R u4 Z560 4)⟩,⟨Z1394,(R Z5399 u112 112),Z1394,Z1394⟩,⟨Z2267,Z6724,Z2267,Z2267⟩,⟨Z3341,Z7193,Z3341,Z3341⟩⟩,⟨⟨Z913,(R (R (R Z4734 u15 15) u78 78) u79 79),Z913,Z913⟩,⟨(R u91 Z1590 91),Z5954,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2670,Z6830,Z2670,Z2670⟩,⟨Z3586,(R Z7361 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7412,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z4780 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1650 96),Z6034,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2729 53),Z6869,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3878,Z7536,(R u68 Z172 68)⟩,⟨Z1129,(R (R Z4941 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1871,Z6306,Z1871,Z1871⟩,⟨(R Z2908 u116 116),(R Z6990 u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4108 u15 15) u79 79),(R (R Z7732 u64 64) u116 116),(R u68 Z372 68)⟩,⟨Z1300,Z5072,Z1300,Z1300⟩,⟨(R (R Z2105 u42 42) u45 45),Z6557,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R Z3099 u116 116),Z7108,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u109 Z645 109),Z4538,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1461,Z5576,Z1461,Z1461⟩,⟨(R u109 Z2441 109),Z6752,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3417,Z7243,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,Z7438,(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4852 u78 78) u112 112),Z1023,Z1023⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2755 53),(R Z6900 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3987 u78 78),(R Z7596 u64 64),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z4976 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1982,Z6370,Z1982,Z1982⟩,⟨(R u121 Z2938 121),(R Z7026 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4142 u102 102),(R Z7762 u64 64),(R u65 Z424 65)⟩,⟨Z1335,Z5183,Z1335,Z1335⟩,⟨Z2198,(R Z6622 u116 116),Z2198,Z2198⟩,⟨Z3231,Z7132,Z3231,Z3231⟩⟩,⟨⟨Z773,Z4620,Z773,Z773⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,Z7295,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,Z7458,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,(R (R Z4896 u78 78) u126 126),Z1079,Z1079⟩,⟨Z1788,Z6150,Z1788,Z1788⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4053 u15 15) u79 79),Z7647,(R (R Z279 u78 78) u102 102)⟩,⟨Z1192,(R (R Z5008 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2018,(R Z6442 u116 116),Z2018,Z2018⟩,⟨Z2999,Z7058,Z2999,Z2999⟩⟩,⟨⟨(R Z515 u15 15),(R Z4226 u112 112),(R Z7807 u64 64),(R Z515 u15 15)⟩,⟨(R u91 Z1379 91),Z5329,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2238 u105 105),(R Z6686 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3263 u125 125),(R Z7161 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z869,Z4692,Z869,Z869⟩,⟨(R (R Z1551 u78 78) u126 126),Z5854,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2634,Z6808,Z2634,Z2634⟩,⟨Z3533,Z7338,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3831,(R Z7487 u64 64),(R u4 Z155 4)⟩,⟨Z1113,(R (R (R Z4919 u15 15) u79 79) u126 126),Z1113,Z1113⟩,⟨(R u4 Z1825 4),(R Z6226 u116 116),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2848 117),Z6965,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z334,(R (R Z4086 u15 15) u79 79),(R Z7681 u64 64),Z334⟩,⟨(R u96 Z1226 96),(R (R (R Z5041 u15 15) u79 79) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2044,Z6498,Z2044,Z2044⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7077,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4410,(R (R Z7842 u64 64) u116 116),(R u4 Z566 4)⟩,⟨(R Z1418 u27 27),Z5405,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2272 106),Z6733,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3355,(R Z7200 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z917,(R (R (R Z4740 u15 15) u78 78) u79 79),Z917,Z917⟩,⟨(R u96 Z1633 96),Z5970,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2674,Z6836,Z2674,Z2674⟩,⟨Z3596,(R Z7381 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z7421 u116 116),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R Z4793 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u96 Z1654 96),Z6050,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u117 Z2738 117),(R Z6877 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R Z7556 u64 64),(R u1 Z176 1)⟩,⟨Z1134,(R (R Z4947 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z6322,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),(R Z7000 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4112 u15 15) u79 79),Z7742,(R u68 Z379 68)⟩,⟨Z1311,Z5087,Z1311,Z1311⟩,⟨(R u106 Z2176 106),(R Z6565 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3103 u116 116),Z7115,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z655,(R Z4546 u126 126),Z655,Z655⟩,⟨Z1472,(R Z5657 u102 102),Z1472,Z1472⟩,⟨Z2461,(R Z6763 u64 64),Z2461,Z2461⟩,⟨Z3424,(R Z7255 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R Z7443 u64 64),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R Z4856 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1736 u42 42),Z6110,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2759 53),Z6906,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z230,(R Z4016 u78 78),(R Z7626 u64 64),Z230⟩,⟨Z1172,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1172,Z1172⟩,⟨Z1995,Z6382,Z1995,Z1995⟩,⟨(R u57 Z2947 57),(R (R Z7036 u64 64) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4166,(R Z7780 u116 116),Z440⟩,⟨Z1339,(R Z5206 u126 126),Z1339,Z1339⟩,⟨Z2220,Z6642,Z2220,Z2220⟩,⟨(R Z3235 u64 64),Z7137,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4658 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1508,(R Z5737 u112 112),Z1508,Z1508⟩,⟨Z2560,Z6785,Z2560,Z2560⟩,⟨Z3491,Z7301,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3794,Z7463,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R Z4903 u78 78) u126 126),Z1093,Z1093⟩,⟨Z1799,(R Z6166 u64 64),Z1799,Z1799⟩,⟨(R u53 Z2820 53),Z6939,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4057 u15 15) u79 79),(R Z7659 u64 64),(R Z302 u15 15)⟩,⟨(R Z1207 u32 32),(R (R (R Z5022 u15 15) u79 79) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2024,Z6454,Z2024,Z2024⟩,⟨(R u57 Z3010 57),Z7062,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4270,Z7820,(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),Z5339,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2247,Z6714,Z2247,Z2247⟩,⟨(R u96 Z3308 96),(R (R Z7172 u64 64) u116 116),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z887,(R Z4702 u126 126),Z887,Z887⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z5860 u126 126),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2659,(R Z6817 u64 64),Z2659,Z2659⟩,⟨Z3546,Z7347,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3858,Z7502,(R u68 Z160 68)⟩,⟨Z1117,(R (R (R Z4925 u15 15) u79 79) u102 102),Z1117,Z1117⟩,⟨(R u4 Z1833 4),Z6250,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2880 u64 64),Z6971,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4094 u15 15) u79 79) u112 112),Z7691,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5045 u15 15) u79 79) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2050,Z6510,Z2050,Z2050⟩,⟨Z3067,Z7082,Z3067,Z3067⟩⟩,⟨⟨(R u68 Z581 68),(R Z4490 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1422 91),(R Z5413 u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6737,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3375,Z7206,Z3375,Z3375⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1638 96),Z5986,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2679,Z6843,Z2679,Z2679⟩,⟨Z3611,(R Z7391 u64 64),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3684,Z7428,(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R (R Z4797 u78 78) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u96 Z1658 96),Z6062,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u117 Z2744 117),Z6887,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,Z7567,(R u1 Z186 1)⟩,⟨Z1146,(R (R Z4951 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1937,(R Z6342 u116 116),Z1937,Z1937⟩,⟨(R u57 Z2918 57),Z7009,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4116 u15 15) u79 79) u126 126),(R Z7747 u64 64),(R u1 Z392 1)⟩,⟨Z1319,Z5114,Z1319,Z1319⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6578,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7122,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z663,(R Z4596 u112 112),Z663,Z663⟩,⟨Z1479,(R (R Z5687 u102 102) u112 112),Z1479,Z1479⟩,⟨(R Z2476 u46 46),Z6768,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z7447,Z35⟩,⟨(R u117 Z1059 117),(R (R Z4885 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1761 u102 102),Z6126,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2763 53),Z6911,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z248,(R Z4030 u78 78),Z7636,Z248⟩,⟨Z1179,(R (R (R Z4998 u15 15) u79 79) u102 102),Z1179,Z1179⟩,⟨Z2004,Z6402,Z2004,Z2004⟩,⟨(R u57 Z2953 57),Z7043,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4178,(R Z7786 u64 64),(R Z464 u42 42)⟩,⟨(R u91 Z1370 91),(R Z5261 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2224,Z6661,Z2224,Z2224⟩,⟨Z3245,Z7145,Z3245,Z3245⟩⟩,⟨⟨Z833,Z4676,Z833,Z833⟩,⟨Z1518,Z5802,Z1518,Z1518⟩,⟨Z2585,(R Z6791 u116 116),Z2585,Z2585⟩,⟨Z3498,Z7310,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,Z7471,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R (R (R Z4909 u15 15) u79 79) u102 102),Z1101,Z1101⟩,⟨Z1808,Z6186,Z1808,Z1808⟩,⟨(R u117 Z2834 117),(R Z6944 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z310,(R (R Z4065 u15 15) u79 79),(R Z7666 u64 64),Z310⟩,⟨(R u96 Z1213 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2028,Z6474,Z2028,Z2028⟩,⟨(R u121 Z3027 121),Z7068,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4291,(R Z7825 u116 116),(R u4 Z551 4)⟩,⟨(R u91 Z1390 91),(R Z5366 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2259,Z6719,Z2259,Z2259⟩,⟨Z3321,Z7189,Z3321,Z3321⟩⟩,⟨⟨Z901,(R Z4729 u126 126),Z901,Z901⟩,⟨(R u96 Z1583 96),(R Z5866 u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2663 u116 116),Z6823,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3566,Z7354,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3862,(R Z7511 u64 64),(R u68 Z164 68)⟩,⟨Z1121,(R (R Z4931 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u4 Z1838 4),Z6266,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2894,Z6977,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4098 u15 15) u79 79),Z7706,(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5049 u15 15) u79 79) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,(R Z6530 u64 64),Z2062,Z2062⟩,⟨(R Z3075 u64 64),Z7089,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4506 u102 102) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5528 u102 102),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2401,Z6742,Z2401,Z2401⟩,⟨Z3384,Z7220,Z3384,Z3384⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u96 Z1642 96),Z5998,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2684,Z6853,Z2684,Z2684⟩,⟨Z3633,Z7399,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z7409 u116 116),(R u1 Z6 1)⟩,⟨Z966,(R Z4765 u78 78),Z966,Z966⟩,⟨(R u96 Z1647 96),(R Z6022 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2724 53),Z6860,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3875,Z7528,(R u68 Z169 68)⟩,⟨Z1126,(R (R Z4936 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u68 Z1859 68),Z6294,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2905,Z6985,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4105 u15 15) u79 79),(R Z7725 u116 116),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5054 u15 15) u79 79) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6546,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3090,Z7101,Z3090,Z3090⟩⟩,⟨⟨Z605,Z4530,Z605,Z605⟩,⟨(R u96 Z1439 96),(R Z5568 u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6748,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3412,Z7232,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3706,Z7434,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z4838 u78 78) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1689 65),Z6082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6894,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7583,(R u65 Z212 65)⟩,⟨Z1160,(R (R Z4973 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1950 u46 46),Z6361,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7021 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4122,(R Z7757 u116 116),(R u65 Z415 65)⟩,⟨Z1328,(R (R Z5176 u112 112) u126 126),Z1328,Z1328⟩,⟨Z2194,Z6606,Z2194,Z2194⟩,⟨(R Z3183 u46 46),Z7128,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z677 u46 46),Z4610,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1497 u125 125),(R Z5718 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6777 u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,(R Z7286 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,Z7454,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4893 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1777,Z6142,Z1777,Z1777⟩,⟨Z2806,Z6923,Z2806,Z2806⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4044 u78 78) u126 126),Z7644,(R Z275 u78 78)⟩,⟨Z1185,(R (R (R Z5005 u15 15) u79 79) u112 112),Z1185,Z1185⟩,⟨Z2011,Z6425,Z2011,Z2011⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7055,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4206 u102 102),(R Z7801 u116 116),(R Z487 u78 78)⟩,⟨(R u91 Z1376 91),(R Z5297 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2235,(R Z6670 u64 64),Z2235,Z2235⟩,⟨(R Z3258 u125 125),Z7155,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z854 65),Z4683,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1528 96),(R (R Z5848 u112 112) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2611,Z6801,Z2611,Z2611⟩,⟨Z3506,Z7332,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3827,(R Z7478 u64 64),(R u4 Z152 4)⟩,⟨Z1107,(R (R Z4916 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1817,Z6210,Z1817,Z1817⟩,⟨(R u117 Z2845 117),(R Z6957 u116 116),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z330,(R (R Z4078 u15 15) u79 79),(R Z7676 u116 116),Z330⟩,⟨(R u96 Z1222 96),(R (R (R Z5038 u15 15) u79 79) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2038,(R Z6491 u64 64),Z2038,Z2038⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7073,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4374 u102 102),(R Z7835 u116 116),(R u4 Z561 4)⟩,⟨Z1409,(R (R Z5401 u112 112) u126 126),Z1409,Z1409⟩,⟨(R Z2268 u42 42),Z6725,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩,⟨⟨Z914,(R (R (R Z4735 u15 15) u78 78) u79 79),Z914,Z914⟩,⟨(R u91 Z1592 91),Z5958,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2671,Z6831,Z2671,Z2671⟩,⟨Z3589,Z7365,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,Z7413,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R (R Z4782 u78 78) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u96 Z1651 96),Z6038,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2735 53),Z6871,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3879,Z7540,(R u68 Z173 68)⟩,⟨Z1130,(R (R Z4943 u15 15) u79 79),Z1130,Z1130⟩,⟨(R u53 Z1874 53),Z6309,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2909,(R Z6991 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4109 u15 15) u79 79),Z7735,(R u68 Z373 68)⟩,⟨Z1302,Z5074,Z1302,Z1302⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6558,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R Z3100 u116 116),Z7110,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4540,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1469,(R Z5582 u126 126),Z1469,Z1469⟩,⟨Z2444,Z6754,Z2444,Z2444⟩,⟨Z3418,(R Z7246 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,Z7439,(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R Z4853 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1724,Z6102,Z1724,Z1724⟩,⟨(R u53 Z2756 53),Z6903,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3988 u78 78),(R Z7604 u64 64),(R u65 Z219 65)⟩,⟨Z1166,(R (R (R Z4977 u15 15) u79 79) u126 126),Z1166,Z1166⟩,⟨Z1984,Z6374,Z1984,Z1984⟩,⟨(R u121 Z2943 121),Z7028,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4146,(R Z7766 u116 116),(R u65 Z427 65)⟩,⟨Z1336,Z5184,Z1336,Z1336⟩,⟨Z2200,(R Z6626 u64 64),Z2200,Z2200⟩,⟨(R Z3232 u64 64),Z7134,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4652 u112 112),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1505,Z5722,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6782,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3479,Z7296,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R Z7460 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z4898 u78 78),Z1087,Z1087⟩,⟨Z1789,Z6158,Z1789,Z1789⟩,⟨(R u53 Z2810 53),Z6935,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4054 u15 15) u79 79),Z7649,(R (R Z280 u78 78) u102 102)⟩,⟨Z1198,(R (R Z5009 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2020,(R Z6446 u64 64),Z2020,Z2020⟩,⟨(R u57 Z3000 57),Z7059,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4230,(R Z7810 u116 116),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1381 91),(R Z5333 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2239 u105 105),(R Z6702 u116 116),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3295,(R Z7162 u64 64),Z3295,Z3295⟩⟩,⟨⟨Z875,Z4694,Z875,Z875⟩,⟨Z1553,(R Z5855 u126 126),Z1553,Z1553⟩,⟨Z2635,Z6809,Z2635,Z2635⟩,⟨Z3534,(R Z7342 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3837,(R (R Z7488 u64 64) u116 116),(R u4 Z156 4)⟩,⟨Z1114,(R (R Z4920 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u4 Z1827 4),(R Z6230 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2857,Z6968,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4087 u15 15) u79 79),(R Z7686 u64 64),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R (R Z5042 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2045,Z6502,Z2045,Z2045⟩,⟨Z3052,Z7079,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),Z4418,(R Z7847 u64 64),(R u68 Z574 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5408,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2282 106),Z6734,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3357,(R Z7201 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z930,(R (R (R Z4742 u15 15) u78 78) u79 79),Z930,Z930⟩,⟨(R u96 Z1634 96),Z5974,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2675,(R Z6838 u64 64),Z2675,Z2675⟩,⟨Z3603,Z7383,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R Z7422 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4794 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u96 Z1655 96),Z6054,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u117 Z2740 117),(R Z6882 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R Z7560 u64 64),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z4948 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6326,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2915 57),Z7004,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z384,(R (R (R Z4113 u15 15) u79 79) u126 126),Z7743,Z384⟩,⟨Z1313,(R Z5108 u112 112),Z1313,Z1313⟩,⟨(R u106 Z2178 106),(R Z6566 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3104 u116 116),(R Z7116 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z657,(R Z4548 u126 126),Z657,Z657⟩,⟨Z1473,(R Z5660 u102 102),Z1473,Z1473⟩,⟨Z2463,Z6764,Z2463,Z2463⟩,⟨Z3425,(R Z7256 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z7444,(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z4871 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1738 u42 42),Z6114,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2760 53),Z6907,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z236,(R (R Z4024 u78 78) u112 112),(R (R Z7632 u64 64) u116 116),Z236⟩,⟨Z1176,(R (R (R (R Z4995 u15 15) u79 79) u102 102) u112 112),Z1176,Z1176⟩,⟨Z1998,Z6390,Z1998,Z1998⟩,⟨(R u57 Z2948 57),Z7038,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z452,Z4170,Z7782,Z452⟩,⟨Z1340,(R Z5233 u126 126),Z1340,Z1340⟩,⟨Z2221,(R Z6646 u116 116),Z2221,Z2221⟩,⟨Z3237,Z7139,Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4666 u112 112) u126 126),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1509,Z5739,Z1509,Z1509⟩,⟨Z2576,Z6787,Z2576,Z2576⟩,⟨Z3493,Z7302,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,Z7465,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,(R (R Z4904 u15 15) u79 79),Z1097,Z1097⟩,⟨Z1802,Z6170,Z1802,Z1802⟩,⟨(R u53 Z2821 53),Z6940,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4058 u15 15) u79 79),Z7660,(R Z303 u15 15)⟩,⟨(R Z1208 u32 32),(R (R Z5023 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2025,Z6462,Z2025,Z2025⟩,⟨(R u57 Z3011 57),Z7063,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4278,(R Z7821 u116 116),(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),(R Z5352 u102 102),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z6716,Z2248,Z2248⟩,⟨(R (R Z3311 u112 112) u126 126),Z7173,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z888,(R Z4714 u126 126),Z888,Z888⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5861,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R Z2660 u116 116),Z6818,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3547,Z7348,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3859,Z7506,(R u68 Z161 68)⟩,⟨Z1118,(R (R Z4926 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u4 Z1834 4),Z6253,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2881 u64 64),Z6972,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4095 u15 15) u79 79) u112 112),(R Z7695 u116 116),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5046 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2052,Z6514,Z2052,Z2052⟩,⟨Z3072,Z7083,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z583 68),(R Z4494 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1423 91),(R Z5417 u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6738,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3376,Z7209,Z3376,Z3376⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1639 96),Z5989,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2680,Z6845,Z2680,Z2680⟩,⟨Z3613,(R Z7396 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7429,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4798 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),Z6070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2745 117),Z6888,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3907,Z7568,(R u65 Z202 65)⟩,⟨Z1151,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1151,Z1151⟩,⟨(R Z1945 u46 46),(R Z6346 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2920 57),(R Z7014 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4117 u15 15) u79 79),Z7748,(R u1 Z398 1)⟩,⟨Z1320,(R Z5127 u102 102),Z1320,Z1320⟩,⟨(R u106 Z2182 106),Z6582,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7123,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z664,Z4600,Z664,Z664⟩,⟨Z1481,(R (R Z5689 u102 102) u112 112),Z1481,Z1481⟩,⟨(R (R Z2477 u46 46) u64 64),Z6769,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3761,Z7448,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1765,Z6129,Z1765,Z1765⟩,⟨(R u117 Z2780 117),Z6914,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z249,(R Z4032 u78 78),Z7637,Z249⟩,⟨Z1180,(R (R (R Z4999 u15 15) u79 79) u102 102),Z1180,Z1180⟩,⟨Z2007,Z6406,Z2007,Z2007⟩,⟨(R u57 Z2955 57),Z7047,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4182 u126 126),Z7788,(R Z466 u42 42)⟩,⟨(R u91 Z1372 91),Z5263,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2225,Z6662,Z2225,Z2225⟩,⟨Z3247,Z7146,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z840 65),Z4678,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1519,(R Z5838 u112 112),Z1519,Z1519⟩,⟨(R Z2607 u116 116),(R Z6792 u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3500,Z7321,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3803,(R Z7472 u116 116),(R u4 Z143 4)⟩,⟨Z1102,(R (R Z4910 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1813,Z6190,Z1813,Z1813⟩,⟨(R u117 Z2835 117),(R Z6945 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z317,(R (R Z4066 u15 15) u79 79),Z7667,Z317⟩,⟨(R u96 Z1216 96),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2029,Z6482,Z2029,Z2029⟩,⟨(R u121 Z3028 121),Z7069,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4294,(R Z7826 u64 64),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),Z5369,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2261,Z6721,Z2261,Z2261⟩,⟨Z3327,Z7190,Z3327,Z3327⟩⟩,⟨⟨Z903,(R Z4730 u126 126),Z903,Z903⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5867,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2665,Z6826,Z2665,Z2665⟩,⟨Z3581,Z7356,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,Z7512,(R u68 Z165 68)⟩,⟨Z1122,(R (R Z4932 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u68 Z1848 68),Z6270,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2895,Z6979,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4101 u15 15) u79 79),Z7712,(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5050 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2066,Z6537,Z2066,Z2066⟩,⟨(R Z3077 u64 64),Z7092,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4510 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5535 u112 112),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2406,Z6743,Z2406,Z2406⟩,⟨Z3385,Z7221,Z3385,Z3385⟩⟩,⟨⟨(R u91 Z954 91),(R Z4752 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1643 96),Z6002,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2689,(R Z6855 u64 64),Z2689,Z2689⟩,⟨Z3635,Z7400,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z7410 u64 64),(R u1 Z7 1)⟩,⟨Z970,(R (R Z4766 u78 78) u126 126),Z970,Z970⟩,⟨(R u96 Z1648 96),(R Z6026 u64 64),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u53 Z2725 53),(R Z6861 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3876,(R Z7529 u116 116),(R u68 Z170 68)⟩,⟨Z1127,(R (R Z4938 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u68 Z1862 68),Z6298,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2906 u116 116),Z6987,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4106 u15 15) u79 79),(R Z7726 u64 64),(R u68 Z367 68)⟩,⟨Z1288,(R (R Z5055 u15 15) u79 79),Z1288,Z1288⟩,⟨(R Z2081 u112 112),Z6549,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3094,(R Z7106 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4534,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1447,(R (R Z5570 u112 112) u126 126),Z1447,Z1447⟩,⟨(R u109 Z2438 109),Z6749,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3413,(R Z7237 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,Z7435,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1698 65),Z6090,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,Z6898,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R Z3982 u78 78),(R Z7586 u116 116),(R u65 Z213 65)⟩,⟨Z1161,(R (R Z4974 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R u121 Z2934 121),Z7022,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4126,(R Z7758 u64 64),(R u65 Z418 65)⟩,⟨Z1329,Z5179,Z1329,Z1329⟩,⟨Z2196,Z6610,Z2196,Z2196⟩,⟨Z3211,Z7129,Z3211,Z3211⟩⟩,⟨⟨Z758,Z4612,Z758,Z758⟩,⟨(R Z1498 u125 125),Z5719,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6778 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,(R (R Z7292 u64 64) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,Z7455,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1070,(R Z4894 u78 78),Z1070,Z1070⟩,⟨Z1782,Z6145,Z1782,Z1782⟩,⟨(R u53 Z2807 53),(R Z6931 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4050 u15 15) u79 79),Z7645,(R (R Z276 u78 78) u102 102)⟩,⟨Z1186,(R (R Z5006 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2012,Z6426,Z2012,Z2012⟩,⟨(R u121 Z2981 121),Z7056,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,Z4210,Z7803,Z493⟩,⟨(R u91 Z1377 91),(R Z5308 u126 126),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2236 u105 105),Z6678,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3259 u125 125),Z7158,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z859,(R Z4686 u126 126),Z859,Z859⟩,⟨Z1531,(R Z5849 u112 112),Z1531,Z1531⟩,⟨Z2613,Z6803,Z2613,Z2613⟩,⟨Z3527,Z7333,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R Z7481 u116 116),(R u4 Z153 4)⟩,⟨Z1108,(R (R Z4917 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨(R u117 Z2846 117),(R Z6958 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4080 u15 15) u79 79),(R Z7677 u64 64),(R Z332 u79 79)⟩,⟨(R u96 Z1223 96),(R (R (R Z5039 u15 15) u79 79) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2040,Z6493,Z2040,Z2040⟩,⟨(R u121 Z3039 121),Z7074,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4378,(R Z7836 u64 64),(R u4 Z563 4)⟩,⟨Z1410,Z5403,Z1410,Z1410⟩,⟨(R u106 Z2270 106),(R Z6730 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3352,Z7196,Z3352,Z3352⟩⟩,⟨⟨Z915,(R (R (R Z4737 u15 15) u78 78) u79 79),Z915,Z915⟩,⟨Z1594,Z5962,Z1594,Z1594⟩,⟨Z2672,Z6833,Z2672,Z2672⟩,⟨Z3591,(R Z7369 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,Z7417,(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z4787 u78 78) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u96 Z1652 96),Z6042,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 Z2736 53),(R Z6872 u116 116),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,Z7546,(R u68 Z174 68)⟩,⟨Z1131,(R (R (R Z4945 u15 15) u79 79) u112 112),Z1131,Z1131⟩,⟨(R u117 Z1909 117),Z6310,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2910 u116 116),Z6995,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4110 u15 15) u79 79),Z7738,(R u68 Z377 68)⟩,⟨Z1305,Z5084,Z1305,Z1305⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z6561 u116 116),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3101,Z7112,Z3101,Z3101⟩⟩,⟨⟨Z653,Z4542,Z653,Z653⟩,⟨Z1470,(R Z5586 u126 126),Z1470,Z1470⟩,⟨(R (R Z2452 u79 79) u112 112),Z6755,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3420,(R Z7247 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,Z7441,(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R Z4854 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1734 u42 42),Z6106,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2757 53),Z6904,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z225,(R (R Z4004 u78 78) u102 102),(R Z7621 u116 116),Z225⟩,⟨Z1167,(R (R Z4978 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1986,Z6377,Z1986,Z1986⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7030 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4154,(R Z7767 u64 64),(R u65 Z430 65)⟩,⟨Z1337,(R Z5192 u126 126),Z1337,Z1337⟩,⟨Z2207,Z6630,Z2207,Z2207⟩,⟨(R Z3233 u64 64),(R Z7135 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4654 u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1506,(R Z5723 u126 126),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6783,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,Z7297,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,Z7461,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R Z4899 u78 78) u126 126),Z1088,Z1088⟩,⟨Z1790,(R Z6162 u116 116),Z1790,Z1790⟩,⟨(R u53 Z2817 53),Z6936,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,(R (R Z4055 u15 15) u79 79),(R Z7650 u116 116),Z281⟩,⟨(R Z1203 u32 32),(R (R (R Z5010 u15 15) u79 79) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2021,Z6450,Z2021,Z2021⟩,⟨(R u57 Z3001 57),Z7060,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z523,Z4250,(R Z7811 u64 64),Z523⟩,⟨(R u91 Z1384 91),Z5336,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2241 u105 105),(R Z6706 u64 64),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u96 Z3297 96),(R Z7166 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z882,Z4696,Z882,Z882⟩,⟨Z1568,Z5856,Z1568,Z1568⟩,⟨Z2639,Z6810,Z2639,Z2639⟩,⟨Z3540,Z7343,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3839,(R Z7499 u116 116),(R u4 Z157 4)⟩,⟨Z1115,(R (R Z4921 u15 15) u79 79),Z1115,Z1115⟩,⟨(R u4 Z1828 4),Z6234,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2859,(R Z6969 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4088 u15 15) u79 79),(R (R Z7687 u64 64) u116 116),(R u4 Z339 4)⟩,⟨Z1231,(R (R Z5043 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2046,Z6506,Z2046,Z2046⟩,⟨Z3061,(R Z7080 u116 116),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z577 68),(R Z4470 u102 102),(R (R Z7848 u64 64) u116 116),(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),Z5409,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2284 106),Z6735,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3359,Z7202,Z3359,Z3359⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R (R Z4744 u15 15) u78 78) u79 79) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1635 96),Z5978,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2677,Z6839,Z2677,Z2677⟩,⟨Z3606,(R Z7386 u116 116),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,Z7423,(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z4795 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u96 Z1656 96),Z6058,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u117 Z2741 117),(R (R Z6883 u64 64) u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3884,(R Z7565 u64 64),(R u1 Z181 1)⟩,⟨Z1137,(R (R Z4949 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6330,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2916 57),(R Z7007 u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,(R (R (R Z4114 u15 15) u79 79) u126 126),Z7745,Z387⟩,⟨Z1316,Z5111,Z1316,Z1316⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6570,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z658,Z4550,Z658,Z658⟩,⟨Z1475,(R Z5662 u102 102),Z1475,Z1475⟩,⟨Z2472,Z6766,Z2472,Z2472⟩,⟨Z3427,Z7260,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7445,(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z1746 106),Z6118,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2761 53),Z6909,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z237,(R Z4027 u78 78),Z7633,Z237⟩,⟨Z1177,(R (R (R Z4996 u15 15) u79 79) u102 102),Z1177,Z1177⟩,⟨Z2000,(R Z6394 u116 116),Z2000,Z2000⟩,⟨(R u57 Z2950 57),Z7041,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z461,Z4174,Z7784,Z461⟩,⟨(R u91 Z1368 91),(R Z5247 u102 102),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2222,(R Z6650 u64 64),Z2222,Z2222⟩,⟨Z3242,Z7142,Z3242,Z3242⟩⟩,⟨⟨(R u1 Z814 1),(R Z4670 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1510,Z5743,Z1510,Z1510⟩,⟨Z2581,Z6788,Z2581,Z2581⟩,⟨Z3495,(R Z7305 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R Z7466 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z4905 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1803,Z6174,Z1803,Z1803⟩,⟨(R u53 Z2822 53),Z6941,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z304,(R (R Z4059 u15 15) u79 79),Z7661,Z304⟩,⟨(R u96 Z1210 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2026,Z6469,Z2026,Z2026⟩,⟨(R u57 Z3013 57),(R Z7066 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,(R Z4286 u112 112),(R Z7822 u64 64),Z546⟩,⟨(R u91 Z1388 91),(R (R Z5356 u102 102) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,Z6717,Z2249,Z2249⟩,⟨Z3317,Z7178,Z3317,Z3317⟩⟩,⟨⟨Z895,Z4718,Z895,Z895⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5862 u126 126),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2661 u116 116),Z6819,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3548,(R Z7352 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,Z7509,(R u68 Z162 68)⟩,⟨Z1119,(R (R Z4928 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u4 Z1836 4),Z6254,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2883 u64 64),Z6975,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4096 u15 15) u79 79) u112 112),(R Z7696 u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z5047 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,Z6522,Z2053,Z2053⟩,⟨(R Z3073 u64 64),Z7085,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4498 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1424 91),(R Z5521 u102 102),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6739,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3378,Z7216,Z3378,Z3378⟩⟩,⟨⟨(R u91 Z945 91),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1640 96),Z5990,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2681,(R Z6846 u116 116),Z2681,Z2681⟩,⟨Z3620,(R (R Z7397 u64 64) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7431,(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z4819 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u1 Z1666 1),Z6074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2747 117),Z6891,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z3973 u15 15) u78 78) u79 79),Z7575,(R u65 Z206 65)⟩,⟨Z1152,(R (R Z4968 u15 15) u79 79),Z1152,Z1152⟩,⟨(R Z1946 u46 46),Z6350,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2922 57),(R Z7015 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4118 u15 15) u79 79),(R Z7753 u64 64),(R u1 Z401 1)⟩,⟨Z1322,(R Z5134 u102 102),Z1322,Z1322⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6590,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3180 u64 64),Z7125,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z666,Z4602,Z666,Z666⟩,⟨Z1487,(R (R Z5692 u102 102) u112 112),Z1487,Z1487⟩,⟨(R (R Z2478 u46 46) u64 64),Z6770,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3445,(R Z7276 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3762,Z7450,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4889 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1770,Z6130,Z1770,Z1770⟩,⟨(R u117 Z2783 117),(R Z6916 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z250,(R Z4035 u78 78),Z7640,Z250⟩,⟨Z1181,(R (R (R (R Z5000 u15 15) u79 79) u102 102) u126 126),Z1181,Z1181⟩,⟨Z2008,Z6409,Z2008,Z2008⟩,⟨(R u121 Z2974 121),(R Z7052 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4186,(R Z7795 u64 64),(R u106 Z470 106)⟩,⟨(R u91 Z1373 91),Z5281,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2232,Z6663,Z2232,Z2232⟩,⟨Z3254,Z7149,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z843 65),Z4680,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1520,(R Z5839 u112 112),Z1520,Z1520⟩,⟨(R Z2608 u116 116),Z6796,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3501,Z7322,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3806,Z7474,(R u4 Z144 4)⟩,⟨Z1103,(R (R Z4912 u15 15) u79 79),Z1103,Z1103⟩,⟨Z1814,Z6193,Z1814,Z1814⟩,⟨(R u117 Z2836 117),Z6949,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z323,(R (R Z4067 u15 15) u79 79),(R Z7671 u116 116),Z323⟩,⟨(R u96 Z1217 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2030,(R Z6486 u116 116),Z2030,Z2030⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7070,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4302,(R Z7831 u64 64),(R u4 Z555 4)⟩,⟨(R u91 Z1392 91),(R Z5371 u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2264 u42 42),Z6722,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3331,Z7191,Z3331,Z3331⟩⟩,⟨⟨Z908,(R Z4731 u126 126),Z908,Z908⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5869 u126 126),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2667,(R Z6828 u64 64),Z2667,Z2667⟩,⟨Z3583,Z7357,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,Z7516,(R u68 Z166 68)⟩,⟨Z1123,(R (R Z4933 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u68 Z1851 68),Z6274,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2899,(R Z6980 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4102 u15 15) u79 79),Z7720,(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5051 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6538,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R Z3078 u64 64),Z7096,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4520,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1429 91),Z5538,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,Z6745,Z2407,Z2407⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨Z956,(R (R Z4761 u78 78) u112 112),Z956,Z956⟩,⟨(R u96 Z1644 96),Z6006,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2690,Z6856,Z2690,Z2690⟩,⟨Z3637,Z7401,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36760 ok36760)
