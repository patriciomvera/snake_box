import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s34970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473717) (lf 90117) (lf 90117)) (node (lf 15637749925) (lf 8855473077860397006892) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1022435873809694758) (lf 6107521091) (lf 6107521091)) (node (lf 128108608659625) (lf 7674674281662374150170) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 105015105904807) (lf 138550679928886) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101206733) (lf 140754334449752) (lf 15101206733) (lf 15101206733)) (node (lf 17114734831) (lf 1153035864554209312) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 139647037456436) (lf 5973155865) (lf 5973155865)) (node (lf 105015642841239) (lf 8412697194487219961932) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272279) (lf 1153024868095590412) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 1153024870511509552) (lf 7986667575) (lf 7986667575))) (node (node (lf 1335331) (lf 1294388) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298398) (lf 1022401787874983958) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123710025179345) (lf 1153049057485979662) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162371) (lf 1153035866970128452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 139649654702126) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022420481854636088) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 7010501426313609642016) (lf 909355) (lf 909355))) (node (node (lf 1215997189164187654) (lf 3359091) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11216124826914660876304) (lf 123157785346106) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 7231799293808627335180) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 7231952429390097743908) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1319067) (lf 14630469639) (lf 1319067) (lf 1319067)) (node (lf 1405154423445192728) (lf 9371954915616207143002) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126021967331803290) (lf 6493929531958414721038) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17248887001) (lf 7010609525898806263864) (lf 17248887001) (lf 17248887001))) (node (node (lf 88255274414891845003001860) (lf 17046945918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 1022405086678351898) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 7674584207470803320854) (lf 827491) (lf 827491)) (lf 3326221))) (node (node (node (lf 139269) (lf 3211601) (lf 139269) (lf 139269)) (node (lf 103915728511141) (lf 14630469684) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989003) (lf 972880880249536572) (lf 14966989003) (lf 14966989003)) (node (lf 2056363) (lf 7231916398394055458848) (lf 2056363) (lf 2056363))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 138552156323916) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 7305631306099873546252) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 8191327236412815376420) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014166282391) (lf 17046757502) (lf 105014166282391) (lf 105014166282391)) (node (lf 102816351084699) (lf 1022413881831981068) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357932669026390) (lf 1153009475066789902) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 2056411) (lf 7969849227131725791292) (lf 2056411) (lf 2056411))) (node (node (lf 88859811120685952352403462) (lf 1135032461027147876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 1022421579755667488) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 7010609507207108591638) (lf 128108474179749) (lf 128108474179749)) (lf 3277083))) (node (node (node (lf 1646761) (lf 3277151) (lf 1646761) (lf 1646761)) (node (lf 26941189349415) (lf 1144034160575987764) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074081079438) (lf 1044959921273897028) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175177933) (lf 1153024869437767712) (lf 16175177933) (lf 16175177933))) (node (node (lf 1237015) (lf 11543085063) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 131956428636256) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 6789194529629104635916) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 1153024869840420902) (lf 2056419) (lf 2056419))) (node (node (lf 8191075032088930599054) (lf 1026943867054456839) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148527) (lf 1022407284896333838) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967038111) (lf 1153022669206519822) (lf 14967038111) (lf 14967038111)) (node (lf 141304358953183) (lf 1153043563014766652) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2751782949) (lf 138550008840236) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1022424878559035428) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 1153049058022850582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260711)))) (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 8560118009301034123428) (lf 8264961095818015064110) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 1022418282294476848) (lf 14698520779) (lf 14698520779)) (node (lf 16175145189) (lf 8560136011600552755226) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797121270128132100) (lf 3309929) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 8486421108292781178934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 140754334580840) (lf 16174948553) (lf 16174948553)) (node (lf 1958119) (lf 7231871364596804927524) (lf 1958119) (lf 1958119))) (node (node (lf 1270064576834265106) (lf 1080963975187660854) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 135801968320663) (lf 9298167931624653324364) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 7305793435686459179020) (lf 14564384969) (lf 14564384969)) (node (lf 2023607) (lf 8191237171017337569328) (lf 2023607) (lf 2023607))) (node (node (lf 11476967587) (lf 1026920781202620470) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1022413882503069718) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 6493974572352735019030) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 1153043563685855302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3260741) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 8265123225404600696878) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 1022435875017654328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958125) (lf 8560027928508030550048) (lf 1958125) (lf 1958125))) (node (node (lf 96217938911371) (lf 3539315) (lf 96217938911371) (lf 96217938911371)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728707) (lf 5903651734897633214476) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 7010609514903689986084) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1548443) (lf 15033491552) (lf 1548443) (lf 1548443)) (node (lf 1531963) (lf 8486529217773582450784) (lf 1531963) (lf 1531963)) (node (lf 8389402715) (lf 1153003977508569102) (lf 8389402715) (lf 8389402715)) (node (lf 140753999036632) (lf 1153024871048380472) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 125905692598437) (lf 1135019266887614540) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940561512800755716) (lf 1022424877887946778) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876195) (lf 7674593214670058078230) (lf 1876195) (lf 1876195)) (lf 3260687))) (node (node (node (lf 204817) (lf 3424599) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 16107044916) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027382927) (lf 1044959920737026108) (lf 14027382927) (lf 14027382927)) (node (lf 7584194661) (lf 8560081971703559094304) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 102266796662946) (lf 126458199326806) (lf 102266796662946) (lf 102266796662946)) (node (lf 52232641372183) (lf 1153009474932572172) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 6936768496512700645414) (lf 974965) (lf 974965))) (node (node (lf 122608365609119) (lf 1035940073541779532) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224218816401005428890) (lf 1022421578413490188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321435) (lf 8191093037137563779086) (lf 15101321435) (lf 15101321435)) (node (lf 141304224653501) (lf 7674728343549600366652) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005338443943) (lf 981879282806980652) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036163) (lf 1022431475360464928) (lf 14430036163) (lf 14430036163)) (node (lf 1044961022799544484) (lf 1153024868766679062) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277089))) (node (node (node (lf 1812045835) (lf 3514795) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 1144037459110920244) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1022439174492110918) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 7969849211738563002400) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044238889312262) (lf 819750798753185838) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93696104730989123407855638) (lf 131956697071716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 7674638245168773726220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 8560226090190170095654) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140077751713934) (lf 1135030260460388448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309487) (lf 846754801915494414) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 1153025967741452302) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 8191246185913173721150) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288670245) (lf 9298077842039919706156) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1044959919126413348) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 7231844337501482516506) (lf 1908841) (lf 1908841)) (lf 3440941)))) (node (node (node (node (lf 548883) (lf 3277113) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 112161863598126) (lf 3959808043) (lf 3959808043)) (node (lf 1663115) (lf 1022425978875985968) (lf 1663115) (lf 1663115)) (node (lf 16175145161) (lf 8191210137324945391642) (lf 16175145161) (lf 16175145161))) (node (node (lf 11611021453) (lf 3457387) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 9298122883533751631926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 7231763265011608305676) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958063) (lf 6789194542823244169252) (lf 1958063) (lf 1958063))) (node (node (lf 14698143899) (lf 981886982408585274) (lf 14698143899) (lf 14698143899)) (node (lf 9076626847213796245654) (lf 9298140915524447191126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1153029266142167052) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 1153030368069730352) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013887651) (lf 13691502668) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1022424877619511318) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441441) (lf 7231844335302459260950) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227913) (lf 1153043564356943952) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 918834384642424884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 1022421581634715708) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 7010510433512864399392) (lf 1941675) (lf 1941675))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 9371954898024021098554) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564352197) (lf 1153006176397639692) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347121) (lf 7231979450987862016036) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684894349) (lf 15436144742) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550600218) (lf 124805710831654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 191323345518682) (lf 6493974567954688507918) (lf 191323345518682) (lf 191323345518682)) (node (lf 140753059381432) (lf 8560172056890246201400) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 125355869642914) (lf 1144031963700510806) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758963909) (lf 738678306463055904) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 7231916392896497319958) (lf 1876069) (lf 1876069)) (lf 3211543))) (node (node (node (lf 598041) (lf 3227993) (lf 598041) (lf 598041)) (node (lf 130304812884109) (lf 1008918473160097844) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966939847) (lf 140754334220348) (lf 14966939847) (lf 14966939847)) (node (lf 8389501029) (lf 7231952427191074488352) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 1105925) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864357) (lf 123159932829786) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 7674584201973245181964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 6936804525309719674918) (lf 974899) (lf 974899))) (node (node (lf 105014032031887) (lf 1080981567373705302) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 1022435872064864268) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603743) (lf 7674593210272011567118) (lf 17114603743) (lf 17114603743)) (node (lf 1153060609606910140) (lf 8560181066288524214332) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 127005875298467) (lf 8043618180232095678508) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 1044959918857977888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 7305793441184017317910) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173))) (node (node (node (lf 11476770955) (lf 3457381) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 8264979114614571089974) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418129) (lf 1022435876628267088) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007367613317292) (lf 7305793446681575456800) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117658348609670) (lf 1035923580867362862) (lf 117658348609670) (lf 117658348609670)) (node (lf 101717107957911) (lf 138553901154406) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 7231952416195958210572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 7674674293757002055728) (lf 8389566517) (lf 8389566517))) (node (node (lf 158336117121048) (lf 1144040758250029158) (lf 158336117121048) (lf 158336117121048)) (node (lf 140200551866543) (lf 1022431474152505358) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 8560172033800502018062) (lf 53332690018385) (lf 53332690018385)) (node (lf 17249067261) (lf 1153035866567475262) (lf 17249067261) (lf 17249067261))) (node (node (lf 7046832169) (lf 9298122878036193493036) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 1022418281623388198) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243881) (lf 7674584209669826576410) (lf 62129454243881) (lf 62129454243881)) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 125356003328046) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 1044959919931719728) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 6125057710773940551712) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 62125695688721) (lf 9371954895824997842998) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 5903633720499123699724) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 8191147092427720228900) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102815008776331) (lf 13691314252) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772813353) (lf 9371972927815693402198) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825607806998102042) (lf 8191327223218675843084) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249001689) (lf 8191327243009885143088) (lf 17249001689) (lf 17249001689))) (node (node (lf 55528894308389) (lf 15302115428) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 1022439171270885398) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564909216) (lf 1153009475603660822) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 981886979388424244) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697804) (lf 891816086956720188) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958059) (lf 8560036935707285307424) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 3441021) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 123158993305676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14497235140) (lf 6789122472035066576908) (lf 14497235140) (lf 14497235140)) (node (lf 132506789224625) (lf 8560181053094384680996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88521357615247) (lf 16912449543) (lf 88521357615247) (lf 88521357615247)) (node (lf 105016045559963) (lf 1022401787203895308) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 7231844330904412749838) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007707) (lf 8560289150480558047288) (lf 1007707) (lf 1007707))) (node (node (lf 56628540203047) (lf 1026943870946803808) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1022413883174158368) (lf 1630279) (lf 1630279)) (node (lf 107598382910851810972958756) (lf 6936804516513626652694) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3326231))) (node (node (node (lf 1384583) (lf 3195229) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 1008923970718318644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040648847) (lf 1022425980218163268) (lf 16040648847) (lf 16040648847)) (node (lf 8389500973) (lf 7674692299359418548256) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 119857371734106) (lf 14027071633) (lf 14027071633)) (node (lf 11363716799950966136868) (lf 138553095848026) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441649815) (lf 7231871351402665394188) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 7010609516003201613862) (lf 2056439) (lf 2056439))) (node (node (lf 122606218043535) (lf 1035947770123173978) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091067) (lf 140754333827084) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 8560081961807954444302) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902529086) (lf 8560226102284798001212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322021408760414342) (lf 123156845821996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 1022413883442593828) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1153030366324899862) (lf 128108608413863) (lf 128108608413863)) (lf 3326245))) (node (node (node (lf 13624270987) (lf 3408231) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 123157516910646) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226405969936) (lf 140754334384208) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523735143) (lf 1153030366995988512) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 123151745187847) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 139654889193596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977304) (lf 7010609501709550452748) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8523800663) (lf 7231970450385677025328) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805829777) (lf 819750800296689710) (lf 10805829777) (lf 10805829777)) (node (lf 140200551833759) (lf 140747018625038) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510288929) (lf 1153035863346249742) (lf 6510288929) (lf 6510288929)) (node (lf 17249050865) (lf 1153049060707205182) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416524455) (lf 9298140892434703007788) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1022421580158320678) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960348811304) (lf 7674638252865355120666) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 9372026947921477763116) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1044959919260631078) (lf 6107521035) (lf 6107521035)) (node (lf 16175145191) (lf 8560117997202043240474) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887652990688889487364) (lf 3211625) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105904783) (lf 139650191573046) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948557) (lf 1044959923018727518) (lf 16174948557) (lf 16174948557)) (node (lf 1974511) (lf 8191327234213792120864) (lf 1974511) (lf 1974511))) (node (node (lf 1269787) (lf 12214919222) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 9371927886321861476428) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 8191210129628363997196) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 1153025970023153712) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 112160789856308) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 1022405086409916438) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 141302345490649) (lf 7010456384819777716246) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195139) (lf 8560289157077627813956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106663500660870) (lf 3178821) (lf 106663500660870) (lf 106663500660870)) (node (lf 12550758539) (lf 8043744282121173909550) (lf 12550758539) (lf 12550758539)) (node (lf 5436448781) (lf 1022424879901212728) (lf 5436448781) (lf 5436448781)) (node (lf 811051) (lf 7231862355198526914592) (lf 811051) (lf 811051))) (node (node (lf 87420906365067) (lf 3391859) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524526761) (lf 125356808634426) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 7674521151578461880332) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074449) (lf 7674674287159932289060) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805797005) (lf 14630838362) (lf 10805797005) (lf 10805797005)) (node (lf 1405154423310975000) (lf 9371972930014716657754) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126020317460381850) (lf 6789077437138304417806) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248886969) (lf 7231970454783723536440) (lf 17248886969) (lf 17248886969))) (node (node (lf 95119098552483) (lf 981896879556739148) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681079912863791333380) (lf 1022407285701640218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 8560027923010472411158) (lf 843875) (lf 843875)) (lf 3162383))) (node (node (node (lf 204805) (lf 3244369) (lf 204805) (lf 204805)) (node (lf 97318390243469) (lf 15033172020) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415695) (lf 1022435875286089788) (lf 14027415695) (lf 14027415695)) (node (lf 1663147) (lf 7305703374689027883040) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 139651667968076) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 7674566187574735667212) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445818464107209818288) (lf 1153040262869221412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 122606352326807) (lf 981896878013235276) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224227824150620029098) (lf 1022418279878557708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576329145255452762) (lf 6493992582353198022670) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 2056379) (lf 8191210156016643063868) (lf 2056379) (lf 2056379))) (node (node (lf 96218610196643) (lf 1135039058096914544) (lf 96218610196643) (lf 96218610196643)) (node (lf 12027736550504451858438) (lf 1130507970812559392) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1062977070778040516) (lf 7231970436092025864214) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178785))) (node (node (node (lf 109962438246534) (lf 3318163) (lf 109962438246534) (lf 109962438246534)) (node (lf 26941189349391) (lf 1026943867054456884) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071978771065159822) (lf 140752723673156) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177901) (lf 7231979448788838760480) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256632912558071889926) (lf 11543830572) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65424767508503) (lf 138553498501216) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068439) (lf 6936768482219049484300) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 7674701309857208188966) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140627843104918) (lf 1026943869403299936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 1022408384407977998) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579551) (lf 7010609502809062080526) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 1153049060572987452) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 1022425978070679588) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 6051252716781923729434) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309863)))) (node (node (node (node (lf 286731) (lf 3178809) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 8855256906177794457646) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 846773493613166640) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 1153024869035114522) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270329483268) (lf 3342697) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 9298077847537477845046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079633) (lf 5534662810227242549260) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 7674593222366639472676) (lf 16040911023) (lf 16040911023))) (node (node (lf 1270064576834265098) (lf 12482723845) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 7010591510958326464662) (lf 9371954907919625748556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843417) (lf 7674728317161321299980) (lf 1843417) (lf 1843417)) (node (lf 17114783975) (lf 8560172052492199690288) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013838499) (lf 12483543098) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 1022418280549646358) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490593) (lf 6789122477532624715798) (lf 141302345490593) (lf 141302345490593)) (node (lf 3383707) (lf 1153049061244076102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 9371954891426951331886) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1044959920468590648) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 1153011675298037792) (lf 1941731) (lf 1941731))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 132503030849681) (lf 139650460008506) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698602707) (lf 6493947545257412608012) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856721) (lf 7674692301558441803812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684845197) (lf 15301640197) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399003) (lf 9371972933313251541088) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389353549) (lf 1153006176531857422) (lf 8389353549) (lf 8389353549)) (node (lf 140753999036600) (lf 7674701319752812838968) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 94569275629730) (lf 981902377114878038) (lf 94569275629730) (lf 94569275629730)) (node (lf 13758931139) (lf 1022425977399590938) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 1153012774138593302) (lf 1892579) (lf 1892579)) (lf 3293455))) (node (node (node (lf 335889) (lf 3490135) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 16912449588) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845521) (lf 1130531062436134972) (lf 16040845521) (lf 16040845521)) (node (lf 8389533805) (lf 1153018272367902752) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715087) (lf 3539327) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579237) (lf 131955757547606) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907479) (lf 6789140486433576091660) (lf 65427317907479) (lf 65427317907479)) (node (lf 958547) (lf 7674638259462424887334) (lf 958547) (lf 958547))) (node (node (lf 87421577519247) (lf 1135019265344110668) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 1022424876948422668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321431) (lf 8560027918612425900046) (lf 15101321431) (lf 15101321431)) (node (lf 140754468946156) (lf 8560172059089269456956) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 127005875314855) (lf 1008900880973856812) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 1022435873407041568) (lf 15503777987) (lf 15503777987)) (node (lf 1062975421309026468) (lf 7674701301061115166742) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326241))) (node (node (node (lf 1812062219) (lf 3375461) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 1144039658134208564) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 1044959921408114758) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484301) (lf 8191210140623480274976) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777044238822162438) (lf 11678048302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 138553766936676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 8191147079233580695564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 1153040263003439142) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1035953267681312868) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 1022420479036063758) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338137) (lf 7305793436785970806798) (lf 6510338137) (lf 6510338137)) (node (lf 9445881521099733975230) (lf 1153030369009254462) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825541157) (lf 9371864818334892130348) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 140752723410980) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 7674566195271317061658) (lf 62129454243941) (lf 62129454243941)) (lf 3457325)))) (node (node (node (node (lf 548899) (lf 3309881) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1022431476434206768) (lf 14698504387) (lf 14698504387)) (node (lf 16175145129) (lf 1153025968546758682) (lf 16175145129) (lf 16175145129))) (node (node (lf 13758505101) (lf 3539307) (lf 13758505101) (lf 13758505101)) (node (lf 1450033) (lf 8265123229802647207990) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 7674485122781442850828) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 7010555471708161441828) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 1144016568994218042) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651826838) (lf 9371927891819419615318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087579) (lf 8560181039900245147660) (lf 6376087579) (lf 6376087579)) (node (lf 16577781943) (lf 8191291214212866113584) (lf 16577781943) (lf 16577781943))) (node (node (lf 8338730055520019054755) (lf 14362591318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1022425977131155478) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 7305631311597431685142) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260681) (lf 1153043564893814872) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1135007169977434164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697860) (lf 1130507972691607612) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958115) (lf 7231871362397781671968) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328744) (lf 9372080998813587701818) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777875) (lf 6051252709085342334988) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 1153025969217847332) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1548429) (lf 16107044869) (lf 1548429) (lf 1548429)) (node (lf 94905178115550791936065562) (lf 138001326563388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 191323345518668) (lf 6789122473134578204686) (lf 191323345518668) (lf 191323345518668)) (node (lf 2056315) (lf 7674737348549831868472) (lf 2056315) (lf 2056315))) (node (node (lf 125355869667493) (lf 1008926173902405722) (lf 125355869667493) (lf 125355869667493)) (node (lf 15369576645) (lf 1022407286104293408) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 7674638250666331865110) (lf 57731139018789) (lf 57731139018789)) (lf 3227927))) (node (node (node (lf 598057) (lf 3277145) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 1026932871938015284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624729743) (lf 1022424880303865918) (lf 13624729743) (lf 13624729743)) (node (lf 7315693645) (lf 7674674284960909033504) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 94568604295212) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 125358956118106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 8191093036038052151308) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 7674674288259443916838) (lf 811059) (lf 811059))) (node (node (lf 122606218076303) (lf 1135024762902249558) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 1022439170599796748) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321375) (lf 1153012773601722382) (lf 15101321375) (lf 15101321375)) (node (lf 139105000063164) (lf 1153030368875036732) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 140752723378208) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 7674728322658879438870) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941))) (node (node (node (lf 13624254603) (lf 3506533) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 112162400469046) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192777) (lf 1022439175163199568) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 7674728328156437577760) (lf 7584211047) (lf 7584211047))) (node (node (lf 117659959222406) (lf 100064618266676) (lf 117659959222406) (lf 117659959222406)) (node (lf 105015777091751) (lf 139653412798566) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 7305739392490930634764) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 8560118009296671146032) (lf 7852564533) (lf 7852564533))) (node (node (lf 158336117121040) (lf 1135039056553410672) (lf 158336117121040) (lf 158336117121040)) (node (lf 140200551866527) (lf 1022435872199081998) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690018337) (lf 1153029266276384782) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304359002353) (lf 8191327250706466537534) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7046897705) (lf 9371909854331165917228) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 846767996055027750) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227529) (lf 8560027925209495666714) (lf 62129454227529) (lf 62129454227529)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 126455514972206) (lf 11745452195) (lf 11745452195)) (node (lf 5167996997) (lf 140752723509296) (lf 5167996997) (lf 5167996997)) (node (lf 1007725) (lf 6493992592248802672672) (lf 1007725) (lf 1007725))) (node (node (lf 1215980696489771014) (lf 3441009) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 62125695672337) (lf 112162668904506) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 6051207673089068548108) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120407194820747) (lf 14362001413) (lf 120407194820747) (lf 120407194820747)) (node (lf 31339772813337) (lf 9372081014206750490710) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245066907) (lf 1153043559793541132) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249001657) (lf 1153040263674527792) (lf 17249001657) (lf 17249001657))) (node (node (lf 55528894341157) (lf 15436333158) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1044959918186889238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564843680) (lf 6493992586751244533782) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195149))) (node (node (node (lf 1630343) (lf 3457357) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1026922976333217844) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1130512370738184252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859787) (lf 6789194540624220913696) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 3473789) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 6936696424625011425292) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 1153030367264423972) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 105014166282395) (lf 16912539772) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399648923) (lf 1022405085738827788) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701911) (lf 7674566188674247294990) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007675) (lf 7231979464182001549372) (lf 1007675) (lf 1007675))) (node (node (lf 88858040197222780681601030) (lf 1135030262003892320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 1022418281220735008) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 7231952421693516349462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162395))) (node (node (node (lf 1646727) (lf 3277149) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 1144031961552699444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845455) (lf 1022431477776384068) (lf 16040845455) (lf 16040845455)) (node (lf 7315497005) (lf 7969840204539308245024) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 126454441500774) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 7674593209172499939340) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 7231970444888118886438) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592727) (lf 1080983766396960858) (lf 122608365592727) (lf 122608365592727)) (node (lf 16980091053) (lf 1022399588314824718) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 1153018271159943182) (lf 14967070879) (lf 14967070879)) (node (lf 14093884496544902398014) (lf 1153035866433257532) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322024707362447494) (lf 125355869110316) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 1022418281489170468) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 8560226081394077073430) (lf 131407143297191) (lf 131407143297191)) (lf 3162407))) (node (node (node (lf 11476885643) (lf 3424615) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 125356540198966) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716473473078722576) (lf 1022439175700070488) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7449927727) (lf 7969930276531855818784) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 123154362794036) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 8265105227498765598796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549287205854838808) (lf 7674692288364302270476) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8523800631) (lf 7674692308155511570480) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813471) (lf 11678236718) (lf 15100813471) (lf 15100813471)) (node (lf 140200551768223) (lf 140752723230734) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510223393) (lf 8191327224318187470862) (lf 6510223393) (lf 6510223393)) (node (lf 17249050849) (lf 7674737355146901635140) (lf 17249050849) (lf 17249050849))) (node (node (lf 15637749927) (lf 9371927868729675431980) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 1022424878693253158) (lf 15638143177) (lf 15638143177)) (node (lf 13282160193960214593576) (lf 8560081968405024210970) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3326257))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 11677368366) (lf 15637815465) (lf 15637815465)) (node (lf 1679563) (lf 140752723427366) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 7231970438291049119770) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797105876965343236) (lf 3228009) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 8043699250522946633782) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 140752723886174) (lf 14027432081) (lf 14027432081)) (node (lf 16175194287) (lf 1153040262600785952) (lf 16175194287) (lf 16175194287))) (node (node (lf 1270046982567772170) (lf 918834388602028086) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015642742935) (lf 8412724216084984234060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777879) (lf 8560145011103226118156) (lf 1777879) (lf 1777879)) (node (lf 2023655) (lf 7305793455477668479024) (lf 2023655) (lf 2023655))) (node (node (lf 87650737709102135901454371) (lf 125354929586228) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1144019320927797406) (lf 1022407285433204758) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025179297) (lf 6051252714582900473878) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260675) (lf 1153040265150922822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3195205) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 8855401021365870575662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315497029) (lf 1022425979412856888) (lf 7315497029) (lf 7315497029)) (node (lf 614443) (lf 7674584212968361459744) (lf 614443) (lf 614443))) (node (node (lf 10671497359) (lf 3424627) (lf 10671497359) (lf 10671497359)) (node (lf 97318524526737) (lf 126456320278586) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761491) (lf 8559964867118130970636) (lf 1761491) (lf 1761491)) (node (lf 141303419363537) (lf 8560118002699601379364) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684894363) (lf 15033171973) (lf 12684894363) (lf 12684894363)) (node (lf 12416639145) (lf 9371981937213971415130) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 6936651389728249266190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248755897) (lf 7674692312553558081592) (lf 17248755897) (lf 17248755897))) (node (node (lf 125905424130211) (lf 1008918477321011276) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940559313576148996) (lf 846761398985261082) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811075) (lf 1153011674626949142) (lf 811075) (lf 811075)) (lf 3211535))) (node (node (node (lf 335877) (lf 3260753) (lf 335877) (lf 335877)) (node (lf 130304007577765) (lf 15301640244) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988999) (lf 999902478013808700) (lf 14966988999) (lf 14966988999)) (node (lf 9224444023323630321834) (lf 7674638256163890004000) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 8191075021639542636556) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445818464106941382832) (lf 1153043561404153892) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 105014166282383) (lf 1008918475777507404) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 846753702403866636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576329145255452758) (lf 6789140487533087719438) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2072701) (lf 8560145037491505184828) (lf 2072701) (lf 2072701))) (node (node (lf 100616656707747) (lf 95669054717996) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430052551) (lf 1022424878290599968) (lf 14430052551) (lf 14430052551)) (node (lf 1062977070778040484) (lf 7674692293861860409366) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211553))) (node (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 1035951066443415604) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978771065127054) (lf 1022431477910601798) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484325) (lf 7305766425083811184672) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777027746147745798) (lf 1008900883591462956) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 139653010145376) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 7010555458514021908492) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 1153025969352065062) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140627843104910) (lf 1035951068658057312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705583) (lf 1022413881966198798) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587295) (lf 8560136005003482988558) (lf 17114587295) (lf 17114587295)) (node (lf 140203773386943) (lf 7674728344649111994430) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825541159) (lf 8043699245025388494892) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1022431475628900388) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 6936696432321592819738) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326247)))) (node (node (node (node (lf 548875) (lf 3211577) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 102266258800686) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 1022420481317765168) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 7305766421785276301338) (lf 15638241481) (lf 15638241481))) (node (node (lf 11610988683) (lf 3359083) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 8043744286519220420662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206673) (lf 5903597691702104670220) (lf 15101206673) (lf 15101206673)) (node (lf 2089199) (lf 8560036937906308562980) (lf 2089199) (lf 2089199))) (node (node (lf 10671579275) (lf 12483354682) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651925158) (lf 9298185946023162839116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777865) (lf 8191237151226128269324) (lf 1777865) (lf 1777865)) (node (lf 17114783959) (lf 1153029268558086192) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476983971) (lf 918836589168787514) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 846759199962005526) (lf 5570601027) (lf 5570601027)) (node (lf 141302345441489) (lf 6936696430122569564182) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178761) (lf 8191327260602071187536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3342661) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 8855473078959908634670) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 140754334187576) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 6789149504627947126816) (lf 2056429) (lf 2056429))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 132503030833321) (lf 8265123232001670463546) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 7674539165976971395084) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 8191201135623248773156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1319053) (lf 15301927012) (lf 1319053) (lf 1319053)) (node (lf 33539064487979) (lf 9371981940512506298464) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402701) (lf 6051252710184853962766) (lf 8389402701) (lf 8389402701)) (node (lf 140753998905528) (lf 1153025970560024632) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1026915284316102818) (lf 1008923974879150166) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125907840311491) (lf 1022431474957811738) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 6789194535126662774806) (lf 1859779) (lf 1859779)) (lf 3326223))) (node (node (node (lf 598033) (lf 3178841) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 17046683700) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966988943) (lf 140750105632828) (lf 14966988943) (lf 14966988943)) (node (lf 7584194637) (lf 6936804522011184791584) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456911) (lf 9060122629) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426780905495) (lf 7010501415318493364236) (lf 65426780905495) (lf 65426780905495)) (node (lf 958515) (lf 8560081975002093977638) (lf 958515) (lf 958515))) (node (node (lf 105014032031895) (lf 1144026464598868044) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548349) (lf 1022425976460066828) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 1153011674090078222) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606910140) (lf 1153029269363392572) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 100617059360931) (lf 100067101294636) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 999887084851019808) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 8191210135125922136086) (lf 1892455) (lf 1892455)) (lf 3522851))) (node (node (node (lf 9597722763) (lf 3391845) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1144040757645852724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 140752723689542) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484269) (lf 8560145022098342395936) (lf 16980484269) (lf 16980484269))) (node (node (lf 118209782210711) (lf 963865986829303854) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091763) (lf 139653278580836) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076770979996205891734) (lf 8560081960708442816524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1126035161941164210) (lf 6936804530807277813808) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 158331889188880) (lf 1135032459483644004) (lf 158331889188880) (lf 158331889188880)) (node (lf 140200551866551) (lf 1022424877082640398) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338129) (lf 7674728318260832927758) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099197104318) (lf 7969930293024530235454) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7046766629) (lf 8043744281021662281772) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 140754334023716) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 8560009910810986151962) (lf 57731273498697) (lf 57731273498697)) (lf 3522861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 119858445107246) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 1022435874480783408) (lf 14698504331) (lf 14698504331)) (node (lf 8855486620552901755048) (lf 7674728324857902694426) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13758734477) (lf 3285391) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688749) (lf 8486484158687564480566) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556881) (lf 8559928838321111941132) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 7231916400593078714404) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14698111115) (lf 13690830853) (lf 14698111115) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 8412724221582542372950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 8560226075896518934540) (lf 6107521051) (lf 6107521051)) (node (lf 16577650871) (lf 8560226095687728234544) (lf 16577650871) (lf 16577650871))) (node (node (lf 1351717) (lf 14631026778) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1022431474689376278) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564909264) (lf 7674566193072293806102) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293449) (lf 1153049062452035672) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171591) (lf 3260743) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 12482723892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 936861435992506508) (lf 882808887701962812) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056431) (lf 7674593220167616217120) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 3391869) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328720) (lf 117661435084876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728709) (lf 6125039685380314759180) (lf 1728709) (lf 1728709)) (node (lf 141303419314385) (lf 7674728330355460833316) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 103364831690892) (lf 16107233392) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559987) (lf 1022395190134030348) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 6936696425724523053070) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 8560181064089500958776) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 1135026963469008986) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 738678308073668640) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280644) (lf 8560081966206000955414) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277079))) (node (node (node (lf 79791760605869320014184452) (lf 3342681) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 1135019264605519924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966939791) (lf 1022431477373730878) (lf 14966939791) (lf 14966939791)) (node (lf 7315693613) (lf 8560118000500578123808) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 1294343) (lf 14026940557) (lf 14026940557)) (node (lf 11363716799950966136882) (lf 126458467762266) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122610110881991) (lf 8560027917512914272268) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 8560118003799113007142) (lf 679987) (lf 679987))) (node (node (lf 122608365592731) (lf 1008926172358901850) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 1044959917515800588) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070935) (lf 6936768483318561112078) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 7969930291925018607676) (lf 2089087) (lf 2089087))) (node (node (lf 6715398561535624495238) (lf 117659287601196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 140754333990944) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 8191237156723686408214) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260709))) (node (node (node (lf 10403045515) (lf 3539301) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 117659958689846) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 1044959922079203408) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523751535) (lf 8560172043696106668064) (lf 8523751535) (lf 8523751535))) (node (node (lf 963870386419851398) (lf 425989) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054346977352) (lf 7674674273965792755724) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023543) (lf 1153022671488221232) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455625232) (lf 1144052852877934716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015642808479) (lf 1022439170734014478) (lf 105015642808479) (lf 105015642808479)) (node (lf 53332689952801) (lf 8560181040999756775438) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249067249) (lf 1153040264614051902) (lf 17249067249) (lf 17249067249))) (node (node (lf 11342766245) (lf 8265123224305089069100) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1022420480646676518) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227497) (lf 1153011674895384602) (lf 62129454227497) (lf 62129454227497)) (lf 3211569)))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 131953073193006) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 140754334122032) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 6789140497428692369440) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 117660227125306) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609772716176) (lf 6493929530858903093260) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 1153018272636338212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120409073901723) (lf 14362402902) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511025036863824265240) (lf 8412724223781565628506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331868874) (lf 5903633721598635327502) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16577798361) (lf 1153043562209460272) (lf 16577798361) (lf 16577798361))) (node (node (lf 88253503491431971867082756) (lf 16107421808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 140752723296278) (lf 1613893) (lf 1613893)) (node (lf 1153045214162190496) (lf 6789140491931134230550) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3244301))) (node (node (node (lf 139271) (lf 3490125) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 13690830900) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 936852083230507068) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859755) (lf 6936768493214165762080) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 126457528238156) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7010483400919983849484) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107210014928) (lf 8560226089090658467876) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 122606352326811) (lf 17046683653) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911276715) (lf 1022407284762116108) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 8191075022739054264334) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072827) (lf 7305766440476973973564) (lf 2072827) (lf 2072827))) (node (node (lf 88859811084653856798556166) (lf 1144037461258649696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 846764697520144416) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307766132933) (lf 7674674279463350894614) (lf 130307766132933) (lf 130307766132933)) (lf 3195163))) (node (node (node (lf 1384593) (lf 3162463) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 1008926169741606964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065159878) (lf 1022435875822960708) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175177957) (lf 8191201133424225517600) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638256168252850316) (lf 138549069406332) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 125359358771296) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 8560036924712169029644) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 7674692302657953431590) (lf 2023635) (lf 2023635))) (node (node (lf 122608365592719) (lf 1135026961925505114) (lf 122608365592719) (lf 122608365592719)) (node (lf 138551150198956) (lf 1022401787338113038) (lf 138551150198956) (lf 138551150198956)) (node (lf 140202699612319) (lf 7231952417295469838350) (lf 140202699612319) (lf 140202699612319)) (node (lf 14093884496544365527102) (lf 8191327249606954909756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 846766896543399972) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 1153040261929697302) (lf 135805189808295) (lf 135805189808295)) (lf 3211559))) (node (node (node (lf 13624369291) (lf 3457383) (lf 13624369291) (lf 13624369291)) (node (lf 131404458762415) (lf 126456051843126) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461164236816) (lf 1044959922616074328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735087) (lf 8191291205416773091360) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475609) (lf 125351036878855) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 8486466156383682871372) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438467608) (lf 8191201122429109239820) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 8191201142220318539824) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813457) (lf 918829992099020846) (lf 15100813457) (lf 15100813457)) (node (lf 860289795624386718) (lf 140747018821646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287299617) (lf 1153040261392826382) (lf 53332287299617) (lf 53332287299617)) (node (lf 17248952545) (lf 8560181070686570725444) (lf 17248952545) (lf 17248952545))) (node (node (lf 11879653541) (lf 9371954890327439704108) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 1153018271965249562) (lf 132506789404901) (lf 132506789404901)) (lf 3375413))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 100067235512366) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 140754334040102) (lf 13758980291) (lf 13758980291)) (node (lf 15638257833) (lf 7674692296060883664922) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 8265060179407863906358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 140753059471464) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 1153043561135718432) (lf 17114718439) (lf 17114718439))) (node (node (lf 1270064574753816586) (lf 1008906381149601846) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 135802505322647) (lf 8486511192379956658252) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 1153025967607234572) (lf 15101272279) (lf 15101272279)) (node (lf 2023639) (lf 7674728336952530599984) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 12215107638) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1022408384944848918) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 6125039690877872898070) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293443) (lf 8560289158177139441734) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3227973) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 9298122879135705120814) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 1022431476971077688) (lf 5167947789) (lf 5167947789)) (node (lf 109412288176133264657432618) (lf 8191093047033168429088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745239183) (lf 3473779) (lf 11745239183) (lf 11745239183)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794259) (lf 1153003977374351372) (lf 1794259) (lf 1794259)) (node (lf 141303419363505) (lf 1153022670682914852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269901) (lf 15033171975) (lf 1269901) (lf 1269901)) (node (lf 12416630952) (lf 9372081016405773746266) (lf 12416630952) (lf 12416630952)) (node (lf 6510305357) (lf 7231799294908138962958) (lf 6510305357) (lf 6510305357)) (node (lf 15638143161) (lf 8560136028093227171896) (lf 15638143161) (lf 15638143161))) (node (node (lf 125905692565667) (lf 1080976071359070284) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512599404548) (lf 1022420479841370138) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 811043) (lf 6936723451720333836310) (lf 811043) (lf 811043)) (lf 3244303))) (node (node (node (lf 598021) (lf 3342673) (lf 598021) (lf 598021)) (node (lf 103915728511117) (lf 15435874356) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730823) (lf 1044938474623098940) (lf 16040730823) (lf 16040730823)) (node (lf 1941613) (lf 8191147090228696973344) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 123159664394326) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 8560009903114404757516) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818463007429755056) (lf 6789194543922755797030) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 122606352326799) (lf 1026932874287022156) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224227824150619963546) (lf 1022420478901846028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195735) (lf 7231862345302922264590) (lf 123710025195735) (lf 123710025195735)) (node (lf 14020088513050675347516) (lf 1153025970828460092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100617059377319) (lf 11543150636) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 1022425977802244128) (lf 15503794375) (lf 15503794375)) (node (lf 8707908163813707907236) (lf 8560136009401529499670) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244321))) (node (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 1135030259721961524) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 1022435875957178438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906676941) (lf 7674701306558673305632) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 1144008872412823596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 126459138850916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 7231916387398939181068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 7674728331454972461094) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843072142) (lf 1080987064931844192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216672815) (lf 1022418280012775438) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918371161194654) (lf 1153024868229808142) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106334) (lf 1153029269497610302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7046766631) (lf 8265060173910305767468) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1022435873675477028) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 7010483408616565243930) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375405)))) (node (node (node (node (lf 286739) (lf 3227961) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 8264979110216524578862) (lf 3959791659) (lf 3959791659)) (node (lf 1794251) (lf 1022424879364341808) (lf 1794251) (lf 1794251)) (node (lf 15638241449) (lf 7969849208440028119066) (lf 15638241449) (lf 15638241449))) (node (node (lf 13758472331) (lf 3391851) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 8486466144289054965814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 6493893502061884063756) (lf 16174948497) (lf 16174948497)) (node (lf 17114718383) (lf 1153012775078117412) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550660251) (lf 918836587625283642) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925142) (lf 8412697199984778100822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 8560172032700990390284) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 8560181059691454447664) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013854883) (lf 1008908581716361274) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 1022420479572934678) (lf 5570650179) (lf 5570650179)) (node (lf 123709622460577) (lf 7010483406417541988374) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211529) (lf 1153040265822011472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 12214255668) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 855787289937690684) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 6936723457217891975200) (lf 1941707) (lf 1941707))) (node (node (lf 11745353871) (lf 3187075) (lf 11745353871) (lf 11745353871)) (node (lf 132503030833297) (lf 9298140900131284402234) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 8559982881516640485388) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347153) (lf 1153024869706203172) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1548449) (lf 15435874309) (lf 1548449) (lf 1548449)) (node (lf 94905178124558541550665770) (lf 9298194966416557129828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 191321466421324) (lf 6125039686479826386958) (lf 191321466421324) (lf 191321466421324)) (node (lf 135255501242552) (lf 7674728341350577111096) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 125355601207458) (lf 1026938373388664918) (lf 125355601207458) (lf 125355601207458)) (node (lf 15369543875) (lf 1044959918455324698) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 6936768487716607623190) (lf 1859747) (lf 1859747)) (lf 3162391))) (node (node (node (lf 335897) (lf 3211609) (lf 335897) (lf 335897)) (node (lf 130303739076749) (lf 981896874993221684) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 140752723607612) (lf 16040730767) (lf 16040730767)) (node (lf 7584194605) (lf 7010591498306157215776) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940559) (lf 100064618266629) (lf 14026940559) (lf 14026940559)) (node (lf 64325524332597) (lf 139652339056726) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215151174) (lf 7231862344203410636812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 1153018272770555942) (lf 974947) (lf 974947))) (node (node (lf 122606218076311) (lf 1008923973335646294) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064504365) (lf 1022431474018287628) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 7231871352502177021966) (lf 123710025162911) (lf 123710025162911)) (node (lf 140754468946108) (lf 7674737350748855124028) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 127005338427555) (lf 102266124582956) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 1022439171941974048) (lf 15503909063) (lf 15503909063)) (node (lf 57731273252903) (lf 1153025968278323222) (lf 57731273252903) (lf 57731273252903)) (lf 3178789))) (node (node (node (lf 10403029131) (lf 3424613) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 102266795671606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 140754334302278) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 1153025968949411872) (lf 15906480301) (lf 15906480301))) (node (node (lf 100066162565254) (lf 981880385338818606) (lf 100066162565254) (lf 100066162565254)) (node (lf 101717107957927) (lf 131956831289446) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1153018271025725452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 7231952435987167510576) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297089471455625232) (lf 1135033558995271782) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911243935) (lf 1022425976594284558) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510338081) (lf 8191237152325639897102) (lf 6510338081) (lf 6510338081)) (node (lf 9408965512754617893054) (lf 8191291221909447508030) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825606697) (lf 8265105209906579554348) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1022413883576811558) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 7231862351899992031258) (lf 62129454243913) (lf 62129454243913)) (lf 3440943)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 123156980039726) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 1022439173015715888) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 8560226083593100328986) (lf 909421) (lf 909421))) (node (node (lf 918828891648401546) (lf 3375473) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695688745) (lf 8486511180285328752694) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 1152999579327774732) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 7674638258362913259556) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14698373275) (lf 13690830855) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 8486529212276024311894) (lf 1515577) (lf 1515577)) (node (lf 52232909905995) (lf 1153035863212032012) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249001705) (lf 1153035865627951152) (lf 17249001705) (lf 17249001705))) (node (node (lf 29140078370853) (lf 15033679968) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 1022435872735952918) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 8560009908611962896406) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326217))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 963872580610506804) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1022424880169648188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 8191102054232423186464) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 3416479) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026295952) (lf 119860458373196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777861) (lf 6493974566855176880140) (lf 1777861) (lf 1777861)) (node (lf 141303419314353) (lf 8560172045895129923620) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88521357615255) (lf 16912449541) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559979) (lf 1022399588180606988) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 7010483402019495477262) (lf 53332690034775) (lf 53332690034775)) (node (lf 1040507) (lf 8560226100085774745656) (lf 1040507) (lf 1040507))) (node (node (lf 30239724199971) (lf 1144034162723766362) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878649893058) (lf 1022408385615937568) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 107598678076773038304280612) (lf 1153018271696814102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293463))) (node (node (node (lf 1187975) (lf 3391835) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 981902372551442484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966907023) (lf 140754334236734) (lf 14966907023) (lf 14966907023)) (node (lf 8389501005) (lf 7231970441589584003104) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 1294471) (lf 11879587985) (lf 11879587985)) (node (lf 11363716799950764785700) (lf 131956025983066) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 122610110881943) (lf 1153011673955860492) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 1153022670817132582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014031999119) (lf 1026940570868416602) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 140752723214348) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099679) (lf 7674638246268285353998) (lf 122610245099679) (lf 122610245099679)) (node (lf 14093884496544902529118) (lf 8191291220809935880252) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486285992611741450374) (lf 119858310889516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1022408385884373028) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 8560172038198548529174) (lf 135805324288167) (lf 135805324288167)) (lf 3309861))) (node (node (node (lf 11476787339) (lf 3359079) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 119858981978166) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632368042000) (lf 140752723771472) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584210991) (lf 8560181050895361425440) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 1105972) (lf 2214797335) (lf 2214797335)) (node (lf 135802505339063) (lf 139654083887216) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210438467608) (lf 8560117989505461846028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800679) (lf 7010609521500759752752) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455625232) (lf 11544018988) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551833775) (lf 1044959917650018318) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510288977) (lf 1153030365788028942) (lf 6510288977) (lf 6510288977)) (node (lf 17249067233) (lf 1153043563148984382) (lf 17249067233) (lf 17249067233))) (node (node (lf 11879653543) (lf 8486484153190006341676) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 1130506871703568422) (lf 14564335817) (lf 14564335817)) (node (lf 13282128667113555558440) (lf 7231916395095520575514) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260721)))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 5436448837) (lf 846777891659677752) (lf 5436448837) (lf 5436448837)) (node (lf 909411) (lf 6936714450018637217824) (lf 909411) (lf 909411))) (node (node (lf 1215997189231337478) (lf 3482023) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11216124826914795094032) (lf 119859250413626) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 6789077436038792790028) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 6936804524210208047140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 981886983952621706) (lf 14630469637) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11511025036863824265240) (lf 9298167939321234718810) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331868826) (lf 6124994650483552600078) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577667257) (lf 1153049059767681072) (lf 16577667257) (lf 16577667257))) (node (node (lf 88255274378863047984037892) (lf 16912728188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 140754333909014) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7231862349700968775702) (lf 1859683) (lf 1859683)) (lf 3260685))) (node (node (node (lf 204807) (lf 3178833) (lf 204807) (lf 204807)) (node (lf 103915460059277) (lf 14362001460) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415751) (lf 1022431477239513148) (lf 14027415751) (lf 14027415751)) (node (lf 2056395) (lf 7010555469509138186272) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 131955086458956) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 7231844329804901122060) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014896) (lf 1153035864822644772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88521357582479) (lf 17046683655) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911276699) (lf 1022408384273760268) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312652513886294) (lf 8560009904213916385294) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 2089211) (lf 7674701321951836094524) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120682653817520134) (lf 1035953269224816740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 1022420480244023328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307766132901) (lf 8560117995003019984918) (lf 130307766132901) (lf 130307766132901)) (lf 3244315))) (node (node (node (lf 1646737) (lf 3244383) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 1135026961187029044) (lf 1433647) (lf 1433647)) (node (lf 999913480043151502) (lf 1022439174357893188) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980517101) (lf 8560136014899087638560) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 11543085061) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 126458870415456) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1153012773467504652) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 8560136018197622521894) (lf 2023603) (lf 2023603))) (node (node (lf 7010483411371519295630) (lf 1144034161180262490) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 1022405085873045518) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 8560117990604973473806) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 1153040264479834172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1022420480512458788) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 1153043560464629782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227943))) (node (node (node (lf 7453250302387237781643) (lf 3539303) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 131953610063926) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 140752723837016) (lf 14027432137) (lf 14027432137)) (node (lf 16175194343) (lf 8560226086891635212320) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 139646432870405) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 8265123241897275113548) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549291054346862616) (lf 8560136003903971360780) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 7986798647) (lf 8560136023695180660784) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108132496) (lf 1080959578684653614) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196298414) (lf 140754333843470) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 12986944728738332016672) (lf 1153043559927758862) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1157564759124345056) (lf 8560226106682844512324) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12416524453) (lf 8855464070661142249516) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022431475763118118) (lf 6107537483) (lf 6107537483)) (node (lf 15638257893) (lf 7231952423892539605018) (lf 15638257893) (lf 15638257893)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p34970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178449d890d12622fdc1a888f697ef312c5fb85cf1875430686c863521a2430410186130d7d436636c86350c221af486bc3f70e5143063e890c0a1ab036403150d18fa21b6439586130c22430662890c10e862a8a860caeb0c820d4c49689db00c60abc4abc09104b11f4686886d90fa21cac30886130e5a43045758bd512ae18fc31a86c301ae4362868c6d90fa21cac39690c115d618d486886c321aa435a86cc0631fe200d423050d78db21cb439586130c221d0c285896300c60abc1ae50d58af631e2869c79b11621ec2868c6110c26255a867c539161d255e3a0850b12ae14a424790ce92af255c58e84970a5a2c024abc95700c5433e4b18062a19b01540cf8bed9fd61e3a3e8c7d10e4e184410390c117da43323c9c0550f26214a866c6350d861b8c320874309720d740998257035e008400c83b7092e018a5f6c13321821f4435c8c790c7e2d6421c8beca18f431c3c850cb87c603fc2be84ff08fa432642890c79156210a862c2af00c52fb62118aba8fa31b6431a86930d7e1af4394820301b60fdc64490c5044e091c1208b5917da00940f690c70bf6220c45887d1033e060c7f18c06a18f0f6c637803b00c543163a1835ca18700d414847d391561f4a860c6e10c6a1d0c30486bf0b8a09041ae50bf819e018a85ec2a721771a1414647538e7a1d4a85cc219042a008a85bc397072212e285ac10f1f4f0d5c7d350b3858e4102827c73f0d1e413a858c73f0e161a1c3b450af8e760d8c831474b8e7a1d2a856c0d702fd21264568848a157129c28e50498cea14f437c9048a153036c03150a79042207243ec89f10f9406e39d8363203542961e785de917f22fc40a87598e6e1d64368832ea1473f4445950a18d3a0a4c144509f81b6127403082b8a13b1bdc33c8756a13718ec3738522a1330b1c84bc4b9212b0eac011509389061182848c4050865423e1fa8062a11b10242538522a1171d0c7ce83491f3e0b1c82247bb915e1eea844c7c9210f1e4c02a4f9d8e86190c11082231f3942163e3880f9156203a409c8631025134625084d0a0d7140483550838cc21af2840c6750ead41fe4488626a0fb1a043b3507b8cc6103c82b50798e1a1d9a821c7430dd60b1c8218524916b1d0c45a851ea0ef1d0c08b85210a3e190c45ac6eb06951e263c488b48f171e2c4598746a0eb087432250738e8608741b8868f0ede1b7c1a55071815e118a837c3b5086541b6087905ea0d7129427550678cde419a834c21706ae419e04a82588ebb1cdc3ae5065879e3e627e1c7431f85418e37d875aa0c319d437d8756a0bf1d0c161836b068941762548022a0b71d0c1b9876e856b081415842b3856a017415944ef8e2a03b418a44e989de1b7427450598cfa1cdc37d83670eb1415e3418644a0ab10442068022a0a71cdc37b86790eb117562d185d4a0a316ac34483cf0e22179a81cc4052071413e1b88768a09b0ddc3b4504b8b5616bc0eb5049911e1d5a446c78b111a189a823c6271166230444650378e8640da42bc8b710ad411620a90438826008a820c40b080e008a7e7cfcf10ad0e6603e8399004521ee43d88c4a07f16b42d78022a07b12ac2ab85249077227c41d47518cd61d4244cc8b5116e226281dcfa1112d40e63378ffaa06f0d643a950358cea40ce39b8758a06316a433285c4a02f1d0c80b502f831e0b0c0ee502d815e08741b7828ca05716a43348ffaa0531c54076830ea04f405445f50258dd613c23f7c7ef10f722b443d5023841a0a54136502184b6407e06982b6a03b025412d501b85820cba3abc7370ead40664178880a02f043c1a55015918222ca3f8c89f0fe1404e0ea868b03b14046190805510221e4e44a8792a01f07d40c381aea01b0bd4193500b807207dc13b81d4821722c43e24109821600240845009817a05b2803c0ef0e2a03c27ccc7131f31401636f86eb09cd400e8018e3b03e63922801c1ef03e239527f9c5d907de3fca800c18703593ffe2d485ad076d3ff60fb81f504a939de7fe8e7507ba39fa738ce711cee0f5473a4e7187b60f847384ffd87ca0f84739445188a23ff41e88445072210ca7fec3e907d610ca7fdc743042e19127fcc689080a19127fbc24f0862025a7f9c0391fe53fd620486449fe7076401083d09fe300ec1f780629fdf091c15c4fed8b561cfc38586ec9fd722c43e84fe983ea00e40c381d89fcf034c06a8e449fcb09dc7f04fe3807207e40314fe1807207dc0ed482f915e20ba248c49100c53f7e39e86650e993f761fc80629fb7186430e8fd98dae0cbc45288ad10313f5e28585989fab129c7dbc7410a923eda7e9c69108cd046e08d80229fa3230440a4fcf8f12230a7e6c0ed02d13e6e7cd85249f970f240114fc98e6e0d9433e82110eba3eb41984fa98b421bcc32a8fa89f8f03b42754fc58b52170a7e1c3470c621d4a7e0c7b311561e9a7dfc7150dd93ef63a084090a453e963a08fa49f771cf433587529f731d0425585551f6f103c28e4fb58e8212ac2aa840f0a493ece2d483b50b953ec6378865906aa1d1a7d7c7370eb61d7436486170e8d3eb64618817916e205a7d5c2bf065d3ea60cd85ba9f4f085c1a34fa5881e12ac2924fa38e6e19f41068759111f189c46188b7111d3e8646088be9f3f148c37583489f3b148c7cdc4af00453e662d5868b03a6179a7cbc70f0edd) (ReplayFast.packedGroup 6 0x22544224835912a20d2419c8ab1109209e45588268fbf22ac3ef47b391561eca410c8ab1065061641081849013208440448039042200a3f6c8210fd9212e434884a907b21a441e4889913e41fa437c89f11391ffe45687fe90cb22b4437481f903e2192416c81f1059218e40f888a90ab207c42a4847903e211a41cc81f1071217643188888ff3218c3fc47e390c61f8a3ebc8630fad1e0e458878290b322c442c4825916220923dec8b10f7901e645780788fb722bc42e47cd915e1f6a36bc8a90dad1e5e45386d68f2b228436b46279126189a0c2c7cd030901563cb80548f1f1e5402a478d8f1e01523c2c78d00a900563c280148f0f1e1c00a47838f060052197c73b065d0cce39d83328ebf1cdc3af45198e7214622dbc5a10b6d16e62d085b88b7716842dd50e78cc6439a86cc73f21b1431e2d590c6a273120c89c512b8cc244aa834c66f20d1145e39e85169f4f1d0c7d350b58e8642d285ec213217941f639f907ca0f31cfc83c5007806e401a817c039205d404e01c9012a05b1a4481647518e7a1d4281ec741207940060fa90009fe707ec7f94ff781aa3fda7f3c0d11fcd075601c81d483af00e40eb41d9807207620eec03903b90f4601d83d08ed71cfc3b547698e7e1da23b6c73f0ed91d9e39f87668edf1cfc3b74f978e7e3e5a0edc03903b514863a085208a3f1d0428f434b8e860d2a292c7410a4914763a0851c8a471d0429150ab8e8242aa3a7c73d0e9d064e2d78192873716b41cd45e78b56179a078c03701e103ce01b80f281eb00dc07a40b1806a02c2077c03701dd17162d485c48b9316a42e445e58b5617922f1c5ab0bc517862d585e08bbf16ac2ef43438e860d0a1a2c74306890d1e3a1834686931d0c1a44fb18e6a3ec22e3c5a90b8d172e2d485ca8e9b1cf43a6509b8e6a452a846c7412119170e32e85c2a0971d0484d4cd78072412a3c0c22d0452335a03cc781002901de058807700f219128aecaf5143e0a544f0439787a216b41cb86eca2b718f411182210dda12b62568022a2b339847ad857d1ebd455e31e863b00fe40fa764cec91dda0b846d751558cf2174a8a9c6db0e51454601a80390515445e2d581d3222d453e32a819b04614536161836b09dd452e39c8737164d429638386830b56180c8525149807613a28a3c5af0c7a06bc12b50e7855e439a7e3c54f1f8d4516383872ca2871c1c282872ca283104489fc0ab00fd44f62878062a2771b7c193872aa2731a0c2028462a26f129c37651358e1244b41869133864a018a898c7090c260c94395512f80b200640d7512d806e00e418a512b8d06120c36151298a1a1ca2873c68321cd449e341861109121af23c5c7350f1544967d0886aa247168c33d86ff2245448632886ef04220d9489051238372174a890c67d117f1cd445f511f8b4221ac3fe85b705a617a418b872aa23b1bbc32887478e6a1d1a88dc5ab222d436638190d8a09f1c0c827511990021fae44f87ea9f5708447d551178c061c1486351158d06122c36151138d061afa888c6030cfe1afa80ac1f3202122fe3a39015117d443e7a285b31e75205629e87568f171e2c40a510d85a621c6438889f1001442e118886f115a1fa2884c6390d8543e61f190f8a20f066c5ef510583c2300a87cd0f900a9440e13a827b0695440602a90f9011543663408768a18f19fc2f045c38b5218242e14c3b8a0a139a616c89f10e11e8e01688af0f46026a5eac6790ba11e46455879100a91f2e423816f103e1f2a5cfd0c700a921464bd83651315145e86c85170c2618d45cf86c318761f443498bd510a21c9c616806297db01545f6819c98f321bc45688b8985b30b407e8c79018a034c0668b5916fe43fe033802d01361e8c45787c32011214663c87d117aa031464083e301fe15f423d88431156214427f50fd84ee075a878c84d0f5f22bc3d748a3916e228c36b4b9f8a2e43642478b9ea1b7436c4e78351138d436e1a9835514692e7e87886b90c262e7c0314c6f82de301e86d87b2973f320460e86e30db2190431a8037006a00e401d8b9f16fe301c1458c6f09da099c26088ec961714ac58550fb87be13fa87cc8910f1d43de3e38176a1e3123c87850f58ff2218c3d550f18e4e1ae430990f0a1e714ac2948944a1e3018c31a80350c8200e414580370db21b941888c2d183a2e7c5bf8c0705c243be13388e88f372b94568853d158d042e085879a87770eec80850ed8936018a875caf906ca287a874cc8915f128ce15f82c11465201e4568806a1cf123c36150e58de6229645688a50dad438e4558850a1c31f0c86fc8af0f45437642890db91561f1a868c28b05124306057838099132aa41b18a8098971bdc33c84ed09d614d41dc875f10f6174261dc63f0c6a1cca5fbc841112322c43cd481d81da0c423e8c0d700c51cce01a803b08c1145e3e890d90dc21b6431a86bf0d7a1cac10180db0a2e018c7f1803b0bc21ccc4b745178dde194406d86d90e56168428b47339912301c2e78c6e8a2f18d437086d91fc61784101806300761d0c48689310a2e0a9c471835306ba2fda28bc73f12821bdc33c874112461d0c486873311d60d9410888f706a20afc197881b1032207444f88ad1042224445288cb0c4e1b5c28b875e8fa3436437086d90c6a1d0c3e890c10c121afc35e872b0406036c0318fe30076)) (q (ReplayFast.packedGroup 6 0x1c143764e2189621bb26f3c4050871363e06492149a6f089c0d54cbd831606ba4bcc4270115021e0438e6d07c225e47314bc385fa0bc43764bc186061bb2043c087246a39a24bcc087096e39a2043c051009a014c1e983e707c60f641ef8e6d1cce39947318391010e363c4bc80cf01aa036c69b8cbd1c7e019c5e083b70b6217042228e211cd608ac25f809b0f4e1ecc3e980e5001e067a5e0c3e31cce12144bcc0871b1e0f7c73183d91cca00ec1f18e6707ce39b427983d3211e07ec1008207040a38c47108e4f1c7e060c1708979082e10bc65e822b24860134029826700ce491c0dd497983f638c46c782071c9e0b841028e3f07220edc30084450892111c7ed8d3702ce0a3c252826709d61c544bc408787b2399401d83df1cc60f8c73383e71cda01342248d371782105c2178485197a423c03381fb040208147188e211c7e099c11592372476021a5e0c3e31cce0f6473283df1cc60f4c92284491a6e111c7ed84e509be12ec21f8391088a39ac2b5803b07ce39b40268bc117860edc2de86ed0c8a0644011806500f6379c289853f01361ea44305247810e22443ee524587b239941f38e6d07be398c01d92450c0e423a922c3e31cce0f6473283e71cda0f7c731839107a612142ff83b6a487112469b52418a261efa91fc009010948f61708183037d48ce0339232a47722443d2523995ca2b0c2968af8a46f019c04e5233813648cc3d252358e4239ba3dfc0df020e03943d987bea4672244042523180d2020c917c107245b1eec3cc522b8dd21b6c18847598e761b4c444881b118e1d62369c6cf0da648a681992279f5a0cba912c40f0ab614927e5c4ad1f96139a911c1fd035d48860ff81aca43f1c24186521d829242b290dc0f7240e037c3d387b301c948663a1873d242f436c52589e1069e2aa290ac06d012d484e202918ca18343041bf52119eba3d542ba8e5aa41f14ec29e8b1ca41b1b44197520b81be038a904c0b9016e3912903c06b0135481606280bb1a61480e3d980e2a4030f8c63a4b9f804e07845cf51ff98ce30042e78c7ca3fb1e3c42e85fa903f207c3dc51fb895a13aa8fcc6eb09d53f6e1f48fdaa3ef060c0ce4b81813601ac5c050cf848606b258ccb19219e2c528fac27b019a0ac28f9c74305863efa8f5c2c323d547c634481d10bcd477633e875ea3b707b4843436d85860db48ed91dca3df0d141a386df0c721da28f6c2c306da0d128f5c36923d308741a551e5a10e479227dd0f109f5479e0818348a3cb214c27d515ba2b60d0a8f1c1d306294786060847d17ee021a8efc21706ae0d0a8eec70f06da1da28edc6390695476616186eca3af1a2438883cf0bbd47560cd86f30b6d474e1a888a0a3a319f43ae48a98e1e1a3c45451cf842609628e6c2130c89472e05e808aa393066c16949ff8ca219644ff51c78e0647162858728a3871a3c1b8876ea38307f415b433b86761bb28d4d0550c891db63b5876d0dbe46a28dfc481080a464e3449192a37b1c0c3b551bb80da008a8dcc7050bcd28b633e8a2ca36f21ec89151b58b461bfc45251b384460d1a8d8c5e90bc146be3ca88b2a11342240b651ad8c8609628d5c1f903b546a631c8342a34f0eac25c516b86ae45aa8d2c1172115468e204918ca343083c1a78332a33f19b48cec35b0ea5466e3488644a333085c1a14b9f973e11e27e1c3591f85465e1109195844641728c9c3cf08b946462ff9102a31f1c2c3438766a31b19bc04a8438a317409c3a35189831606aa8c3c0cf0519461625284b8a3070edc25c5181906245fe41283a2a2fb07ec0ea517b874245e641680549cf33a1473c84c11b3145de45188c2a2eb087414851738cca3f128b8c075016145be286872ca2db081c30a516b842e0d228b4c203064d459e146828f043607628b2c21d0685458e30a87288ff31e3c3fc829ea2c320941d0515f8f061e928aac3b5094a140425c514b890241be202866720dd451e3818766a26f142c398511f89e61cc2881c667076a3f12880c6650e9543f6207851ca1971a3483c507f8cd61d2a831c68d0aa21d9a826c1fd036541261028614a0471e3c3fc82a0a03b1c0c7f7c68d0ecd117e31b845e9dd73bac2e78f849fb70e441e84fc781fa40427d5c6f3223d312e39b8c4a9f3f00948804f9b8e6e412203bc03500ed2f562d4914691831d047cd461b8c363f6a45bc0c52195114601d845091631d0c7cf48af8b464552456c7151f8d22ae3a0913691531cfc82648a78e86440a450c73b1f55227e2d18bd4913b00e487e489584061f42449c6772045222e337901c910f1cdc831488581a63fba198c73b066116d62d085b48ba3168c2e8419f804e067a0d0c02703410676013819c874f00a41d343a380520e8a1d0c02907410e9601483a4810f00940434089804a0222041c0250105021601280848117009404540e7805e039a072c02f01c903ae01780ea81d300bc07440e3805e038a04ec02d0139026e016809a814300b4050409f805a027a0dec031037906fe01881be837700c40dd41c1806207021d4c02907510efe01983be878300cc1e043bd80660ef21e1c03307851d6e39b875a8ba7168c2e9486d916e21b23cac8c10f2921de4608876802b225400a4829912a20a23f0c8950fc11f5644a87d48f3f22543cf4869912a221a3fbc8950fed1ea644a87a8908b) (ReplayFast.packedGroup 6 0x1f2a9c8c891104a4e42387c70f0ed54e56253851ea7272f0c0795391884e0e8400680849ccf00cc733538f83160b229c6c01700c54e2e1eb8476a493053c9ae401180220024213924901094e262138084a70f00bc844439387260eda43cc8a310f217529c2c033071245ea9c1cfdb27031a242f0407380e201cc322537f8b820eda9bec26b01394b3e0fa92cea6f71f1c0b6537984ce02729bbc3890b9e0efa9bac15122e14bee33192faa6e7129427853718886113c322536f87ee163424e536d8f7e041c02487c10f3e02129b5c3d507120ef41d09369904a20c29b3c68d0edd4d961bc837b03a9432e2af90ca88b3156c28e445388a61164322427f84ea09fc3225363829e03c29b0c4c101c94d7e06a842b00e6025a86ec16f21ba13da9aec4d701e14d6e01883db0b9e1e3c3f181bea6b3009c07d802f07ce476a9abc0f701be31bc07144dd89ba03c29aac1e1030606829a9c0c325513f7606d8fdca6a300a41ef9086a69f01ac04e534d835e0952436c4c1173516de2db886d10f14d2e56e85eb15bd4d2603a903ea43702dc90d53398c7a4ce29a3c037007248aa9a2c07f019a02a415b5343806a015c14882b6a6832a8499fc36314f14cf601b903f021a03ba99dc0b716e14ce612d932b04b14cde34c8bc8a64f3ff40ec5323a64631841ee8c74a20b4c9c8828be8a66b0be40ec5333819201b4058533190220c8a997c0bd265b01a4041532b8b5216bc9115329828e0a42993c1ed03ce2f5a992c029004e2f82991c3e507c2316a5f6c18317d94c8605e80c5169d4c7e018802d16c54c7698e8c1903c6300a98ec1f103ce2fba97ac3ed25e943c607290f109ed4c6e05a9086a633437c04e5317817a01a40419315821605ba989d2510f854c462d485af18d14c3e7e887fca61b16cc5e2530b81ee0392984c033005e2e4a811c0c320454c1e2bc8bbaa60b1b6c37384ed088a13aa981c57b18e902960528462a6031b6c37485ab0b5e07640eb8377061d4bfe2bd857918e14bf62d485af040206ba97dc2af0d853ffe83f8ffea5f3017406a80db17a94bce9798bb6a5ef21743c752f58b5616b426a83d0a5e7173c5e352f19122020a977c3f1076d4bb615682070d7d4bae02a882d07514ba61f880d5085e1272973c5a90b56016c02c8614a5cb2f6c2d98c22a5c716a42d5896512c617ac4b352e180c6080c0ff8256a1af1b6c86b4c7b87d6119a634c1ff035d0b4e37985b305a52e666348c7b09822e6296fc2a70d7d4b761038326a4db01bc81f511f822a008a7cbc68d0aca3e5a3c9c32705b613ec07345db805e176c69445dd8f2613da2edc033006235dc6a9911f0bb2176c2ee87290e561364936516f831e0b2288fc0311aa600dc88f830906060be48a180331aee2dfc8b78396a5b7403c96792d98cd23f1288fc0311aa600cc6bb8b7f16f6447c0ec818f09be03ca88fc0331aee447c6be92d789b203ca88fc0311aa607e40fd911e905320a442952d583f61cc226fc4df09ca1bb2969c1f903b14b462ec85dd0e512f068038bc101dd4b3e0c381aaa59b07dc10285e4a59706bc80782010bc14b261638221068545f62f3917d0bbd3bf62e582011f893ab6337825a99fb33f4756822b1df910de06980db086d4b1e38d86ec8d671acc3548644a58b00dc01a8168a583047482192c0a57f4afc1a452c388121482960c11d257e0d2a821c6eb20854afe32182210446230295ec4a10a314aee37d9032a57307fc0d95299a236444495b81f725314ade33f86030d794ad63d487c08d8f462c3ab46c58d8e18a436252b38dd6146c7ce834aa5631a342b2905aa55f0af43808794a55b22ec437869aa087149420a9042a5570f3c38884e6902b1be440a52a98f2243da953c70923b14a963348258a54717a434d4ff98b563fe28ecc74323b14a867d0909ca53f429c46590328a8f151c7d2529d83fa0ac294dc56101da13a23fac0bf053a020c44887f4a533036c1585297a0661884197529591121e5a949c20103654a4633a864d08da1a6a947c20f065d4a3629c909ca5170ed42e1528987fe3e6a943c18703a94656375925f232a0d22942c39d08754a0e06c817ea503199c219843b1f8a0354307860d00c549fe36e872ea4fb1bc41a88746a4f740ec3ab487f822e4232404d123037221fc40482eaa4f303c41bc80f2a4ef184c0315275893a033c23352738e3a1bb2938c26b037549be05b816ca4db1c9c38f85e124d70be40795025880a1a448125269877a1eb641c87aca4cf086c0e7868b0511499600e80cb027e02c40e680eea4c749443c2526189b203c221ed1b90c2910d621e862f08691f2e06287cb08ed497e1638221069149763eb882aa4b7069c92cc6690b89495e062884308ed49560028084a4a70b942e781bea4a31ebc07145bd8b7a10b41db524f8196423a926c3f9093a1aae35586a30c89119641c87b888bf117c232524b8d0e1dba924c3a1248f20b43d050d787f2435a7cac0db09393bae7758f94a48b38fc24e400f81c6003c0dd5243856e080c1028730a46b080c15b5215894e044428f51cd881242aa866c6290c6e10e2812c66f239939ae01385ef0bd64332734c06b0f45399e1ed87909ccb1c54076902509dd398e389868b03a61782727c62f0c86095271fc42b08621912189c1eb004e00bc07c908686170c4c36f830a9c63))) (q (q (ReplayFast.packedGroup 6 0xdbc1a354ed8e0a177aa75c36f293953a636f872ea9cf1f7c0df54e58fc21f22a71c0390076179aa70c64304ad2fde5fb8476a9bf0d5c8d254dd8cd2171aa5bc117296d536e870816ea9b301a405e93f4a94b529434e54d7881e152429054d5843e086c01154d3881e41c28f1c37523c5534632a85b4a99f12ac37643ad80420eb4a4d54cd8d22103c32252c3818a31ba3f7ccf5083e33c22e9c111258509b613687ef0ba5532e07084f0a3631fc4437826d0d3a06d48d847878fae1e1aa64c6870e161782a63c08d026953162a89366a97b1014a5e441988321a7aa61c64d0c922c32a60c4811bcd3fd63308ff4a97f080c15854bd8902118aa5dc371297308741a354b78a3e148437586430691149636e8524a3d30dc48f442e78b461bfc0dc82e6a96b1c1c27554b390e20b62a58c79510d552be2029070a95b18a431b8432a847508c1a454ab8cee1a72a54c7050bc145961b49164a94f00ec1e68022a29b0b0c814914d03f2075aa52c877112d478e38991e2a9471a2c0e7819325261782a50c0db057122d645a86430a41527e0878346a93b154c0578164a937172c77e81aaa933043c8f5549785860dac1a550718d2241c2a4ac21d06de0d2aa49c88d112d524633186c2a57f047495f548f8a421054011548d895e104c28e44098812025424ac66f0875124624a8490a917085c12a5489841a453a850c68b1cc6074c2f490a0a90f084c3318644a90b120490952238cde3ab491182588b6f19242f585b7251d520e1aa820d052a3ec48a788bd8fda22f2a40c7310b1e1b128c5d18b206543b624c90eca8ff49f485191d2a51f17ac8915245857e0d3c94748798b4621e2735c0d5248917c62f88e6aa4ef184493b4e318b5638c27e5c5611f95456e3a1915a9897168c62550998dd64262447c737111d4aee32592baa70b0f549c253c381f24f0a9adc1e726b54d0e02c9342872f00ec1cb529f8df64a7aa3ec101064151361f3944c98df037c6375233817648ca9c8c0bd27214de60359378a4a703f4937480983ce494a369c6ff1011187e30f86d297ab18ac5ea5471858251c2a2dc3d928b513fe1f384fea8830fc4a2050d5806e4352a3dc0bb240d51e605d809aa6ef0f849bb536181f64d82a3bc0f7262d4bb633192eca49f081c92751c78eee471a0c2c5a70309518e0699462a89f0804a2745bd87f216f29bfc3f526fd4f8e0fd93e288b3103c22c51f783c247da97cc62b25f14676332919ca67318ac99c51f18e2647c298cc0b5246d433e0fe90cea41302ec9045205818e48124ffc64b13fd22be37b88ae913f1bdc44f489d83ee2272442c20311091fce05c829f26321fcaa3ac77b20fd4a1e0fa92868bb700b42ed4f9786f23e5a925c70b2495145e3168516a8e71a440578290a53f0d8c94f901aa8e3083c1b1832e911f168c447905280fb01f408f52bba3164aea8e7c2a7239d51be1ad874ca0fb1c0c83e546d82f2018aa35c6170c3a48a2a34c7130bcd519e1018062a8cb0edc00f8096a8c707f412182b8a8c307f40d5545f89b603ca173c8a3100a0b9a805c2f909a603ca414c2f3201513e62bb882889eb13d402884f8a8bb12d4376545b897a0ef2a2cc02f01f61e42a2bc1e70b6651560c1819ea48f158427443a380a6012c04592470745514e3178462a8a31a44230544f8b8206baa26c1f3289704043c854498cc61b0227fc10109fd511e01488270f22001e00383a0a88b18e432184668217042c80454438c5218e412a544181aa10bc031801b076d1fde3fb87c89fbb08147ee543f80fa01ec322543d887e1912a1dc0d9093950e63d1816ea86f1a0c20286610c8920a61ee841f10520e8283ec77520f950d68b58ffb2867044c81f54318cc2101489c827f019a01daa17c6dd0e5943de05b90f6a85b197c3a553e7a40e037c9f3542ba1be1ebc04d828f8012038a143c28f0c720a1aa14c5a30ce62232a13c5ff1cc550963328752a84718c43a9542191961d72a0fc6f10d8d50760d38192a2cb0b0c8b2541b8c9649f2a0cc523027a14729cec3dd2739505e17a80eea82b214c27e541391224f42a08c65d0b894f0e18f93c301c5503e2d98a44a81b4e041e8540b8846501603394049f67199c7d9540980d24902a03c44909e1501605a8084a807144c083423d847a1912a00c56d27ff144c29f53fd830606ea9fdc02907ba421a9fcc16f27ef39a43e153f5a62a02129f9c3ed00c54fc601280c527df03dc9c35233884648ca9f6c83900a94fae3e4816e84bb125c1db425384a618c412e53e98f6a20d41de53e79f82038a414c82909ed4f961e09369a6d20e929f1c5d903b14f861c483bca7bf0fbc1e853dd83564b640d75313a62605b29edc57902ed4f660a3817ea7af03042108084a7ab03042118084a7a7108c9e8c06901094f3e386855f26cd4f361eb83bca797144c4d94c6f81ee31bc07253c9840e018a9e3c4a70a454f1607c81f301c60c849e1c8130f6d4f0605a842724654efe05a9232a77b0be49ddc1f9064d4ee63178466a76f04dc07853b580ce4ece05a809aa76318249d7c65d0d7d4eb61ee93aba7224e8a9d4c16d210a0c829d3c7c502d94e9618083070dd943663ba90d8a7471f140bb53a1883e0e829cfc14b01e14e761c484c907794e6e0ab80f0a7330bdc17686eca72f08047f847a38f461f0a3e5c3dd083e) (ReplayFast.packedGroup 6 0x10142408460ac2b0d4c10783652c2719f4364488f8cf2083c32d888ea93f0dbca4f5611861a0534188560f894e43f2b06c68d08cd582e1f583d08d9b1b343a356098dee1d7ab03c6dd0a361d9ab02c08f0875411e2d08651208e4472913c5bb10ca22e488e48bf985a4752364c8bf0d921b3491346c9a0661b2445f54cf8c961d1a764c20103591e2e163822106951b560778ec88d971be436346218e82533a30bc6d50d96188430b878b065d029624280a4ac07428cacf55a9880a56a25f6c03117d9473e33191ceac03152c27355bf8cc256faaffc643086557f678685b31d3957ee1b2836714dd57e61a6911cabef0d9c8c555f5846a02fc1185085a95e285218ed08506392a4684195132256484c06982b4944f289c7318a90a04f409c3ae55f386ca1d728f8c3cf232647c482a520d8eba1d6c310920ca21f443c75447d58faa2042a65c2eb0772532a14cc29908e21a7aaf8c6750eb956962f595a4abdf0f2c8be546b8df651aaaf6c6851fe957ae01980310ba957a60da85d4abcf40ec81955e58a161cb2af1c6090d894bde97b85f8abc31174aefc3ed07a157763358fbb026610eaaedc3ab08115766225864492af198c4ab55d7a87e047aaeac075023d574e1fc93c8aba3197c3bc874a9fdf1c0c3b88feeab9f159480e554f8a7647ee37c90809f7b04447de470f822242321bcc3790e1d3f3605790711fa6121c1e844ef8a16167203dc0ed0e2a158434880af06ea3f340b3954f09de07340e38e6523f64a6c275807b078a1bac1468895061d399603183ed07ee117a277c3750ac2399427794730792087ca9d554f815e1a4406c80d72a9d573628084a51159572e252850509d5572622e8461015e159a138c1f7031a09c40ea476f8e061dba5f6c1e117d9003e3d987df001d571e26986ecab8b0d5ca7755c381a60ae2ae0c10f292956fe20295bd890610caaddc1b915e5005600a87c1020953be10e810f29dd53fe337821706ae222c04a83b5034e410421d51dfa3be53fc8b5508389061a0c841519b843a466a951c86f254556e687880030bb956de0579166ab6b0ffc44445e1a0624b3c2f055b393c656c60cd8a4cab5f0d445265443855a510a83ac74320e90eb633383ac9feb1d047fa547d83e651f29bcc0b926f155c62a595708bab1bdc2ea45638e1a158aa80c63d2a01530e32594c2a9a7156ca6951d58caa4752927c035249d31a60c58c68ab5b0d6408b959d1161498e01892628f2703ec3c9510d8caa47540cd910cab5719b43a950798c5241e22a6c54d20f151be336946eaa171c2ca8555a989061172a8bca412a2e260230cc61924f943f62ac90fcab4f02bc7e955a58ce61a6aad1c06b0f7d5686508829513a553f62a594fcab3f084419755658e225592acec62f0ea5566e1f385dcab330a9ca245597881e148aacac391076d4ca60a49328a5bf198c34292deab271a0c230559188da193434f558f8cea1a6a4f2c5290a5a2792ac6c7f702d9562e34191a8a1e303ec8784787804e1e1c9aa5589806200bc17554f38d3653cc21455878c6e10eaac2c73b0cfa084444455838e76083c3278888ab03122c2a9859aaaeb1a44aba557f87ce1e42abec2130d0a0a9c144557b8a021662abcc643051555de25d87beaae31294ab85575815e0a2aab8c501255555961e784f0aac7083cab8546b85820d8ca3587472ac65592ab9c213051555c633a929e848b18bc31b86be846f08dc1228644a37f152c8df556f821a02a40b2556d811e043409a556b811e102c21c55698c820a32952c2172549559e10b82b0a99b1d04a665565a8d6462aab1c8b30c423f4480d551f8d06547aa8cc7c302e114962ac840f0a4a5462ab0c6630d7d552633f9548a57719d495d555f806e00d40af555d841e4a7aa21c1ff28864bb20b9c8c50ebd05c60b8804902e5552632e9548aab70444aad549f843a0d64a4f555b8e220f3c07784f09f9f3f3c40a55598cea2052aabc2bf05ad55560cd91d52aa721c416b530f857e083c0cd8333261e0b5a914c3650cfa08449145551815e1a44aa7d0712a9b190c146554b9fa221aaaa4c5fd0d7d551e31c8258aa8b198c12b5543822254e2aa0c66304b1175633c85d4935b14f44d651af857e46bc93e553f8d1a1da22abc715095603b42ab84eaaa7b062c376553b858a008aa9bc1112a6d207e40f853eaa73103ca9c47738cbe1dcc3a555398ab61482a9bc5571f4954d61e787110d1245f2a99c679111d54c633e918aaa5f1b7c3b74fcd86ea3f32a96c0af050d54ae34184830d81187e39b861eaa530d648365515815e44e294bc67d20651b5e82595150a45188e33a864b2315187e30f86d7114a429c46292968c3f188c30f5527892e3f8a83ac68520e9521e3429486aa4b0fbc2745523812a04d2a90c1f70561547ea18912aaa3b0d647dd551b8e7e1a3c83a55198ab23fba2b1c5630ed5545e2ae85d2aa2b12bca6a8644aa2719842418de6aa230a9c1099066a427120c909550f82be1d8c0b0437b86f654362b29366aa171a1c2ef524b8aca492aa84c3732169541e347837b0edd54160c38256903b1c5440e55038d0a0e12a80c6db05860daca4b8119225a40faa7fc10f070953f62408596a9f70dd485054f98222535aa57c553295d53de28380f2a9eb0f943c854f38bd20e747e254af890252baa78c21d29df)) (q (ReplayFast.packedGroup 6 0x4bf45e842d58a1e1b6c2f482d50e5e1cac3be96690a1248e46129000a0470fdc9a386db0dd2036403181f52c0a0c32800c3f70db61ba42d485ab0b5e2bcc97981ad2002017481152f387ee1b6c37485a9201e4be4811c30d06225844b3c92f2984b1b6c2f4872f07ee143c39586bb0d261ba42d485ab0b5e06bc0d8900f03be089c188961115e624fc49e85ed184a03f48118c110b9e2fba612cbf10b9e3092942c63d0c5604cc094825723d60d7291cc6db0bd20b54284850f0e561aecb34877d15f218f431596630dde1944b26834d223a22ec61689e3026656c431d862b0b764a1491c564d949a4bde58189e297cb10bc1db4509acd2143c36d85e905aa1cac3be872f268e18cc31586c12cee1424b089107096e2f92883c5a90b5e07f486281ac97cb18cc31585e90a1e1b04349863b0b5616bc5f281f7220d2f9697285e9264659dc16d86db0dd20c3497b8be4ac2316ac2d684d907a14bde06b96788a131b6c2f482d50e5e18cc315850f0d8259dcb34872b0efa1a4c16d85ab0b5e017c03083d30a120fcc1f6964d113a59e497b8be525c94bde2d585af113a59dc9a386db0dd216a486780f1273658448ab4be583e64c9498680fd2caa00c4b418be517c603142e792f6ad0716cc0c18c5b18b203149ad565597ae16cc5fd564d8c6618ac2f4850f0d821b6c31d86e90b5616bc186910783ae5954a284383a68e1b6c37482a7055a091c66b838306192c0e1aa910685b3320c581425d8b5216b41f8825d22650b564a085a915da2be416c8651062e2934b268aab2b5e49f445c87ff0dde0afc16a42d9862e59a43778a4d13c60d547d888b90ffe066c16c5681a8660d2286bc6330c561af486b80db226559de36d86e90b5616bc187889d24554c369868bb2acb304b40909156ac0b59e418843838db618f4374862b04ae581415382ad06220e0cb2c966b82ae455ab02c63d0c56095c15382ad19ad4d76036903e915b16a42d588ac9617009c0f592a896072c0c2948b0a96072c842968b02965b18ec3159604964b2cb42948b24990b08049cb83fb0879320e2d785ad2cd529b60ac935c915b29ac2f58a6c8a1f2bdcb3b850f0dce32143918725190622b44d04c83acbe31f42d58c8318d63f6cb384c83959e12f46418553134159fe07f92a8acfb2934988965f0b522bb44f1819b17d21c8c5f556778a1e2bdc2d48c850efe467c988872315da597c4f18a4d03362fa2642c50f15ee597c6428c86abf3066c4f14c858b521b9c2d5916d0e4e0fd425c450f8db61ba428796732bf21cb4b24830d062259dcb3c8c8515c959ee5f58c1b04562d5a642c62b0e962be45e9856f0a52321456d9249209559e60a0817eacef1b6caf2567583f6335ab39c5a90b56595e02f805d0c29591623689fcabf3143c2d495f90b561dec2f48af70c7618ac5768af315ca192433996452cae219444d869b08d211b42198ac2acaf467c4f185a92ce62bb2b22caf70b522bb42d5850f2bf2467c4f196570bd24d1c1fa8615207e591444d88652ce7475452656458b562bcc33985a915da192434e8295144202b4b2255f98b52143c39085e92bf22be44ff8aed13c61bbcb38839d0b6a219445c8fb1149959c637384b8abf32be457b850f2cae16a439086e70c962bb425c86ef0bd218f42d4862b0b5657e2b37c5ab15e557e61ce83f50b6a18544328201117257e412a566d863e1f548fb56578b5616a428786330c760814824965707f20fbc230566ba23e412ab2fc5a90b56597c576566794420a544f143bb983200cc61585ab01fa030c57983bb159d596e29b8ada8a1f59a4b33965b17d2143cad956698b522bb2591c5371645599e57b85ab2cbf17ac579564f825204cc8ab450f8db618cc31d86e90dc216ac8cf872b0e5e597c3bf850f0b1a593ab32c5b315d9598e12a96618266095ab2dc5af0b5206c49a3903f011a4d1c81f85af0b5206c48cf86db0dd2403c188830d035e4cac99c965b22ae055c078965f8db65976395872f0a0e1dfab2dc6e90db60c3419c80752c2259141c156598db61ba42d585af03ae0c34b088382acaf033415b96558db61ba413d82790619594e2d485af048259460fe81aca66f2f4499b8bb8ac9f160c1cb845cac9b18cc31d86e90c5650d2b25c72d07f64122b24c6db0b5216ac0fd872d2c8f0fec30a56458c6618f40e3828aac871a241e79468ac8316a4b19563f8c6218e435f563d84460464a4b487b89d613b429a83b910f558ee06b94beac730fdc85f4ec59d8a3c741158d1a90f7427443d85d4ac6f285414a89d6ac6b3c5c75f822b1a2d514e3149452ac6712948f94f8f8af615e47c7514d86d61c54161912d021e52548a656318a0a1ca27dfd53b1f7d4ee631493b8ac1b103cb06562f8d1a101423350938d0600ec01a8405212558b618582c88e171a1c38594e2a91f1a0c31784410d795236838960b2b4d046ea46811b291d559630194eca29b03b42b0836b292e1e2c111914d095a5592855c40f215558ae8af809aac531c5416286eca9971bdc0dc905906ce231c462887d100e532c2ea56278e1222aa6efc4bd0982377aa1cc06728714e4e26b84b32725589607d87bea87b111ca1e562385c206fa9f9c03b27e55886202842f07221182aadc4ab2ab5587e46287ff057e0d3c379961d83360b5ab0dc4810b29586607e92a8ac2f) (q (ReplayFast.packedGroup 6 0x7640ee82851fca077c0fd8b6b181a312405c88ff14d622b42f687f886330da46108901035a16ac2d7831906362fd40ec81dd050a3f947f481fb16d630345ef8c490fe62e9c9368b470456019c3fa47f380d6597c3f9431b86d2308418d81ad05c22e3c077814d0282055c5d38bbf16d602dc9a78971a1be244e3e1816c920300dc01c897091cf16a431590d7225e24043a9897506aa0d444738912a1af408c8cf8a4d13c60d3c8858aaaa047408c57c50478ce61a725fccb871736173c5c94b31835a16ac2d7825f03ba2cc41bf954b17f12cc60d6825f0c7a1ba48238b310692594c2d585af03ba16a457690d717ae45acad950478b5616bc0d6825f03ba250486b95af070a2fe2598c25f035a16acaa589410b5616bc0d6825f03ba2fe45f783852b760ce41a683690db618cc2d4862b0b5a008c82389e32b622cc435f86c30e5a0fec764861317ae08ac59f80d52719411e12f9616966316ac579867b035a16a4576825f0b5e07745fc838517de2cc431986e70c56278cad8820d0ef22be488e9047117621f489185e90d8248942418adb07fe2b0ab0bc1ad0dd2477aaddc63d0dd216bc2d68349023225040114971971e0b845fa436986d225c4add850b22a556ee4b895bb035a1b6c31986e90dc216a431585ab0b5e16b43928fff076e0c9c02c94c12cfa0e5c8dd9616acfb04b4a7e56678a9e03baad8d66715ed47866248bdf181a2d1c61f842304561a648f04971835a25c47ffc061064d25c64b8919f2b763ffc3bc95b0a5f75a046324b25acfa2f1a4b8caf906d218cc31592fb2d0625c439286bc92e356ec97d83f312e206b496983690db61ba437085ab16495a0e2d485ad2b764bec1f983b712e206b496983690db61ba437085ab2d062c963bf8505072e320c6028b24ad0718cc315849728ce1c9435f52fb86d2454c4b883692b7618cc2d4862b0b5a1dfc97d83e9076e120c36082030c7618ac21c80d300c5480690083e707ca31c2900d20118f94bee97d966eaca30f6c1ec8c7ca5f71dfc98895bb035a4b4c1b4863d0b5218ac2d691ff2ca20f64b4196810d760fc41db8417085e095c97d967d01fe00cc88296870b9e2d545f48c19017e5a12b43cbd717de2cfc061968584563e7a97dc1ad25a60da431e86e9024204bc1a4900125f6173c5fa5683835a0da4319862b08d245a4360568198ea173c5ff567d976e173c5e85651a6222f8c3bf95bb06d218cc31e85a90c5616b4b28806104060edc3608c11085e095c5a6822b13c525c6add81ad25a60da42d485ab0b5a016c01d8971076e3014849877e980b301464352d38b5616bc96955bd8c7618acade4c6d98b216cc5f14c05980a173c6365669ab5e5252b32c4271f3d59460d68326ab774c44b2895baacc7080ca5056518dce1c9425c564d990e318c2d98beaac0b4c345e855bb86d216a46438c632cca2faaad8d67d15ed56be08c903eaa97435c51048e78c7a1ba43158349024e239aa19c12d0b39442e31e86e92d011cce319863b0e65435eadd8a829f8f18cc31e862b05560a2c06786c2927f05140bf450f95560d845414369835a4b7216ac7ed046906b616a850f0db618cc3158779128206b435f90d70e5506b616a919f13c625042d485af0a1e1de489881ad0c6618ac308910b0d860da489980d52cf50da6319862b0a1e0b543bc910b0d8618447ff919f13c624f449f89410b522bb42d79131035a0b6c1b490d5149a49dc0cd80b3092e2f845ed8bb315860e7c2848fc686d30b5436d85e9233e278c2d48aed0dd20c3c915835f2cea0da45558a4d25ef4754aa59244a217143c2f485a915da0b548cf89e30caa25043bc862b0e9a0d34526910b24ed0e0e2d485af2ca10b665a5842318b50b5697b834d15f216a45768651128250cc1c182d50a1e18cc31592770e46293416c910b85260abc15589e31442066c8ea820d22154bde57c89410b522bb4a1983830a1e4c4493b8a4d2b5e0abc97b55af870650cc39189410a1e49dc57c86330c560b66361849b092e0b62a19c38305aa16a49888be915da29340cd89e315f20e0ca1993110a1e18f431589410266320c12b8adb21ae14a43be8ae4a8670b5431e86e9189250cc0938349286b2be4ad78aaaa8670b541c1931117d2312431e862b16aa096c11789e2a5f70d7457c90db18914be659d8bb904562eca473c25b11ce50ca91cc1fb03ad0eee31e862b2cc10e0e57c83bb07064d1c31e862b2472095c04a8ac319064bce2958adaa473293457c85a915da0b544f191d510ca22e47d8438387764d1c31e85a90c560e0c5768af9149a40fc8118bdf0336278c046825aa0472934319863b0dd218acad78355155650d44f14383a0460d5c287902307760e0a811d02306b9441e0fb8cd6a047408cb3b934705aa143c31e86e9220e0d2ca4b9239056247d40699156a4731b9c2d485ad00c2081409980f116aa12eca8983b718c212e4213926126d631aa883d3472865408e09491eaa003436c57c4c2580ba05fa284c1eb03de2f621ddc6db07764bf439743bb87764d1c28786330c561424360850d220d14269a386330b5216bc30886131d921c8497d80628777143c28483bb0b1e408a284c6db0e5e1ad439643bb8a1e0b5428483f705b61b6c37486e10b564bf4615872b0d76306449e81ef0a0a0eec1cb8c6a854307bc06182a08a13) (ReplayFast.packedGroup 6 0x2594294896e8c2f015c01a80a325ea31641878bfb063203c45c886330c7a1c943b187750e42308c0bf934318c203e41708bc507764d6a18ec0a30632159c97a8c59061e2fec0788b910b5640fc596831d0e4e31842e7861718c60b943b18c528c2f2a5454b852715110c7618c80a30ace308c823831901e22e441878bfb05c203e481f8b2d0146159c97a8c590db618cc2d485af0ed20c740d78be1264a060c286872100c63184059935a863b1b6c319876901464bd462c830f17f60c642d5806100ba4364390849d18c205fc62d85cf178a15ec54b430f8632028c36d86330c7a16ac2d780391906159cb38830f25a61fcc0ee89010e5640fc3b180ad05190c3e07886db0c66159c18782f30e4a1da2187c6db0dd20c3c980876303f61caa18cc0a30c761b9c31e85a90b5616bc18c803702864d8c079815b02b240fc5e28ba905b658f46298b6d00fe04cc0468c3706562a9425c81b125ea2f8462c861705f2308c07e925303d60b3418e46178db61ba45fd830d0b9e3f1a18ccb91063229ac5d4431981461b6c374941b021a055481f8b6d18a600e4896831917f6185c17288e894d7028c31e86e9020629ac096812f028e052461b834918a60cac486915694d7028c2d785ad178a03dc5358133186e430c62e8c5b0af605bc3e190df28f62db401a91ba98bb488416d80f70146111462c931302de31bc3e384c1101e31749728c2326224b4c3939325220a399c63052e585b603dc2d582e125ca2fec1918fe9059a2f82989c5ab0146111462c82db01ee00bc2bc8c5d18c61c843928c6118460f6c0f982e117f642247f49324a44303dc06f931292271ebc48950c3818a02dc9108c5a94d72f1407b80df01462d2c03480bd28ee29ac07193570f6222443de80850a4e041a535c2db218629ac61150c3a18645a46074a6b85be29ac0ae8c52a8ef2d2c05194770af615e462d8c5d18c611343928a6b18454b8644893a6a4631aec7ca489986562a823f0c0f905c21fd419087e11021028e62f95af1752144c31d86e70a3a16a431585af0146467c3a981b1025e2f845e2856f1131028e31d862b2b6610ec5a58c5f2b5e2ea428986e70a3a16a42d780a303622f8444c856f178a04bc61b822f13ca27e244ccb1d14ba066c4fa40a38dce12e4ad78ba92b662d2c31d862b0876317c289851d0c7a089c99c812f178a02f42b79317246225544d98aff01fa226481f82d91846028c1fb92e0ab67317cad78ba90a2618ec373851d025a2f142b78ad0ab5f56bc0938b4aab5f506c5b68c5f02422f142b793b521be5462aa5c56f01ee05baa0dc03526914ece2d585ad2c150e0e113822f045a2f841c18c0e84f307dc13c8cd6a6eb08ac993c069017e020a972c5a90b56077c0f981ef18c2303c35c83f90c2948862268b6ca247164c63150d784f64dd2868c4230115430e2d485af044e08ac9108be0a08f1d8c6315023827e05fa80bc44d05213f96062816e9f8f1c9c6304c31897616ac2d684bf09923174aef8c5897f300c40f3878c81eb050c07a47d5863e1f540ce4bdf806e596409f90ac801f027c00787a6966303e49f34a6b96da019c53587c321be4eca535c0fd201123fe10286b70c2922665d480df17221fe601b91568feb079417081ba8d3b043481f46178b5616bc12f826b03ba2fea2f6cad30336275a2cfc0fd0186563414e43bb816e030c5b243698db6592439541ad835a268218cc6330c7a167a0d6c69d06320d7c0d686330c7a28841dd83690b3f00d401c8290877718cc31e85ab1fd24cac14443698b3e408c1dd8319035a18f42d4862b0b5616bc1b482dd0c2e2f7c5fa93270bd9185e3fa8aab0d3a28842cf863d0c560d74b30859f15f216a457686510c2e29321b4c59f15f216a45768651204629340d687f515561a7418c835f14420da4610835d0ff2185e14982a715ee506c44c86168ff318cc31e85a90c5616ac2d785ad0512095c0ec87f3012a018461583b725c91fd618c835f0c7a1ba480b469d87760c641af863d0dd20d844d08aab128256bc1a5459f8b3e1a741ac8aaa8d3b0c641af863d0dd20d0c555459f8776467c4f18a4d069e1fd21ddc1ad15050c660d68a83166228841dd87f9063225042cf8a6b11fe16ac57985a915da2be432881ad1202594c149834d06d21b6c88e88bb10de185c57b86b705520aac397869d096e03bc9f9965525ca0b845fc469d86d206b46158c0305c203bc5cd46178b562bccb2f90468b3f16ac57986ff0b522bb43fc8af90dde194439a83bb05260c641a6859f15560b0488e88bb117222cc43788a51fa2185c197820f13c60a9c57b965f0d3929ae53581ad12023f1c36d836924ee1caa535c36912eb1b6c2d485ab2c961caa480c5ab0b5e07dc0ec48ff91fe00e4319863d06de430c47fc6e92cd10eee1dd8a4c91cf12dc39743bb8ff22be41dd86f1057a0c641a685a915da2aac88e8357117217b4456c7ff05ad0eee19487f906320d7445681ad0c6618f42d583bb1fd24342456cb3114411fe618c834d149a1fd6315874b233e16a415e8aed13c61bcc32a877915ee597caaa47f38b5616bc0fd81d886332cc4b3788e7063230c22f6ca4d2bf22bb218cc369184224040d68319171e03bc0a08157207e2efc5b5806501fa02dc18dc97101390c6618c8369184206b42d485ab0b5e00bc17080f917ea))))) (q (q (q (ReplayFast.packedGroup 6 0xcc01586b516dd2c5607f80fd18512c3e1f48460946f07b49544a01804e009459e49f1a7f20c524f4c1df19ae4412473d4db269d21b6062933a908f2ebc63a8b9b258631f44368c6a89ff16a431585ad09fd1fe601a86b58b5218ac2d683e909ff0edcab5903e862b028c5e284ff0d6a1fe44738035019612dc097812d26721b6c3749311108e2db44f4806104f247d415c8fff062a1df45ef4847806a04b4a0d80cb0c7a16bc2d68593108e05fa4f4d10b0b5e16b4900802300ca27a486d8c43187e15dc8f049e98c6618ac360875313d223fc4f88af493d318ac31d84390ea6312463a8c1916aa108c11689e893e316ac2f58af091ff16a45754847a282008a3fcc6b509fe2f143fc80a30c562d0c0978121209604b42c987532cb22e4447446b589fe2f1405188471686596435a92e690a7037c8784847814613fc42383f516d9211e27f8bc501460fd442985a90b5a0edc2f486db0c761b9c31e862b0b56234c2c986b50892185422682010e42147427382571752506c42388ff13e22b342d48a01161e14a458a4a018c7a1ba437794d110ca22e488e8fb1069a0d4c1a48a3693e327bc4f6852913e123fe0978fba90a716a42d588fe89ff028c5e287f916be16a42d684ff07ea0edc01a863b0c5616bc42991bb0871214e2d685a909fe12dc5e583f5076e105c2d588d30d6a11243918b99167618545e38bbb17722f840ef803307b2040462944ff806a13fc1f880cf10a6519c47349f78db61cba429c8d30c7a18ac62c825725f22f442d5844907e2033c31d86e7096e506c61b8ba10a462eec7f18b2513ee144c60744ff97a231645d981ed004e00d4319863d0c5616ac2d78bc907ca12dc5e584ff17724cdc3608c5b018e214ca2c8b83207e01b497c8257140231740fc933498bb16a431585ad164a0fa4ab583b690a7031c25b8bcb006a210c2bb847d207e108c0368b3a89ff00d42d685af179213fc060885289ff316413c80cd006a16bc2d684ff10a746ec59d44ff976e00c425b8bcb17a22f241f28bb303da009c62e908710a631845dd857709fd31865e88bb3176e009c62e81830406018c1f48bc726b6317e16d832698bb12dc5e581011776080c03183e9164a0ec42d584231579316e36d84f30e5d316698888e78db6239a629c0bf1f3d30de2d485ad07e20edc20b88d316762f2ca0d8ba100d202243ce90e309fe15ac607c44d179d2f163fc8bc517a52fee3cf885297c316a42d782271d924be25e2c0a3096e028c8a98bc5249e2dea5e2c6db0e592db631d85a90c5616b45b64ba9827e03c2474c5ab006a00e45b78b7716c6173c4744b6d876e04b421c4a6b8d3a05fa3fcc0a30b5216b43fc8b6d178e0fa41db841714d6234c9df8b3a94d716a42d683e9076e105c01d80990c6618ec5e4846325ea2f2c1f18ba924da15dc5358ba0975318ec315843896db028c2d485ad16da0fc446983b7082e2ea49df8b4c9753234c04c8121172300ec8ab4b6d814602645a147f981462e443fc8bc4968704b45b647f996861fe431d83b90c66026423048db8282505a3fcc7f90b5216b41f88ba9076d1fe646988db1682048405c88d316721fe459b92070f4e1ecc5fd47f981321fe23d5c7e30f55236e4698b550132048459c806b11b601245f0809a91b7234c1ed83f10b5216b41db80d90c56303c12f9107167e09ac5a488db028253040bf48db967201ac1dc8b3711b630c490e8b529863144c26487be91b72cdc06f85690b12163c42388da981f234c04c8b3900d602845f0c7a70f662fec3fc8b3696870ee41fa8b43016a02e460788d317322d025a1c5a90b5a0fd41db841707722d0c3ce87a7280a303c4698b991682308c04e806b17c1308e12f82672cea2cfa607c09917c92d0e2d485ad07ea0edc20b83b9005a0264319863b277e11844698b430d6a2d5a5fdc0df26c22fea5f0c12116712d0e2d483f50b5618548b681df04022d0c59e802717c22fee25b8b5097cb18cc31d8460973316a42d58b9897c30f64a254bc58b5216b45e483f111a60edc59d8ba9882e4efa5ccc6b920912e4e17c92d2972318ec1dc8633013211a42304b6d8c7616a431585ad08720edc02d965896971a4c30a4a6b817611dc734883e91b72cdc8788b5091a716a42d683f117c9211e5cc8847097a12fc5c9484798ce13245cb4617806e49b218ec067276a0b6691d8082814759c4051831d2ce2028c30b82d90b0718ec319846285b3028cb3882d918be0c762c18c6285b3234c62d82d9018a0c7216cc2d9172230c401a93491752028c2b48c6f063b0c745e242d991a6316c01a9671014615a481f806500da2d2c16c80c1010a1e84423938b18b20fb4b0848d3ace2028c30bc58d18c5162e3d7951887071304637431d814618ec373862b025a0484291843b17520c7416c8c630b16317c2898ab6863b448c051c0a32ce10c6601b803b09d9028e28280a2861f27a44f289e68147028c36d86e9063203c41879671063a0c541c18c83208e159a1c1c0a32ce24bd462c830f17f60c64078831d245616ac3938c610b9e236a18ec319063a320c8258129024e30dc5a583832672234a18ec0a325ea31641878bfb063203c45c886330c7618f42d4862b0b56159c18e912f006a2f849928b6d08c2060c30b874b11d2173c630872725ce308c35c82e1181e454487748e992b2) (ReplayFast.packedGroup 6 0x13fe319863d0b5616bc0fc81d703b23f8c17980db230d124e01b903e87071bccaaa431587c611dc86484f684bb0c5405185a90b5616b435a83f5076e105c97e825d11a6049c04992ff16da13fc30a8ff1006e00d401580390d26229c436838318e22f9c6338c0107ae2e7a1c1c8b7175a31941c18b9484bb1ad42d680a30b524bf41fa83b7062a18ec315843914022e6451687f70a1230545ec80ff0af209743f987f903c22fba12ed2fd01460fd431585a90b5a0edc31d843917322f6431e82570b5623fc8b6825d0926258c47d819b11c91fe61fa8b99182a16ac3f98b4317de4c145c480311fb61fe460848ff81460fd431585a90b5a0edc31d843917320c5451684170b5e4d1c011806527e914263fb83150d6a028c1fa862b0b5216b41db863b08722e6451692fd082e16bc28488ff006e2d0c0118065010a1e74448880f0f8a097458a82db13e227a212ec3f50b5216ac12e916c93e30b6c0b5817706424c1a4f4c9e9064230a247fc0a30d6a0fd42d485ad076e4bf4315863b087214243fb8315173228b450084170b564c144538fdb11fe2f9c115810b011527a63918c7e8a132e642d485ab03be14240f481e30c2a2f6ca938bd691ff4c2447f822b170a2f8c2bc87f891ff022c44887c527b51fde18a86b501460fd431585a90b5a0edc31d8439173228b497e8a010b562d445a08b3d01fe15e40f487f7260a2cdc7ed802f169a1fe61ec87f88fef028c1fa8b9916824bf459e81e9062a03fc5168a01006e23fc59a964f18462d1c11481770fee0a7247fc31501fe028c1fa8b99145a11245a68033108f0f6495446b5862a028c36d86e70dd21ad41f888d3108e00dc4f48b4311fe02cc06180bd00c62cd45a0844904f2080c587830c91ff028c35a88d307e2211c5a182db13d216b42d78037004601942d483b7082e0c5447f804f01fe2c545b98b5126220be4224808517ce30048ff879d0306539a47fc0a30d6a234c1f88847168627a42d685af006e008c03285a9076e105c18a89f111fe506c34e8b7716e62cd407883e70af2021425d8bfb09ed23fe2d685af014600dc01180650b520fc41db84170dce234c18a86db22ae033c224806311fe077c4ff8a3701e127fe2d4815913fe403c5008b910066319c5d58b4d0af253624ffc6db0dd20c349888a0113fe2e463c6879111221f1c042816f16a215cc5a94b438b5a16bc01b8023267a03bc055915693e300dc05188d313e24cf4b3580ee93e300dc05188d30db61b9c16d82f5060a27c48ab8449161f4e6c51bc44d09cd27c6a0d8b7716e62cd45b3931f07ce009480a49e981461ad41f885ad0b5e211c01b80230b520edc469831502d61b6c04c964f22ae55b499e848500c627a4a0b872e93d31b6c4f481f90e5d27a63749134908f028c35a83f10b5216b41db88d30c7a16bc423809913d206c4897964f244527a618a80b70b56028c9828fdb11fe229c98488d3140227a45aa8b51166e2d3459e8579098207b42ee49e98146234c5008315016e16a42d683f1076e105c03394050f3a1e643c890df13d2097c04e48478b56028c35a93051fb6234c18a85a90b5e27c4a0d8129108e4ce40d849f1862a028c46985ab260a3f6c47f8a370b5227c4423912f22ad27c618a80bd004a16ac05183f1260a3f6c98485a90b5a0edc20b88d30b5e00d4067802300c601940ef89f0946f2cd45a88b37169a506c2bc84c110a62ce2516c0c3017a2d024f8c8a725521e3444880850af22d4247fd65118ce0f9c63548a781fe03dc5cb484794024c245bb8b7316c22cd45ad8b6f07ce03fc2bc81ed017a1fe626085dc8d6b0c5405192ff24022db45a187f910da23fc4238b7316c21ad44534847862a028c3fc86330c7627c407f80f7172e00dc42349f1862a028c5b68b430ff221b490092ff0c6618ec4f88a2d220a00e44234a2d81462db45a18a2d005a0c5497f92a8945b009c5008127174523fe18a87f910da028c5b68b4324024bfc5bb8c7d17d200b407f802702de1f0c3e390df0f2227a412f809e914f03fc0138a36908f2c3c27f47f993ee028c5b6831525fe05ac374862b0b5600d43fc84ff00be454c423903f00da01d4ab5813511fe09e44538adf173627fe019803117f9229e15c94bf0ef2229c1ae48ff8c6616a431585ab0d822ae447f8adf15c217ac56e48ff98ea108c5aa4847862a454c0b586db0b2e211c5c881ac908f454c3bd85ab108e2bc442380a322a600d45b6863b0c7a16ac3be88ff283640fc0368bd5268a266a47fc8470b5216ac57380a3006a13fc02f8b6d062a27dc8a9816b0b2e211c3be82b90b5227fc3bd8535168618f437485ab0dde0ec4a0d8fff1b1e04d41a6835d250a1d1c1a588b306be3e84af88a2d0eb9211e18a816b0b2e14d48a9909d118e230c43e87892bd62e6c42388ff014600d427f831502d616a43be89ff0762506c6c78135069a1d1c3788a4491ff00d488e834d2216436a423c31502d6165c29a9153213a231c43e95eb173600d431585af0b5a23fc423956b0045211e0518b6d13ee00d418a87f922a61dec97f816b0c7a1ba46c7941b026a40fc3be832706ba0d2cb1e9417108e17ac57a4b9b81461fe401a8b6d1686480418a92ff207e01b45008bd504f2441497d91ff018a59fa47fc77b11fd2e463b194c496db018402c84fe968716a42d781ae8d6b)) (q (ReplayFast.packedGroup 6 0x1cba5cbc4a50e0e30ea5cac6dd0e524f24a174711815e1a441b791748bcf1a4438883cf0bce569c0e7905497270fdc9184b91817a4f425c4c76f050a3f4a5c2c7072c612dee327820d052a08c25bbc14d282d2dd601391da96e703ec0724b71843e02b403f4b6f8cda094c12c8189035d2db6093812d1bc92dae0319467040a1caa5b3c0db1fba519c3954b65825e04a40af4b638cba18242e24b61806e018a5afc0bb013d2d76014842107ba45ea5adc6290c72096a5a9c29529112d46381905a969b0d84a3f4b498e061ddc8314b43a48a066c7e88faa967f3c04677822f1d392cf63b486290e952ce637991c8966f1dc4ae74b358ef61d3a597c4231e0d2c5e15f9228962b0d64535c65f0ef21d32313c35108370d9453542d58836109c16a8626961f1be429d86c695fb19fcab24a6b8422584a364c3530d9128de1b291d2945b0ff421d49ff857a26fa4fbd61f213927c633a864b0d8d0b4e1698fa89383101421d49bf8b4243924d7c22d1d3126262109404920319bc12b42d980ce02d416c9236913b00e401a86430c6e0a423c3c3e92b290676166819c8dc30094016931a835b02ec9fd404b89661bb201ec3bb009600f40968b8280cb0b849e2403d80960eec096803d179202ec032403d8776012c09685af0b5206b48678bb3024e2e8406f86e90c7a04cc1a48bbf0c561d4c01e80a3073a16ac47f960511a62d7c03586e1178e0e2444e8bd312022edc5928183154a0d443c349018d7616bc2d680391202008cb3b808d2cc522762d485ab0b5e2704597815f113a2c92370c3bb00924ecc22284bb24822f3a0d6c04b077604b45dc80b900cb234c5af404b9062012c05f80b5018202cc0328b71182600d44d783ed28ce1b6c37489af0dc216ac1f683970976012c060806525ea31cc05f8c13016a2dc413c8bff172a2624613967705c203041dd8bc9016a2dc402480b30db605fc0a2813901d23154a868bad0f6206b406f80690f7e1ef429c933f020926be02580b5018201945b883bb179202fc60989890c6618ec22e8147215901960518065009602fc05a8b65089230445c4844d182e13c6264842726d5019602580b5016626242788065089200ec9d992f516ea2d6c25d804914d650245ae406587ee27c44d788ff0db61cac051839d0c7618ac03249af82fe080c1fb89bf0d7626ba4dfc6330c7618f415b93292b4d26be5bd803528cd13c602580bf016a0eec5af8bb9089a11241dd88ff04f22c945e88bc7006a2e0c051839d0db61b9c2d485ab179e13c42648b17261a07f4b1c4989809602fc05a80c10776028c1ce863b0c5616ac41889af1312163c9d9858117062d7c5dc8bc7179e23fc13c84c9084e2c9421d8afc931303041dd8988935f262436d86e70b1e1604a038b5e93132f242c88c76910b18ec315843a90db20bc42684f69063028c1ce96708c2f12fc42940658d7610ec9b7404b80962d3401d8b3707762cec02480a3073a1b9c2d585ad02422ce425c92f507da40fc5a983d100ca144cabb404b966e0eec59d804d009602cc051839d0c7618ac30b84c909822d4c5a8858510622cd405d80b9169e2d041fb88ff13e22d5459f85cf087612743499377203217e2418c3bb167602cc9ec461781460e2459b8831169e02ec30b8b3490630eec59d80a307122cdc024804d10622cd405c8b4111fe2d540908b3901be03943da88350782173c59f803922ad20c60518389166e185ea0d8b3901be23921ddc04d014602f405b83bb0c2e4c8459a88ff04f22d5459f8449169a0e242e78831166e506c59c80df10da0f04232930a90db11245a684c9089a2d4a418c0bd0c2e02dc59a80352692185c05e83bb016e2cd413c8b3f264223fc5aa8449169a173c01a80a30db61b9c31e86e90b5216ac59c8831168e0d24552832b1692055c9cd844d09ce58e40fe89bf0b662cf2418c617017a0eec05b8b3504f22cfc99088ff16aa11245a685cf014616a42d59653167a16cc57346178c2e234c436469d809a012c42e85f68c2f028c05b88d313122dbc1c483bb11fe2ddc2d785a9219e2d842d9804d01661a7401b861707ee018c1d281f710462d8c41793768c2f234c2d783bb0b52433c05b8b6113121a7401b8b6f11fe2ddc02680b30c2e28b405183890b664da49bb461791a616bc1dd85a9219e02dc5b089890d3a185c5b780a311fe2ddc2d9863d0dd216ac24489af172622145b18b6b06924ddc2e78831154a3fac9aa834f28ad26be1dd88ff13ed1a7605b8b6f01460eec47f8b770b6605ac36d86e70b5216ac2d78b5b13fe016c1fb8b7309da130458b85cf16c626bc44e869d02bd27fe05b83bb11fe27fc5bb4a2d96c628060fb806293ff02dc5ad80a30b660eec02580b30b5216ac4f88b6326ee173c41b896b0fc6519c91e8b6693e300e448094672ced2396024804d11c9262605183bb11fe02dc4698b770b5e16a48678b610b6602cc1f584450076028c1ce86e71312584425c498982d616a45ad94672cee2d9c4808b6305c22624936816093d3028c1ce8c6d0b9e595247fc3f9173123969f480e4903f15bc28984c9103e03921ddca2d0776234e01a935c8fef07c40f981ed0fee302212ec0c302ed028e05184b704b922de1eb9086914f0f6c84347f98b5216bc98e90cf22091fde9888bd88fe7033486b46b5a8261e32284c207211d) (q (ReplayFast.packedGroup 6 0x283e11785b313b51746a5285d0936f1c1cae549b1ac3e553a4d5c9ab136e14dc4d849ab8a7614e44d54a098e0e5494394481b8052009c0128cce86c3206c5588a9906c228aa40dc81b141e0d9c538481b86ca0d8c50445e18e0a17fc2f042d3857e4bdc92285e9103620643988c2d0ffe0c5c169511980420b22888c5b307c247f2886c1830fc10a0e14184430c892f2e5e5951ea20f1bc41a8946aa1df0d6492f50e583de4aa22aec55d2429435e2ad92c0940717ac8ea49eb940659144f550cf97c21b0a600c36b1801430e0798168947352341ba864320aa0734a3949c993920d4c51c50bf857e26fa832c53b0a722c42831d1171911411e29d853d163d23d60e988f4a03308a47f4c2cd138d3f0610a941c98f31c543898fda98c7056c0774c4b80d20412603c0bd24412d9e10181ff04a5289e05a932c944b03ec1ec84c109f9200e16f8175180e31d220cc64d10de1064444461d8692497c374958a8aab0d4430e44ab89563ed42aa880318c5282eafd8a0706c628324bfd3cf2a1a03c249ec0df020d24ce55f8295142124be3bd9100925716a4376400f83c6003a48fc4d71237050c078491585be03a2485c1632182058247ac68928d20f2c057837529aa0a42464c36523b9226e37d87070a0a450c2528b85062e17a417480e118951d7629c88c90eb614e4464875d0a722324af8852911361bec53f853911ea232443a95f10a52226c57786f920ca2b2a47ac539119221d4af8852911362bbc33e86f90df6289450584110ac225fa44dc8f52ba2232429c889a91eb574429c88c910ea2bc244dc75b0eba221c37c889a91bf180c88892b729c61ca4468c3f716cd226e33e8603214a289a43ac6792c1121ce0748fc1276921960398096907b0864046810d228112b61fc849c88231c4c34494e32c860f3c8eb81d103f6200c25684112326119c1fc90be9007475cb2181fb03a20f3c389868929c647c427390552c72119a2ebc5d71fd106ee62d87ab037510de2028437019a3f6c23047ed852a52aa336c7392b69199617092208c4b182435e45b998f224bc4928665123624bc2dc89370a5218922dcd5d1126616e449591010ee224f4336909d118e21bc3f685e91006193c8ce88de9007563c23688d112291fb67dc891f0a4e440c48a466d8a7218967dc891e8b7357444998025004e00a432485b910e621d441e87ed10061d2c3a7866d0cd60d3446f8915046a11b431284289007574449985b910ca226c4358fa10bd6192433987710d3624f42b6909c8ccb2494332892b1006433c2dc89372ba224ca401d047122a21ac43a8fa11006418c49b86ef0a52247c43f890b203223d2831c66b2ba21d2c49987712a9e24f2823c52d0a4e24dc48f95d1094e24cc2dc886b1f42553c87e893c8ccb249482389370cca418c49e87710e95418e3328025004e19e4ae8942512660d34aa788c710761fac43788d1122a11b432694f30c4a467c11a88de91a323441da84052501411e4929047123e103c468852d122a0ed494050478a52249263cd04720c614ac48a892f2186246c8aa892b11ea31e41aa948511bd430e86b88c521862d2449e50d790ca433c8a5892aa19f009c0148fd18ca23f42861c679102942a60498062a0c73f5448f505b83fe0c9a823c92f126e411c3bd946f11bd411e3bd8025004e5744499864f0e9e44041a6892b0b7221d43f68235041e0d6448545b98c9216e2813d57928a11fee43187faa033009c1a895568b73009c01485eb0b714056aa98fa88b77009c01486f30b753fe616b9119046931e6328911d18f2009c0148fd18dde16ea7e6ca9b06a228f27e3c6650e961c8c8b94fab81be0412764c26918b52cbe7648427165d3b26674841f19cd39a6680822b1d5d1a0634095028dcb1b9416382172b1537962d086f3057a228a66bd027299d31fe347868703ad31f61fb90a898eb03e40714c738aa63f32638c7072b8d22de01988b6978f2f1c9434c6d817a552a3f0c1e50fc12fb60138bec870719541c145e78ac2179a633c743233506b601681ac927f032c49f4c658b5e58a2631c5552ab5029620280a498770d3c61d4c6187aa4f825b8c41116e131760f093fc98b702dc9a74c598ab2583262ac21b2945314e341943098871bcc8864c3b8de64c3a61bc77d290130a60149384984700e49a14c1787f608143e84c15a8f215d4a6d4bc183de4d4a5aec421288e1e740428005001a2d722ecc5d9072d137626e8bc0916f031445b4c1388422e42608c99f13160d4c4bb461d8f12205c15f927d0c3a0cba607cfb3032a0b5a600d5012c7a043c953878b20b922fe45f88c697ff19ac7fc4bfd822e22c25fdc35928492f7e2528bde97df00d401d8be117cf10143a9813308712f86314862f08c12f7e01d80370a0a1c1c2764bdba2021c848b94bd780ae05fa46cc8d90a5223725eac5771cf92f3e11080229797028c1ce95bc9793420c89582050906198434184052a2610cc069839d014640e483a82b0978f3fa430192df259d116e22d84550c892f160ad80f0975f03fc9ed4bad89ba2f0c07742718cc2446c2d5851722224adc13884050d652eae1ef944697531324637427f819a45c4202827e8d6b009435a48e7816e239a1dec7a9106a026c00683bc97470e241ea83a497430094060878e973f009405a878497370c9490f4b998e12) (ReplayFast.packedGroup 6 0x261423888fb19322d746c849859966388c0608b5c91f700bc23484351cee0b34238878f00aa1e443f1882d0f3a261472b812911f526165ae841f196a0ea466385eb247923ee65f93d31bd111c6060847508e2331c65f85b316090c4e2348435137a0c4c23a847114a106862348e770b9204cc0d08e551c3a38b47288e4d0b66107c1d4882b0fae4d54a2b867386aa2baa0d0c67301f20682339c4691cee365c339925c8343049c2348e770b92068433988fb1c52388c70c8de300520b8406f934b08ea498a47dc4691cee0b345b68e5f1c5e395c06f82e10b66107c9288823075106862348e771b160c4c6cb8d851b0e3644013818317f216cc7f581a0862700bc1898e231c324fec5324313805e11a473b802706260154408882d063e38e49e28e3291f31cfc9b4898511f623e49c6c1eb03e638a29b4d32b03fa54f49ee48f99a6a172447d8c9311f134d6017936891f711a473b8cb91caa23ec70e8e5108461e742d9938c992711a421a80f91932365c6c28d91084616cc55d48f9903611a46498e7700aa1e44416879d11f234d49ec8b5d19654f669e28d35997e502c69c49bd88d210d464c8d971b0a364421185b314a52616349812701a6518c123950f23b6172450089850ce626f472a8e1d1ca234be2d98998937b34bc2348e7701f234d405d89bd004e0b3402a8e5f1cae20b49e2c5b3083e0ea269acd2d059a34d24c2c5c9278a2612500c03914014f162e484691cee362c9e280f91b2e49766c28d871b22060c2d9841f034249741d449859caa38744c28e50a78b34bc2348e77137a009c9e2878f1b2e361c6c887d70b664d529e2c31310220c7c71c8e33130b16cc4c24d8b88ea290a52cc7c914b1299e2bd8a4294cb204418f4a598af605ba47dccb9281634ca47ccd3f2816331a339cd851b160b346c645d1852623ec47c8a6714b2018c32581df03ee421c45b94c907ca299433986fd0ba1476e0ef933f23b5091e12382b32b860d7434781f7043a0dc414850238196408a9d0d38d0f3932ae9da920719554e6e21093d716ba1e742fa938d904e0ea29c2c21b042606aa9b4c02d1a394d7606080b51af101d603a8151023d4d6e2fa83a8a6a709ac16c51dd80ce51e28edd1dd23b5306e60e8c1b0dd94d2607c8b5ca68f00a49f74ceb806a33aa9a2c0b3192600d40314c139bfa33bc6098f0ca6874e3404b533f8072018a99ecf1507c23c1a3fac1830fe94cee3bf87032a194cd678e84bf1b6d0c7e170831ea65b0dec1595329a65202f40628ce8a65332dc0608e44991f323c69880b5196d324e6499329018202ec6465329998602d469d4c93817a031405b8c92a64b144c297532189924daa98fc0350192018a904d209240a355a98dc5530b2d323e05e80b7191d4c1e9838ae282fb05f403153138af63c5a987cad90a4e2b02983d307261b14b42948ab6a60f2ae4982c52b15a14bfe2938ad2951f19d4ac78a8f2bcd27065308553002e047a31fc9c1093918b6316863f087124ce49989d2a5f723ac14a88e29eef282c7bb52f98d16538a97bc0b91a754b9e217937ea5cb19c443252d380760fa4031446b88d611cc55c52c39b8e3294211822d13a54ade0a995d4a50b08ac04552818b621e1a1bec28106f949b613482d8a49f276c14a8a1892e325c404d52418d1a1dba91bc22b13b5229e01988a6a463276414a8a16a45714a450a5229819e1b3290fc58d0e5d487629489d6800f00a4191880d102220940039086a403097c1428d3f01724d3a8ffc0d50939295e5058a209457295c51551fd8c7e18d423151f58e7e1d042b34307860e517a8f0d47b0f5a318276ac0c11d9b1e1486f93b49a5f00c40168d2e9d8f3b3476381f103c63b52763cecd1d8e079c7794ecd83ca07cc0f78ecc9daf3b5c0f18ef4a3bb079c0f98e2ca3b738e40f28e54a3a70bd407951b39c7e025a585c0fd16153e060f994f49a4b04cc6924d17a366008a007c267001d25e611589789a23345c211841f1a21345e7c084271a2d47263b88e69825e1d3a59fc3dd16b91e0659f87811cd146ee1d785c88d9b0fc424e4353806a363c03690410736008a197c353041e1964366832ea36f379446151afa31e42c40aa837c91bf1c1446f519d81b2574a364c20f0d91466e7d8834f11721ffc15f86f12c39464e2939404a30f1964b0a5175a36e41628b9c0352c7145c60c481aaa1e3037c1f190f0a2db1bac25c515787124e828a9c993134214f44ca5151a8f61eb41df5145997e08ac7115135805e50ac04d80010f09437607f90dca25b170463484a50dd920e606780352ba51e8641c87a0a2471cd48d751198a16165a81dc5a1057e1cec37e94b1140533f634895c893f71a44adb49f5803a0b220ecc18f03b127ce1cb911907a127be3aa89ed13de27d24f6c9f30a7214ec4f649f393f614dc4f94a8f8df61bdc37c8a8e99d7033403149bd9c3234b46c28de305c24f9a4d6c9ab135a26f25e0c5eb160d2d0e34485e0967300e40fd8062956340ec81a4a9981fa2f02504ca09228929c60c581b094d30afc1a78b4293df14f44f74a61891a121c0314a5b8c5e18a401a803b08cd295e52d85390a76295a52dca5d0a7a2962515ca6914c214dc52d4a098e0e13a45048729079e45b24d6c9ad136526be67e89af045208bc67549af935e334a169c34f05a521c659c88711f51)))) (q (q (ReplayFast.packedGroup 6 0x583c31586310cde1bb4159837b08b604d41bb83718fe60dc480b91c28fe727d408f437786ee0c2a22dc0db0fe5092640d85c901fa09246d08cd11d6a3af401780bd07c207cc9c8878c849310d439f869308b607dc98086ed04921fbc7ac8d151efe0b342138a3c8fdf07ac21a80fd0fde1fe61668a3d149614b4521424983ee063c63f80390e7e1fe411c824923511fe6159835d0ce24154a8d445b81fa532422d88091bb63d6468a822f0ff120260f580fd11f61fbe6e2802f19f63d2405e8a5888b707ac21a80fd0d2604a422d82270fde374c6ed8ca31b520f8421380bd00623e7a3f7c227299203f43f78e171a2a3ba406f932f05c2434c07147ef844e20243f74a59884e1f82404c0bd005e07ac07e90890bde17cc57347ef81fa342c6568cdb28ae037c17092510f9d116e39f82b306ba19c4347907323d208741b886e908b60a4213dc721096e172425981ad03321dc438c87250a1a1414285869301a6049c0998a0108e209ec6d08df11d7a3a2c2f8c0df00c909ee0698a010d2609ec2f88dd31bb611cc6e245f1844e07ac01380d31402532407e87f90be20eec99193ee8be3092c11d80d314021cfc34986ed0fde407c02c85f08ff307ac7ac8ee9059a2c022f8c08d044e1cfc3468645005e03f439f87f914b202c47cb845520aa114c0c088090be20b345234a59aa1e2964166898094b33b743328e068ff31cfc05b87f901623e5c22a8453101223ee16688f9948e17ac52248099dba3d3c7ab82e10b9e15bc54b47f9aa1e34bc6b647ef8476034c500868f054652ec98f80630522006447d427ba992034c39f82b30d1e52ec3f78dc5187e3d6437692e5082e09ea3f7c2cd21b6292a13dc02f03d603f413d87e11dce199470a47e1804e16cc1f092ea84f7097c02680b70fde09ec18589f3059206043f085b30752291441582cd0fc63b747a788091e7d1f863f08ee68fdf44346a841ad83321dc438c87250a1a142c390873f0d2606b425984b726d217243fc938d0fdd1fe665c8e531caa38747288b9301b618fc500866f141e39343f9c1290ff11fbe39f87210e3212cc25b93690b921a4c0cc81ad0a1a142c3f78c991b2e36146c88d951726036c31f8a010cde23e45078d8c8fdf12dc39f87210e3212cc9b4881b0b9214342858693005e03e452c88f9026a1fcc7128cb31c52388c5c980db0c7e0f84346866f0566097c4c287ef1a5926165cf90df26311fce07c86930fe62e4c06d863f082e19bc159825f14ca299c72f8cc7130a38e2580c2e12cd9299e2d983e1075220ac3f187f5196a283c7174a6581f232fc7198e57130b0b840c1822f059a1f5247cc73f0e421c6425984b726d217243b8850d0a161a4c094898511f2389252cc03903ee33ac63e93451a7639cc73b8cc313731e44033879d2711261634987f311f3036c3fc47f38fe639fa3fccb930c7e1a34318866f05660d748398371202d1fce7398cc3086a16cc2138aba8fdf1fcc226876e835b1c64392850d0a161c84069946323b628042598127026611c46ca8e25035a394a238cb93012a10ac04784310d1a0accae18059207e0c4e39f86ed2a36191413981912c5906b671a8deb1cb20b8406f82cd27850686018802d1a3d066623487710e321c9428685050a161c8439f84b3096e4da42e481a1033203346758a0103be53240d68435103611c43f783131b7e296464f431387ba031401780f706251fbe23484351e6233c4211857b17822c12238c469086a532406285c901fa1fbc53284708fdf11a421a802f01fa206c06287f8835b033450094c919d6077c2e48127026606b43f789851b7d1fbe07b8247018a3cc475083e50beb009c9f741ad819a2804a648ceb03be03f40d6824708e111ce166940e848f0f74062841f288e091a238c9851bad06b607e8ceb03be0334062802f11f206b2189c791048f0f742bd841f24ad06b601780fd140203142398471004e0b34189419983421cfc9b485c908d206b421a82470fde06644dc8dba833315ec20f8a51160a17d40cc8ea48fdf014c02780c503d607cc75b8cd50af64eaa123c469086a172412387ef1b7e327c6dd8a599b3a108c2d9857b16091fbe40d80c508d200bc07b89b907ba2d7402a8ccb19ee20b42d987ef075126e607b802f018a3cc475083e516ea2962123c81b08d210d406285c901fa26e41238a6587ba2d746528c9b0b6615ec4dec41f1609091e6938ca11bae00b412349b9805e11a421a80c508d615ecb0c47f98af611ac95442479f021e74a0541ad83421cfc9b48693024e034c123950f140206b40ef87f92b86407c03186ed04761a3ca5d8019184623ee1bb82c8835b034c2e481ad11f635146ce8ea1005a03dc01489bc91f723ec6df8dbb0b6615ec4dc48fb804e2804a64802f01ee23ec4dec0c507ba174247dc9851e6106b60698a01299217240d688fb1b4626162bd934a91f703140178471018a03f447cc3dd005217462bd92a888e33a243328dee835b03f4349824701a603142388a67059a34946e181ad14b111c60138a01005e11c4166847307ba03142bd8b0a88e7031476d8e050af60b849ab4471805e03f4189d331018a1744239908683431cfc9b485c908d223e406691db140253240d08435062632e472a8e1d1ca2108c2d98b05161a14a4b078b0086271724649881b08d210d473b85c90626) (ReplayFast.packedGroup 6 0x36c46908025272200b43c6438b805e0e2c014838d81fa42221c5c02f01fa339c012908886fb32dc7208d891c9234d4698802501f20f844dc42cf965e0b3c07e82e306fa0e34014944722f61e740068085071633a21c6c38b1e0d0df6171802f000a32746d98db5273636c2171c2e326790d4e67386b51bed0b3e65b8e411b1239dc9a48e44848f07b4123429b8f3a4952123c3771d2106860d08f0b07aa3c3a0d0c3e107b63c120c5c0b3093a4ca2032c37706e1001e0cc87710e321c9428685050a161c8439f8693096612dc0938133000e062c0d08247059e47fc2158431082e440c04a808f06fa0a6c34680c30e7e01946158dbf1e4e380c75286ed0c8a4884114819105b60d4a032c0c303e211cc07b8d9d00ca36e21bec68d01861cfc0518dff1e4636ec376864514e206449108ea105b608a41a9c2c9256225da167c0c31e5e36f479b8029005e03dc0f883e12111091e06186991b7e3cc401483dd083e15ec9f78ab91252077c85441a18d2636b47778ef318123bb401780f70dda068477891ff220602545388e910b66291433989da83430f8401480c5083e15ec0b787c50f8e20949ad879083171c8428585050a1a1c9438c8771033212cc25b81270266001c39f8693048e0b3c1a9838d018647fc1be802903424c8c1f086ed1bb6385c0c5866527ba07d477441a1818607bc07e81a125b2403c9f78da9006242220d0c0fd1b1e4b3c9f781a121110df60518dd31c2a1bb4332818b1dce07d49ee4353818607bc07e873f08b6105c04a8353185211cc2f8901917d2368c6f98ebd1d721bb49108665085610c4223844508920b6c1be8e8c8be31cfc6248f591c12371c7a892210dda10ac2188665088e111422482db1dbe0df6322876f02c20cf41be447387c211c6a23937a86a7030c39f80a306a61bb421584310d1a19140c88471203237bc6cf922105b60b7c164833d1d6111c60c88dc31c0a488416d82df05920cf479d445ba3fe116c7ac87f91d79116e22d8eb50ff23d2222dc02907c2116c3fc93ef1b41116e9f78dc486a73ad480c8f48859f1cfc1678353071b440c04a808f05350d4e34c80c303de11ac1a9841f071715ec55c437b94e206c42d786ec86a7375c2bd892527dd0b3e34c80c303de0b3c04a838b00520f741a9901906f50e2e75b90191e950b3e23582cf00520d4c1bd82cd148611b451e437ba7de368a1a9d3ef1b8d0b3e75b85f51bad091e390850b0a0a143439287190ee2066425984b7024e04cc003873f0d260b3c1bb824706a63c5460c837a86a71cfc1c5802901fa0f841c6835311a61bb422d8a71012a47fc9f78db288b7440c96c8d8e871b00f4376818b27ba07d41c68a71012a47fc6d98df90be23b2a1c6d10325b247fc6c792088717028c783837b8dda47fc881809514e1091e171824686ef077c96d8ec685c70f741f28f0a848f03f412382e286a7543c46a908885c7031407e8db1005e15ec4929088859f1a4c2e48371059e0b8c78a8e9b06ee3bfa171c3710e7e0b8c5ec8e971b363a5437691ff00520f849f7868d012a02dc71f8d43032211241a942e386e203f439f837b0b660e2c171841723fe1fe477d438b816600f405b8a450dda0b3477d8d55093a45cc22480950412063c1a9437b9e0e3be41bbc0d5059a12745218a4b0a52545a1b8c1eb03e63a6a167c0c501fa0b3c74d8f0b0af6249c01383dd25510b3e06280fd07ca0b3c01483710b660b8c236896125510dc69f78d9a85c716cc3f0802f11fa0b346d742cf81fa36c474a802f004e4222003c73f0d26400c00381ad1ca638ec72a8e511776393406a86ed093a440c04a8a711c3a01962d9822913b5001e39f869306ee0dec03280d5093a105c8818095011e42343468007053744bc538903f0dd9001e0038e5f203238a2003c3710052035434b869505360f8422d8bb31b0a2ed45d88e1f0dda46cc01780f90576082c8bd9011000e0e341c582e3059e4a5222dc3e1005240642d98d8d075200bc07c917886e3388c80c8e5685370a6c1b840658e7e4cdc6ca8e7f1cb237ac37680df08b6062c9ee81f500ca38d222dce7f1ce638942e4847286f711a406386991cee397c6cb8ded1cea107c01780f900524044003944705b60b8416f82cd0f4e38e47368e2924024a1a1bbc73f0d2636247248bb91c8238f401780f90dda0ddc7228fe7093a440c04a8a7108e6386a1bbce491c820f84014841f06ee0154614917b0fc220b472183871c360ea41e8818b0b621a1c96543779c7a39249028475263e0ddc0fa94c92696440c0d48d8e86ef390472485c91c3616cc1668a6286e3276490e89e084f7062c9ee4249ac6e45742949230835b38ec34c8e5483331dc438c87250a1a142c390873f0d2606640d6827b049211c425984b708b604d43f98b9301b618fc500868d2c1e18ac318866f0dda0acc1bb837b06e11fce6de8f251e6e3cbc7518cf5005e03dc11783e103da02f4b32445b82521fcc06d8a0108b51fce6de8f371e5e3a8c67a8e01005e03dc1f081ed017a109c35a44718e42143438c827b0e4a142c39f80d3140212dc2e484b3024e11c479b8ed31e5e3a8c2d989992a1e4cb461382270476092ca2b87cf08a620bc9bb8f3284f71cfc25b84b326d109260d681990ee21c64392850d0a161c8439f8693096612dc13d82491726036c31f8a010d1a)) (q (ReplayFast.packedGroup 6 0x6b40e481a100a20f841ea8cf71e6a0b3c2248d5e834310d488184170e7e1a4c123831b1b7e2e2c0458d9d09660684376431b81ee11c2123c029193e33dc01780f70fc245ec6148ccb070e0c6c67941c9a206105c7988cf11b7603dc12382cf0391091e07b802f1f3e1ad41168dff02523c8a0d6d103082e062c07e81ad185211c41f08323048d0df69709404864703f421a8693059e0c8c067863f0c6219bc224844d1f0e4d9c2b79231132e0a14aba4323a2061cfc6ba8405087619bc1918d4b14e2403ca648396864708ac80c89d913c23594294835d10fe275a123c0fd0e7e32940b68b550f8e203c191832105b60b8416f84b319ba3414376900f031e335416482cd066a33fa0d6d103035a091c1be8dd70bde17cc0e48add15ce0264202856f0d0e10ec6ea86310cde1d8c146924e86fb03f421a82cf039235c4224844d1efa3e0c264856f158d072621a85ef0be62b9ca64900f080a10ec33789db249e08ac0e491731a8d091e21a91031a1e0f6c2f98d0915ba15bc2228d0c835b028c88181ad01fa1cfc123837d0716089c1158d9f14e2012a1c5c4171f3e23844938939081214a4490437d81fa4e1a123d387194106b640d81ad0b71021e21a9103082e1a4c082873f010e39445dd8cb91caa12cc376808b1c3a06865388cbd0cde017431f408b87c216cc9d09284810f10d488184170d26041439f81a1011639c41f084051b2e331c21d866f010e20344489405089234fa043c05122060c8c19082e105be38e4043900f0ec638a48e6822b0bda276429489e08117091c5c18c9909661bb41be88270f3a022c942822714e236121becd9707520e842d98387071236146c9831ba01e503214dd44705360d4a123c029005e03e4614917b288e1e341c3800d0f3a209404283a9198e33042d9940d201e32ca0d0c4171b2239d40d085ef0be6101421d866f13b6451457381ada01e53220d0c0f9005e32fc0128f9f044e451496781a12021002e3908725033212dc002818b0d26001c082800b0359062e0f881e903de0ddc752400b8ee21c64392850d0a0a142c39086930316014400583dd07c20f54123936f00ba033c18d8cf7059e357a18dc31b059e35d413d8d4b20121f1444889788637344c64a816d04f61f0c3e38cd521be203c9038323195e0b340948cfe84f74f7401081872819091e68a850b0966109c5608ab90a5243f455b400b80a2002c6508dd70d320f6c6e98dd1089243fc693400b80a21a4c123936f00ba033c0058cf1059e3572005c0a300a21cfc00582cf1ae20f6c6b584451ade4d9c80487c7101e0c8417084b31a9e1bb40c7856f26ca265a005c0511a1e32442f9816d0f861f1486f942b1fd6026c04f82db05c2002c12f829519b2067c9438cce848f09ec12380a300a21cfc2358f7f07b617cc7bd84b30dda0b3c6b6831b00ba0df416d82e105be3b9c7b2818f050a075218dc247059e35b401d806306360df6190880f0f8e402218dcf7f05b60b8416f8ee71eca07d40c782850b923ad4164924f06ae1fba167c06720120c6c3e2829525e1091e68786991a15062e349818b00524d1c123936f019e583c1be82cf2782348a167c2cf122e24e4295892086fb327c64580fd005a4222123c24706fa36fc34c8dbc86fb0b3c2138916859f03f41a9424799461a64652418b8e7e1a4c12382cf1b76375c07e86991ba64dbc0678d27005a062a167c02527dd09ee79786991e61091e051869319e2328468780f9005e1a6468584b326de1bb402e908904f6206a0d6c693000e12dc002810503321c943909003048e06b473b8e7107c2112466393c11a7d06b63908725000e12dc0028693020a066480182470e321cfc16781ad1706365c34c8d9526de01740678d1d00ce12cc376842727121e7441383a90b6216cc65e8d84835b400c349837d01f206b4729936f019e4f04699437d805e0d4e01487910f3a109c9c4800d22f50b3e12380290d262cec65c8cc719321a6401780f919861e44843936f09661e9c408805d019e1bb46469207195204a465d901106460b841668cb51966063c9ee42478d2632fc6c88e751ca203e434c8e7326de033c69c806701361e9c3d2880f1122020c113914506424b3c0d0c2e11c65062e03380250f2226143ce82950105041605980c3018e02e405f8c8d197e3264661936f082e11342248cc526423302002c4b7000e066438c87250a1a141428587210d2612cc0c59103059e091c21a9103082e1dc439f806506fa00140d093b3080a1bb421d866f14e20d4c1f08ced1b6a3a6c08281291dfe08bc7f4410599da04d46fd810506b90d4e6738db11e163a542f989db045e3be4094835d1bee0416194806901be2e449168104800b1cfc1be80fd06a600a4a23879d071a00bc002808519390d4e0518ce71b621bb401783531f3e04a41138ef914e208bc74a437d996e39046c48e49177200bc07c83e10fc21bb47cf8e1b044e29c2167c4350e7e02cc01e8c8f0c7e1bb48b98443089e1134224866f0ede542c5388209031e2e2417f81dc831712dc00381990e4a143428587210d26062c167824799c238ec7778dad1de6009401780f707c24e44123878c859f1a4c285850d0332001c0c584b70ee21c943908065059e4dbcb0780cf06fa0e2c0d0844508b60f8467693c11ab1116e784856f260d0e2e07e838b193a) (q (ReplayFast.packedGroup 6 0x22a48b440758392048418d80050e061cac39f84b70966216c95c836d0eca0554094874f0d2619c4286855900ea0da431e847109fe258441443698dda0cfcaeb40758ab207240aa84b3000a12c403a431b8392001434985f10e4e0c6c3b285ef12fa18ac31e967312ea0da4642825692fb00140e485f10d260c6c2f781550a1a12cc25b850b0e061cfc376833f14b204a43a7825329863e5482482050e16018c152835f1a2225f252cc201197917be3b281c902aa12cc381873f0b5224ac334833f287e17ba2f8c4b3096e1c0c39f92d90e5604a452c87690be24c4412d45f196ce17c41934a5996ce18cc5ad8cbd0dd929568b88644949f02dc05e8c96926722449c448d9884e33ba46ad0db1266292a414d64d249d17be2ac811e81bb275c29389d8803f007caeb95df17c101f608c82c7004501d6381873f0dda0cfc381872b22521d9403a807d003e047c230801d281a577c41480dd05e646ba1c6c05d064d0db6002831b8e0654fa0e4c55103910c4e202945084931a4c12442ff949e3c7a142c4b7086907262b288d5000a14341428093012a023c202868d0d2607242228431026612cc07882ff0e06598c4ba8a0106260aca17fd07f08621a4c9748703211a1cfc17f8c11189e39ac3768997032223643b042ff8e061a4c1b6904f24be17bc3b0949b22fa306c02c8615227507262b288d5050a024c002817f012a41fc0e4838d209e0d7460889971eb615ec73041c991aa15948378703050a024c002953f0a1a0254202868d20fe1cfc258846100762dac25b84b306361bb40e4904f05fe2582142c8d50aca001483f873f0e0654fc25b84b3086a125444286ed090a05fc142813494a319bc12c4a4f9d9e173c78841058c52561a003c105000d003e05c800e93eb00a40138eb49377079476f49b993b20d5452149a5883e3c3246ac55911a9268e3a7838a91ab268c46a89a4936b26a44a5852712b926ce29389f8935325144b4852b12a92696002874f0a160e2a4c6c2ff05920644145485b90b624aa4c1c0d316d5216e96c85c903fe4622299c0c527f6107c42d853292fb26a44c1898d28fe25f24d1c4b32b2e235438180052a7e0d7c4d1874b2202467c1ac86471241268e28588d5071526169df8d5a92ff57f478f497987ee1272490c981133225dc534898a87170e2c19189a90a52268a2dcc693246216e4b1b4917819a2daa142c33506b9037606e82851fc61caa46ac0052b9d206e3038062831703e40c5406f80de025a3b1c40b00fd0a1659c828501b910ce315863b08651d8682090950d291b569648d168d330854460418b85c2003a032c06503163a440f68ef28d2f081467544b1a5ea2f9224ac405092911ce4cd85eb1331096e315863d04b50ea6807831084f718ac31e8258831f18bc8d6408b8c52551a002c7250a0a248400285910e4209eca6492cf08e605fc06880d900ba42b48e489170e7e12cc25b81211c62063c25883a9011512c68f694bb03a90ea600285910e4209eca64873f096638c40c78921096e0484239817f01a2032c06c80b3215a472448b876105920b6c4bf427b800a1644239817f01a2032c06c80b300ae017485691c90e3214344908721122e1d8439f8693096210d4346819904f61d8c0d984b30242596437686d523da52ec81786970752235234bc4350d321a5c597846d24611a5e51e86970ff30d544e946998d3225e236ac1b3086a022c4bf82db03b2459c40d869985b61fe436a824f05ba1a6476f408b9822022a4bfc435103625e64bc8699258635947048b311e4d25e667192331aa92586347828a896300142c8847302fe032c06c805d0e32143449087210e7e0e742588fdb01461bb48c4868d08c22f8420285c5072524ce86d834f13c1248600285910e42245c239873f096612dc09692d926721c640bf90ad0dda017465e8252922f04bc00248e191c22ae455b852915812386470852d11fb149c56c48fb94aa293c2948a5091c34c1457144738aca11ca46ac08b11c2235451748e1a2ba2cbc54548d586aa27323fccef7221e493a127cdb91e420b94768423d849e08f2239c00502f21a4c39085050a1a1c649b392b11f2e05143fc84b308e5206e86d8696901b14a452048098c5e53823fcc73f13e60664b17936e8fe7192c3248aea811733ec7ac8eab1e923bec05f808a8ec31d8428280f08ec300140a181410e324d9a34ac02320ba0e6a002c0050d2a1d843b1897e8fdf192c95686868d2b1c6434a93668d2f2b042368ae28d2b141493c80048d0f1bc4a67467381fa4ea22fad32b03fa09048c486ec8117109c04545f189664e62032c18b00c90a6e213829a803f007c08f45ef92f60a544bb45b98a4e24ca239d4c91fda0bfe0c782ff059111c605182531682303460c8a0f17b111ae0c9905488b71014230427b9f8a172413d8be087530ea47958dcb05c23b8a1d4c3a91b7a0b746d443a985be0b94769439785be48821c5c9a5071626ca1c6c56526650e2e29589ba8647149c29689b4863718c4aff42cf80d625c2123c0c5005e03dc9fd93ea839326644bb8981133e520c4bd41ada59e4b6480741a1831e008a0ccc68d08c6117c20683d0820b030c904408780b254ea003c0072411002e01d845e800f031c97b40058d261c8428585050a1a1c9438c87710332001c25b8005020a062c0058435010e) (ReplayFast.packedGroup 6 0x2a7c2ffc527153517c6b2b84ac84ff0454a128bcf2b56040c2f8411584fe550c4cb827f234a17fc08a877f242e32d208ac27f0bfe1dfc3cd840f196e1d042968cb5163611142258fcd0cde548c3228115042a1d8265bc5ff0efe1e6c13f855b133d2f560d38b62865f205c3c4832e8bff17fc13f8bd5242a265a5eac5ff17aa265a5f1c6dd0e51299693b87288bff09fc8d28a648adb15b42ff4a6594ca2f8c90b861f9972187a5f1c27f0ab6330465b848317c532de65b85790af63d52660ca65242d32fe0939512997707b48884bd58ab609fa5e7c4a714b2147a532ca6524262f8a1d4d4e90e120ea2532c27f0ab6299258dcf8f1d0a15dc7404a65a15609fa2ffc5ff17aa3a0a46ac74120f51e6e46a8b1a8adb15ac2b7856d1cf517fe2bc857b1f190b3e05b82ce88370354432427f88361e6c2ff8bcf260e1dfc13f8cbb29de26b45324cbb85663c041248ae094cb159c7b045ff8f36106c5e7877f14ca26e4983827f882e1d0c1139069012a19bc09a85ff021e26b413f8e871f26346c5278c9f81fe4c548e54bcf8f36327c9834a6595c61e6e20d879b14ca32d23cdc41b0f3614a45e788d51636328c2ff8135012a3286520835513ad2f3e20d8a658efe2994651479b8f36106c6518cbb0efe328458d85670bfe53bc09a809504922f3a65dcca3193f299420d4bcf8566392c2bc8f1a96373a1c2bc8f9294cb19843a184832b7e50dcab583ab179d1e6e8328a651635106e3cd841b193d32e62b5856f1cb532de72d85771cb1187e72e85791eb9106e3cd841b0c3d299629b8a64945b16843248f9a91ab15ac2b78e848c3f328c56c8af9159a411c37c84a111aa292c57c8cb50efe4a2c57585a1057e2c5c3798a1f191a187c8318af091ab2b6456684a115f21be48238ca3213628b465084a10df24a2c57588d51496544415f8a1f137e23144644a2da102231446188d51496215c3378095057e04d44df810315d614641da8a2c88371e6c64f852915b614a46518ac50a761be465b8cb50efe4a2c56986510dde106c363946b142a19e453b911715a932de1a88a40996b3d7c2bc8e608f3732cc521930715420afc57186f1158e2b9437c8ad10942265c58b861f142e306c3cd877f2a224a2c4ec919b15b91e6e5638ad109421e6c5728c4d11ea323456f4cb395c62a841a88a429963198c82b4be3933e14b44c847e181461f846148be2887310e43528644969f028c213841f169d32be051839d012a2212656c8c519531ffcb0e4ca59bb237842e78daa99474c349874ca195ae14a457a42a181fa56341504c9f955214a454f4c9d8d06119a64dc0a307c20f546354c99922e45cc3614c9582662212649d0a72841002e01a800a99230dbc159445b8d06116a447c3ff111d0aae15482ab00c5323e15690c482cf059c19c8160991b1cdc37b91772139322e8958721190b1984a954c7f9f5a2322534c65514d1309e6168fa8980b245c258496b980a25aa611d0790e95306e9a08ae494af501491d9318922f00d448b476b8e1a1daa139c27304fa1912505c3d722a1143e505850f14ad30560678978981b0e241ea83c098130804126918897f307b40f98ec7201e3a425f2c7c30f8a1ebc448923f01c92f664488b909783037c98546e58dd21b925dac0b702dd2cfe0608b3e9763031460a4b9f8cea335a5c9c0c121a12e263bd8fd691bf197c46f491581ee24523f6c64f0fd9160e0f0923c896312c42c1437183de0dc25bac1e128a92db634195a896bb07fc0d54b418b1a2e4a598c60f03512cbe33b91b085ab196c16a4b2b81f656e235ac0bd0d691f560f587d491d300ec47446d78e821b5a593ccb1045637d2591d3531e052c662b793ca961b1c549b94b0b8ade4c9222ec78708b9249e1008192924b249449392a8853b02e404f90f505390dde7818db705be3bd2032c37700c90cee3a1833a960319bc404843a927b01ac49e4a9783de19ca545cd41277e3322533c57b1fc929968328b2688d7190c2354a598ace27f620793c693df1a44aa6945093db346c6bf92331f2125f61f285f692c327bc4f689fc810f021c8c4492b9632483c5918b2a8c031e1c3008fda924316b42d5863b0c665782454c6290c620a22186d2cf23120c3242dc85b018a030c789485b9c8e031c73e42a5854a0a8c03148298a2615b456847659f7656ac6c745ff821e045c2b345f192ee26644c58c3b1301037606e89d28bdf41149e345cb95a617ac56a45bf957617ac55e4471a3b2465ca4b41a9835249620d0c03b27020f2c0d04379a4f61a7a1b6c6490c9e276a03ac43500e90da6078837901e50c6e50a852b143d0a0e05d80c71ab507261418076820b02fc0608f16803f007c002901c803f0724093873f000a0724381801f096e12cc44281050dda1da419f835f02aa101421d86470cde199c490401f8392049c38181c9000a1cfc259801f28361bb434685590ed20cfc95b40759a221e044e9401f8966142c39f800503921c0c2388693063601d41b6801f02aa1d94338855906d259cc4bc84b088e304a43a7401f80ea1cfc38184b3125607241b6833f0b5217fc3b281550a1a142c34984711f2a007a238c1c90e7e1c0c259892b00ea12dc18d84710b7e001488081290a1615643c089d913ca278200fc559003d11c630791890b9501d600287030e560c6c34980750566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141439285ab0b5a577c2d487f70252412c4f38037005644bc4d489b5171614b43f049e7825218f481f9141071517c6051839d192a20c45dc85f113cd0c3e41889e71772028c1ce86330c560c3c35f8c950be330545c1964e861f028c1ce8c9525fa20c4315874b13ce0fdc5dc85ab0db618cc31e85a90be204cc3098c9904ae361c6b7967b061d361e5dc8d6f1352593a4f3cbb901460e7431985a90c5616ac21989e70d8204cc5a78abf15724cdc2df93029adf04a482549e781460e742198bb90b5620c431985a90c561c843619647040204cc5a789e717a615ec63b49e78c7a18ac12b967b13cd2ee6285883097033eec90b4b3b84b6028c2d48d6e87770eec5dc80bf1675000e01680a300521e1486f800317013616b3380f29aeb243447b8351127535be5d98bbf1676283c5e84b87806200bc5c34bb78d22409a5c1c05b00ae127222ac455015635ba592c3e728b1160e5db8b83007a028c01493090f1e1f8c592858297172e2c5dd80f917052e2e07b80fd171535c610d82b089c7138c0794d6f88ae1a52682cd051dad35b60458253031e40ac0d74d6b8d06191422086c29acb1d0c68d86b10c89086600e80170432562a6afd07f1abd358e7af85771eb533a66748f749abf44048c14d5d8a0a007a08cc6d50232008a6acc4a526e64fcc27548a783ce229a16fcbc11c15093e16f824f1b820b8476c4d559aaa3c5a137c67d04dd35567888d5b1e1a47846fe4d518c6244226a7c68328a61b0a4ddc1f3137513b62768d4b8f0e12e26a3c1f303da3a7a16fc24f05be0b746d34d458e0e14143974d3b831a5412649c5792b3510e633087430816088c21c447b89ee432423d418b9e42062c77b4251a42234ec649407d80fa456a11fc23f04a21912595c02f1655206e38a8d448c0b52a4302881a9a8b03b48fc90288317358c6e0818b1db121e643c89e29a8707e48094d3f8afa43c269dc5730ae2396269cc37321b1295694982010cce295269ac3eb2875237e05487628cff1de433f88de995b1bcc6564c939eae15f472e4c8d86ca324cacf4b13991a2be2451d63715ad189632e86248c1b44c403143b38c1a0ecc96c451989421462402c805142121e64e6836713890ad615a86bc900b2b0c1b38a7285d706e41b386790b460af437c8173114621e440284c905d52a3638089fe94472c4c51190591519323650f8367150105ce33e8367057a46d40b946578cae274a08ec11d20864afa47ad05d254d08ce3278295041a08ca3acc5a31919187e10883650eb1181e10d861e878f1a241e3860529d9072e382860703951c4e38988f49a67438c27e48f5a5f223d2698c36314ed349e3338d269a5f1a24a544d2d8dbe1cb2693c3b52935349629a835f023a4b149604d239ebe372425f8f60947323d451c4d2182ba55ca660c3af1981347e37891229a3b1bc43778a6288e354042384d1b843a559a68cc685054e524263fd23115c122861b28c7f1141345e37892ba9a2b059480681609a270884163819286971bac1a5418b8172062a0e5c1cb2701343e5508ae506ca285a0e1c1c3050d33ce6798ef69a1b415434a4d0ba91e564a5fcc3611e8d0dc61b88bf91d4a07a47794d09816a4f9a682c1e503de3b3a5fcc1f117f10d2e8cb834a99ff4acc2914cfb83fe0c2a0d4c78703524b4a67bcfff071a127267ac977133e0d544c04cf3a21e3aa491b8cf899e301a40358c9699db18bc31b86c08ec7087c3b14ceb89061a0c9d792ee99d315dc7b84ce787ea2ce2671c30b0e122ce439747498e921ac43bf4ce1802e006404a82251c7d337606d86b9095918e631886390d81336e35d877e99b302d449ec93d256a481a34cc741081e1a646584cd785be31d20d1c1a3032533564c0899f06a2262a64ed05d212d0e4e1c98c9c99a30fe48ff442d885a5762667c6510dde489a001d42b226a1e143d3800324050e561ca92ee96df50945b74ccb805242224f2c489091e018a4d9d2cf22e251ca187c9e513660c3a663c6dd09713316337818f20ce10ec10c8215212932763c38c9c998756749e347178e2e1bb2660c6312935249e493843c997317ac5474971816e25c263dc3f107d60e6a30fc1cf051509fe318828a822b20c408a827f0c3e31eca1287531f7656ac323865f158e2b445728add13b22ae457086f90e7212842d083ff0cea3e6c40a820d1186285c8b28a791bca290a63dd4252b561d4c53586470cd631ea28cc6751f9e146263dcac715a22a845728add13b22ae457083ff0b42083c7cd461fa34a09fc30f8114945b168439d82bf29623ea230fd4250ea656ac31784a70a46040c5508add148630ec4ec44618a76596a13fc11504fe187c3a986310cbe18bc3148fbb284a043c1a4813522da1d943c392e908c126ae08e908a8c3f04545168567135656ac7dd8cb52b56187ca12856d18f632e42bc8cc5045a08bc723904d1c4d32e665c8d1898f71d4c32f8fbb0c5e18a43b28c7b23fd32e6116822f1e3241347604a2da34a09fe08a827f2a8628b265bc73b217d28b65168a9f1f7617fa516cfbb196e1d4c32f95ab1f7650945164cb593ae149c4e94a2d996a32e406e820f25fe33045208a2d1491330629389b115ad32e655d89d3147a26c455f4a2d87fe28b213fc1150ea619ac13f8bce996f2b6c2938ac2996b2b142938ab4979f265429389908ec3) (ReplayFast.packedGroup 6 0x4ae4a129216917b19645a788bd04612eb601b9148974f1c1c3104b9d876a46122fec5fd218e4b3ca084a8d82ca0584076837e8d672ad43598a732ba22afc33a919f13a62a3455d8bfb284a2a6c1a6955c951b574455f8a3d233e274c37c8737173a2ae429d9081118a587c5468a9b09422e3c55b4b9d947a467c4e98b350ef6142c1ac8a9b06c60b4a359cab5173a1accae88abe8d672a6c384919f13a628f41a782bf174e2ae43bd850b125e57943948abb062e1aca5d3ca3d057e467c4e9834f041e19d437c853b2102228446388c32c3e284440b8abb0666509c0818abd0b46560c1fe93c70a2a2ada5ced52913212e3ead68631206d2e2e43790a0936726cc96781fd2a592e1e1b386fb2a612d5e1b590d696ab1c1c252863c89c70c242714b4f8cb21d1a5a3c17b22310f4692593cf07a12d06aed90b8877b02ec1de46578cb2195a35ec6630d792cfe05e90dc9677043ca754b2d9a622a7a584cd191062110c85e4b0789fe477a582c365142928e62a9840d14712c0e326865b13bd2bfe81a929714391ace2f48c428433346c359400380060862355c0030d552bee0018d64952f000c6b54a558006295211fc003047d10e6001843891eb000c47a4a538006338234cc0030d3128b600193a4885b000c2164a0f800657b238bc0030e2d106e001841a91ab000c46a49e9800632c24f3c003258d09ce00182728677000c19d41c98006072211ec00304792706001912c90cb000c43244dd800613724dfc00318cd08de0018236936b000c5e1404b8006012a4d4c003272525d6001962692d7000ca1e494580063efa490c0032c651886001862091ff000c63848fb8006562a474c0032071234e00190749173000ca1f48ab80064092442c003299921a60018ff49063000ca434803800651723fbc003286d1f860018c5280e7000c03944538006114a399c00326e11bf600193988d67000c35944df8006137a376c00323b11ba600192a68dcf000c92646e5800649ca36dc0031c411b2600191f280ef000c03b46c1800622aa35ec0031ff5191600186448c7b000c37641738df605ca31dc389078118ce50a836714ed18ae434941482334b2408c461f8cba1b0230ec6f10dde2912303c6f10dde294a2f8d2ab15290fee1fd8ea88bb3000c5d645198a7a14622d7c67d0c3d16b633e8c8c8b57342c22f45a999fe22d22cfcceb0d89160e3798a2c872744e41c9453381ee200a18ec0b5063912a625491a6807b03e401e44ff8cc61b92258c68b0c0d0bbe17793ba892700b476a44378af614ca219c54913810fee0138cba87771bcc81d431f890a10da187c7430c390a6e1f785d884f70f4c1d0425b83de167a0d0c0c3152d028e36f81a080cb1964364403d83ca0c7a015c0db07ee519a001c0a3073a18ec373862b000600f441880650b2200ac3a9825b08762f5ca0c827880cb20c401e800301460e7431d862b0e9601942c7825b087604848258279935226d4879852d1285096e096800280cb20c413d803d9062000c01e858f0c7a04840969283228240fa01ec03d1906028c1ce8433005618ac3a988e0807b000c41885850a0e2482015c12f0007019412d883104f21c840018039053600ec01b8b8b265600ac64d829b17162eec2c18bb2805700ec64d80a3005200ac01b803d2111000e418827900ca028c1ce800316822cb481f400380ca4cac001862b0ea620c413c872104b6028c885830f26722cec90b8c21189230fc6a38b4701fa2cfa187c83111a612c214dc29b03e6079c5f8429b98560794601427980ca1b6c12d872b11fe1ccc13c427b806a12c213cc0650db6096c395883107f625d4001862b0e9a323c885827a84b7019441886db0e4a1c9c101931104b60fdc06d84ff11a24fcc051839d0b5216acb26896a84b720c43928727177209e441887270e4a4c4400180650db6143412d427997a618cc31586bd190e31dc2bd92e284b7260c12d80a30b52313c6438b57141e2faa032c2790b5216bc1dd80a3073a09e4418829b061e1c840328417165a124c5c5803d014616ac2d685051852577c63593090fc10eee65781b0861f000c14d827901460e74219888501aa20c41fb862b0ea61b6c31e86e90e564bf412a812716720d24596921709262efc6108ba717ea00f43328b8e853720c4393827901460e7421983f709fe4c7439280290b5616b45968493007a2e1c28295df19362f4c1dd908884f7485c6274279800616a42d7827b1062000c31587530a1618f412a829b194609e213dc1b1225e09ec046903e853718f431582550c7618f42d4904b19062ff4081890d125a23dc61d88e284f316a45218ae315ba2c0c4ec400381460e7464a85ab0b5a20c428295df053618ec0018b41177235bc13c919f2ba21dc467e82b284f320c414d8003177216ac2d685052bbe04cc392872116822d3c47d8ca32ca60d342d485ab128a2c145838afb16122bfcb27911d0dfa1cd42508279117227a44df8c2b05962fa2001c29b1062594c2d585ad0a0a577c36d862b0e962ee418783f711fe036c4688c9b0e56280401b812922d2441401e904b05b623a40018bd3077703dc5ce430f853620c436d850d18090a6e051839d192a0c3c41885050b5616b4aef872119361c940518133077617c46158bd116aa306407e81ef053517c65dc830f0be21de409983bb1062)) (q (ReplayFast.packedGroup 6 0x36dc27181050a5f05ec0784105801a36dc271812109e612ec6fe81051e3a144c2ca85690a5e13dc1e983e707be0f6486a8f1f1e1a3c4410084b509ca0e446af817b001a36dc090854701de04b409786ed04a62724780452f801a36dc60e81210a8e37f478e85130ad2213442788590a5e14c43a2854101de401c096812f19de3c042138f0d10060b0c66a45418fb61eec25d8513001a36dc2b4814101da04242a08d311e0504160068db709c604846fe85691236162425d8f1707c604b427b8cef109e108c082941289c713cc2b48e4b0b321674445884717ea392c2b4800d1b6e13cc2cc888b02de1f1c4078d8505b616740789363178a05646fe8f031ab6138c4738cef04d6035476782f91dea51f478f8c0387f22ce22c7c0bd016e33bc6c78d5a801b00342b4858f0242300c78d8f1707c637f40968cef020a01a42118bf70109300e0908dfd01be163c78b85851e3a144c6018c05825a33ba300c1311e0106a630081a897d3048c677458f97d211242c48f1d0b1e3c6c25f80fb1ab604846fe85132b452fa609085891e3a15a42c78f1b1e220f6425f88531bf926960908dfc801b392c00689a50b022fa478d49a5934a1672006ce4b01ee00bc2b48f1d0b32166c0068c051ab6033c25b8f0d0052049c094917319de077c05e8c6d084e4aa43e283e107aa224478f8f1123964e5c3c0419f833e3c7a602c0f70d6a2ea63e190df024e4ed467749a59c9603dc78b859b14ce1f1444889a51bfa2ea46ad940b167d2ea659380f714ce1f2442280c50ad211dc2118b3e934b392c07b8f1714ce1f24422859b018a15a45d48d5b164e11dc25b89a49753031407b88e5a7ee299a006ce4b1bfa160478e85690a2600345d4893d1e2211246ad400d81be03dc05b8d5b08923c442648c31001a2392601c10500d22ff6211922f01092fc628980692c492fa62bc8bf119de049c6fe84451e220f64260885289c703fc2bc80bd02de1f145f48f0d0f861ebc03484e31b6e037c9b087ce89c7361442384e317eb12ec86e44e381fe05bc3e190df183a2f140788f0302b2356c9be8ecf09c60c0c4014be987be4e42512c1271e3615e407f8cef017a05bc3e190df144a2fa25f8c0ff0af202f40b787c321be11345f84a25944a2fc69da8d5a944b1f1c871814b1b6e28945f5c4491e212fa678d80ff0af202f40b787c511223c5c1f1940b21ba356c0a9814b266923fe47f80bd167d23fe0878c1d17d236dc5bb924902963c0c78e8d5b0ade05c43e190df11fe3b3c135809e91ff49ac17c916f11fd2fa607b8127096e33bc78693a7084e22449c8940507c2356c41c8f1e97a73c6c2bc814b1ab602dc86e4b75818a02dc78b91731ab52cfe0938cee964f0f5c54bc4571e21222e06280b71e2e11346ad484787b21f3e2228f108c1703142268f1689a7307407f80fd01ee3c6c77a8db7095b03bc07882fd05e2134c31e440d983a035421783f1108e5584256840d26fe04cc72744ad983a035421783f1108e198c88a823f047a3a74305842f07e20edc00d8f01183a035442395612882574c77a82cd025a392c2568a428c17307406a842f07e2211c4f48215047a3a744189561044e16c4aa4860b24723b3c5ba87cf21be4c7c6ad812d024e392c6fe80b7240d211e432865d28c91f6614192068dcf081c7f846b58ade2ed20cfc417040a081c77a82011d3a07ec767819f1e1a107c2138f1719de1b9c35a8feb0a131f140b8419f840a105c28484b71e3615e410282071dea03f41008e9d004e07ec767803103be1ad467780bd108e067c9408f108d6b363c09982271e020b348fb450983f608147678031040e3bd41008e9d03be183c3ec885501fa009c3c38f11096e067478d804d018a15e427b8f17097a1ad20cfc20504023a740fd8ecf0306077c02e816b033e089c6c7850919dd1b9e2b786b5889a3c720cec4b71e3615e44234071840a080474e82071dea03f408180b7082e07ec767818303be01c411384ad262e05bc67787c502663fac0ce8f00895b081460e805d00b215a42bc856f095a3c6c78e8663000612dc54b8445042a3432038c417040a02dc0388cef084e3c3425b8f1b175e1f0c86f8caa80e308141038ef5183a080474e805d26be025c09980711e021d3c37382cd178633d2284c88b0456339c1fa8081006a1a5c03185090f02392c7678ef5025200c407e8dfd017a077c0408025096e3c6c2bc88471e221124b1a83e308461ad2445cce7010200947158e8f017a222c01887811d3a04a45938b3f1a9a00d42848ea701fa12dc761857921ca0f8c1ec8ebf08923aea59fc88b1d3a02f46738e8f04ce316c86f87c3175e12dc761488b840a423c96980371d76369425b8ec307b213042bc8b3e8c1b449c306427d84fa23a2354c1e503ce3ce213ec63706ae2f4c964918d20d209f41ab8217111607f406d86a9056d2f4e10b8357012a53fc9114bd1841a0a545974bc38a1653e45208bc3149605ec2a98597090214ac51e4bc38ef62efe285817b0aa61662340c3850d020a2a37fc48b0d8906e637f81b8977705ecac04bb9822e17ba557c42329b1297e42f87db21c627e63e184f7009a05ba33dc32b1f55124e06f82e501c509b60128492837319ec0dc826c93a3354c1708d288a4b1a34292960721f927264fc89c906aa0d444e849f9955e27e41a78a5e9767) (q (ReplayFast.packedGroup 6 0x109c0ce8f0c824736dc0918139027604f46778d5b06ee3c74264887282ab053c0a580e9001a044447093b90e9503a6788801103be105c07481051c9603f40aa8dfd0296053c6ad8f1d016e15bc9df840d19de117c2178f0c82ab0414725801101fa105c0ef82ff09c615e40aa44e3820a392ca6c816f19de1f24422840d1e1a0f0c9c58f16881b00cc01483d525510bfe08181051c96003406280bd11163c5c6778f1d085615bc289852115a103a620b8f11002236dc07c80e91c9605446fe80df05fe207c78e42ff8022105c6db80f91c9605446fe82ff1ab60574781860b072d0bfe6db80b7243636dc0ef84c102ab3c6c614849282a3392c6db8011062e077c0a88f1d02a605546ad8377016e19ca0a8ce4b002203e42b784c905fe356c0a88f030b16245217fc0b70d6a2f9459f40e9802236dc07c8f11062e0bfc6ad840d1bfa04ec09e83771e3a132407487b50f524ed45f4440d85fe356c6db84171e22004406f806b070e05247818cd70f6222443de94050cf6180467743879ab601ac0088db701f2150217fc0111b6e03e47888317028e051409c8f1d06ee37f426480df01d21ec43de8c05002b37f403484e28023077c02e80611dea3f8c0ff8207002a392c0088387081a151c2b182ff1e2e031474e80271d9e00c40069313255203fc78d84b712fe52b42e485e31651158e78b80c5040e0e1c0ff8e9d004e01740308fe31d9e00c40ef800d26264aa407f8f1b096e3c344bf85c91379151e77a80151c96103478b80c5040e00441c381ff1d3a009c02e80611fc63b3c01881df0ba2017402c806101ee03fc6db8f1b22664b5a206cef503fe081c00883c312fe3c341c380151c963c7c02e80611fc63b3c006840d093a105c2a38f11071246049bb45479dea081c00883c303fe018402e800d002a392c206849d0862171c4bf84451e3a15bc2e98b1d0a26150e0938dfc881b07fc103897f070e017478f81df0d2644ac34192ed00de163c6c78dfd1ab6481c3d388330bf50f0e00692e90d0610321c3cf1f001a0f941f083db1e2e3c3478892e90722167a008cef5002a392c0ff8e9d004e01740308fe31d9e00c41038f1f19de00441c383c31e3a05746ad854307ca0f6c3e78f168a8702f40ef8ecc87873bd400a8e4b19de02f40ff8e9d004e01740308fe31d9e00c41038f1f03be151c78d83c307c2124e25b8f0c8787077c77a820700ba01847f18ecf006207fc74e8027002a392c67780bd002242241c3ce4b00a203dc07f8db71e362ddc17a84b71bfa03cc96b8f0d09763c4417f85430f420f0a008c0151c9633bc05e81ff1d3a009c02e80611fc63b3c0c18031040e3c7c0ef8f03070e356c2498db702b2052c78e8dfd00d2151c78d8563096e3c342a187990f760044271456387ca0f6c5f58f168a8f03fc1f385732551124e0ef805d00c23f8c10381ff1d3a3b3c0c18027002a392c6778f03070e356c05e8f1f01ee0b942a38f1b26b21ed40748493097e37f40a98f1c8a8f03dc7818cef017a081c78f805d00c23f8c76781ff03be3a740138031096e3c341f090870f1a1ed47f5849328ae37f409487808a8733bc03480bd27110e1e05e8ecf00623c7c033826b26fa1e9c3ef9271037a0b6c17282ff1b6e4b5c78d80ff2afd005602e80611fc63b3c0ff80150272048c09d81251ab633bc3c08b22802b04bc7808dfd0a5e07fc74e802700ba01847f18ecf030600c402c812d19de2d9c3c080690e9e485c1948c4b002a1f041c3879f0daa289c0a28d5a8a8330c478e452f820a36dc06f89a489c737f4a018f1c860b331490b4105801a04846fe81052046356c0978f01060a3c0c19584e306060b0c767828704d62832271c105060a3c0c0908dfd001a408c6ad80ef01e6050c2b184e31e390c160a0830101dd04160828ef5183a14bc0a080ef200e04b4025830519de3c6c7678d05020200c40128141001a59e494180b301963c5c6ad90f9281514be78181211bfa00dc006812d025e3c041a2874f065632cc90b8aa9198a12b62968fcc820b30740908dfd001a236c781810501de12b409782f11e363c041a2832b0a5e176478e452f8ad6263a082c8db1e0604846fe813f0286356c78e810501da158c271c12d025e54dc6778f010a2602d419581090f821ea49a7825f047f18cc56d4105827e356c46d8f03024203cc9358ecf04d604b40978cef1e02417c16c822717661e02006c00d1b6e04142718f1b01fe392c297800d1b6e04142718f1b01fe392c0808ef5183a08fc0a185d8847f138c0828f1b047e37f478e851301fe392c0bd823f0a8e2652271c501020a138c72580fd1dea00346db8c1d01e614c617882fd009508fe11f81211c9508fe11f84bb001a36dc082805109a614045e9423f801a36dc08293b726c603c472585990b3603f447f8ef4820b00346db8569020a3c6c2988e4b047e37f42a08d5b17522ed22a0c501273d08fe2988e4b001a36dc0828f1b0ad2040c2a085811e3a144c3768d5b108e055c78194d7015e08fc0b787c30f761f6c0848b050a8508fe72580bd19de00346db81571e06040c60e94d70902110c227858f216a08fc780832b153d211e0828f1b001a36dc28080f08ddb02dc9fc45418a62392c78b8a670f86437c062859b020a3c6c0068db7240e29b46ad4531820a3c6c271c501001a14bc6db4105801a) (ReplayFast.packedGroup 6 0x36dc07b82ce8027004c0378e4b013203fc07e8f1b1dea14148e9409980de392c009815b1e3a15bc376401380de392c05b806b020602640b2815f00263c0c1358ecf0f4601bc0748e4a802701bc7258c5b002636dc07b90df0f8649ba009c01300de392c62d90df0f863074082815b1e3a048c77a82ef02623c6c07f810a8263402c183863c8247437c3e1806f24a6392a085c57317690416009806f1c96316c86f87c3020602dc04c816501d303a40378e4b24d6135c5d78f1a81d70b84050401380de392c62d90df0f8603ac00982db00220c9a075d2531de903a677a80fd02d9004e767806f1c96316c86f87c3016e05b40378e4b18b61e9c3ef8c5d1d3a209c008804f00a203fc0dd8f1b0302004c25b81af1e1a16c41d240a181ee482a037c1051b6e03a478e813d028e05246fe8d5b1e0601ac03787a50f7a19ec0978f0080df03a478e8147027a37f40a48f0300de3b3c6ad826b00d60282037c0e91e3a05240a3801101d601bc25881cd13f501be01c801128da03ac12f806f020a36dc0748f1d027a37f406f81471ab60524017801107a6042c78d80fb09823c441f583ef07d23c5c78f8f0d050600a49a787a70f665134a2c80e31dea07b416d8d431d3a4e14146410b81d23c740a4814701d60fdc1f689ee81d700e40748f1d028e356c09e8dfd002203ac78d810b03ae173409883f707e60fb4091410b81d63c6c01c806f097604146db80e91e3a04f46fe80df028e356c0a4802f002200840c0878b030e3a74013810b03a2577c788946d00d60fdc1f98f171e1a51ec1c4915e821703a478e81491e06004408581da82473c4478b8f0d0712282a075c0e91e3a04f46fe81051b6e037c0a48f03002203ec07587b519ae038c77a82db03aa46ac3c5810ba162143a075c06f020a36dc2608f1101d23c7409e8dfd028e1ea46ad8445240e0a0c78b406f81d23c7409e8dfd020a36dc06f80eb1e362dcc0378f17028e356c3da87a90fb101be0748f1d02923c0c0a38d5b0216048c01c806e8247048c098c01128d9048e0828db701d23c7409e8dfd01be03ac78d8b730f6a20d41f883eb1e1a3184788410b81d2158478e40eb81d23c7409e81491e06051c6ad8011021603ac06c8063267e3b3c143826b0ac223b2075c0e91e3a04f40a3810b002203ac01d946c81d703a478e8147027a12dc6aa40e9820a36dc00880e91e3604846fe80eb1ab600d4065917327e6018c78b8f1107e61324786939d1042217ca0040eb81d23c6c0828db7002203ac2648f1100760fb4a3640eb813204840748f1b01d6042e1fb83f307da3552075c01128da04840828db71bfa037c008803b1e22042c3da80eb02460b6c1938ef482171ea441a93b528f631846778f1707863c32074c1211bfa04146db84bf01f604b4a048cee80e312fc2b890f080df3b3c143826b11d900565128e4a802300446fe8b3f00b200446fe810f0102003400a811102521d3c4704015a0fe04a41828f00802301bc0388417002a0044725812d19de12dc21a8449130900460388417002203f4074810b19dd03a603881030022003404a81331e021d44846921724be349c0d88e9d059a290c4068a4a802b01c420b801103be003478d8101002a36dc0828e4b026233bc17f80e90af21f1c5d58f0d07863c5c1f1892482630414725810b82162e42074c1051c960bfc5d7401580223c6c0388417002a392c07487af0f8615e40b840e98022037c18b8c7505c24b54767401581be040400a87b101ca335c25f80e8802b22443de812d19de50146ad8147002903a60748f0280e301bc00880711c9603f40988cef02723c740aa84491e2e15d455741559c9601a44b88d5a827304e40988cef00e2392c03781df0892056478b8db7164e4fc209cc0711c96004407e8d5b059e392a098c131002201c472580fd00de392c22284571e2e356c00388e4826300440388e4b01fa003478e81311b6e15bc3768d5b1b1e055c05790b51e0646f468741319e3a01c4725810300de077c02e80e102c211246c78f17018a15d46378247097606a47864071802204142978db700e2356c0a381451e06335c3d887bd180a00562978103002901c600881051b6e03e418b812d19de01c478e814906ee3422038c1051b6e144c66c406f80223c440378dfd00e2392c0828db701be048c3d887bd027233bc0aa81470292356c781806b026219ec78041559e2201bc6fe80711c9600440828db701be048c09c8cef0f621ef478e8513070e0514781813102120cac780413980223c440388e4b00de37f40828db701f204e478e815180d230c209cc0111e2201c4725806f1bfa04146db80df02461ed43d481471ab602d49034123820a36dc07c8cd701ca3c0c26480e982923c72038c0e919de02f4012806f002203f46fe8f1103be048c6ad81551e2e4efc90387a71cce01c478f412381d233bc05e806f1bfa01a400880fd1e22048c6db8c31072e3c740ae8f02824703a467780bd004a01bc00880fd1bfa3c4401981df02b23c742b7908929b20f6c0cf40e981d2003409181511ab604e46c74151802203f40378dfd1e2202dc0aa8f1707863c341ea815082ab299c870947a82a3004407e803303be332a091d53900df03a402e800d0222048c677806f027351bc470412380220c5c78881551b6e03e40918e4b02a200cc0ef8025017a)))) (q (q (ReplayFast.packedGroup 6 0x3174a2b80c304be360400686b9203d02160b58037007635dc69480f716fe105c61480c3001a015c02c8095085610c415c82b1043209ccaaf8c10807b0f541ec8d73096e35f200ac8f7002a00e401b89d10032016401e8d4d225e06ac042824d1ace3f7c0434085992e016400c803d1a9a06ac1138015007200dc4e88d2901f200ec6bb80851a8204bc0908d671a5633c40a880df1afe039c3d888910f7a2e4c33d8d791ad216240a49282810b016400c803d1a9a06ac8cf912f002a00e401b89d1149e02146b380879aea240cb20891c810b00e46a980371a5204a43328d2a807b005401b8d2901f20b346b3812f026604a46a08c97149e34ac6788c6f17821efc3d8852717b1005601c803713a2354c0f28d2901f200ec6bb8b7916fa176c26084c9099a131c6be8d7f007a021404384690b02241c25b8d7307aa00546a682cb05a20b344528d6710ce04cc64b8353149e15fa00ac0371a5200ec6bb84c11afa13246bf858100b6015c00c8059225e06ac9ee85c30cd20054668863e810f021401b8d29007227446a981e501f203944088320810b021401b8d29007635dc2608d7d062e1c243958087096e35ca01ec03d0131039601d8d771af20f5c01c803713a2233c69484c91afe13046be8d5303ca03e42ed88b7210e35042c2890708ea11bc484845b1209026601c803713a223ca01ec0851af200ec6bb803700720c5c1858d29099235fc2608d7d1aa6079407c803d1022233404c40879af200dc01c8317061634a401d8d77099235fc2608d7d1aa6079407c8029010e00f44088099916e35042c2814917ad021e014803b1aee35e41eb80371a520c5c01c831105862434185835f13a2354c0f280f9002e006c2ed8099059a3534808808726ba0a0c1218c96813300ec6bb838900520f5c37582bb0072354c0f280371a5203e402c8b7f0bb6359c04c8d4d197a17d460485b10506325c3c6842122fd02666b380371a5200ec6bb84c7099a00e46a981e501f22de42ed82d10c3604bc68f84371a81021601b8d29007635dc2608d7d062e00e438483110586243439582bb06160d7c2648d7f098e13344e880f91aa6015c00b801916fe2de45be8581002a11044bc8cdd0d561a8c9d8820b225e35340c180850f9a1fd412f8225044e1f5416882cd1fb102160f280f910160c8200ac03b1aee00dc69484c11afa00e46a98417002a358407c81e513a212dc6b983d507120e8441588130641005626087271af900461f181010f1d003600a8e4b0022003494180151c96004400680851e2e00547258011001a05fc21180151c96032c4c2408599de03440bf4015824600542b78f1d089a356c0728cef00ce02f400884d301324b84042409981ca33bc04c8f1b084e124a072c54301ca031405b8f17020a356a072c0991e36004426981311ab601ac25b8f0d02aa03940b781330f8a24cc67740e581323c6c08184b71e1a0044006856f2626039478e83f714b204e400f907f2ba247fc46c89a682ab0044006874f132e04e604c8f1b020604c46ad8011001a15bc78e80e501e229646db801f127a1444294838b2256270a072c56f1e3a026478d84b71e1a04c46ad806b0022134c25d84d709aa36dc78880df01ca1efc1c483d50f62149c8b04131820a048e78b80991e3600442699313096e1f2c7864105820600440068443089a3c742908b188133004400680718af2265a037d269240d00560068011132d004e3dc87af10aa27e2008c06f1c9600440098a251bf9004e0098d5b00e23c5c0378e4b002a33bc05e80111e3602646db80f701be1124788891326c101c60088f1b013236dc0098d5b00de392c0918dfd1a7e01c4082412380223c6c1f1806f1c9615f400a8cef017a02646db80131ab6054c78e810b897e437200ac10b02461ee442a80111e3601bc72580991b6e03dc00a8dfd1a7e3c5c1e18f0d07be15e427e401580220052091c0991b6e01bc7258bc10a85042e04c8db700223c6c0098d5b097e04162608a971e390046082806f1c964c4c0098d5b002245ca082c0131ab6004408291731e2d04160378e4b018a02646db80f70026356c00681051e3a054c0ae8dfd1e06037c2998ef5096e05bc9ab87c505ca22447678c1305de04cc1a288991e010416234800d020a37f40938cef08460a1455c410580de392c04c8db701ee041467794d90842124a082c0991b6e004c6ad806f1c960044064931f27e60fcc7888f0d09924e742328bc08133004c6ad806f1c9600440ac8f1d01322dd48b98f170aea0414064931f27e60f4c1f98f111e1a0e2420f84771086209c13d41058026356c0ac8f1d029637f403780991c9600448b98f170aea33bc2118b911122142204cc0131ab6056478e814b1bfa01bc7258f1b01fe15cc0828f1701322abc67740999e36041478b83e30132004c6ad81591e3a01bc7258573006a003486e84bb06d204cc08a41058132004c6ad81591e3a01bc7258573006a0044067806307a60fac78880e9897a437204cc0131ab6056478e806f1c9615cc07f814b1bfa00d400880b3018a018c78b83eb1e2212f42898a5f0a7d004e0098dfd013201bc72580b7020a36dc0a78f1d0ade05c43e2889101d104160378e4b01ee02dc0b687c5112202640098dfd01d3049c25b8cef1e1a019c9c44099802637f400ac06f0029004e0378e4b0026) (ReplayFast.packedGroup 6 0xb8479441cd807200d402c82870522084ca5040878916002a01bca5b0e95006e01d80390036016402d874b285a44046af8629087a2f8a00ac9410e161cfc005805700b2016c00a868d2196021c24e907f12de25cc4a9801f039a00dc4b64087807600d462c800b0906574413c4015a19600544a7870b12ca1cfc01d803500b2016c3468c5912aa43cc8498967039a007c4b180378c2a17ac1654015a196005401b852d156900de38180150e161cfc02c805b2126254434681cd003e458a00ac7450a5200546ae901d0ab209e4849895a802b002c01d8037010e37646ee85791bbe00546cc40878a521d1404384c909823e4c385873f007600e402c805b0d1a156413c895921263bac0e68614810f002c01d80371f0a15ac2bc8f891cf200562b292828017021c00a8301126a0bfc49d82b900161524a4282d08603021c00a830112690c1637888f6860324a417f893b057214a449191a30a5a246217fd46f0573015c01d8039006a016415c800d176e4bea165c03b007200dc7c58eeb09823292160c3591669005604382c105fe005418090d9007600d43419593219e227416588d700ae016485a82b0859700d401d9593113a103c29582ca8603424c48c40158582021c7b8803b1ed60f5c01a8015017600dc6e786930602107c7b384b71eea33a426080fb08f50c0605d8479107e210486f8891240e501470981271a0d0bfe043942d12750b0601d8035058214d422f42c185820bfc01a803b2b26103c8498301129a14ac4af4301a12600d401d82ff0e8a564c207800b0aa209e217fd5d112750b06849803b15fa0d7c043801b006a016c2d595930c120ff4321840f076e50b45ef82c104f2142ca198d108583252c4a48943128e2ad437b8679213a1bbc32884a11186462c3ac953310ae0d3415d832d257a479c48740878582021c172c8d7125214a429689230e1e2462168c9230a562462166c4a506310b2e4af891106ca23ba043c2cb010e24d416089290ee20b3401d803517c225045f3800b0a6a015c01d8039006a016433a919f05722edc97d8d571d962464ac888971f42553c84e95f104d623c482888ec859b11b45f78918810f0b2c166808711b90b36160877e85970b0401d80350ef225a4849894b0a4e257420795928583002c16082cb0ef624ec29a909d11861e242a489230a56246447b8fb1290a238a165c00b0aa22502160c931007600e434491b8851b0d6448642858e061dc439642838e061dc4394427b8fc2322a126d1d720a207ec5d68a6123e1091e5b68fdb2b7d0866a9b8a9c83b7159434981da8423363c0bc886528a634d49dc41e1821e3f0a0e8cb3703a107562b281d503b73fbc0e841d58aca41f2043c08715e907460438af516922b84b07852915ad0576202815c8377025424a41af806a00ec005962f1705021e04381af15d61a3439f81bb039b1014082910314aa3eca0ddc08716922b8c560855d11f906be5a480870aca1a343b7835f0e06541c0d78f970aba073432485b10b42287c1088a8105822b8c39d8ad903762b3438084a1114a1e5c293887d15824a3c5788bd1165e278414981d110320d34acf41d1812a419c1298215259507363798a4a8377287c54082c103522bc42f586d301c303844db41a9879e2e5a0aec66f0c89021e0d78f97010e0afc1608a2e810f06bc0dd855d010e1bc440640878aca1c0ca83868d0ede0d7c2ae81bb0c9606a4915947f02ba021a0ddc64b0aca1c0ca838b491f2e29e450b8b4d148506be0d781a9155214a4b078a9e835f06a45a48aa0835315943468b508007198c3a080030d31067e20781110ab623020ceccbd0e2d060e253845919a905c633182a72ae6061c12a415d949604c452088f7242e129c7db8cb3095a055620790ab0e8210248d18b41085905462b0813981da26da098ca4b242e04c465994850a563f32098c5291495041604a8104824702545228105876a1252073c4a50e7a1c34611800509d603bc51693ce81cb0d647e18fbb28461b7c072407380e62dc2072c0990602318a04cc4a509d9022617884ea810f580c3a34085811e1d8a01ec3ff0a31005601e8d67025200f46b3812f1a56021464b80151ac200dc69480591a82317c6034085807a04cc6b3403d810a350409680851a8200ec6bb80391aa600dc694801900b2176c64b8025024234ac67880df007a35cc1ea8389084e0e84411882700f21e740c180891a6e353201ec0371a5202146a081211a56037c00a8d61007635dc02c803d096e35f42608792810b02146a68087192e293c012912f0b62016400c81ab044e00dc69480f7007635dc01c8d530bb602646b985c1096e36046be81e70982324a04cc03b1aee00f401285db07122e8c412878d084e0e8a043c0851a9a016400c81ab007635dc01c8d53006e34a4121800d03c6030c04c803d268e35ca042c0851ae6021c04cc03b1aee00dc6948127007a12dc6958d7d098215e44294087810a35cc01c8d5303c2009c01b8d2901ee00ec6bb85db149e00f425b8d7d098215e42ee40858072354c0f080371a5203dc01d8d770bb60f540428c97149e08bcb3240858072354c0f080371a5202146bc857b048d021601b81271a560d343a7803b1aee0f5401c8d5303c2009c69480f7002a358402b805900b6176c0429343044e0c9c16d80a10f6e1ed43f187d7210e)) (q (ReplayFast.packedGroup 6 0xfe5d2804f0092010c01f85a70b4a04b45a2806909ce2e3407d80df0b823102273c12d168a03bc46d813f185e2da48b4905b18162f74115926c809f012402785a70b460b6c2738c4101f604045c68c1f02420bc417c82fd174a2fcc0df87dd11222ccc0968b4500d24e244018c3489cf139c5c68049008600fc2d385a5024204b45d28b4501be01a42e0c0790f324e242dcc4b7186916ae03485a9825a2d122cfc06b0b1f04845d244e785b6012402785a70b46139c09b8141027e2e946178b6900d6163c5f981bf0f564df22c7cb330a670c0c184804a89cf0b6c028804f1666169c2d285a301e2498480384bb18720f0441b87e3037e2fcc181804a89a3265c4ca8529133d100e1da8bda879b1dc48e48d5d1635074e34581d31f3214cc14883cd01520bfa200d0331a4a1d5a1b8d2a901fe03dc26842e38e0e597215ac5070b2d084603480c117f9078624186830cc20ad489541b1854e084caa240e58802100c03c400786b229ac1b6835929e2467c0f0837328461b7c92f8bfb03621d4c318862f0c521d3c82f81cd1f760b04273876504220394ad882b3022a03cc28687210e4a12dc8ff837105c6001c2c789eb15b62bdc5108ac315ca2bb433b820d0b19163e6d98e4513ea4fba108c7530c52467c7dd873d02920842273c1350292051403f802308c631eca1d42859aba0a121b6c35929e2417c1b684e7143a3eec53f8abf15ae2fec8cf86fb07fe2c0c574859f13bd0db6a788fbb06da1d3c50a8a110ef6149c50b436d86da139e1af81e086db417ca788b3528461b7c8cf8bfb039a3eec2dc836d0d66039628280e51a96139a1b6c58f15a20ffc53c836d0cea1bec82c88c7185a21bc34f841f0b522b747d489d88b53272c531859f8b423e8a2c7c6750eaa564429388971f4257c4aa7905920a6288c29a85050be111b623680188b1b19242d0873907fe524cac8458b880a26fa2c3c539132d15fe304861e8aeb149c55041c5894214f43ac41a3838a068a2b1c535082226b22aec2ff0db5156634495ee84ef19343248aba823f047c09a425584ee09522a4c8511341151e0fa8cfa887f10fc322430f821e085c1874543aa8628522a0c213054e0dd405790ba8a7f1acc56141c9819e0722299c0ed23c5124e245855300f6124c838452f8ee21d3a284cab12b2113fe6a8847b2c7d13b61b590b4849b152c282824c89c70acc00644d38cfa57ca266c34f1141002e1d780228007002c001419f8016067a0aac00b02a909f6005827c898f002c5dc44ad8016183224ec00b16ad125600590b88927002c51c449180162c1a08cc00b023100ae005802a88ab002c22a447b8016467223cc00b0c0901f6005807c823b002c08e4477801623d21a5c00b069511d600585a888e3002c4d5446f80162792235c00b1939116e0058a64822b002c08a444b80163312155c00b055511060058c8e854b002c1524437801617ba219c00b08d510b600589828857002c238442180161b52204c00b0d290f0e00590d682fb002c0be43a380162982187c00b061d0e660058b94872f002c27f438b801630021c3c00b18f90de600585e686ef002c60b435b80162daa1a9c00b11a10cb600595d28657002c9e44321801649da18cc00b28d90c1e00589448237002c08d407b801601ea182c00b1cc90c0600588fa85ff002ca9d42e580161b5a170c00b29bd0b460058490859b002c87642cb8016519a15cc00b23490ade005911e851b002c7ee42258016465a0e6c00b232906be005908e8357002c7e5412b80160e62092c00b2265021e005913c80c7002c3e8405b8016225202cc00b2165015e0058f9c8077002c84c40398016415201bc00b208100d6005905c8047002c011401b8016018a00cc67506f1005e0ca8fd0802b1924ad2400b802e021c00d8017003200540058329127624d43258675060a23dc6ba9107006a240c48e87150a020b32005cbdf002e142c00d8019002a002c23480591276243449a891d0c9619d418286f911ee00d4165916b1f4e1b7c161835f064e40d439792a3118d00d637c918b0d8e0d7c29a92c511ad006e00b850b0ef6006a00bc017006a00dc32f828d0ea500de01a800b00ae016c24e828d1f75005e00a8035233e005c005805700b600dc24e8fbb069a240c4719563126900deae88034802f235c01b8931006a54a400a801706be414c4618817233e238c47b92451219005e01a95290032002c96284410896005cae88b82806f00ec01c868928d1006601b8019006b0b9449d4019803214d400a803702061d548cf88f711c600d44868117021e2f7c2b3403580760afc1a7820f1f920ccc47590a71196427485789311f32240a00cc0371252049449d80150206006401a8059233e23dc47181ab2156248c293853912323eec693834d06b204ac496890d03363f246698a571a910496294852d1246473448c4037801600dc49d812521562f7c01b893b0a6a002c04389350c96005433a88f70de2247437c86c71aea045c092c9230a56049201bc00b00b200dc2c381af086500de3bd8036824b120448c4037801600dc2cc812514b61d3201bc58d006d06be1ac874e802f1cf40058057002e006402c866b090619140e6822514a60adc1ad8b6e802b250400a82b90eea06ba165c35511c506be0d7856511ad0ae63bb8015802a2d244a042799dc2) (q (ReplayFast.packedGroup 6 0xe94412884f0ad613da016c02d002203bc09f8b6901e612ec0218ba5000230d42d283d500de02d42d44031805a00440a180ee805b000461a80110b4a168c2d080f3097600b462284d709c2310461c83df27c900b6016856f177900b60008c35005a31041ef80110b4a168c2d080f3097600c49f28c38806300440798bbd0062030c0628c0b187a0fac07a4031802203cc25d8001186a00b462083df21ba2ef2016c01101e6000461a85a30976135c26c8c4518720f5431d882110be00b49ff8ba4805b000461a83d50b4618ec410816d177a00fc0a590f716d1000600880ef0166302c0008c3d018e004401f84b7005a010c0a5814d029e2ef45b48c2f04a209a4a6d8b5e805b12dc62080b31816000461e80c7007e2e940168c45028605640ad8bbd16d230bc2be94db1d9100b60008c3d096e31041f180b31816004401f8571005a050409f8c2f16d209a404e8b5e805b2e940168c39000230f425b8c410ae214d41f180b31816031c008803f0b2e00c40ab8b6900d6026c04ec0f30f4e12ec699403187220fa461784212aa20f441b0402d800230f425b8c410ae20f8c01f85a528b612f44364001800212dc620400187e2004404e802d000203ba016c025168a035400d40018002311c1f380b3181607c405c8bbd018606bc61c8445188a15cc01f844916d200b4954400181722ef40598c0b00222ccc018800117e605d461c818d035e07bc0f48c1f17ba175c4e080f2831b009c0c68bdd0042513a0d7c0330186004401f85a50b461e1441783c1097603ca0c6c027004a2f749738b4482eb0e4422385bd031900060f18000806302cc60580b9177a030c008803f1666014c1ec8c390722111422385bd188a15cc0c68bf3006205d20c6d3e3031a10fa0bac5a70b4606ba04ec0b3181602e45de80c3007e169c2d1805d03be05b404e8c4718062fcc00083d918721114622857302ea1f0c3e681af837a09941338c2f02ae2da204ec1df018600fc1f3800117e607e460f853110664dea000c0c3007e169c2d1800116d205640ab8c45185e15cc13281bd006353940ba40018062169c2d18267037a1f343ef87850f4e000404e416d802203ba05cc3f10022435406c80ef0022010c5d281df0166302c2d385a3028204fc6178b69017209a49a787a70fbe20cc0de8bf303f2339c60f8531188d02ce00885a70b4602cc1f880db009e307c0d78bbd21aa0a3450081df188e2fcc0b68c410a6222043e681bf05ba30bc0a080ee82db00440b680f2835f004407980b302da31042bc81ae82db0e1c14681df03fa311c0b68bdc809f080c02741af81660fc407ac4bb01b600fc165828d0036307c62381df03fa2f740b68c4107ce18ac29840b381ea02cc0d784bb177a30f4620857d03830f8c06290dc835f004407940b381ea2ef40598c1f187a00441f981c1188e081434b81af16d2034c5a280f30b4a12ec26c8c3923ba1eb49e641c1818a00440f9825d17ba07f400d80d3168a00940e0425d83e6004401381c187b603ca07ac0b3183e004407a8c4107e60ddc03181f7188e26ec0fe8bdd01e605b601385a30b4205b41ed869d106d03d606b80b3183e30f401f85a70b460f8c07a8a0100362fcc0ef820503fa00c46238bdd0a62009c440886310ba01543e68ba1017606f45a28b6904be01b409f80b081eb0f8c00885a50b460fd41f48c47187214c4440882f0782516c25d80f5188902ce61e80110b4a168c10180b316c24b4c1f98c3903822ef40218ba501de282c09f8b68838331041018b6107a630f400880c50afa0702059cc3d007e035c06680d3177a2da45a2825d18820f8c059826c84bb019c008803f1762311426b80f28167014c06b8bbd016630f42be801103832fd40794177877e30e2027c3f101b62d82008c04f186a004417e82f11666200a027c01105ea30bc14d8bf3009e310416d85a70b4a168c2d083df0612079c0f18c4718160e9441588230fc620bc0e0826b16d21a5c1f78c39078212f425d8c4502b203c2008c04f1882307c16d85a70b460a6c5f981e5037e1f944318531188e1f343e187dd11220c2461a83f502ee2ef4090812d174a2d140128011040a0804605937517b9004616d85a70b460a6c5f981e5037e1f8c018804f1882006c86a80b3002230f20bbc03f0af209740bb8c0b016608140d7430985b6169c2d1829b17e606fc3ee8825009e31042d285a106070f7c1d2429b809e310459985a50b46168417c83030612307c4018c3507be0e944158823104a217441787c50a62311c31e84a501e20a6c61c83c1097a311448d8159177a2da405b8bae8a63168c2d081f307ce17da273cc1f0e4e311a0fbc1f700c50f6e26c8c39006600fc0b683db27d90e9e06280c3187a302c0fb838682db16942d184bb09b230e41ed83c0809f0b6c59985a70b4a168c2d0804f02da2ef4299812d096e2fcc5a28c35037e109c3ee8825074d013e0278c1f166607942998bf282db0b6c01f8b330b4e16942d185a1096e30d42998bf3037e1f743e688250f860e94026816c809f2ccc298403f966600fc5de80ff01fa03dc6208c1f171a14c401f8bbd01ee2e3407f8c4100a216942d185a101e64b5c25d84b718724f9461a403f824200fa021c13701dd00fe027804900a216945d2803f183e040407c8c41171a03bc079813f097613645b4806f1871) (ReplayFast.packedGroup 6 0x31a42258060813f03fc062831480fb03ac7a98391008639842828f5f01fe00cc7b08573097631443c3809f1eb603141f1831509fa213403e80f51b1e1254334845281eb108c680409f81d63d4c1c880431cc214147af80ff00663d842b984491ace01f43e18bb480fb00cc0748f61008639842828f5f0ae6265c0768d67016e03ac7a984e50976437c3ed9207013e1514705825f0eaa053403e8bf881d7141401983b9200a31445aa40e9808600ccabd409d818602f405b8f011a02359c240809c819b00cc2cc40c987c64372030c78113b1010e0908e0b00863d7c0308f5b07c600cc7b08571025a340421180c101632fdc9e8406181624a0c0648e0b00663d8428980431ebe15ac0308fa5016203b40a08a931e8e1dac590836306ce2ab4a5c8a28819302c409b9282816302c4059c1211c1502c6019806102063e940198f610a2605ec4ca406181e2050409f8d67276e010c7af80331ec20da4079905f1e8e15ac0bd812d02f23404687923304be3d6c52b8417084e3d341f886cd00360aac0e3952c8087010c0bd80f10a02010e06483f721aa036405980431c1602c426d84d900663d84077813f02821dac7d2851300c23d1c7a98f29019a0ddc50092cd1ec63b8416e85cf1529033611f8fd3038600e2064c0b30086382c05884d91ea612ec0198f611eb60f5c064813f1ace0ef44309400819303bc059c0b101da13647a984bb006604849ca874f096e265c191936b1e9902c6078813f1ace12dc7a6812d27823402019c0b3123e02cc0a180330192340406080b11eb5032609680b2816316249414033816602ec05980331ea6138448d4033819202c4059814301e212ec01940b181923ca40598143016100ce7af83d900660094794810123c90326059814318a2176205dc12d1a0102ce73080b3017615e47af40b3816602ee9248e0b18a229b46b389a91cc23ca407e82ce816702cc73080791ebe03fc0788bc501e64d8c0ac8f4705b6382c0b78d670f861f1c47390df101e09a4135947b1e023b847ad82f9051a3ca4a3e8f6281731e7441380468167398403c84bb09ae3d7c2708f5307b215e486e40b198a2079426e8ee080db03e400d8f2900c307fc0304027825a02740068d8f019201b4059844f18a2110c11e8eaf03d2009c2248f53006611347b080b11cc2030c06680b91e9a0f5405d8569090e103454c80f71e52006c6e481f9065a055c7708f6329ba3d1c2d98265143102ee60a80bb1ebd03360068e610186113c11386932ac220e41508f28817715cc1ec80e88173032422680bb0d9902ce6c780c90166198c22680b90d9a04b405dc4b70b3102e67a680b9025a398205cc0b3013a00340368ff71d5e07a46c78663044e03242268f61015e11247a9825f001a096c79480b9132e30542b98f5e817300340618569090e103407b8fe31b92505c45440b39b1e084c6288732813b363c628823b04961cca04dc44d1ec101be06080b500dd01e606280b700df3d6c2268d6680c33abc0fc8ee1040e3d8c030805b001a009c0ef8121025a382c6808781017e4c9c3ce87d328ae3d340378dc9096e2c947af406f98a2236c25a8f47136a099407782d9027e359a031c3d907be3d4c1c88f4c809b0bec2eb404787120f541d040458cce0ed477e9103080a10ec84880d507f2006a020c17d287500fe4488882805b31e49c1401183fa018a000c011186a12dc620802d007e01145a28001177a15e405e816f0f8e438c27a4001808a2d142c7802d008200045c6802f0b4e169406f80690f061ec45b94045805a00045c68127174a01140968bbc808b15e4637804d10a500b6016800100de2e32020c02d002230d40008b8d004a01140238041168a04b45de84b7188215e4595806f897e13046228445187100b60168c41002216e2016c02d177a00045c6806f01be163a037c02d177a01e45b4806f013604842d58ba480df00045c684bf00de311204dc001171a00bc2d385a516e61ec404d878280f330f40168bbd0b3e01e404dc0250b5101e605d8001171a00bc2d385a52c5501be0008b8d0982115c61c402d987a05ac279802d0b2e15f406283e300022e3486e84c11872115c5b4806f21be1f0c5d7406fa40e4ed40378ba4805b15f406283e3005a265c0b584f321ba12ec2b28114805b15f406283e300022e340858c44802300b462085a10b4a00441814031a6c2119404d402d8b4a1684008802d188e0f841d2402d8e423132008c82b10461f8c86f801107a6014c1ee83e1187a311c01680cf01aa2da49da8b44805b00045c685a70b460cac59c8c1f2c462fca008c011177a208c3d78001171a00c4620802d018603141d38079181630f45f98ba5005603ac60f402d805220b40188c4100022e34017803f00aa00b460581ef03e2139a016c001171a00bc01f882d005201540ef80311882208c41785a50b460e1c61e802d16d203349f98176805b00c462088270f3a208c4178029013a30e401680d313122d1204ec5a50b460efa04dc4c1181901e605e806f824e2d12018c011177a2094427803f0af243ea016c82d105600045c6802f007e168c2d083ed27e6077c02a80bb018e2da460586970d3a311a008c823005200045c6802f0b4e16940968121168a2e9403480df00f1000601f85a50b4200440008c350062311407984bb005a30e496b8c4107be))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc6b380e31e0200c47af9361013900c60098f5b000200cc6e483f7005607dc13c402980021ec444887bd00523d7c25b8f4d025a34040348043271100a63d887bd005200c46b340438066372406f806900de041c2898f60806300cc6e480df00263d6c000812d1a0201a40838513013500a60008029016a02ea014c06b0066372407d87b50f521ec406f800100263d6c06c802f269e097c0218f01051a3d8c9ac8eaf03fa006c1f883eb1e9a3d4c01483890062229c3c185cd1dc206040eb40438066372407d87a90002004c7ad80d926f23b846018f6307ce07c437080ba802700040098d67246602ea009c013006637240238e0b01be11a40008043028e161409684b71a023d3421a806927ae1e643dd81070a22268a021c0331b92011c70580df00023d84289812d04223402009c0131ebe0f8c68080c1084611a46b180470162382a013c0010242009c7a680431ebe0f7c0198dc91c1601347b0861700863d7c026856b1ec101360198dc91c16037c02180271e9a12ec000812d1a0201a47af80331b922dcc3d8889100de4e22021c0271e9a000402184d51ea604840968e0b1a0201a4213806f01724e22021c00101663d840138f4d097600040198dc9025a3404213806901be144c9b64027896e000405d8033004e3d847af84bb000237240908bf11c15009e0198dc91ebe03ec25d80010026340402185690b123d6c1f184f7109e224401380b28087004c6808f5f097600040218d63016600cc6e480fb01be2dcc3d88891089a359c8c995a2808f048400040438ac2265a013c0690b124f547ad4013825a0006730800100f2009c25d80131eb6010c7a684b71ebe4564064404380263d6c0138e61000201e40198dc901ee01347af84d51ea615ec20f83890085004e01384bb1cc2000403c804f0066372407b802f01aa004c7a68029009a011c7af85030036077c3c287af024e0b7a009c0270026000473084b71ebe1584038404787be0f547af84d51ea5009e0008e6100c23d7c25b8f4d00a615ec7ad802707aa0022013c0611ebe013c73080530af63d6c06a83f70036077c25b8f4d0052000403c80331b9203dc017879100aa1e9c4168027082e011c00440279cc2014c2bd8f5b000201e40278027024e359c9038e0a80a701847af84b71e9a39840008079009e00cc6e480f702de049c3e287c91c162094422806703be014c03e8f5322ae3d6c06a83f7003501f602981df0066372407b83ed27e64c7c06980d51ace00347ad88e7083e0a5c23e40679cc200cc6e480f7000201e40b787c30f5e013c0938e0b014201847af84b71e9a00a4017840d2552018e0318f5280c33984000801309e604542bc8565132d0136730800100f2013c0198dc901ee0e740268f0101a601840338f2900fa1b9c1968f531eb613041c484f880fb3d8c0f681e71d5e06b47704067809e07ac0f28eaf1dc2090c967404d9cc2030c03081ef009a3ca2030ce610af200cc6e48e6101ee00bc9a893ea809b013c62881f103d2078c7b18eaf1dc201340c382ef259e18f40468034809f398468080bd002600040308f5f0af204d44cb8153009d018600084b71e9a0184730857b1eb634042138e61017a00cc6e480f7089a0df46b340619a0212dc7a684271cc202f400980010066372407b813502de265c3e28153112250146b34013800200cc6e48e6101ee15a403080131a02019c25b85811e9a4eb47ad40679cc201842b4859d089a013e0198dc91cc203dca1c8d66802739842b480331b9203dc0098f5b0b3a12dc3e58f4c80870f741d088252745004e73080610ad200cc6e4801318de01f2009c0010b023d7c0198dc9098200262228f52800339847b0856f002612dc7a6874f096600247b08e610066372402184bb0992132c2628f530002031405b804e800300cc6e480f702de1f0c3e287af112200040938d0127224e24031828e80031f1442c87c30f763d840008e0b0a3e144c5858a5d163e04242128d1e808739840198dc900ce31bc021807d824e382a033c0c5017a02dc7ad8d011ace009c20b844926d63d4a027c07d1eb5010e0198dc91cc203dc6808c6d084e2f92004ce6100c2004c0198dc901ee05bc3e187c50f5e224402193570012038a021c013009e12ec7b080331b9213247a980431cc203dc030816f0f8a00bc03192a903be4fcc25b8f4d0b364e4406a8d00808700a4021406385b600cc6e484b71e9a0f847b187271fe609e2027c0331b92398407b806102de1f1444887c30f5e004c637930b0013382c00481271a024e24021c4b71e99004e2cc80331a463d7c7308f610066372407b81c100263d6c5b98bc10012382c0938d0118da02f43e28be521ba224420b842707ce018c0418f4d1ec64dfc66e8780806700cc021804f00ce0da408a806700860332033c04f00ce03ca04ec4491ea501f62248d6680cf14343848c5100ce0bc402540678e120b6c0218e611e5203f40d08f01008639840198f6106a6245c2168f5b1ace34040338bb080c3031404e8f5a809f013c7a680611eb600cc7b080431cc214147af857301fe031425d841f062901862828f5f0086398407f84bb00663d842b9804f1e9a0f7c27e90e30f8e03ac7a98449176a359a027c0eb1ea613940198f61008639842828f5f0ae603a425d8c5100fa105c04f8f5b085e0ed4401872d009e) (ReplayFast.packedGroup 6 0x2bdc555954315b60d3c10782bf03361954379873d19521fa440c8231248a0a4cad8835f0ac254b456784a107762bcc382871302af45bc31e40b7816e02620a9ccb713b5028e05185de829f0d8ca388fad110d05362d186790cd9052e2f489b32061050e3898ae6827f043c877413d97f62a7a09bc3ab2bb9049e5e180368217042c5c48553006d042e3bd8e6882130acc451800c810b02a40424107aa862b5a080c68f23822d6a043c023006a0ebc25c8efd010d03fe08694c681f319dc14c40b9a31a025421a840b080e02e207ac7050bc903c60e7802281d704a408a40e98c6a55a2071cfb113b5036e510905301b6286c29a80e3140e1bec57f80e9142e122c0758a130a7a150c01b40eba0a20f3c282953508be13a4932859681d314ec29c8a1309562852071c0db0a6a414c50d80e30a76104450940e3806e285c06d80e3142614f42a140e3a0a6093450d40dba0a6286caf8875b143a1be48528a1281ab279c38487170e5d034e3a18443019e234c03740cd88c22b14064c539159d0316321822304421022060c0db253902fe19086c48177120c189406380c63e6410d821f294d02d624f8458814f2e3c5684007821e001a01bc037133a01c405395d109a1029e01b8083133900de01b8071132a029c2858997016a264c00f89a10cea205429389911f76100c4cc919f06b226044bb961f131502d62828036814f00dc053850b132d029e2b480ba806f01c44ca8037133e192c05388b30a5626444c08fb124fa25dc13e898a814f3e8405f8071132a029c4c995590169029e38384a510ee3e8405f8037133e192c3498071132a1ce45a4854b2ae258044d0906b13360ee41e290530baa227c1af81b50bd211cc171914b132202dc1ff80ef0a9250a409286910416029c14840bf806e02ee03884d081730bfc40140b7894a1b240774037a33e25dc4c08071132a02dc83f8fbb28ea54742548771069a265c4c589a1057e161c2d6956312f6261c38480371186587c40b8999248a0ed47d991030c1e3f1c1af830c806f19ac39e954f213a264c4cd84a518ca0c1c3458037043e191205bd19f12ee26040388995016e264c25080b9132e24bc59a877b058226641a6898b07760afc1c1899b0bd21c148e240b980e22f3a05bc99100e2265405b8527132d02de59a877b0a9604bcabd4071ac1e01c405b8b8f131502de0388fd5132e02e44ce89a11f72264caa788c3102e103c25385230206260415f919f016d01c605c8fd5132e267c3bf852d132221fc0aa835d00e102e6ae8899f0172264465f908c81733f542968996816f46844bb40b596922682059d18f21960662044c6eb011102c6314827e81430bcc21e409f92f2118a04ec12d008352dc020409b821e04d2020c0410a16085c8cf8a5111c1010610b92a504a6027463483490242085c9528253013a31a41a483430082026c5bb8597136e045204ec2170082027404f8a51233e045c2cb88e0813f094c10b925f069235b410094e8813b4a9412982170142027c04e81210399027ea74809e8143028402085948143026c10b9541233e1dfc696809f82420d22020c09b042e55048cf8041013e028439885930efd028612992a5042e027c06c8b6718d20d0c1a4801b0276121c941409f80821d0c04f94e916aa094c952900f0082027c10b8253254a53a41a4810f014203c41d440a181160104a548217013e53a41a4818f24fe550428e92a5233e294404d834302060d7c23482590c8e028405883ff0a562be4566851915e902c65618abd157e32e455d40a195ae2b6c5698cb915a9027e04d82172a82467c952825316ce31a41a1834916ee027c1d1877e813f166450481148083026c10b954114a2063c04592a504a608041fc86150082027c93a83cf0229027e129821714a2550495280410b3202743758349021e1d0c952825304020fe410b95410c2a1c14528809b0082166404e86eb06861c8c045900f1ada249c22484b1070a0c4426f80f0813b08043a1819c80830fe4100804081371c0c04587670eee085c12992a5031e467c528809b013a1b04470409d86e61bac19f8cbd013a309409a409d8ece04d42c8859308ba12e204dd52f2331020e3be8083013613ba041c083013a126c24c82ca8137027404182030a161df406b845b0e120c9a041c09b01061df437f409b8a161df404d409d8efa44dc30982cd013e1df489b8611013a13ba04fc77d226e1ae427780d7064102760be8613186d026e245859c81071844309817c80fb1104ab0407996c615fc0c4823728c101de1ae9217000101ce13982b280e31d3c0c1800080df1a0c03b406d86ae0c3a035c68502e101a619490e880cf0254225402786e6009a031c37503a5018645c807280ab00842ac405382f62cea027c0571161013610a81a280931cf45ff40478a0a4aaa021c25319e500ce39b82ea8063049467140298a1a006a013c76d027a47ba012cd2d0dbe0ddc3954013889e0722004c6d90dc613aa000c001016600cc6e480df005200240128f4c8013004c7ad80331b9212dc7af8b7326c200246914025800204b46808069004a00a40198dc901be004c7ad80d9004e00bc21380310f3a1e643dd81070a263d840218f5f07ee006c037806d03be30a407180630f21010e0098f5b006637249b080088063109c0098f5b006637249c494050092)) (q (ReplayFast.packedGroup 6 0x42c8cf89d92ba22b84327820f09420eec56e9289008a2ae2072c10b233e2764ae88ae103522b1c37c853d099a285c34585e1033a2b72040d5d1014e001c024919f0a7203944ef808113ba05c446281a9233e275409f86f90942054a040c0a7233e574407289df0a72001c19480490dee427446388c510fa02044ea84a10a4e32dc4e9804513b50206ae8919f172e04e41dc8081113e17ac4ed40e5814e14e4ae8800700920d3c072813d15de041cae88539159612840a195d102ee2ba20a1c2bf0de61d6209ec0e5000e0d3c05385392ba20afc39d8049233e04f456586f90942228450e868b0bc22ba42d086f303361e540c0413daba2041e09c814f14fd0396003834f2ba2029c0249563020e039409e413f8a4e4644359413d820e001c1a780a72ac614e40248a7d027205b4b0f818715cd041e0538007057e14e41a78675041e168c84e88c71186560c40b85150665039615f8539069e16b48cf8b43028603940cc8379140d039620887130341029eae8810b233e278c57280070652012439e816b15da029c54180e5052656c434880af020e2b3c5aa916f131a54b2083c10b233e278c5768ae509421c04293858315860e7420295dc81cb1bcc1a7820f057e453c65487e8814f278c576819b15ee144409c8acf019a12841dd8af30e26072cad882b303663a62040d425233e042c39e8505172e2d548c2812f22de04a41da856d0592427c914844703220a2c5464007800e056455540078216001c0408add17f62a82040c007029a2fec00380490102053429380451535020604080a7242a2a7a053d19f171e0d64a94810f29e2547458a8ad714ee18cc4518ab70cea1bec2844007a33e001c04080a701ca2e3ca9489d7031229da072d543153d029e00380810a76029c10c8a9e814f1bcc2d8919f171e0d64a94810f027e53c458a85ed15ae033453b9535142a16dc56a40818216029c55040078b6201248cf810b000e14e429e89d915422b1c1ac9529021e04fca788b1514f254d450b8c7f15c22b7c9a5820d06ce06e2003c10b000e05645504007a33e001c040834d170217fa040c007010257445538175154a03940c282bd0319039607288c72a9e04e454e40e5833630b43f591d516f617a47318a0c800f144400340818a22467c00389ce8093467c01b8049010205644e74081806e0204083804901ca54a409e95d1154d04f601b8081020e01240729529027a14d40a69543153e19d40ba8aa50e26283410682950b1a2a6c7dd834d16a61f9c7d0954f0359039629a814d027a03940c48a6f171e29da0c4c18903462e3ca8e8ab683471bec39b8a9b153e41fca9b8fbd0ef22a7424f8aa7236e553a0c4c6fb057a19540c48a9f2a6e0444ae88a9d154e553c656834d198506268cf8b8f06b2043ca788b1515ae228c23640e58a6a053409e818501ca068c2938188835b158454e41a3857a41fca8e8fbb0ef20d34553818d995a41820c4ca9b293e28420c2c511000e29ba072c67d041a066c32a85a10e6e0af437d83670ebe231c46288cb185a19b4444880713fe16ec8ea8fa9071e562425183e10742208c07281b7030905360ac8aa2809300dc0408107029a01240c4818d0a6a3eec1a6907f029e0afc2d68779027a15840a1819903421c4c577961f02d906865098a1d033b587caac419994fe26c453a41439432050c53d418d8a6a3eec1a6907f041e0afc3bc85a30cf2427446388c3102e0cccb0f8ae90a2a560a0c4c535010205347dd834d0092083c15f8107006e062484e88c3102e0cccb0f81032a722b4a0c4c535010205347dd834d0092053c15f85ad006e550c56a8a770e262852024c037233e05bc8cf810713b61bcc15f8037010201240e2856113a90126040919f029a41fc3bc89df020e0afc7dd834d0a6a16b44e28037027a27740b888c3102e1c4c4e6901b041601220a6c0370102041c09e919f029a274c8cf852702dd05c6aa790af09a627544e680631389053615f80370102041c29a820f069e05c455d95d115d2558c2d68a7b1432050c32d909d118e0534aa18ad282e30d3c15f80810a6a1bcc0cd8171254206063fe82d682eb1bdc5019125210105c601b808102e2158429f417183361bcc1a7820f057e05c433a867d02ea200416b41758336195461687eb23aa3ea48a795f5073e07c414f87fb0bf105c632a85a1069e083c15f873702e222340cd86550de60b5c7fc8801083a309a0b8c19b0b421cdc43582d51f5104f629a919f0216276456e81591542587c09e8adf0cfe158457091fb158d04f6085919f13ee2762083c175006e550c0838171027a042c5fd8574820f02048cf810b020e05d40c0820f2ba22d0c0c48ae1158e2b7c32785a3008a4a243594189820e05d40c3c52702e10606085919f13b205de02285270d6505d62b08036820f00dc2b0810702e3011429f4107806e467cae8810702df550c4eb4107806e020415f834f020e14d40a5416daa9e4274564414ba33e042c0a785ad2a862b4453b8a150e260dd456a909d118e21bc0a59290810300dc0ad808102d7042c5728527008a2b0a0add54315b5020601b808102b32e3c0034081aba22bdc8cf89e315da066c32a86f315560afc1a78159093e129456783bb15e622b436e86eb041e1fa440c8231046a0cccad88081020631545b8803482b300dc8cf89e32ba2) (q (ReplayFast.packedGroup 6 0x147c25b81d7086a070a013c0f302390096014850d096604b4090812f02fe01cc25b80270202147c02085c30642145c89880f32186022c00881f7059611041558025068a0572045c0bf048a58fc4f48347015e11240e9850f1e7a3d0c6e08f3b09e233e2020c0290a1a05fc045800d031e53c402081e8831f01dc03381c281170004165835b004a1c241a28077011607841518f76820312dc039812f025a12cc080415d83a60476287824f221e29ea080c17f0002040415c81828203070c0dd8435080a01dc222839b0231009e286817f0e06009c3b4835b020101ce097807302fe04ec0a28149272a44e40e1409f92c228ac1aa80cd02b1022e06681ce80e705fc03981d1035101ce096811d02fe05140a48073025a01dc033808b031e027a039c12d023a01cc0ae807680e705fc0a48073228d05761bb817f028a05240ae82a3060905761bf870902b904760bf813b029204741b9836f20be06a40f59169056600948b541eb8352010400681e983ca04240f3c52918fd07960db84e283c7142c2a79185172e4b4c598878682c7058c01b4007800e0b8a0f0c0072869060e00381828263001c09841df800e43aa0ecc007162501a6003806883af001c66d41d3800e485a0e7c007196507260038ca28387001c47041c1800e0c6a0dfc007049106f600387f28373001c99d41b7800e45720d9c007213506be0038a32835b001c64441a9800e1dfa0d1c00715d506860038936833b001c4f04199800e2b020c9c007127106460038a80831b001c50f4189800e2c420c3c00715e106160038aa88303001c5594177800e2be20bac00715e905c6003835c82df001c525402f800e19c2010c0210e3600bc0b789fd0a360cea0b7c02f004205bc19c939482df41dc017c021000e0d742538129026600bc29180a722d22022063d05b02e9013e3c58475082610540114021ac1e001c0108fd50efd00be053905a80431c943ba877d004200dc2ab802f082612bca0c8114805f00bc35886a70e82013c2078644809f1c943ba877d004200bc01b80c70046155c24a821b009d031e2ab86b10d4e1d0420a8645092a087c027d63b022900be01b802f02de1c8c2ad804e812f3cfc2bb8f40809f33b4290402f82421df43ba87251f720452010c16f0e460084017811719da013a017c38d0d4e080c2078afa804305c41c6816f0e4600843428a0f018e00740179599012d00be01780c7004205c40bb86b1110905de8e7868502de15fc9338289257207e40ec8174805f00840b78775005d05d69dd8192818f1c6c16486c0805f534c1c04021800e05c40c18fff02de1dd434987410e361c94391837f0a1e3cfc7a28f4122d23bdc06380210592279c31084af01e6370401780fb0d0621a4a24857f076e2d741fd8f3a80433ffc1c68021003a235434188690afe025c1db92b9008505c61c6816f0e4618e41018171042a35c20b8c203071a1d0416489e7095e1254011821f056105be0b78111094e48940b7c77d0e4a05bc3ba9283022905be0b786af0e821a942078645174e064416483411f6905be0b7848f024905be3be8775000e12243bf416d825a42b4aa04159800e2b8a0a9c00715b10136162804c8203022c03b40738c6e18a439f807301ae04020a7c2bf0e6a231446188a50f1218620a6c50520a2475c2cb81fb0745052e342832105561afa0a1c007200101de0038076826f001c56640e781ce04dc6728229199904de117822d1d25039e7548ef7045633e2050c11322d50186330868322560c7c0f0400780c2467c00389c680c3001c0508061026e28fc0a5855f03aa039a09bc1590ee6052a050c0a12ba20562085c19b0de64052050c03700c20534349813702a6001c1078a3f094a042c29c86750e7a2d5415d8527147a3eec050834d025204cc94f85ad145e281446f8306826f050c087836c8217050c0038a408143101c09b4061829a001c0a18a41000e01840a5877314923574050877120fd0286003810b0ee6292438191c90ee20a141e682830f36440459e82070d1a33dc22283f90141018637c8537000e12ec8cf80610a4e1acc7dd8045069a0d644e38a45146a1d6c32a820f029e230c5178037102e0cc428a85af2a6628143898a4680c3001c0308a0506ca0d9c51a80372a5228ba030c75509760184293853e80c31a4439e866b080a0184322821b026e008a0b5d38f0c79057e0b1845502bd057639591290249056e346815c82b3001c5244153800e28d20a6c10b000e290a0a5c0071499050e00390ab0ab6260209fc40f0d220b9209ecb2d15b5041e8a192dd1709039627985770ada05147b740558e0a0152053c975058a10da024c20d0fd610641194007800e1dc483f91010092039455d8527014d03960038771009241fc8cf960f196a001c3b887032c1e2cf41af874f06b2012483f8a690ec1029e3b8852515a502060ea80368093042c8cf89d9000e1dc438195d10a5e440459e8ae106b2357456e835f05a62a82003c0370102056c040919f02de012490a8049000e0204053834f01ca574415f919f158a033456b86f92ac6553c58b8a772c3e28543848ad306ea052c3598fb3076a349c0d28fc706190396ae8953702722b5cab18a76814f042caa18ad08103001c024919f0216029cae8808113b22b841a7867501ca2b7c0838ac70272557453c41078b46) (ReplayFast.packedGroup 6 0x45b425c82252776031c2198035022602840e6802f02661ccc03f427383fe0b9c086c3a305bd03c61788487091a049482d82f1090e123409282e70b261c8c8e389b70e36171492c85c9237609cc0788037021e058405581a5100503c6317838121820dfc485810d18e603c405842f185be0b9a177c1a9091a121c86086911fc645a414542eb9a5e27ca173c21503ba0b9601081c285c7061c2f581a285bf06a416ec1db006d08061008b4a83cb07940b6807685b3153c15a418988d2153c0c44057822e1d0402b824e85af02f464f40eb894e03aa16ac1f70b15002e01a800b09710b4e234931a84b71be429e86f113e1034656d8a9f220e29da00fc7770e7e07542a8825b003e03420bacd3902e9036e34980da82d705ac0ba408d811a05d2039c69300e500ee01d8174817f02fc0ba405f8d26017a0f2c69303c9052e0a58174859f444c0ba406180c205d2084c69302110b363499234859713fc0ba40bb817605d2164c68102e9020e041817481a7034c0ba407d80fa05d2037c06f02e9001e349800680f301e40ba406d80da05d2163c54102e90b162498174836306c40ba42c18d7a05d2035c06b02e909ee13d81748007000c0ba4247848e05d215cc5fd02e90ace256817485632c240ba42af892205d2156cd1902e90aae3128174855354540ba42a78d2633da151cbd502e90a861c98174853f11bc0ba429b855605d214cc69319210a5e6428174852b1a4ca1d42918d263052147c69323fd0a26adf817483731a4c0dc4287978e05d2138c27102e90a165e4817485070e5c0ba427f96c605d213cd63f02e909ce349966284df0c840ba426d95fa05d2135d2df02e909a6548817484cf420c0ba4265a88605d212ed57d02e9096e5e5817484b3544c0ba4255a42605d2129c86902e909464188174849f1fdc0ba424da76205d2125d28b02e9092694c8174848b1a4c9214243a22e05d211ed0a502e906de34981b684771a4c8244237a1ce05d211ac5c302e908ce86c81748463449c0ba422fa23605d2116d12b02e908ae28b8174845318240ba41a98d2606a210fc60302e908663ba8174842b1df40ba42118d6e05d2107c6af02e9082e353817484131a840ba42058d0a05d20fdc68302e907e6331817483ef19840ba41f58cba05d20f9c61302e907be308817483db1a4c15941eb854e05d20f4c6bb02e9079e24b817483c3123c0ba41df891205d20eec48302e907462458174839f0ab40ba402f8d2600ba0e3c6c302e907060e0818d021e071a0e0c1c1039e1df450b41cf83822eec50b41c78a5214b450a908d1421070606d81c1078628520e0c081144205d40c68a05021e036c7d389c51f6222cc7d086750f165564509914d140e1bec3ab85290a6a285c0bd81650156008c1e48b9681b702040ba835f031a036c4618789140a1a1c7d8834d138a09f423881c1142106961638022832f542401b418f844a18f20c1cad10a56056204ec3570139053e378814e81471b7c051408b8306022a068c77701a103e632680f881131b7c044406d8cc601b2035c21b00d505aea4c816a82b71cfc0ad417f8eee15320bcc64d251105ce39b817281c71e2439a8de501c505d60ba8179006e05ec0bf850b0aa6165c240852b157d062e39a8fb1255e22ca0c4c17b0569011e2b0804682f32b840bc817f95ae01c6aa1807082f314a40ba416da3d604a48b2416ba9de043ca4a836f0f161b7c10e87432a1a014c180902d0d5a1d24154913a82bb00dc088815282af28ac438892a828f11240b441318a0a004208fc1df0309023606c808c81af07e4aba408d81ae032c6a740878122023404340ebab2e0484075411dab0a231c46441018a9614044db84a50e0e58041e28101056a03bc192817c8203123409280ee81d348c400640d18aa2586a062c669042e0b1c96481a71f8209548ef40bf855e255a059c17d023d00ee3a18b5512421414083803b011e10e2053c52b13ad022e0988a4080eb15544618351241a428c7d74073842e19a459890212915017e0f281090566079c00640498a7214ec0c4403f8e6e083433b82950c9e3ec437894831176462c45e87eb0fe221bc36786f7032e08cc13787ed0d3e0124a02803f12f901764dc81588087128417340418e8e44743788a3a804f044405340258c1e06942e24011802203440128591096e036402080d70e42010c0d48ced086a009c0e14043803e1dd4570852d02e901060128591096e004406880d9086a1c8406b8041003e1dd455f404183322ae40d48ced0a522adc013c121278d009600880d90196142c0bc8025025e048406884b7086a12cc06b805d00be344401386c51aa2578c372816d197a01d2013c02714b2007c55f40278a3e02cc4d689ec804b47d48fe40118a1605fc03980250e32543401287210e4a1c64014850d025a0484097817f00e612dc0d485c30082246c0a38043002207dc22082ab03ae0c2c21a808b03860ae4013408b886a074c23881c2808712dc2e184b30086022c129820903a603a496483470232417c0ee83cb0189022e04585471f4e5504320816a8087170c02181f50a8e0a1c0c5850f216a0402021c5c30412010c07480bf0572029c28740e9a9e2071c07481568083048409684b3004a01040d484b30242147c05f410183ea0dec53887431736143a05fcc8b0385022e90c837a8083)))) (q (q (ReplayFast.packedGroup 6 0xfe045809b006e14d40bd802f0eaa00fc1ab84ed23be03fc55b81a50a7a2ad428590b7172d00fe0458037071600dc04581c10332026c303875500de533c4598fa120b22014518803f139900be0bd810f0e86526410e95c506de00bc0b194f70b2e03cc4b58b96813700dc04d835f0116043c3c5834b0dd202a426381c2815305ec045809b06be02dc087878b0172142c005956f015236145b240b981361d5440240b7821e1e2c85a80b68137022c3aa8037009e05ec05c835709da19a40628087013502e601b8fd5156e05ec045810f033201bc05c8b9f0c464aec29a853d0dea1bdc55a842b029a2a2205cc1990de2049a05bc11919820d1a027c08b0eaa06a40e1800d821e013c170836f0532568400640ad8de228f2055c19900de2e7a04ed14d1569022e01b80ab013a022cae68ab4811702ac7ea86f901162a6c0cc8ab7142214f446488c3102e28dc093408b8156022c7ea80ad01632ad429e8ab6815b02b401b408b806e02c404580aa816302740558a9b033201ec1628ab523f61be4250814f024d02b603d809c8157027401b8027038502765398a9b0332441c51e408b9faa2ada03fc53b0a7a2a1c7ea8a8480df28f43fc819880c3348412e405f8336333a02dc0e701b9012e0fb824900c1010e05886910b8a52f4977402d86a2022a015c1eb2ae500a64db80291b9a384406f803702d2058c065802b008600440164043806e05ec6e68f6f00223dcc878812d0982340c7b48423157210d48668fdb08f24b440dc82588057058c008803702d200a46e68e1101be3dcc072814700563da2016cf73005611247b4402b81f64d841ec84c109f500a601b816302f626dc9208163006e05a49ca8029158a03245634029805600a46c1402b897e00ac22480111eda20a4707402b89923834014c51315b614ec5684023835201da010c357004241a408b8215038500860e78217017e00a401082830e36082c16088e90242086410a874313ce04ac08a82a3016d00860f587430422086493f94e901aa477a009c1f90e8601bc06982ac8003008400980950cde008c00080050e560d4c8b4918d086a55ac31684070ab9008e01080950cde0a346f340018042000400980950e5e1ca4101916903520b4431680b880030004010823902b5008604a8021160224041d58494804300840dd4005800a142c0d44021873a00040ca834d0246333c0b74013a90a004c14987050e061c2408280950cde06a401084a9198e0ec424a825720b6080439840218e0609f40d487050e121b64082871d1156143c1bf88f91ef1004e000812f0e0a1c0c384800104fa048c0828095044e52140d4800d0482004c286871f0e3a0a94287837f1fc23b946838f2d1cde3de475980fd017a17cc5f640138e0a1c2466383b122d208ec398400184fa004c09381a90001004e6ae84a9092a056a000c08b0001003e00780d900564a0c2438125001e00ac94183a303fe03642438fe300b612040988023004240741c083850e86344c10e8691051602b4009809d001600ba015c00f028a008c06c813108f6008401582f705e60dac1ba82cd02f601dc41e804308fe025433781bb003607fc0268257035600b4a22404388f644a414a402b801e04ec9ca802300423ffc8b493bb00560dbc0bd829504fa017a015c14503b60dfc348957300ed003e0108fd700424074011800f005600dc4db8115054e0bdc1928729065a033c0948d148057003c0108023090a11fc0928485203a1e6c01b802b06de09f412280e88057105c860837f00ee089c04a88ab1516320416b8b58801f008480e802b07ee003c2428fe3024a00dc025837f008601da025c0210046003c1fb8485024a00dc82d8fe3005600341b78d130236012c218807f291606fa03fc743066e1ccc0b3404b86de026c19b890100bd003e010802b07ee008c148828f006e0584006871f021e01dc153822705b60bb4179804b063a329c66f8cc901ee003a025cb7f0095010e1099574804707840ef8125006e010c1b781e10042077c0e8806d297e07ec1268023026224fc1cc82a10971008e0ee8037008601b408781611b1e00840ee81d1006e010c0ef81e100da043c0b080ab03f60dbca5f824d2572112413691ab1a26067c221874303aa0c5c04d834d066a0cac03f924717c6036c06b839d0736008a06dcec501b9035e4b08a2b1256066c7d486f3296501fe38f804a8087010c0f081df0655010e010803703aa0dfc0ef826b008601fc02d82cb277655d203fc03717c652d40b881d503a20452021c1e103be00ac7f182792ae9008601087430c821cfc01a838106fe0c9c10180d6806b0c941d181a903be0784092402185ce0084192810c804303c41738043010206a4240871b00420cfc31e839504e602040d484810e4a00d2021c2e705be26dc173871b0e461ddc24390c106fe0bbc14082eb28890086243848d024a1ddc2c9802112160e02010c021090e123409282e70b2603c402194eb006d010e19b84810eee164c1c281670e660d5c0174021890e12347f180f105ce120413b8487091a04943bb8593136e0084391846906be34bc01b890b0e22036c112804300fe2a3a021c4690eee121c2468125090209dc112802103661c6c18b8adb039a18f415d8127159e2a0c57986f1008508960bb82e3151d031e1ff842880ff16fc29585ca806b) (ReplayFast.packedGroup 6 0x23c02c8223227d010e04085110032001c021804504fa014c240805513aa28fc3788fb106aa22cc7d08087168e454a043c0190902001c4f8909d0df62b2453a81cb078e05f488c4055803209f433a88150942230c09387890df2001c00c8fb10d0e0d348a580e3006e41b44e64053800e00d4563805d04b6290a022c081159e020401a8ae509420064a42808113c6001c8a58a4d0c3a2bb42d09483031628840b68a82808700dc04080350032001c13e855313b22b945638675102a230c3c4803d9f62290a01ac529000d001600386f11469000600c80370002154c240817b0b2e00142cd4001806e076c19481a900ee00dc0ed8019080a0ca4003864b0a5246345728001020a11a433a802d220e189c3f78a79142e1c4c9a5401f8d1a05fc00f4019800e0034295801900e200d45a48ad0806b00540034019800e00f4038800d014e00dc0038045007a01c4006801900aa049c7d888bb116621bc7d0804302f6001c33a864b158a47ec29a8053000a165c234958f0d3e17a4149803501a240b4b1b405380ee014c084405580e2070a011cad1161e2b1200cc055006e00f400c89212b9a008a00cc037008a01c40068007038614ac093854f14ee006468b4055807a01c400680070a56328201ec071001a001c979803d00e2001c325805514822a7c0688627142a084c01b8073800e192c93e88b31f4222ec437887d0c4e285433a837529f62b542d186f7213a347c29a8139158a130caf4947280ab001c028c52b001900f60228007007a00342958037021e45ac1ab94ef0382085ca4b807115a629dc82c81c3118e05ec43e80ff251e069402a8ad4807b0d5c03886691662014406283b30386142c01e405186ae0b0c8b280a100e6069c23b404580e2003456d80438a56001a01ec08702fa002c0898134806b1c2401a921e8033141c1af8adb165a08fc01b810f2b8205ec0b2900508920b6200ac52d0019001e00a8159000e0034038802e800f001c09b82dd02ee00540ac954f118a1be439b801902a61284022816f034632dc4ff8185032209f4045401985ba00540d4887f02aa01da00ac043006e05ec16e8177000e04dc04d85690df219d40d08193102a231c46288c3107621bc4248817002a154c048800d0c9a0ffc01e81030a1605bc169859700321a6c0f885e90152089c41e80ab031a03e40288bcd02f204741308263030a38dc69e84ed23be40bc22780a280a30dc402883e1262e031a055c1f104be02bc14e8d7b1a7a0f9c0618370815305ec0ce81b7248a53ac0c240918aa6005416e8177000e04dc33a8815118a2124463886f0fe205ec04d85690df206840c99485090252bc0ce859b0b2e06340db81ed0c9e1c9439087ed11260064723885b0d520f941b8401582f6154c00a800d0902446200ac2dd01560d7c0bb8007026e05ec01e81030716527408f400785ba05dc00a819d0c9e001c29a809102b2141c7ea8153006e05ec0a68597030e53f42468487001a02a41af80ab024a206a055c177035a014c0ec40a987fe1bdc2d1888f1f460614029818c8123001c16e81770a720242003c2dd02ee001c05580a902b102ae01b80070a0e05ec2a7859708d202b4a7e800c81170b740d481e4800f0b740bb8675000e1d5c84e86fb030e064401b8063229a047a003c8c710de022c0ac8015033a193c16e8177000e563c0c48036802b0b740bb8037002a0d7c85a811f00f606b200ac0370e0e0b740bb867501560564283817b0a9e0b642349485001a193441e814d0356061c82988c710de1a6c00a85e924b6068a056c64d05ba05dc33a95f1118e21bc003869a815700dca9b815305ba05dc29c80a9abe2022e463816f000e141416e8177185a21bc948800d173a068c0de86f30115026e29e80428123054c0ae8fb480873f540a94007810217a45c281a9000e440c0d191bf0bd6061a003c5e90a0a02045c291850352001c0bb8091075e55c425287070a0a061c04d918502de152c08096012b9a05ec0c8916920b60b6415e94cb0892010c0c6409d8a9641aa04dc1b5277a21ea048c0810bd214148c280070e0e068c04c87870bd64ef407a8186811705bc2da91d5073a06ec0ce407f8432085401b8ad102a62b6c0b58a9f005a290415f80d104862b5403f909d00f6033203fc1530de2231446187ff0f1214b488e800d181e2b4a037c5270019013e0ac8187251a054a01fc159005f149c0a9400d81022b0c0068036802707ac1ab874304a2393c8b28217017e0ac40098287059100363aa804f11861e24045802f06d600340b58199055e02b401f404f811600bc1b5835f001a05ac0e0804f20b2414c03f8a89047a2ad2017c08b021e00340b5875500de00bc4028535229a22d4058406f80de0244045800d02d64a5c0e0409181161bec37c809d14e501be0cc808b021e230c3c480ad01163e9c01f404f811600340b591d1038100fe0cc806f169e274a017c1990116043c7d3806f001a05ac0e0867d0eaa201451e8657229a1bc43658ab4801b022c01780371faa1d540d4800c805f022c01b810f0332026c3038737007e013c0bd802f06be0dac55b8b9f2be20d344628abb14e628f405581350df627fc04884a103c62ad2017c08b006e013c01f810f0332026c303864b0cea1d547d3806f01561b1c37c8ab5229a153c0178804807f00fc027c04f006d)) (q (ReplayFast.packedGroup 6 0x1bcc46382bf10fa071444f88af026e0ee40da8b97008606340308036808745d401b929b032100f60008215003100e600285290071008e000821500fe054c5698a4115aa187450a86510cf2189c8ba8a9f14ee1d0c00382c319422d540114039834606740b788bf009d00d60009543080a0774144826904ce0eac38993df008100c60fc82131ffa004a014c17b05c900960d680510069006e192802500360ec414440258126096200ec0010e4607bc014801d004900a60008723045609bc0f782290e4e0c943848569006200a418c829f163500c6000808d0f3500a639385d9013201d401e4025800209a2007c00103be0c640f081dd03a226dc1378029001e0514398927f0e5e083c25c87051fb60092014c00104de26dc9ca803102d200a4057804300ba0d2c0978d8f00b212e41a280b7073a0aeca748c69062e45a44d7806900d900960fd82a108ce009401c40098102002203ac08101d501ce040811e80db02040ab40698102027a033c0810285019604080cc80c702042b1405d81020aba02cc08110f10156040823e80a702040ec4051810201a2025c08103ad01160408114808702042874041810233f201ec0810acd00d60408180806702040bb402b81022932013c08113c5007e0408aec803b07dc102829b0296079c0e340198a520012009c205005500160028001006e004c4ec82c701020014000803702d60062009c081000a0004009803702d62a8400e801f15a22b940ac832f00ca230c33c875b15be14f411e8ac6803f02040028001003e306c01b8243004e07dc057807b0552114405d40278026070a00fc01315a20564002800105aa0142009c013006d00760408ae5000a000437d86f714f2090c56f401994f2290c5728159220e2a82009c08114862b940ac8001000a05ac5508027220e29e2002c037000a54dc040801914f2056452186f100262b7c50b8ae5000a2b1c05a80328033006424e8004803302040ac8ae5142e2a8400c80050002000a009c001000a000c04080131542285c57281590033461c4ec40138002001417089d900262b742d0808102b2196450b820d000a0444572867d0e6a006445d88b311123e841fe8401207a1be45634019807a0562009c7050571000e088855b0005001601b8013000a00640a88a78803302045728159220e290a002c013006e0014040803702b22b94550867d000e45344ec805d148629e432c86f10df657da009c03700260064550800713b1004e00980810652343c0ac8ac715a2285c37c853d0cfa1d7c4618817146e290a00cc013044e001433e81590cb201740098ad1158e14f437c8159283e290a00bc1fb0552091c052822f043e548414b401381022b92008c7430002004c11980110a160072008c013021e1e2c1c580f3002212dc0af40138002004c38c8019001a005c25b823480331d0c000824f067a063a00bc0370032060c20b803700020dac0ba801e802700dc1b5800102ea05ac00380130096005c006801f803e001c29380219942054a00fc00d004200d402086f30ca6007c000816b03822e1c0174041834614ac569403582de14ac520402194ee14a40c8401f8a4e2b6a00ec56704f6070a00cc001042a2efa00bc001045209fc0fa801880272efc1c58001002608a400b401983f60b3c06082aa802f00040c182670019004e5df800102d607040c1801304e20032009cae502b22b1c5218a7915be2b4468e853d094205ca004cadb0a5205da003c197000201b40038001050600048b591df0042004a003c21700020d5c05f81f909da0b0c8b58021056500160e08a0c80030064002887f000a002401b810f0102000400c80070c962b6c4eb8675002e29dc37d8ca114821bc47d8918b117608fc61680852b8206941d68ad31406475456a85e90d16028a00bc005071600da004c00504fa0062002c019000a0b7400b80010032001c56d8009035252144eb9187210a00da004c2dd0002005c0038009003e00740008adb206a1be42828ac4803f0b740008adb002e0064003864b027a2c1401b801f006a42748fd8ad500c62b1201ac8c30f1249f4520401f80f60334a578ad080130b740008adb002e002409e8b05006e290403b821300e50026004800105ba2b6c00b8c570002007c5628707000e29043968b55020e01d429a80888013000416e8adb002e001c1af801f158a1c1c520872d094a2e1403a80d1040e403437e85350011007e00080070df240d400ec8c30aaa290200bc001153e0064002c70f006d000600c8001006a010c5508005003e2aaa002c0010086015454e8045000e19d400c80351542001432591550a0228d455184a9230a0e7400b86d1003a273c0e9810a803b010c00080070c9600640028675008a00d45508055153a45545518501095246141ce80170dee2a9437d8a6f0762014c2888495003a0d340208b9f11760d7c5c58850803b02540338ead244607f400e80b2802f1b1c3ab834d03a6231c04a8495185a005c7564055808a001c33a8019006a00040218aa1000a192c02a4053808a001c33a80350002010c55080050032192c0298a9d00ab1be4363948503a5014e01a800100862a840bd80190a0e53f2022c019006a00040218aa10a6a14f454e803702f6120415a4043808602043838921020e06a402280ef0139011600c87430a0a12a45aa81a50226) (q (ReplayFast.packedGroup 5 0x4c001807f142a19f4002800b001e001c4eb86590022290401086f11f62462c5c388b30dee29dc7d08ad5229a018c8e84013803200160008005001a054c005800f007601ba008c00f0016004401b914d0049004601b80010016003c0068005229a05ac2948054801f002c01b8015001e010c012400f801e00dc0a8800a801f003c001800d0046005401b81530322002c00883171a89004600280090a72221c46288070df6002c2b081af01c20ba2007c015030900367dc800b806e000400b800d002202bc007817103f220f40f58013026606c469d800b201d003e0008017015e003400781f9107a07ac03582130062002c9a6400f801a011400880710012001400e804903a6006c0a4813b02823d7400785771ead006e000801103a600340228017040a00740018071004626cc00f80251732006c014401f8002000c00280971866083c0f481dd0836016a00bc00d002201c4002801d000601cc0158045004e074c00b8149003e012c04b40178002005a013c001004d00ae000801100e200140b8802784aa072200bc017039100360008027001a12dc1444027803a01c401f401f800201c4002800300460a5c0e440118002007403880110e860014017800d03ee0774127956b044211aa00ec001000601c40048005003200540038065158a01fc50a89d70df219f43ab88c30f123ec45204015800a005400c8071003a00b454f401d8002000c125801900e20024000807f142a2a7c8908ad2801300140048001081e07ec3a08033005600740068255049e0774144805700ce009c03c839d00be007a00ec0330a5a0012001c0050006007400081fb0a5a00340fb8253045a0a2412c826904ea086cb1082b7027d0076000800503920074134826703ba1014144821f1fb60102001c039000200dc00184f3000a07dc13381dd046207cc18c8b1a800700dc001800500a2014c01a8001082201ec0768715229a07ec019815302de06140c681870a721bdc450834d03a608dc41e8b0d1ab20f141e4804d04ca01f417f9239103900d60298035009e000c019800502a605bc0c88539057a1294023818710ea00f44624053806a04da028c0350ac204da027c025008604da012c001004a05ac0294043a29a01ec0394035800212ec021800d009e00d41428024809f000400184bb0086003420281dd0066001429d86f902a61d74250884b099e0ee402082688087000c01f403d900e226a01cc1c30007000c113803900ed00765c29143003a041a01cc11713f9000e000819d000600da011c001042a00140048001043e08a43908211041217a40118001042a00e4003803d034605bc0c3804f030a) (ReplayFast.packedGroup 0 0x2020c0008009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34970 : (runProg 6 (evenMask 217) (s34970,get4 s34970 0) p34970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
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
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h74 h78 h96 h103 h106 h110 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s34970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),Z5183,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z6430,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2696,Z7347,Z2696,Z2696⟩⟩,⟨⟨Z228,Z3793,Z228,Z228⟩,⟨Z1166,(R (R Z5441 u32 32) u96 96),Z1166,Z1166⟩,⟨(R u103 Z2058 103),(R Z6688 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2834 117),(R Z7478 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4312 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1379,Z5681,Z1379,Z1379⟩,⟨(R u106 Z2269 106),(R Z6847 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3015 57),(R Z7651 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z811,(R (R (R (R Z4939 u15 15) u32 32) u90 90) u96 96),Z811,Z811⟩,⟨(R Z1602 u96 96),Z6170,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2485,(R Z7036 u64 64),Z2485,Z2485⟩,⟨Z3317,(R Z7807 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6494,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z7402,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3833,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R Z1208 u32 32),(R (R Z5514 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z6756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,Z7514,Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z4439 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5822,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2345 u110 110),Z6905,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3095 124),Z7688,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z888,(R (R (R Z4990 u15 15) u32 32) u96 96),Z888,Z888⟩,⟨(R Z1734 u42 42),Z6234,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7209,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3690,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1113,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1113,Z1113⟩,⟨(R u103 Z2005 103),Z6549,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2750 117),Z7426,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R (R Z5596 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6786,Z2198,Z2198⟩,⟨Z2908,Z7558,Z2908,Z2908⟩⟩,⟨⟨Z737,(R (R Z4468 u32 32) u96 96),Z737,Z737⟩,⟨Z1490,Z5982,Z1490,Z1490⟩,⟨(R Z2424 u15 15),(R Z6945 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7736,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z943,(R Z5045 u15 15),Z943,Z943⟩,⟨Z1789,Z6314,Z1789,Z1789⟩,⟨Z2602,Z7248,Z2602,Z2602⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3754,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1130,(R Z5396 u90 90),Z1130,Z1130⟩,⟨(R u103 Z2026 103),Z6622,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2782 117),(R Z7452 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z493,(R (R Z4139 u32 32) u96 96),Z493,Z493⟩,⟨Z1349,(R (R Z5634 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2233,Z6818,Z2233,Z2233⟩,⟨(R u121 Z2939 121),(R Z7596 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z753,Z4651,Z753,Z753⟩,⟨Z1564,Z6046,Z1564,Z1564⟩,⟨(R u103 Z2445 103),(R Z6991 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3243,(R Z7767 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5125 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z6370,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z7292 u64 64),Z2661,Z2661⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,Z5215,Z1018,Z1018⟩,⟨(R u117 Z1905 117),Z6450,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2703 124),Z7360,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3799,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1177,Z5449,Z1177,Z1177⟩,⟨(R u103 Z2062 103),(R Z6712 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7493,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4356,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1387,Z5691,Z1387,Z1387⟩,⟨(R u124 Z2276 124),Z6856,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7664,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4960 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z6186,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z7190,Z2489,Z2489⟩,⟨Z3331,(R Z7831 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z5285,Z1087,Z1087⟩,⟨Z1947,Z6514,Z1947,Z1947⟩,⟨(R u117 Z2737 117),Z7409,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z321,Z3841,Z321,Z321⟩,⟨Z1215,(R (R Z5519 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6764,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2895,Z7522,Z2895,Z2895⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4444 u32 32) u96 96),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1447,Z5838,Z1447,Z1447⟩,⟨(R u46 Z2351 46),(R Z6916 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7696 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z903,(R Z5000 u15 15),Z903,Z903⟩,⟨(R Z1738 u42 42),Z6262,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7221,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1117,Z1117⟩,⟨(R u103 Z2010 103),Z6562,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2754 53),Z7432,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z5620 u32 32) u96 96),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2207,(R Z6792 u64 64),Z2207,Z2207⟩,⟨(R u57 Z2914 57),Z7568,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z741,Z4496,Z741,Z741⟩,⟨Z1498,Z5994,Z1498,Z1498⟩,⟨(R u103 Z2429 103),Z6956,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3199,Z7742,Z3199,Z3199⟩⟩,⟨⟨Z950,(R Z5080 u90 90),Z950,Z950⟩,⟨(R u103 Z1802 103),Z6326,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2610 u122 122),(R Z7256 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3763,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R Z5402 u90 90),Z1137,Z1137⟩,⟨Z2030,Z6642,Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z7456,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4196,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1364,(R (R Z5639 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2237,Z6823,Z2237,Z2237⟩,⟨(R u121 Z2943 121),Z7621,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z757,Z4668,Z757,Z757⟩,⟨Z1590,Z6061,Z1590,Z1590⟩,⟨Z2454,(R Z7008 u64 64),Z2454,Z2454⟩,⟨Z3259,Z7779,Z3259,Z3259⟩⟩,⟨⟨(R u4 Z982 4),Z5136,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6394,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z7299,Z2666,Z2666⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6466,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u124 Z2709 124),Z7367,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3806,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1181,Z5479,Z1181,Z1181⟩,⟨Z2067,Z6723,Z2067,Z2067⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7501,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4392,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1391,Z5794,Z1391,Z1391⟩,⟨Z2295,(R Z6862 u64 64),Z2295,Z2295⟩,⟨(R u121 Z3039 121),(R Z7672 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2499,Z7194,Z2499,Z2499⟩,⟨Z3353,(R Z7841 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3644,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R Z5315 u90 90),Z1098,Z1098⟩,⟨Z1966,Z6534,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z7414,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R Z1229 u96 96),Z5571,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2164 106),(R Z6778 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2900,Z7531,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4452 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1471,Z5903,Z1471,Z1471⟩,⟨(R u46 (R (R Z2371 u14 14) u42 42) 46),Z6934,(R u46 (R (R Z2371 u14 14) u42 42) 46),(R u46 (R (R Z2371 u14 14) u42 42) 46)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7710,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5028 u15 15),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u106 Z1749 106),Z6293,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2560,Z7230,Z2560,Z2560⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1122,(R Z5356 u90 90),Z1122,Z1122⟩,⟨(R u103 Z2014 103),(R Z6568 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2758 53),Z7436,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3922 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1303,(R (R Z5625 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2212,Z6800,Z2212,Z2212⟩,⟨(R u57 Z2922 57),Z7578,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z745,Z4608,Z745,Z745⟩,⟨Z1507,Z6010,Z1507,Z1507⟩,⟨(R u103 Z2435 103),Z6965,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3208 u110 110),Z7752,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z958,Z5107,Z958,Z958⟩,⟨Z1815,Z6342,Z1815,Z1815⟩,⟨Z2634,Z7265,Z2634,Z2634⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3780,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,Z5424,Z1156,Z1156⟩,⟨Z2046,Z6654,Z2046,Z2046⟩,⟨Z2805,Z7461,Z2805,Z2805⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z4236,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1370,(R (R Z5645 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2241,Z6831,Z2241,Z2241⟩,⟨(R u57 Z2953 57),Z7637,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4708,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1594,Z6078,Z1594,Z1594⟩,⟨Z2459,Z7014,Z2459,Z2459⟩,⟨(R u124 Z3291 124),(R Z7786 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z989 4),Z5163,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z6406,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,Z7314,Z2673,Z2673⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1928,Z6486,Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z7398,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨Z1192,Z5493,Z1192,Z1192⟩,⟨Z2073,Z6749,Z2073,Z2073⟩,⟨Z2878,Z7509,Z2878,Z2878⟩⟩,⟨⟨Z639,(R (R Z4424 u32 32) u96 96),Z639,Z639⟩,⟨Z1396,Z5806,Z1396,Z1396⟩,⟨Z2321,Z6875,Z2321,Z2321⟩,⟨(R u124 Z3084 124),Z7679,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z879,(R (R (R Z4985 u15 15) u32 32) u96 96),Z879,Z879⟩,⟨(R u65 Z1703 65),Z6222,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u110 110),(R Z7201 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R Z5332 u90 90),Z1104,Z1104⟩,⟨(R Z1974 u110 110),Z6541,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2745 117),Z7421,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3876,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),(R (R Z5591 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6782,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z2904,Z7550,Z2904,Z2904⟩⟩,⟨⟨Z733,(R (R Z4463 u32 32) u96 96),Z733,Z733⟩,⟨Z1476,Z5966,Z1476,Z1476⟩,⟨Z2404,Z6938,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7730,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z935,(R Z5036 u15 15),Z935,Z935⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨Z2583,Z7238,Z2583,Z2583⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3743,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R Z5383 u90 90),Z1126,Z1126⟩,⟨(R u103 Z2022 103),Z6602,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2762 53),Z7447,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4092 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1314 u10 10),(R (R Z5630 u32 32) u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2224,Z6810,Z2224,Z2224⟩,⟨(R u121 Z2935 121),Z7588,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z749,Z4632,Z749,Z749⟩,⟨(R u78 Z1536 78),(R Z6028 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u103 Z2441 103),Z6980,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3233 u64 64),Z7757,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z967,(R (R Z5120 u32 32) u96 96),Z967,Z967⟩,⟨(R u4 Z1827 4),Z6354,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R Z7277 u64 64),Z2649,Z2649⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3786,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,(R (R Z5436 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z2053 u39 39),(R Z6672 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2817 53),(R Z7473 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4287 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,(R (R Z5652 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2265 u42 42) u60 60),Z6839,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u57 Z3011 57),Z7644,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4922 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1598,(R Z6097 u64 64),Z1598,Z1598⟩,⟨(R u46 Z2467 46),(R Z7026 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u124 Z3301 124),(R Z7796 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u68 Z1004 68),Z5170,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z6414,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2691 u60 60),Z7337,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),Z5189,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z6442,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2697 124),Z7351,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3794,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1169,(R (R Z5442 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u103 Z2059 103),Z6702,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7480,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z599,(R (R Z4320 u32 32) u96 96),Z599,Z599⟩,⟨Z1381,Z5686,Z1381,Z1381⟩,⟨(R u106 Z2270 106),Z6853,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7659 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4940 u15 15) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),Z6174,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2486,Z7179,Z2486,Z2486⟩,⟨Z3319,Z7815,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3632,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u117 Z1069 117),Z5277,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1939 46),Z6502,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2732 53),Z7403,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z309,Z3835,Z309,Z309⟩,⟨Z1209,(R (R Z5515 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2102 57),Z6758,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2891,Z7516,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4440 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5827,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2346 u110 110),Z6906,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3096 124),Z7689,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z891,(R Z4994 u15 15),Z891,Z891⟩,⟨Z1735,Z6238,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7213,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1114,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨(R u103 Z2007 103),Z6550,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2751 117),Z7427,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),(R (R Z5597 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,Z6787,Z2200,Z2200⟩,⟨Z2909,(R Z7560 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z738,Z4484,Z738,Z738⟩,⟨Z1495,Z5986,Z1495,Z1495⟩,⟨(R (R Z2425 u15 15) u39 39),Z6947,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7738,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z944,(R Z5052 u15 15),Z944,Z944⟩,⟨(R Z1790 u39 39),Z6316,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2607 u122 122),Z7249,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3469⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3756,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1132,(R Z5397 u90 90),Z1132,Z1132⟩,⟨(R u103 Z2027 103),(R Z6626 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2783 117),Z7453,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4140 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1351,(R (R Z5636 u32 32) u96 96),Z1351,Z1351⟩,⟨Z2234,Z6819,Z2234,Z2234⟩,⟨(R u121 Z2940 121),Z7599,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z754,Z4652,Z754,Z754⟩,⟨Z1566,Z6050,Z1566,Z1566⟩,⟨Z2446,Z6992,Z2446,Z2446⟩,⟨Z3247,(R Z7768 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5126 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z6374,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,Z7293,Z2662,Z2662⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5218,Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6453,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2705,(R Z7361 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R Z254 u14 14),Z3800,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1178,Z5452,Z1178,Z1178⟩,⟨(R u103 Z2064 103),Z6714,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2845 117),Z7495,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4369 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1388,Z5692,Z1388,Z1388⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6857,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u121 Z3036 121),Z7665,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z6190,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2490,Z7191,Z2490,Z2490⟩,⟨Z3341,(R Z7832 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1088,Z5297,Z1088,Z1088⟩,⟨Z1954,Z6526,Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R Z7410 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u103 Z322 103),Z3854,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1218,(R (R Z5520 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u121 Z2121 121),Z6767,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2897,Z7525,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4445 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1450,Z5842,Z1450,Z1450⟩,⟨(R u46 Z2356 46),(R Z6931 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7699,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5021 u15 15),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u106 Z1743 106),Z6266,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3722,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1118,Z1118⟩,⟨(R u103 Z2011 103),Z6564,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2755 53),(R Z7433 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1290,(R (R Z5621 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2208,Z6795,Z2208,Z2208⟩,⟨(R u57 Z2917 57),Z7572,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z742,Z4508,Z742,Z742⟩,⟨Z1499,Z5998,Z1499,Z1499⟩,⟨(R u103 Z2432 103),Z6957,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7746,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z952,(R Z5081 u90 90),Z952,Z952⟩,⟨(R u103 Z1803 103),Z6330,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2611 u122 122),Z7259,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3775,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5407 u90 90),Z1146,Z1146⟩,⟨Z2042,Z6646,Z2042,Z2042⟩,⟨(R u117 Z2787 117),Z7458,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4204 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1367,(R (R Z5641 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2238,Z6826,Z2238,Z2238⟩,⟨(R u121 Z2944 121),(R Z7626 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨Z1591,Z6062,Z1591,Z1591⟩,⟨(R u46 Z2455 46),Z7009,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3260,(R Z7781 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z984 4),Z5137,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R Z6398 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z7301,Z2667,Z2667⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z6470,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z2710 124),(R Z7369 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3809,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1182,Z5481,Z1182,Z1182⟩,⟨Z2070,Z6725,Z2070,Z2070⟩,⟨Z2859,Z7503,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),Z4420,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1392,Z5795,Z1392,Z1392⟩,⟨(R u46 Z2299 46),Z6867,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3040 121),Z7675,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z859,(R (R (R Z4982 u15 15) u32 32) u96 96),Z859,Z859⟩,⟨(R u65 Z1692 65),Z6206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,Z7195,Z2500,Z2500⟩,⟨Z3355,(R Z7847 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3645,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z5325 u90 90),Z1100,Z1100⟩,⟨(R Z1971 u110 110),Z6536,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2742 117),Z7415,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R Z1230 u96 96),Z5586,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6779,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z2901,(R Z7538 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z4453 u32 32) u96 96),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1472,Z5914,Z1472,Z1472⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),Z6935,(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,⟨Z3105,Z7712,Z3105,Z3105⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5029 u15 15),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u106 Z1752 106),Z6294,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,Z7232,Z2576,Z2576⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,(R Z5357 u90 90),Z1123,Z1123⟩,⟨(R u103 Z2016 103),Z6570,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2759 53),Z7438,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4052 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z5626 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2219,Z6803,Z2219,Z2219⟩,⟨(R u57 Z2927 57),Z7582,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z746,Z4616,Z746,Z746⟩,⟨Z1509,Z6018,Z1509,Z1509⟩,⟨(R u103 Z2436 103),(R Z6970 u64 64),(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7753 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z961,(R (R Z5115 u32 32) u96 96),Z961,Z961⟩,⟨Z1818,(R Z6346 u64 64),Z1818,Z1818⟩,⟨Z2635,Z7266,Z2635,Z2635⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3782,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R (R Z5431 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2047,Z6662,Z2047,Z2047⟩,⟨(R u53 Z2807 53),Z7462,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z543 u73 73) u76 76),(R Z4256 u90 90),(R (R Z543 u73 73) u76 76),(R (R Z543 u73 73) u76 76)⟩,⟨Z1372,(R (R Z5646 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2242,Z6832,Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z7641,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4716,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1595,Z6082,Z1595,Z1595⟩,⟨Z2461,(R Z7015 u64 64),Z2461,Z2461⟩,⟨Z3292,Z7788,Z3292,Z3292⟩⟩,⟨⟨(R u4 Z990 4),Z5164,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z6409,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,Z7318,Z2678,Z2678⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1929 46),(R Z6490 u64 64),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2723 53),Z7399,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3828,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1198,(R (R Z5509 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2076,Z6750,Z2076,Z2076⟩,⟨(R Z2880 u64 64),Z7510,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z640,(R (R Z4433 u32 32) u96 96),Z640,Z640⟩,⟨Z1397,Z5816,Z1397,Z1397⟩,⟨Z2334,(R Z6882 u64 64),Z2334,Z2334⟩,⟨(R u124 Z3085 124),(R Z7681 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z882,(R (R (R Z4986 u15 15) u32 32) u96 96),Z882,Z882⟩,⟨Z1706,Z6226,Z1706,Z1706⟩,⟨(R Z2504 u110 110),Z7203,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z5334 u90 90),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z6544,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2747 117),Z7423,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5592 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2189,Z6783,Z2189,Z2189⟩,⟨Z2905,(R Z7551 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z734,(R (R Z4464 u32 32) u96 96),Z734,Z734⟩,⟨Z1479,Z5970,Z1479,Z1479⟩,⟨Z2407,Z6940,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7733,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z938,(R Z5040 u15 15),Z938,Z938⟩,⟨Z1773,Z6306,Z1773,Z1773⟩,⟨Z2585,Z7240,Z2585,Z2585⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3746,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z5389 u90 90),Z1127,Z1127⟩,⟨(R u103 Z2023 103),Z6606,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2763 53),Z7448,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4104 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1341,(R (R Z5631 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2225,Z6812,Z2225,Z2225⟩,⟨(R u121 Z2936 121),Z7589,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z750,Z4636,Z750,Z750⟩,⟨(R u78 Z1546 78),Z6034,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u103 Z2442 103),(R Z6981 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨(R Z3234 u64 64),(R Z7758 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z968,(R (R Z5121 u32 32) u96 96),Z968,Z968⟩,⟨(R u4 Z1828 4),Z6358,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z7281,Z2658,Z2658⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3787,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R (R Z5437 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z2055 u39 39),Z6678,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2819 53),Z7474,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4288 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1376,Z5673,Z1376,Z1376⟩,⟨(R (R Z2266 u42 42) u60 60),Z6842,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u57 Z3012 57),Z7646,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z788 78),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1599,(R Z6098 u64 64),Z1599,Z1599⟩,⟨(R u46 Z2469 46),Z7028,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u124 Z3302 124),Z7797,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u68 Z1006 68),Z5171,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z6418,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2692 u60 60),Z7341,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6446 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 Z2700 124),Z7354,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3795,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1172,Z5446,Z1172,Z1172⟩,⟨(R u103 Z2060 103),(R Z6706 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2836 117),(R Z7482 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4324,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1384,Z5687,Z1384,Z1384⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6854,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7660,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z833,(R (R Z4946 u15 15) u90 90),Z833,Z833⟩,⟨(R Z1604 u96 96),Z6178,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2487,Z7188,Z2487,Z2487⟩,⟨Z3323,(R Z7826 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,Z5281,Z1070,Z1070⟩,⟨(R u46 Z1941 46),Z6506,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u53 Z2735 53),Z7405,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u103 Z316 103),Z3837,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1211,(R (R Z5516 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6762,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2893,Z7520,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4441 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u124 Z1429 124),Z5831,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,Z6907,Z2347,Z2347⟩,⟨(R u124 Z3097 124),Z7691,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z894,(R Z4995 u15 15),Z894,Z894⟩,⟨(R Z1736 u42 42),Z6253,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7214 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3692,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1115,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1115,Z1115⟩,⟨(R u103 Z2008 103),Z6557,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2752 117),Z7428,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z6790,Z2202,Z2202⟩,⟨Z2910,(R Z7565 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨Z1496,Z5989,Z1496,Z1496⟩,⟨(R (R Z2426 u15 15) u39 39),Z6948,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3158,Z7739,Z3158,Z3158⟩⟩,⟨⟨Z945,(R (R Z5060 u32 32) u96 96),Z945,Z945⟩,⟨(R u103 Z1796 103),Z6318,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2608 u122 122),Z7251,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3470⟩⟩,⟨⟨⟨Z175,Z3757,Z175,Z175⟩,⟨Z1134,(R Z5398 u90 90),Z1134,Z1134⟩,⟨(R u103 Z2028 103),Z6630,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2784 117),Z7454,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4164,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1358,(R (R Z5637 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2235,Z6820,Z2235,Z2235⟩,⟨(R u121 Z2941 121),(R Z7604 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z755,Z4656,Z755,Z755⟩,⟨Z1568,Z6054,Z1568,Z1568⟩,⟨(R u103 Z2447 103),Z6999,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3257,Z7770,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z978 4),Z5130,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),Z6378,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z7297,Z2663,Z2663⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6454,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u124 Z2706 124),Z7363,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3801,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1179,Z5473,Z1179,Z1179⟩,⟨(R u103 Z2065 103),Z6716,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7499,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4372 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6860,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u121 Z3037 121),(R Z7666 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4967 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),Z6193,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2497,Z7192,Z2497,Z2497⟩,⟨Z3351,Z7834,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3641,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z5303,Z1090,Z1090⟩,⟨Z1962,(R Z6532 u64 64),Z1962,Z1962⟩,⟨(R u117 Z2739 117),Z7412,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3861,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1221,Z5559,Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z6773,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,Z7528,Z2898,Z2898⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z4448 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1452,Z5846,Z1452,Z1452⟩,⟨(R u46 Z2362 46),Z6932,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7704 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R Z913 u66 66),(R Z5022 u15 15),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1744,Z6270,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7227,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1119,Z1119⟩,⟨(R u103 Z2012 103),(R Z6565 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2756 53),Z7434,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3910 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R (R Z5623 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2209,Z6797,Z2209,Z2209⟩,⟨(R u57 Z2918 57),Z7576,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z743,Z4512,Z743,Z743⟩,⟨Z1500,Z6002,Z1500,Z1500⟩,⟨Z2433,(R Z6958 u64 64),Z2433,Z2433⟩,⟨(R Z3206 u122 122),(R Z7747 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z954,(R (R Z5089 u32 32) u96 96),Z954,Z954⟩,⟨Z1805,Z6337,Z1805,Z1805⟩,⟨Z2613,Z7262,Z2613,Z2613⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3776,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R Z5411 u90 90),Z1151,Z1151⟩,⟨Z2044,(R Z6650 u64 64),Z2044,Z2044⟩,⟨(R u117 Z2788 117),Z7459,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z538,Z4220,Z538,Z538⟩,⟨Z1368,(R (R Z5642 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2239,Z6827,Z2239,Z2239⟩,⟨(R (R u121 Z2945 121) u122 122),Z7633,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4688,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1592,Z6070,Z1592,Z1592⟩,⟨(R u46 Z2456 46),Z7010,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3261,Z7782,Z3261,Z3261⟩⟩,⟨⟨(R u4 Z986 4),Z5157,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R Z6400 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z7305,Z2669,Z2669⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z6474,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2715,Z7371,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z274 78),Z3823,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1186,Z5483,Z1186,Z1186⟩,⟨Z2071,Z6729,Z2071,Z2071⟩,⟨Z2866,Z7504,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4421 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1393,Z5796,Z1393,Z1393⟩,⟨(R u46 Z2304 46),Z6872,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z3041 121),Z7676,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z864,(R (R (R Z4983 u15 15) u32 32) u96 96),Z864,Z864⟩,⟨(R u65 Z1694 65),Z6210,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u110 110),Z7196,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3357,(R Z7848 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1101,Z1101⟩,⟨(R Z1972 u110 110),Z6537,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2743 117),Z7417,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1232 u96 96),(R (R Z5589 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6780,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2902,Z7540,Z2902,Z2902⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4456 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1474,Z5954,Z1474,Z1474⟩,⟨Z2401,Z6936,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7716,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z917,(R Z5034 u15 15),Z917,Z917⟩,⟨(R u106 Z1755 106),Z6295,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2581,Z7236,Z2581,Z2581⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3732,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,(R Z5361 u90 90),Z1124,Z1124⟩,⟨(R u103 Z2018 103),Z6578,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2760 53),Z7442,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1311 u10 10),(R (R Z5627 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2220,Z6804,Z2220,Z2220⟩,⟨(R u57 Z2928 57),Z7586,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z747,Z4624,Z747,Z747⟩,⟨Z1518,Z6022,Z1518,Z1518⟩,⟨(R u103 Z2438 103),Z6972,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3211,Z7754,Z3211,Z3211⟩⟩,⟨⟨Z964,(R (R Z5118 u32 32) u96 96),Z964,Z964⟩,⟨(R u4 Z1822 4),(R Z6348 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z7269,Z2639,Z2639⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3783,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,(R (R Z5434 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2050,Z6666,Z2050,Z2050⟩,⟨(R u53 Z2808 53),Z7466,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1373,(R (R Z5648 u32 32) u96 96),Z1373,Z1373⟩,⟨(R (R Z2263 u42 42) u60 60),Z6833,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z2999,(R Z7642 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4732,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1596,Z6090,Z1596,Z1596⟩,⟨Z2463,Z7020,Z2463,Z2463⟩,⟨(R u124 Z3295 124),(R Z7790 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u68 Z999 68),Z5165,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z6410,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,(R Z7319 u64 64),Z2679,Z2679⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5243 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R Z6492 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2725 53),Z7400,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3829,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1203 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2082,Z6752,Z2082,Z2082⟩,⟨(R Z2881 u64 64),(R Z7511 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z641,(R (R Z4436 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1415 u32 32),Z5817,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2342 u110 110),Z6902,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3086 124),(R Z7686 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z885,(R (R (R Z4987 u15 15) u32 32) u96 96),Z885,Z885⟩,⟨Z1712,(R Z6230 u64 64),Z1712,Z1712⟩,⟨(R Z2506 u110 110),Z7204,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3677,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1108,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1108,Z1108⟩,⟨(R Z1976 u110 110),Z6545,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2748 117),Z7424,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3879,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R (R Z5593 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6784,Z2194,Z2194⟩,⟨Z2906,Z7555,Z2906,Z2906⟩⟩,⟨⟨Z735,(R (R Z4465 u32 32) u96 96),Z735,Z735⟩,⟨Z1484,Z5974,Z1484,Z1484⟩,⟨Z2413,Z6943,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7734,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z940,(R Z5041 u15 15),Z940,Z940⟩,⟨(R Z1787 u39 39),Z6309,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2598,Z7242,Z2598,Z2598⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3750,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,(R Z5390 u90 90),Z1128,Z1128⟩,⟨(R u103 Z2024 103),Z6610,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2780 117),Z7450,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z384,(R Z4116 u15 15),Z384,Z384⟩,⟨Z1346,(R (R Z5632 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2228,Z6816,Z2228,Z2228⟩,⟨(R u121 Z2937 121),Z7591,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z751,Z4644,Z751,Z751⟩,⟨(R (R Z1548 u90 90) u96 96),Z6038,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2443,Z6984,Z2443,Z2443⟩,⟨(R Z3235 u64 64),Z7760,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z969,(R (R Z5122 u32 32) u96 96),Z969,Z969⟩,⟨(R u4 Z1831 4),Z6361,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,(R Z7286 u64 64),Z2659,Z2659⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3789,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1164,(R (R Z5438 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2056,Z6682,Z2056,Z2056⟩,⟨(R u53 Z2821 53),Z7476,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4291 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1377,Z5675,Z1377,Z1377⟩,⟨(R Z2267 u60 60),Z6845,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3013 57),Z7649,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4925 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1600 u96 96),(R Z6099 u64 64),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2472,(R Z7030 u64 64),Z2472,Z2472⟩,⟨(R u124 Z3307 124),Z7801,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u68 Z1008 68),Z5177,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨Z2693,(R Z7342 u64 64),Z2693,Z2693⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z5209 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z6448 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2701 124),Z7356,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z251,Z3797,Z251,Z251⟩,⟨Z1176,Z5447,Z1176,Z1176⟩,⟨(R u103 Z2061 103),(R Z6710 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2843 117),(R Z7487 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4344,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1386,Z5688,Z1386,Z1386⟩,⟨(R u124 Z2274 124),(R Z6855 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7661,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4953 u15 15) u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z6182,Z1659,Z1659⟩,⟨Z2488,Z7189,Z2488,Z2488⟩,⟨Z3325,Z7830,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨(R u46 Z1942 46),Z6510,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2736 53),Z7408,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3839,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1212,(R (R Z5517 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6763 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2894,(R Z7521 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z4443 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5837,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u46 Z2350 46),Z6909,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3098 124),Z7695,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z897,(R Z4998 u15 15),Z897,Z897⟩,⟨(R Z1737 u42 42),Z6254,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7217,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3696,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1116,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1116,Z1116⟩,⟨(R u103 Z2009 103),Z6561,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2753,Z7431,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),Z3884,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R Z5618 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z6791,Z2204,Z2204⟩,⟨Z2911,Z7567,Z2911,Z2911⟩⟩,⟨⟨Z740,Z4492,Z740,Z740⟩,⟨Z1497,Z5990,Z1497,Z1497⟩,⟨Z2428,Z6951,Z2428,Z2428⟩,⟨(R Z3180 u64 64),(R Z7740 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z948,(R (R (R Z5075 u32 32) u90 90) u96 96),Z948,Z948⟩,⟨(R u103 Z1797 103),Z6322,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2609,Z7255,Z2609,Z2609⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3760,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R Z5401 u90 90),Z1135,Z1135⟩,⟨(R u103 Z2029 103),Z6634,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2785 117),Z7455,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z4188,Z517,Z517⟩,⟨Z1363,(R (R Z5638 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2236,Z6821,Z2236,Z2236⟩,⟨(R u121 Z2942 121),Z7606,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z756,Z4660,Z756,Z756⟩,⟨Z1571,Z6058,Z1571,Z1571⟩,⟨Z2450,(R Z7000 u64 64),Z2450,Z2450⟩,⟨Z3258,(R Z7775 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z980 4),Z5131,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6382,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,Z7298,Z2665,Z2665⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),Z5228,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6462,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u124 Z2707 124),Z7365,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3803,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1180,Z5476,Z1180,Z1180⟩,⟨(R u103 Z2066 103),Z6719,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2847 117),(R Z7500 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4376,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1390,Z5790,Z1390,Z1390⟩,⟨(R u124 Z2285 124),Z6861,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3038 121),Z7671,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4972 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),Z6194,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2498,Z7193,Z2498,Z2498⟩,⟨Z3352,(R Z7836 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3642,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1093,Z1093⟩,⟨Z1963,Z6533,Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z7413,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u103 Z327 103),Z3866,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1224,Z5564,Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2899,(R Z7530 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4449 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1469,Z5855,Z1469,Z1469⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6933,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7706,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5023 u15 15),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u106 Z1746 106),Z6286,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7228,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3726,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1121,(R Z5355 u90 90),Z1121,Z1121⟩,⟨(R u103 Z2013 103),(R Z6566 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2757 53),Z7435,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3914,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1301,(R (R Z5624 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2210,Z6798,Z2210,Z2210⟩,⟨(R u57 Z2920 57),(R Z7577 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z744,Z4596,Z744,Z744⟩,⟨Z1505,Z6006,Z1505,Z1505⟩,⟨Z2434,Z6963,Z2434,Z2434⟩,⟨(R (R Z3207 u110 110) u122 122),Z7748,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z956,(R (R Z5102 u32 32) u96 96),Z956,Z956⟩,⟨(R u103 Z1808 103),Z6338,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2623,(R Z7264 u64 64),Z2623,Z2623⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3778,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,(R (R Z5418 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2045,(R Z6652 u64 64),Z2045,Z2045⟩,⟨(R u117 Z2789 117),(R Z7460 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z540 u73 73) u76 76),Z4224,(R (R Z540 u73 73) u76 76),(R (R Z540 u73 73) u76 76)⟩,⟨Z1369,(R (R Z5643 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2240,(R Z6828 u64 64),Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z7635,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4704,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1593,Z6074,Z1593,Z1593⟩,⟨(R u46 Z2458 46),Z7013,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3263,Z7784,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z987 4),Z5158,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6402,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,Z7312,Z2672,Z2672⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6482,Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z7386,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z277 u66 66),Z3826,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1189,Z5489,Z1189,Z1189⟩,⟨Z2072,(R Z6730 u64 64),Z2072,Z2072⟩,⟨Z2872,Z7506,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4423 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1394,Z5802,Z1394,Z1394⟩,⟨Z2306,(R Z6873 u64 64),Z2306,Z2306⟩,⟨(R u124 Z3083 124),(R Z7677 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z875,(R (R (R Z4984 u15 15) u32 32) u96 96),Z875,Z875⟩,⟨(R u65 Z1700 65),Z6214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u110 110),Z7200,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R Z5331 u90 90),Z1103,Z1103⟩,⟨Z1973,Z6538,Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z7420,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3875,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1233 u96 96),(R (R Z5590 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6781,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z2903,Z7544,Z2903,Z2903⟩⟩,⟨⟨Z732,(R (R Z4461 u32 32) u96 96),Z732,Z732⟩,⟨Z1475,Z5962,Z1475,Z1475⟩,⟨Z2402,Z6937,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7721,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z928,(R Z5035 u15 15),Z928,Z928⟩,⟨(R Z1761 u66 66),Z6298,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2582,(R Z7237 u64 64),Z2582,Z2582⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,(R Z5382 u90 90),Z1125,Z1125⟩,⟨(R u103 Z2021 103),(R Z6600 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2761 53),Z7445,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1313 u10 10),(R (R Z5628 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2222,(R Z6805 u64 64),Z2222,Z2222⟩,⟨(R u57 Z2929 57),(R Z7587 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z748,Z4628,Z748,Z748⟩,⟨(R u78 Z1534 78),(R Z6026 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2440,Z6976,Z2440,Z2440⟩,⟨(R Z3232 u64 64),Z7756,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z966,(R (R Z5119 u32 32) u96 96),Z966,Z966⟩,⟨(R u4 Z1825 4),Z6350,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z7270,Z2648,Z2648⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3784,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R (R Z5435 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2052 u39 39),(R Z6670 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2810 53),Z7472,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1374,(R (R Z5649 u32 32) u96 96),Z1374,Z1374⟩,⟨(R Z2264 u42 42),Z6837,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3010 57),Z7643,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4908 u15 15) u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1597,Z6094,Z1597,Z1597⟩,⟨(R u46 Z2465 46),(R Z7021 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u124 Z3296 124),(R Z7795 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u68 Z1002 68),Z5167,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z6412,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2690 u60 60),Z7335,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1935 46),Z6493,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2726 53),Z7401,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3830,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1207 u32 32),(R (R Z5513 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z7512,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z651 u73 73),(R (R Z4437 u32 32) u96 96),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R Z1418 u60 60),Z5821,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2344 u110 110),Z6904,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 Z3088 124),(R Z7687 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z887,(R (R (R Z4989 u15 15) u32 32) u96 96),Z887,Z887⟩,⟨Z1724,(R Z6232 u64 64),Z1724,Z1724⟩,⟨Z2507,Z7207,Z2507,Z2507⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1110,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1110,Z1110⟩,⟨(R u103 Z2004 103),Z6546,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2749 117),Z7425,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R (R Z5594 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6785,Z2196,Z2196⟩,⟨Z2907,(R Z7556 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z736,(R (R Z4467 u32 32) u96 96),Z736,Z736⟩,⟨Z1485,Z5978,Z1485,Z1485⟩,⟨(R (R Z2423 u15 15) u39 39),Z6944,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7735,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z941,(R Z5042 u15 15),Z941,Z941⟩,⟨(R Z1788 u39 39),Z6310,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2599,Z7246,Z2599,Z2599⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3753,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z5395 u90 90),Z1129,Z1129⟩,⟨(R u103 Z2025 103),Z6618,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2781 117),Z7451,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4137 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R (R Z5633 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2230,(R Z6817 u64 64),Z2230,Z2230⟩,⟨(R u121 Z2938 121),Z7595,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z752,Z4648,Z752,Z752⟩,⟨Z1553,Z6042,Z1553,Z1553⟩,⟨(R u103 Z2444 103),Z6990,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3237,(R Z7762 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z970,(R (R Z5123 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1833 4),Z6362,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R Z7291 u64 64),Z2660,Z2660⟩,Z3501⟩⟩,⟨⟨⟨Z225,Z3792,Z225,Z225⟩,⟨Z1165,(R (R Z5439 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u103 Z2057 103),(R Z6686 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2833 117),Z7477,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4309 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1378,Z5680,Z1378,Z1378⟩,⟨(R (R Z2268 u42 42) u60 60),Z6846,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u57 Z3014 57),Z7650,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4933 u15 15),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1601 u96 96),(R Z6100 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2479 u64 64),(R Z7035 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3314 u96 96),Z7806,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u68 Z1010 68),Z5179,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6426,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2694 124),Z7345,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34970 ok34970)
