import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s13504 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 792710506539778060) (lf 155659) (lf 155659)) (lf 33538661720085) (lf 53332690051153) (lf 3449251)) (node (node (lf 7600842271574514024582) (lf 7305604289999667413014) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 34638576148511) (lf 7584194605) (lf 113261912113206)) (node (node (lf 120409073901723) (lf 8560136023695180660784) (lf 120409073901723) (lf 120409073901723)) (lf 15638143177) (lf 2089087) (lf 783713204097630238)) (node (lf 7046897705) (lf 48933972254741) (lf 3473723) (lf 1144016568389894202))) (node (node (node (lf 1613957) (lf 6936651389728249266190) (lf 1613957) (lf 1613957)) (lf 1515577) (lf 1876069) (lf 17046683653)) (node (node (lf 11879456909) (lf 7674638250666331865110) (lf 11879456909) (lf 11879456909)) (lf 1144019320927797406) (lf 7449927727) (lf 139650460008506)) (node (node (lf 52231030431771) (lf 7969876246530466807864) (lf 52231030431771) (lf 52231030431771)) (lf 100344827939109294114947140) (lf 925793) (lf 94565516869676)) (node (lf 12550758563) (lf 103972048137830297584074776) (lf 3440975) (lf 963882477960216652))) (node (node (node (lf 1646745) (lf 720654012013346830) (lf 1646745) (lf 1646745)) (lf 105015911211163) (lf 1908841) (lf 119857371365406)) (node (node (lf 98966248267908) (lf 7010555466210603302938) (lf 98966248267908) (lf 98966248267908)) (lf 13356277955) (lf 8121131093) (lf 917588)) (node (node (lf 1318945) (lf 972891875030270032) (lf 1318945) (lf 1318945)) (lf 44535523106831) (lf 3211535) (lf 95665028497454)) (node (lf 1433647) (lf 120960977551514) (lf 3473755) (lf 123152819290196))) (node (node (node (lf 9887652990688889487364) (lf 5682272796012252938260) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 139100905971885) (lf 909387) (lf 138550008840236)) (node (node (lf 12416393367) (lf 8560136014899087638560) (lf 12416393367) (lf 12416393367)) (lf 4899528773) (lf 2039929) (lf 139653010145376)) (node (lf 88255274414891845003001860) (lf 62128917192781) (lf 3457325) (lf 9150548929844295155764)) (node (lf 7583703087) (lf 69825498701911) (lf 3539303) (lf 9298194966416557129828)))) (node (node (node (node (lf 1335435) (lf 8117396131735627300876) (lf 1335435) (lf 1335435)) (lf 103915996881045) (lf 6510288977) (lf 3416479)) (node (node (lf 5435957263) (lf 8559982887014198624278) (lf 5435957263) (lf 5435957263)) (lf 105015911309487) (lf 7315497005) (lf 126456051843126)) (node (node (lf 981886983952621706) (lf 7674728336952530599984) (lf 981886983952621706) (lf 981886983952621706)) (lf 6107521035) (lf 1040509) (lf 963857189192777758)) (node (lf 11879653541) (lf 52232775721031) (lf 3375425) (lf 1008908578629353530))) (node (node (node (lf 581639) (lf 675618015739559950) (lf 581639) (lf 581639)) (lf 101717107974313) (lf 107598678076773038304280612) (lf 1144014369366392839)) (node (node (lf 1543675923) (lf 828744801116946454) (lf 1543675923) (lf 1543675923)) (lf 516129) (lf 17114718383) (lf 136353133035596)) (node (node (lf 88521357615247) (lf 936849883871707192) (lf 88521357615247) (lf 88521357615247)) (lf 121509793849485) (lf 3416479) (lf 1026915280557473836)) (node (lf 26941055082509) (lf 1117015867454570648) (lf 3375445) (lf 9298276018015710412876))) (node (node (node (lf 1812045835) (lf 7674638246268285353998) (lf 1812045835) (lf 1812045835)) (lf 104466155389082) (lf 62129454243913) (lf 136350046027806)) (node (node (lf 7895918115861830975622) (lf 855768597904474138) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 55531042086981) (lf 7852564533) (lf 119861129461846)) (node (lf 123705863954577) (lf 100949364644900102929465414) (lf 3162391) (lf 9298140893534214635566)) (node (lf 91277957943850287122169894) (lf 53332555817037) (lf 3277151) (lf 139646433362004))) (node (node (node (lf 7527046280383705464964) (lf 7674638249566820237332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1564735) (lf 614443) (lf 136351119769646)) (node (node (lf 14563877013) (lf 792723700679311396) (lf 14563877013) (lf 14563877013)) (lf 7047028805) (lf 136904835801273) (lf 139653278580836)) (node (lf 56628540203047) (lf 123709085573265) (lf 3457327) (lf 1144014369366638646)) (node (lf 97318457409704) (lf 52232909938767) (lf 3457387) (lf 1135033558256975974)))) (node (node (node (node (lf 7158066364012550996100) (lf 8560226075896518934540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103366241058964) (lf 123709622460577) (lf 3383707)) (node (node (lf 3288604689) (lf 7231844335302459260950) (lf 3288604689) (lf 3288604689)) (lf 140200551866543) (lf 16980484301) (lf 112162668904506)) (node (node (lf 18144022454287) (lf 8117504237917893689392) (lf 18144022454287) (lf 18144022454287)) (lf 14698537163) (lf 8389599345) (lf 783720900679024684)) (node (lf 15637815465) (lf 12617996333166656897046) (lf 3342661) (lf 9371981919621785370682))) (node (node (node (lf 1630343) (lf 7674539167076483022862) (lf 1630343) (lf 1630343)) (lf 1116994424628740248) (lf 1062977070777794724) (lf 94568603549726)) (node (node (lf 10403094675) (lf 8560226081394077073430) (lf 10403094675) (lf 10403094675)) (lf 3825606689) (lf 7584161841) (lf 117661569302606)) (node (node (lf 105014032031895) (lf 936853182406590526) (lf 105014032031895) (lf 105014032031895)) (lf 121509793800333) (lf 3178761) (lf 9150620983040286703660)) (node (lf 90673421238059478307651596) (lf 52233044189211) (lf 3408215) (lf 9150611994532729618510))) (node (node (node (lf 10403029131) (lf 846754801579950094) (lf 10403029131) (lf 10403029131)) (lf 8389107771) (lf 136904835916005) (lf 100067101294636)) (node (node (lf 2214797335) (lf 1044919782925385754) (lf 2214797335) (lf 2214797335)) (lf 1026932878649892996) (lf 2040023) (lf 138552827412566)) (node (lf 123156108083344) (lf 113813078204559) (lf 3490079) (lf 1144009971320356910)) (node (lf 105015105872015) (lf 68725718556749) (lf 3391845) (lf 1035945569556414550))) (node (node (node (lf 81604190059559036492267526) (lf 8117396136133673811988) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 8523341883) (lf 1941675) (lf 117659824472116)) (node (node (lf 1269787) (lf 8560081975002093977638) (lf 1269787) (lf 1269787)) (lf 99135754527527676485877828) (lf 1007707) (lf 16643981424)) (node (lf 8486322024707295297670) (lf 941365585509941392) (lf 3522869) (lf 9150620988537844842550)) (node (lf 3691421747) (lf 52232909873183) (lf 3482023) (lf 114355853836368)))) (node (node (node (node (lf 565253) (lf 5682272792713718054926) (lf 565253) (lf 565253)) (lf 105015777091735) (lf 123709555343520) (lf 1089648)) (node (node (lf 10805715087) (lf 8560009908611962896406) (lf 10805715087) (lf 10805715087)) (lf 140200551768223) (lf 7584211047) (lf 119859250413626)) (node (node (lf 52229017165839) (lf 1044931877553291312) (lf 52229017165839) (lf 52229017165839)) (lf 51132727140421) (lf 1024097) (lf 837764096207568940)) (node (lf 3959808043) (lf 1777753) (lf 3375437) (lf 9150512914241415659596))) (node (node (node (lf 1253521) (lf 6936696425724523053070) (lf 1253521) (lf 1253521)) (lf 94905178124558541550600218) (lf 13208364209916567371814) (lf 112160789856286)) (node (node (lf 46732801155093) (lf 8117288053041151606810) (lf 46732801155093) (lf 46732801155093)) (lf 11806195463340117327904) (lf 811059) (lf 139651802185806)) (node (node (lf 855771900802187414) (lf 936856480941473860) (lf 855771900802187414) (lf 855771900802187414)) (lf 8707854109071898132620) (lf 3326217) (lf 9150404811357684154414)) (node (lf 97318390243469) (lf 104576584816600607743361050) (lf 3277145) (lf 9372062995410194464846))) (node (node (node (lf 11476787339) (lf 882783598598979598) (lf 11476787339) (lf 11476787339)) (lf 8389107757) (lf 1117020816129425576) (lf 117659287601196)) (node (node (lf 5972893717) (lf 792721501656055840) (lf 5972893717) (lf 5972893717)) (lf 98531217821735768226848774) (lf 2089143) (lf 138553095848026)) (node (lf 11476983971) (lf 1071971074416623758) (lf 3277089) (lf 7527109350565335220276)) (node (lf 8781505959783715651726) (lf 139103322218701) (lf 3539301) (lf 1135026961187209306))) (node (node (node (lf 6420178585566483398790) (lf 8560226080294565445652) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4228243487) (lf 130857723052202) (lf 138550545711156)) (node (node (lf 10404224882845061103626) (lf 7674674293757002055728) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 14027399365) (lf 16980476124) (lf 139654620758136)) (node (lf 7046766631) (lf 6107603027) (lf 3522871) (lf 9371864826031473524794)) (node (lf 1482805) (lf 69825364418591) (lf 3473779) (lf 738667311011233804))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8560081960708442816524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 93091568025198314593337380) (lf 53332690018385) (lf 3187075)) (node (node (lf 1140973581) (lf 7674539171474529533974) (lf 1140973581) (lf 1140973581)) (lf 69823216705591) (lf 7315693645) (lf 12214501430)) (node (node (lf 837756402512576650) (lf 7674701315354766327856) (lf 837756402512576650) (lf 837756402512576650)) (lf 5302231115) (lf 8523735135) (lf 837756399626174494)) (node (lf 11342766245) (lf 51132995510293) (lf 3506491) (lf 963872582355566650))) (node (node (node (lf 122887) (lf 7231799294908138962958) (lf 122887) (lf 122887)) (lf 3825655861) (lf 59930430971941) (lf 17046741118)) (node (node (lf 14026940557) (lf 792716004097916950) (lf 14026940557) (lf 14026940557)) (lf 4228325425) (lf 8523735119) (lf 13690896460)) (node (node (lf 52228882882575) (lf 8117450199120411656248) (lf 52228882882575) (lf 52228882882575)) (lf 100344827939109294114947084) (lf 3162371) (lf 1144008871808499756)) (node (lf 1417261) (lf 136904298930391) (lf 3457359) (lf 9150548943038434689100))) (node (node (node (lf 1646761) (lf 8560009904213916385294) (lf 1646761) (lf 1646761)) (lf 104466222637226) (lf 62129454243941) (lf 123155906297886)) (node (node (lf 1237015) (lf 7674638252865355120666) (lf 1237015) (lf 1237015)) (lf 13624713411) (lf 8121131061) (lf 16643981396)) (node (node (lf 6509830175) (lf 8560280156475442823248) (lf 6509830175) (lf 6509830175)) (lf 61029271347279) (lf 3260687) (lf 963865985285799982)) (node (lf 26941189349391) (lf 14698496154) (lf 3490139) (lf 1144039658134208596))) (node (node (node (lf 9887797105876965343236) (lf 5903633724897170210836) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 103916332548268) (lf 909355) (lf 139649520484396)) (node (node (lf 14563877015) (lf 936836689732173856) (lf 14563877015) (lf 14563877015)) (lf 5436416071) (lf 8121032793) (lf 126459138850916)) (node (lf 125905692565667) (lf 101553901350691461298454544) (lf 3522861) (lf 1116991671688364084)) (node (lf 7583703085) (lf 53332690001951) (lf 3359083) (lf 1144039658134306916)))) (node (node (node (node (lf 1597579) (lf 846753702068322316) (lf 1597579) (lf 1597579)) (lf 103366442524836) (lf 123709890961617) (lf 3441021)) (node (node (lf 2214731789) (lf 6493974572352735019030) (lf 2214731789) (lf 2214731789)) (lf 105015911309471) (lf 16980484325) (lf 12214730806)) (node (node (lf 981886983751221386) (lf 8117450194722365145136) (lf 981886983751221386) (lf 981886983751221386)) (lf 13893214411) (lf 1040505) (lf 1008893185466564638)) (node (lf 12416524453) (lf 52232775720983) (lf 3522881) (lf 9371954898024021098554))) (node (node (node (lf 1171591) (lf 8559964868217642598414) (lf 1171591) (lf 1171591)) (lf 136901614297269) (lf 107598678076771388835266596) (lf 1144026463994478597)) (node (node (lf 1812111379) (lf 8560117995003019984918) (lf 1812111379) (lf 1812111379)) (lf 4094107697) (lf 16040714415) (lf 138552156323916)) (node (node (lf 88521357582479) (lf 8117540271112959230008) (lf 88521357582479) (lf 88521357582479)) (lf 114912724033677) (lf 3514795) (lf 9150611975841031946284)) (node (lf 33538393350157) (lf 1117012018962432152) (lf 3424597) (lf 1117005965339295822))) (node (node (node (lf 2885787659) (lf 792711606051405838) (lf 2885787659) (lf 2885787659)) (lf 1548349) (lf 66528037642341) (lf 138549069316126)) (node (node (lf 7896026202252887867526) (lf 891797394923503642) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 97926090784102505085681668) (lf 7852433461) (lf 125358687682646)) (node (lf 88521290481808) (lf 100949364644900102929465358) (lf 3162395) (lf 9298194936729743179822)) (node (lf 105015240155307) (lf 51133398294605) (lf 3318163) (lf 1144050653250650196))) (node (node (node (lf 918828891648401540) (lf 8560081965106489327636) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228341815) (lf 109412288176133264657432618) (lf 139649654702126)) (node (node (lf 12416458905) (lf 846766896207855652) (lf 12416458905) (lf 12416458905)) (lf 5973352521) (lf 136904768684216) (lf 15435956326)) (node (lf 8486285992611741450374) (lf 123709085556937) (lf 3522863) (lf 9150548930943806783542)) (node (lf 97318457409680) (lf 69825364451415) (lf 3506539) (lf 9298276032309361573990)))) (node (node (node (node (lf 106501) (lf 5682263785514463297550) (lf 106501) (lf 106501)) (lf 11437260579666835947558) (lf 123709823844560) (lf 3408255)) (node (node (lf 5436088337) (lf 7674566193072293806102) (lf 5436088337) (lf 5436088337)) (lf 140200551866527) (lf 16980484269) (lf 113262180548666)) (node (node (lf 52229017165851) (lf 936845485825196080) (lf 52229017165851) (lf 52229017165851)) (lf 13893197963) (lf 8389599329) (lf 9150368781461153497132)) (node (lf 15637881001) (lf 14564384967) (lf 3162439) (lf 1135009369001164858))) (node (node (node (lf 79791760605869320014184452) (lf 8117261024846317568014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1116994424628641944) (lf 129757741613220) (lf 98966650126366)) (node (node (lf 10403111059) (lf 1044917583902130198) (lf 10403111059) (lf 10403111059)) (lf 466993) (lf 62129454063665) (lf 119860592590926)) (node (node (lf 105014032031887) (lf 7674737355146901635140) (lf 105014032031887) (lf 105014032031887)) (lf 130306960629901) (lf 3211529) (lf 1116987273641852972)) (node (lf 90673421238057828838834188) (lf 104576584825608357357961290) (lf 3424599) (lf 9150621001731984375886))) (node (node (node (lf 11476770955) (lf 855762000834707470) (lf 11476770955) (lf 11476770955)) (lf 33539064504365) (lf 136904835899593) (lf 102266124582956)) (node (node (lf 3825410071) (lf 6789194540624220913696) (lf 3825410071) (lf 3825410071)) (lf 1630279) (lf 2039991) (lf 139652339056726)) (node (lf 2617548835) (lf 1071971074416656582) (lf 3522847) (lf 9372062977818008420398)) (node (lf 7010555477762724118670) (lf 123709890977997) (lf 3424613) (lf 9150621006130030886998))) (node (node (node (lf 81605370651179753903570950) (lf 8560117993903508357140) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 4228309039) (lf 1958091) (lf 125356405981236)) (node (node (lf 50031738740763) (lf 8560118003799113007142) (lf 50031738740763) (lf 50031738740763)) (lf 13490512069) (lf 1007675) (lf 16912449648)) (node (lf 2751782949) (lf 1008921229322190992) (lf 3408183) (lf 1116992771199991862)) (node (lf 3959857203) (lf 69825364451359) (lf 3359091) (lf 114357464449104)))) (node (node (node (node (lf 1155205) (lf 5903633721598635327502) (lf 1155205) (lf 1155205)) (lf 101717107859607) (lf 827491) (lf 1106032)) (node (node (lf 11879456911) (lf 7305658333195195957270) (lf 11879456911) (lf 11879456911)) (lf 860289795624386718) (lf 7584211023) (lf 12483166266)) (node (node (lf 17044242358287) (lf 8560136028093227171896) (lf 17044242358287) (lf 17044242358287)) (lf 44535388872717) (lf 8121098337) (lf 9371864818334892130348)) (node (lf 11745468587) (lf 53332287348821) (lf 3457357) (lf 112157702914124))) (node (node (node (lf 1384593) (lf 7231844330904412749838) (lf 1384593) (lf 1384593)) (lf 94905178115550791936065562) (lf 13208364209366475784230) (lf 113260301500446)) (node (node (lf 10182836929063844724740) (lf 720660609083113498) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1597507) (lf 679987) (lf 14362001492)) (node (node (lf 855771900802187406) (lf 8560226106682844512324) (lf 855771900802187406) (lf 855771900802187406)) (lf 8707854109071898083468) (lf 3195149) (lf 837765195719196718)) (node (lf 103915728511117) (lf 104576584825607806998102042) (lf 3359067) (lf 117655261069396))) (node (node (node (lf 13624270987) (lf 8560226076996030562318) (lf 13624270987) (lf 13624270987)) (lf 103916399665325) (lf 1117020816129196200) (lf 126455380754476)) (node (node (lf 3825475609) (lf 8560081971703559094304) (lf 3825475609) (lf 3825475609)) (lf 8486466154191170060422) (lf 1892567) (lf 139652607492186)) (node (lf 1351717) (lf 1071970524325265550) (lf 3309861) (lf 7600896326860307644468)) (node (lf 8781505959783715618958) (lf 138553297944780) (lf 3408231) (lf 1144034160576168026))) (node (node (node (lf 7600770206283894702214) (lf 5903651740395191353366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8523341871) (lf 1941613) (lf 139650057355316)) (node (node (lf 102815008776339) (lf 828759094768107568) (lf 102815008776339) (lf 102815008776339)) (lf 14564270277) (lf 16980476092) (lf 139654889193596)) (node (lf 3825541157) (lf 6107619411) (lf 3359035) (lf 927843785336537146)) (node (lf 31339638579221) (lf 105785658228184424664121374) (lf 3506547) (lf 7231916387398939181068))))) (node (node (node (node (node (lf 1138823) (lf 7231952416195958210572) (lf 1138823) (lf 1138823)) (lf 93091568025196665124454420) (lf 6510338137) (lf 3219847)) (node (node (lf 2214731791) (lf 8117261029244364079126) (lf 2214731791) (lf 2214731791)) (lf 69823216705567) (lf 7315693613) (lf 117659958689846)) (node (node (lf 981871590588432522) (lf 7969849220534656024624) (lf 981871590588432522) (lf 981871590588432522)) (lf 6107537483) (lf 14093884496544365527102) (lf 927828392173748254)) (node (lf 12416524455) (lf 102762974726248130400632900) (lf 3522875) (lf 9150548933142830039098))) (node (node (node (lf 188423) (lf 7674521152677973508110) (lf 188423) (lf 188423)) (lf 8120639543) (lf 57731139018789) (lf 17046683655)) (node (node (lf 11879587985) (lf 8560081966206000955414) (lf 11879587985) (lf 11879587985)) (lf 516153) (lf 8523735087) (lf 119860458373196)) (node (node (lf 86441664369572614550798358) (lf 8560172056890246201400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 100344827939107644646129676) (lf 3260675) (lf 9150548925446248644652)) (node (lf 26941055131661) (lf 136904298930329) (lf 3244369) (lf 9371909871923351961676))) (node (node (node (lf 7379454317793767374980) (lf 7010510423617259749390) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 104466222637210) (lf 66527500755045) (lf 126454441230366)) (node (node (lf 47832447049751) (lf 792718203121172506) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 8389566549) (lf 16912449620)) (node (node (lf 10625756950164884619280) (lf 1044949469739335760) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 52232238784527) (lf 3195157) (lf 9150548926545760272430)) (node (lf 34637904994319) (lf 1810525) (lf 3539291) (lf 1144040757645852756))) (node (node (node (lf 774698310208405636) (lf 5903651739295679725588) (lf 774698310208405636) (lf 774698310208405636)) (lf 138551150198964) (lf 811083) (lf 100067235512366)) (node (node (lf 10805780629) (lf 8560226086891635212320) (lf 10805780629) (lf 10805780629)) (lf 7047028807) (lf 16712016089) (lf 15301738596)) (node (lf 6641602578041397330052) (lf 123709085573325) (lf 3408175) (lf 9150512902146787754038)) (node (lf 97318524526761) (lf 53332689936415) (lf 3391851) (lf 9298276031209849946212)))) (node (node (node (node (lf 1335443) (lf 7674728317161321299980) (lf 1335443) (lf 1335443)) (lf 103366442524820) (lf 123709890961569) (lf 3473789)) (node (node (lf 3288473613) (lf 6789122477532624715798) (lf 3288473613) (lf 3288473613)) (lf 140200551866551) (lf 15906676941) (lf 136351656640566)) (node (node (lf 1302559) (lf 882802290296651824) (lf 1302559) (lf 1302559)) (lf 14698520779) (lf 1040497) (lf 1134993975838375966)) (node (lf 15637749925) (lf 52232641372183) (lf 3547567) (lf 1035930176393625658))) (node (node (node (lf 1237127) (lf 5903651735997144842254) (lf 1237127) (lf 1237127)) (lf 833265998702641304) (lf 129757943210180) (lf 1144026463994478599)) (node (node (lf 1812127763) (lf 846759199626461206) (lf 1812127763) (lf 1812127763)) (lf 4094107681) (lf 62129856913489) (lf 139651667968076)) (node (node (lf 105014166282391) (lf 8560280143281303289912) (lf 105014166282391) (lf 105014166282391)) (lf 121510062301325) (lf 3547567) (lf 9371972904725949218860)) (node (lf 33538124849165) (lf 9150593986187843141784) (lf 3473749) (lf 963883577471844430))) (node (node (node (lf 1812062219) (lf 8560081961807954444302) (lf 1812062219) (lf 1812062219)) (lf 4094124085) (lf 62129454227529) (lf 139648580960286)) (node (node (lf 7896026205551489900678) (lf 936833391197290522) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 918844288368394372) (lf 2089209) (lf 14362214486)) (node (lf 123156108132504) (lf 131405666967751) (lf 3277083) (lf 1116988373153480750)) (node (lf 105015240155279) (lf 68725718605909) (lf 3514795) (lf 1008923971792142422))) (node (node (node (lf 1171471) (lf 7231952420594004721684) (lf 1171471) (lf 1171471)) (lf 4228341807) (lf 1958125) (lf 100067638165556)) (node (node (lf 14563942553) (lf 6789194543922755797030) (lf 14563942553) (lf 14563942553)) (lf 7047094345) (lf 1024123) (lf 136354877866086)) (node (lf 8486322021408760414342) (lf 123709085556881) (lf 3375413) (lf 9150611981338590085174)) (node (lf 97318457376912) (lf 52232909938719) (lf 3285391) (lf 1144052852273938544)))) (node (node (node (node (lf 172037) (lf 5903624714399380570126) (lf 172037) (lf 172037)) (lf 11437260579666835947542) (lf 123709823844512) (lf 3473791)) (node (node (lf 5436219409) (lf 8117288050842128351254) (lf 5436219409) (lf 5436219409)) (lf 105015642808479) (lf 15906480301) (lf 12482936890)) (node (node (lf 18144022421519) (lf 8560226095687728234544) (lf 18144022421519) (lf 18144022421519)) (lf 14698504387) (lf 1024121) (lf 9371729710346070769708)) (node (lf 3154485291) (lf 119311441649815) (lf 3227975) (lf 1144016568390123578))) (node (node (node (lf 1253511) (lf 6493974567954688507918) (lf 1253511) (lf 1253511)) (lf 94905178124558541550665770) (lf 1892455) (lf 100066161770526)) (node (node (lf 1220629) (lf 7231844337501482516506) (lf 1220629) (lf 1220629)) (lf 466977) (lf 7583965233) (lf 13825343566)) (node (node (lf 105014031999119) (lf 891820484667686980) (lf 105014031999119) (lf 105014031999119)) (lf 8707854109071898132676) (lf 3227913) (lf 1144008871808729132)) (node (lf 97318390292621) (lf 104576584825608357357961242) (lf 3178841) (lf 1117005965339525198))) (node (node (node (lf 13624254603) (lf 7305793436785970806798) (lf 13624254603) (lf 13624254603)) (lf 4094074925) (lf 136904835899561) (lf 112161729380396)) (node (node (lf 5972893719) (lf 7674638256163890004000) (lf 5972893719) (lf 5972893719)) (lf 56630687948871) (lf 2089191) (lf 14630649946)) (node (lf 11208532131) (lf 936862535504150670) (lf 3211553) (lf 819754093865517108)) (node (lf 8781505959783715651750) (lf 139103322218715) (lf 3457381) (lf 1117010363386036310))) (node (node (node (lf 81605370723237347941498886) (lf 891794096388620308) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4228309023) (lf 1958059) (lf 12080513076)) (node (node (lf 50031738707987) (lf 6936804530807277813808) (lf 50031738707987) (lf 50031738707987)) (lf 14564270279) (lf 114852565098911132447113276) (lf 17046683760)) (node (lf 3288670247) (lf 1008921229187940496) (lf 3424567) (lf 1135007169977909302)) (node (lf 3557187619) (lf 69825364418639) (lf 3391859) (lf 6493974566855176880140)))) (node (node (node (node (lf 1220741) (lf 6493929531958414721038) (lf 1220741) (lf 1220741)) (lf 12416639143) (lf 843875) (lf 16644087928)) (node (node (lf 14026940559) (lf 6789194535126662774806) (lf 14026940559) (lf 14026940559)) (lf 1144019321196298414) (lf 8523735143) (lf 136351925076026)) (node (node (lf 52228882915351) (lf 855785090578890808) (lf 52228882915351) (lf 52228882915351)) (lf 51132727140365) (lf 991345) (lf 9150512896649229615148)) (node (lf 12550774955) (lf 48934106603593) (lf 3490125) (lf 1117004865827668044))) (node (node (node (lf 1646737) (lf 7674566188674247294990) (lf 1646737) (lf 1646737)) (lf 94905178124557991190806554) (lf 15638257863) (lf 10603888670)) (node (node (lf 10182981044251920580612) (lf 8560009910810986151962) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 4765294659) (lf 13651140117477859147826) (lf 14630469716)) (node (node (lf 855771900802154638) (lf 8560226107782356140102) (lf 855771900802154638) (lf 855771900802154638)) (lf 1695823) (lf 3244301) (lf 9150512897748741242926)) (node (lf 130304007577741) (lf 14765744330) (lf 3391835) (lf 1117010363385823316))) (node (node (node (lf 1155085) (lf 972855591146553358) (lf 1155085) (lf 1155085)) (lf 139100906021045) (lf 909411) (lf 11543642156)) (node (node (lf 10268893333) (lf 828750298675085344) (lf 10268893333) (lf 10268893333)) (lf 8486466157489772093574) (lf 1892535) (lf 15033303136)) (node (lf 55528894308389) (lf 1712209) (lf 3375405) (lf 1116991671688134708)) (node (lf 8781505959233624260750) (lf 53332690034719) (lf 3424615) (lf 1144037459111051360))) (node (node (node (lf 7600842263877932630150) (lf 6493947550754970746902) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8523341855) (lf 7584194661) (lf 102266795671606)) (node (node (lf 120407194820755) (lf 8560118009296671146032) (lf 120407194820755) (lf 120407194820755)) (lf 15638012101) (lf 16980345020) (lf 6420241643651337650206)) (node (lf 3825606697) (lf 51133264076869) (lf 3391803) (lf 9150512904345811009594)) (node (lf 33538661834773) (lf 105785658228184424395685918) (lf 3539315) (lf 7674638245168773726220))))) (node (node (node (node (node (lf 1204363) (lf 7674674273965792755724) (lf 1204363) (lf 1204363)) (lf 103916265447573) (lf 6510338129) (lf 3375485)) (node (node (lf 3288473615) (lf 693636812295585814) (lf 3288473615) (lf 3288473615)) (lf 34638307647519) (lf 8389501005) (lf 119858981978166)) (node (node (lf 981886983952621714) (lf 855780692532379696) (lf 981886983952621714) (lf 981886983952621714)) (lf 6107553867) (lf 17114710206) (lf 86868935475230)) (node (lf 15637749927) (lf 102762974726246480931749908) (lf 3350935) (lf 981886980865081402))) (node (node (node (lf 319495) (lf 8117243010447808053262) (lf 319495) (lf 319495)) (lf 8120639541) (lf 107598678076773038304280644) (lf 17046757502)) (node (node (lf 14027202705) (lf 7674674279463350894614) (lf 14027202705) (lf 14027202705)) (lf 516145) (lf 17114718415) (lf 13691125836)) (node (node (lf 86441664369572614550798350) (lf 8117504242315940200504) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 114912724082829) (lf 3293443) (lf 9371954890327439704108)) (node (lf 33538393350181) (lf 1117015867454570696) (lf 3342673) (lf 1144026463994773580))) (node (node (node (lf 1006739467) (lf 7305658328797149446158) (lf 1006739467) (lf 1006739467)) (lf 103366643761306) (lf 66528037642343) (lf 10604118046)) (node (node (lf 84023517438318590189256710) (lf 8560081968405024210970) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 55531042054213) (lf 7852564565) (lf 17046683732)) (node (lf 123705863954585) (lf 52232104501263) (lf 3326229) (lf 9298122879135705120814)) (node (lf 34637770711055) (lf 53332555817045) (lf 3162463) (lf 138546787516500))) (node (node (node (lf 918813498284261508) (lf 720657310548230164) (lf 918813498284261508) (lf 918813498284261508)) (lf 138551150198956) (lf 811051) (lf 11677859886)) (node (node (lf 12416393365) (lf 1044923081460269088) (lf 12416393365) (lf 12416393365)) (lf 5436416069) (lf 16711884985) (lf 136354743648356)) (node (lf 8412490009117514285188) (lf 123709085573321) (lf 3440943) (lf 1116992771199762486)) (node (lf 797232803100295312) (lf 69825498701855) (lf 3441003) (lf 1117019159479058534)))) (node (node (node (node (lf 1597587) (lf 8560172032700990390284) (lf 1597587) (lf 1597587)) (lf 101167217803412) (lf 123709890896033) (lf 3359103)) (node (node (lf 5435957261) (lf 6936696430122569564182) (lf 5435957261) (lf 5435957261)) (lf 105015911243935) (lf 15906676909) (lf 139650191573046)) (node (node (lf 18144022454295) (lf 8560172052492199690288) (lf 18144022454295) (lf 18144022454295)) (lf 13893198019) (lf 1040481) (lf 8043564137036567134252)) (node (lf 12416589993) (lf 12617996333166656897094) (lf 3490115) (lf 9150620990736868098106))) (node (node (node (lf 1368199) (lf 7231817309306648477710) (lf 1368199) (lf 1368199)) (lf 1116994424628740264) (lf 129757943210148) (lf 1144040757645852679)) (node (node (lf 10134659219) (lf 936831192174034966) (lf 10134659219) (lf 10134659219)) (lf 4094042145) (lf 7584161873) (lf 13825114190)) (node (node (lf 105014166282383) (lf 891817186132803646) (lf 105014166282383) (lf 105014166282383)) (lf 130306155323533) (lf 3383707) (lf 1035922479812231212)) (node (lf 90673421238059478307651620) (lf 1794139) (lf 3490133) (lf 1008919573745631310))) (node (node (node (lf 9597722763) (lf 828740403070435342) (lf 9597722763) (lf 9597722763)) (lf 4094124077) (lf 66528037642313) (lf 98967589650476)) (node (node (lf 1677910037) (lf 8560226083593100328986) (lf 1677910037) (lf 1677910037)) (lf 1026930679425286276) (lf 2040039) (lf 136353804124246)) (node (lf 123156108132496) (lf 114912858267791) (lf 3408159) (lf 1135002771931398190)) (node (lf 105015105904783) (lf 68725718605901) (lf 3375461) (lf 1026938370301657174))) (node (node (node (lf 43433863667727) (lf 7969822183543728963604) (lf 43433863667727) (lf 43433863667727)) (lf 4228341791) (lf 1941707) (lf 12080283700)) (node (node (lf 14564139161) (lf 792724800190939174) (lf 14564139161) (lf 14564139161)) (lf 7047159881) (lf 1040507) (lf 139653412798566)) (node (lf 8486322024707362447494) (lf 1008921229322191048) (lf 3473717) (lf 9371972910223507357750)) (node (lf 97318323159184) (lf 69825364451407) (lf 3457393) (lf 9372081032898448162936)))) (node (node (node (node (lf 303109) (lf 666610816484802574) (lf 303109) (lf 303109)) (lf 11437260579116744491030) (lf 123709823778976) (lf 3506559)) (node (node (lf 9731956877) (lf 720658410059857942) (lf 9731956877) (lf 9731956877)) (lf 140200551833759) (lf 1957999) (lf 117660227125306)) (node (node (lf 52229017165847) (lf 8560280138883256778800) (lf 52229017165847) (lf 52229017165847)) (lf 1679437) (lf 1024113) (lf 9150404810258172526636)) (node (lf 3959791659) (lf 118761685827734) (lf 3539273) (lf 9372062984415078187066))) (node (node (node (lf 1646727) (lf 6789122473134578204686) (lf 1646727) (lf 1646727)) (lf 94905178124558541550665754) (lf 13208364209916567371846) (lf 102265185058846)) (node (node (lf 46732801122323) (lf 7674566195271317061658) (lf 46732801122323) (lf 46732801122323)) (lf 401441) (lf 111225344864161882050265136) (lf 136353267253326)) (node (node (lf 720663361889681550) (lf 8560181070686570725444) (lf 720663361889681550) (lf 720663361889681550)) (lf 8117504253868195217548) (lf 3260681) (lf 819750797209681966)) (node (lf 103915728511141) (lf 104576584825608357357895706) (lf 3211609) (lf 1135020364117442638))) (node (node (node (lf 10403045515) (lf 7674728318260832927758) (lf 10403045515) (lf 10403045515)) (lf 8389107765) (lf 1117020816129425608) (lf 11543412780)) (node (node (lf 2214797333) (lf 7969786161343779700768) (lf 2214797333) (lf 2214797333)) (lf 98531217785703672605851654) (lf 2089175) (lf 136354072559706)) (node (lf 11476967587) (lf 1071971074416656526) (lf 3244321) (lf 7896026217641687826484)) (node (lf 8781442908838841073806) (lf 139103053766861) (lf 3506533) (lf 1135024762163953750))) (node (node (node (lf 113811198828687) (lf 936830092662407188) (lf 113811198828687) (lf 113811198828687)) (lf 8523341879) (lf 1663147) (lf 136351522422836)) (node (node (lf 50031738707979) (lf 7010591507102250238000) (lf 50031738707979) (lf 50031738707979)) (lf 15638012103) (lf 139104127525053) (lf 138555109113976)) (node (lf 3825541159) (lf 5839167571) (lf 3473719) (lf 9150503897146556252218)) (node (lf 3959873587) (lf 52232641437727) (lf 3424627) (lf 7674566187574735667212)))) (node (node (node (node (lf 1351813) (lf 6789077437138304417806) (lf 1351813) (lf 1351813)) (lf 105015642742935) (lf 811075) (lf 16644104312)) (node (node (lf 10805715085) (lf 7010555464011580047382) (lf 10805715085) (lf 10805715085)) (lf 1144019321196298398) (lf 7449927759) (lf 138550948364346)) (node (node (lf 52228882915343) (lf 7674728341350577111096) (lf 52228882915343) (lf 52228882915343)) (lf 51132458639373) (lf 991329) (lf 963864884029325356)) (node (lf 12550791339) (lf 66526426882133) (lf 3408207) (lf 1144026463994544204))) (node (node (node (lf 1384601) (lf 8117288046444081840142) (lf 1384601) (lf 1384601)) (lf 105016045559963) (lf 128108608413863) (lf 117658348077086)) (node (node (lf 83572884127876) (lf 6789194537325686030362) (lf 83572884127876) (lf 83572884127876)) (lf 97322144410151951708749891) (lf 8121131109) (lf 15435874388)) (node (node (lf 855771350710796430) (lf 972886377472131142) (lf 855771350710796430) (lf 855771350710796430)) (lf 52232238784583) (lf 3162383) (lf 9298086850338686091310)) (node (lf 8707655931444491223180) (lf 14765744282) (lf 3440987) (lf 1144031961552699476))) (node (node (node (lf 42334217707533) (lf 1044913185855619086) (lf 42334217707533) (lf 42334217707533)) (lf 139100906021037) (lf 1007727) (lf 136350985551916)) (node (node (lf 10805780631) (lf 846764697184600096) (lf 10805780631) (lf 10805780631)) (lf 1646665) (lf 1761463) (lf 136354475212896)) (node (lf 55528894341157) (lf 62127843434573) (lf 3440941) (lf 1144013269855010868)) (node (lf 3288719405) (lf 53332690001999) (lf 3457383) (lf 9150621013826612281444))) (node (node (node (lf 7600842271574581174406) (lf 7231817313704694988822) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 34638576148527) (lf 7584194637) (lf 112162400469046)) (node (node (lf 120407194820747) (lf 846773493277622320) (lf 120407194820747) (lf 120407194820747)) (lf 14564335817) (lf 139104060407996) (lf 774706004842872862)) (node (lf 7046832169) (lf 51133264076821) (lf 3440955) (lf 102262098264122)) (node (lf 33538930286613) (lf 1843297) (lf 3252619) (lf 8117360102938608271372))))))
set_option maxRecDepth 524288 in
private def p13504 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27060498089106926fe10c80cc937b086407082329377143c37a49b981d2030206fc0df019926de12e84fb08e2091a4d4c275135126d60f8898e87230ddc1c849b38a1e1e524c8c483132126c60f9824d046d26be01c81ec935b0a240cf824893570c1419249a9818a267a4d3c49304be13ea4d2c2ad0429268e28486f4934302cc016499f844607c410a499d88ea09224cdc24b0571266624984fa88131024190499788d208f24cac19b08f1264e0af8202859b0de41664991859205ba4c1c9830a0d1236246842c872303141cf8390931f10742fb498d8b0a0eca4b4c0c512d1262e0fb82369313038c06649878ae212f24c2c185017d260e23a824292ff11a416e437580720dd24b8c23f020d259e247843292b7093c0cb8238929712ac23c4931848e067c150419d833a090a2e6c30d0b99169626585f68b1b16342d2492f8c0a109a45cc2c9070a0c8445ac59b0b5922561ec85f89123122c27c45bd859216f2429c05700f1184e1b484188c23063c1164609871e16cc2df4607833e090a040c0570101180e22285af890616ba2dec3cb0b7a1652300c6130bff257c2ca45fd8c0e0eda2fdc48b085917e624884f88be7015c03d45f187aa13e423783bc8bdf0d9418583528bdb12a428345e9884e179e1c2858f0bad0f5e24883d68b770c442dd45d1860a0b6a2e6c3d30779172e1bc85c7860e0b6a2dec3850a6616fa2d7c2c9084d16ae0c8845a8b4316842d9838e8b4f026c03f435588e60d521ebc3d709f1165618285948b3f0c0c2cf432389e20c8a02cc02b00b1001600288528b3b13cc4a5459789de25fa2cac4f112b508e62798238884f106c21340bb802a02ea21bc41d086d058600b816085970064165406180260182031c01300c5031e01280c680e3008c0384075804601d2039c02300e502f600a80bc85af00a416b42d980520b622c8c6090ba111ae308846a800717b400145438bda150a2c6c5ff0b2915e62c685788ae316342b845638b1a158a2a9c58d0aa50afe2e682be8b1f17342d745878b9a16722a8c5cd0aa1156e2f885e88a7317c42f745338c0216aa298c5870b21149e2c385a68a4b172c2ad45238c06148a282c6030b8d12f62fe84bc89eb17ec25e44ed8bf212f2235c5f30979118e2f3846a85e3165c17842bf8b1e0afa019c539006510ae2998032877714c401940038a4a000a1dcc52700050a161f9828501e608dc25d84ef047211a423183b50c2618242de82dc846b13cc11a423d89e608f211bc4f3046d08ee279823a876f13b427a43b589de14121d9c4f1076d0b7627883ba85b713c41d942cd89e20ed20b8c4f1077105be20d842a82d712a44b3402f805e05aa0b6c02f02d9059e0178170806300c416d40c980620b7205fc02f02dd019e00f81668037006c033401d803a02fa03ec02b00f902060158080805b00b406440cb805a032a066c02d019901fe015807e80f300ac03c407b805601ea034c01b00d101ae00d806a818300740604165803e0592010c02105990b3e01082ce85a3008416845238a46000a02cc07900b2016c23c4877890a057c0d7487585660adc46e485380160c4c4b846ab81da05422bdc57b0d550e961d28418902f21dc40b834110e920fe4298931068224ba41dc83b1122046c45a46c59172225408d883e8af71b141e586d8887310742508169087114be297857a8acf159c0e449818ade15862f8856092db06644b6497f86f60fac1da45a38be2168a214c15f085125f60f982028853121420d84c904aa07c41118429040617562ea85f10add25ee0cb824f12d9174e2e986010abd25d60ef897492f307c4111821292ef15a42c040ff81fe12f24bac195039117762ee86010b4118162f885d48a6b17fc29a80328a9316d430185488beb18242fa84bc8a8b18142a249738066018429d853292e30b6c1ad45758c0215d24b7c4c90bef18042fb84bc8a7f180c29f453b8c0a14ea084c57d0ae5041e0848007020d16162c2858d0b8916ce30085b28b3f126c1af846b0b3e0d224aac58d0b09177e2f885de850713cc141895492db13cc135895492af10744ab496b85aa10da2f2c30b0669152e301854a8a6f14dc019459f8bca18242cf496986f60e424b3c2910a0d14be297855c8bd317a4235496587aa13f24b1c4a70a0d16ee1ea83bc875301dc1ab43a78c2216ea0f5c3a700820ea20f4c1eb007607a24b0c2930a0d10ee20e843a8bc7061c0c1842e8b8714bc2f1846a8acb11ac0e485e50c121592295c52b0b85257e30485bc86e70dcc2de495d801e041227fc49309fd166e2f8859a929b0f644a6495b86f20f2c1d94959891610ba2b5c101078514b6296856a8acf159c30085dc92af0b5421d428b8516090a4aac1f704690c8e1d983230b7618442cc4953896a12bc48c46078b76184430345698be215a229bc5ed0a6d254601882f70089239625884b511c9019600d8064929f060c017815502d9164e301859286d70dac02245eb891613ea07fc5f70c0215fa07ec59d08d614ac2f5401181fa03fc00845298c2215ea1b9c5290c250dbe1b7803d06e5183e20d84c9090a183a4a6c49109fd162e296858a929703cc11e4949818a04924a3c311077915f6304857c8c1f057c215423186220f0a117c231007e08ba22cc4f101e608e20a7c6110c1d05360a68039029d115e22b804308b1) (ReplayFast.packedGroup 6 0x124c13084fa926304041df492783f208ba24ac529092900b606e802c8acb107425081690ac9248603b81d28b0b09bc2c2423589e615f411a437386e6171a470c13d0272015c03e48df93ca04da0f6c03d03d91b7628e86dc8beb0a4c2b54235846a17d217cc2f905a12376079837e91a70bec16840fd81fa2172333c48b086514960cb824f04de199a274c3790a49085608e8214883f0de420f44b985de13a211ac467097208d238ac3cd0e2922b6164885c8ad30a3c2b448a988ee06fa447c4d90d1910c61bf81130b2902ee2478430815702ac06b80ba911b005400c83868eb70d7c3ad458581e60dfc2c289b090e313cc0fb80ff12f512b616484c708360c141e5847f0c0a166c2ad85af095a0c82437c26b131517962f284c289eb0e142c784f4900f107424f855a89870f2c4d542b1849a130a003c00700390aae15582b111c120164038319100921b6501837e90cf15fc0b884650bed1496431837e877314941dc4851894e2142431c4f30b7e17142fb895508ce08f2010c2fb00410dfe1e589cc86fb0dfc1be88709087239c42181231131214618589fe8ccf0de407983cb060a199c22c442f886621442174661849e1982428c2fd00410ce61b2830b06712026493831b1011213e1e58930907312242ad41e7831e079a41bc839111e048c46f437f90e20dfc1c1892090430ab441b88ad0232208241bc117022a214240fc815103d0df6436837d10dd207e46e888d024620da40ac84f1152046440f425b90c6219c0918814833b096c0ce43f187e2165240ec119103922fe45f88d293ff0d941ab48bf917e044c47d47eb88961faa4fcc41d02d227fa498c4c7059224c44e6c379060a05c24e2c053003521ce1c1887292bb11ac2e749318cd605ba2bbc46d08e60cd219dc49106750a26144860687530ea42bb80209257002c4ae4751926209122cfc28f0c0d06163a8859f0e6900be0c2802e8ea3078c0ef875090e324ac438838112451c561bc81708b3f078438a45778752010c17e8165085d15a603b813a875310cc1e08164831712ac1d4406780ce02c410889c50419019e1058067007e062c00e820c8acf06640fb81690427084c0e485690aed0db625081e10acd00b6057802c862b0c541de436b86da0daa123c105048d159e0b485670b3d270612a81df032a21da21cc445087126860af81970cd10416004800d0209167e2218438892b07cc1298494864711fc2cf4073860a0c8a026c04d00e516f618089cc883f131c2de42bf883e0afa4b5c0ed134110060c3840086630bec1984089893e25aa03ac08300e902160448084937f02544e040e181c226fa179c09713f1039607285c8859f0bcc16749e5812e2792502c4ab00ee0772427c115022e213a333c5830a5605c2261c4c30ccd07560cd81d49407161411d4a0186e60ed24ffc5f50ae6084a4fec0a300d527ee17f83aa93f3013c4e384ab00f126be021803d03dd25062378356872f0e8c1cb493f814201421e7c0a703dd0b0e1618020813b027403e4217890e0c141e78320821307dc10b8109046921761818320895312a423c41db807a26ba0e9c1db08ea074a2dcc41d0932170a028c05100c9150e42e8941068224fa274c5370b720e8201dc03f0076052a272c30109ca0eaa21fc5370ab205121acc2f706b1100621f816c817702ec0a240ef81de08ca1fdc0ef09d20c041d542c185820bcc010407381120d1420083b100e6150c1fd49f7830a08b24fac46f06b527ce0278097003527c60c6895093df145437849a185fe10441d64173816205ca000c53b00010cc619880208bb71344267803083070d940f5405380a6015423c4155830605522bdc0e3134113fe13084fe87a315ec2ed89ef07a21a924f7c6bd0bb70f341e786a282e703a400e416182e6054c0b045918b22176a4f6c097009e01e24f5c08b13d30124030454581ba02bc00e40018a8a00024f3c9df00392796027807c93c7103c27c49e181ca0302371c44708961b8a2b6c5290ad9277e003801a93bb1bac22286e48287050c32349db88d205c22f4c483059217a24ecc49309f1275e37386f108861bb2073c0e7018123fe28686dc91d7123c216485381c60e54065480b85ea0eaa167c2c1059d02ee2aa8545017505560aa816487a7068412143c18866063421641a9901623ac0d488fe81330264429430d861a0f4c1e049d58492274e23b83c2884f0b2421349d184ba13ea4b5c41d12d515ae2b5810108ee09224bec101046119a60f181ae8ccf089c4be45318cce14c428e86688a6314c433346138292184a335c6050b81109e21383210bcb161c2eb4531899a14343354495832e08d219dc3650bc9082e108820b01ce007214bc02d052e032a19bc04f012e019400d89c700f20c2c255849485970cec2378336857b0ccc1948478848f068412340bd85c20af405e85310595273e072801c887b123c21743938026023c1dd4359887a0e4c018435586aa0d624e6c45b007e0eb24d7c0390759265601f89ae8d5712a414c85068a8f11b42398338892b12544ca45318a62151a197c09f0d5507b602181ec864f0c9c1978478800302ec00080608b9302c400e45438a8617224e5c0510035150629d8540939300e41b84075808e01d24e3c04f012e01ea4e2c18b00cd270e0f8822304050a7614e8077053d0216043808511a9)) (q (ReplayFast.packedGroup 6 0x2f21b2c3650bde0d5417985468777165433582108107004c04183ba80a727f400d81bd00a50b9e21b85dd06910ac617382ed126d086612987c302be121410c856f0ac226843e442198f86132415889c30f96134c3b4410b8016003c08540cd843203344de40c781aa031a1cac39510a6003c01843cd898a0f342fe8714888b133437844398a2e27ba213c51d099a1b7a1fbc4f90926098a0e4c19903910f9e28e82410dbd0d062648992867f0d0442b8859067e21521efc3df0c46133430e851d0c310f96285814c87c70c7448443e1925a21cc49243df8a1a18620d5c41b12dd047e0d588e880e3047c08d889680cb210408e881a808f011c041806500e10e6e26385e886b70b2430743478d3a147434d43458906109a1a0c34512720d0449a4345868e0d144994151881a054218ac2e30a6d09fe35d86bf05aa1aba032c54100c1001e0038064840f128413f856681cf081c073430b8f8a11143e5420383e613240cb815f10ee260410142918a2e1bd2120c51f0a421bc2118c5110df5079e0f3850b0a99079e0f385170de1079e3f7814d8a1a1bc2052c0a503cd00de2368940806b00d401b83aa828711b44fa4101894e0c2c1ad408185ea0bfc1a94011862a00441df401f803e27c2037c06f0102050c12086f502021f5c1fc83f50e1a25f43db410185220534080839b07c20fd411887ae8737143c3e6429187aa0efc080864707f21b32120c2410fda17c426886f10a3e1f72146c50b0de1090628584d10de105360a6870907ce1f320a6c3e107f21c2a0a1c06f13450206040806f0f2a14243c940818be21e244d9806f80de020414985e100de02041498789099a1cca040c0810e06050c3c483e30ec5050e2f0808180de020414681430e1617c4239870c8287090418884a708f20ffc26b870905221c04383839b07be1334249814d028607ac0f486ff11ad0f7e28c870c851b0f7c1f1828d099a135c37885130fad0a36146868b046213343788291047e0f5c26a85eb09ae1f443e787430f7610e43d043df87ca17c426683de87cb13341e1c9ef0de50206040847307860f941fb84d70fae17c43e643df8dba1bc21e1c0810e1a17c438584d707bd020604084730f6d020638285f10f5e0f8c26b87ac80df0f0c3a684d709aa125c19e83df0c8e0fdc3e887cd13aa17b426c8507099a02043a1868b08da1bc40b4828700de173442287a10f7602fc21c85e30f9d0f7e1f283df0e11125e24b89630e0a0f8c3d64497892e258c3d7449792c617c43db84cd0a2a125a3a6c3c30e061d343b1c4d70f051d361fb89630ef51cce28f86f0878717d408684d707861e0c2fa83df0f1217862f8879308e713344f743c38a0e11cc25383c30e0a04043bd41c989420722296c1e9120d125e26c877309ae1f5426a87e70a0e17b424b84a70e9a1ed41398169127e1784296857912f21d8c0ce89750e6516961bc85a490e30dec43841c984fe25b40b48977039106860d0824892af0314451494b832a077c2b2493f893e255a37ec1e30df91bfe0f081df0dfd1f9612e85ea8eeb14743c946158eea082c3c942418482274a2f2c46d06a50cd623b833486a306cc04681ae83bb11dc1a881dc81fb0b2407e438786f20b241e58386894713bc25183030ab618541da42838592179423240ff89de07dc07f8282814f029c1b8459787d628042cb4447888e110c3f244098b2a17042cd83050592120c204841e925f16543358464916b129c1a9479185ea00c23c7c0a503dd1e363c6878f0a1a1e423c7c51d099a1e3a433c0ed008a0bd417f835490c709f43504071808e01c23f4c4cd0ded1f6628486f2819b134406641bb837624fa368c211059217922a6c5150df5000e001854d01f119860cf894a8c030dec1f485c68b5f0c142ad44c184a21982026c11f0099119626389908423131c2d7420b8a2a1d3c10585f110c5082e28a820b0a3a1b52105c20b08ca1f642608379079608443004463931e118a300c4c103ee13cc36884d50d561804298446584960de40fb84f304160f2c23287e90bd6218e28e86f28fd31474372420b8416147435347d98a1613b628e86f488cb130420d84650592120c27646d98a3a1e82368c51d0c8d18064b6857f131e1474375420b8c021d3c28a88950fb2135c10585cd0db1082e260864b04161b42300c5150c021d3e28f86dc8c031f6435588950c0217343a7460189aa0de430047d9912a142c28e87ec8c0309ac26081f709e6089428e86008e9f14743ec4603808227220acc15902cd0a0645a832481fb0c0c07e421185020842300c74f13f21fa22bec66304c219ea16ec57d12be0b721dcc4a30c05058600b83b902c10b764cb82dc8bff13cc0cb84810ab5167630083b486e716741f783728b6312ac03b81d689db13b4271892e8b3b128c1f783b48b23128c1fa83b489eb10544fd841688cb106c16484f481bb0374065423d847a0fb42ff85b0887310e42c8859c847b0e7c1f68968842307dc27880f310c6219c11e420b87da1192058c2110162082a11ec9db047920e627981970c070c0c41c459d8982180a0c3c187017d119614081f709e60de4079886305ba11a423280ff0b39218e14081f701e6218a121c25d048611c44e8456d83e6065c0af823b0ada08122fbc5f705b716fc16d41d980ee12ac0c5847703b104ee4f2813a84c3) (q (ReplayFast.packedGroup 6 0x9961ff810d01ae05142aa853b04b610ec4f580ab03f2068c131400187b617d4132826703f2068c00040458d56133415684d5055e00e401e803503d603b44b5840d008a05e40bb82e905f613bc22d8251112206b222dc90f096a24ea223c44907ef0bfc2058040879b25ac097844885b70fdc132425b852626742834113822615220ffc1e10a61063618283cc8247207c2d0883704b6048c0ff818d0cf10966205836e8227159c40e88a28223044c088885e8387009402d40298a2e0784014410f80ca043c257844e82db13640b6405b85b610fc0e1805a8373192431e8635041618da08dc4c10ca6096434f408784ce09940db80ef041d02160428086817706e405d410f8236043c0888518821f20c408788248157148405543df8a2e14743d443ad839a169a0d6c51d0a2e1bda0c8c2e50876043c0c884b50b2d064617281ad0962064206dc51701b505e62b684b102f1010602083ac82ef1534258817685eb1924288864a858718ec16186410c7e0c1c32242e985ea0ba208ac83b022a0444087882286330e0c18c86a286370b9421d811106350d9e21d81110add0bd625a82f48323064421d431b909212c442d42f5895e245a174c9110962250a08dc893107a046c45b4191821e22c205ec19106ce02f436242e591ca1582170c947020d05f6068802502ea10fa01fc17d007e20aa08bc8cb022e2202098c1310af50b0e31d835f0c710ac62a0831b0d49037644c88e7023a22f2057c0af01b9070e16d81c3087d0aae17d82c2807f045c42f403d808600fa01cc03d00720eaa00cc01900260aaa157c30108b600fe01f83aa83230d9c442407d889e01f40c842ad83da26541d540b381c602ca0c8c2ad022e043c462402b832200aa041c08312360abc47e413d852604f2128c6e313ad032617a80c883cb078c29741d588de22a20e1c2e905ca24ca023c1a50386011a0c6c3df04a21d6a06dc4470fd61f82014c73f0e8e1d2c1838748804f00a40138023108d02362fd83010319022e045808c81370cd4158805b927a0b8449d4031813600ac0f2807900fe002c02d8031116903460ea80d101b6227425988aa85570aac3fd408b8122022a046c08b012a02343fb444f889e043c08988b2889f222408b88d080fb12cc03e444986aa0bd42ac42b185c60ac219ac44d089e11243ef4123824620f214cc4710669075606880db114d01f629f810f022622ba027c097009e271c03e829903a90456417811510fd04664438119103116960f086fc831b116c22b818d0ccd156625383570aaf0d54187803085b7024c0a285570ab214d416d82b08a7f233408b8882804b00942d2408581220212043c08701090ab643e81131145021e04a80868557203c259880c81070aac156890080eb020c29f80748b4b00a4013889a8b43208440a41ad91aa230c08788a0805700ac0d64597895e22922b7c849095e21322b6c803095e1ff2045c56d0116024c3fe456d8fea023c46a451f80e2147a091c8930246238a2b3c115022e212a042c085137e21222b0c8d5095e236a2a6c86b095e21a20c7c189031e083a2a4c8351116048c46c45478a421b7a2a0c1e303c21c3a29bc5790b8914be0f087128a3f204c432811510c1021e043883c8a33045444145158896110c398432789b226220bec119022a22ca059c0b3019505e625a881082ef12d443c417582ee05e40bf817511e505e60bb88ed02f223f20bbc177030205f44784069864e01a2289c6550d2210dc33f407180ca01c408781131051142632185210c8d0196284807100c91426416887b024622ea277c383063e1a8a25dc20b0d5d10de0cb824f12f614bc21b446184d609b4332445986f6182430043a381e60e9c294897f08b105961d1841882af055c0b24071822201c222ec15f10ee174c23243ef898e132c339436987d616521b3c0c30d8a043c08a8832835b026c02241a986f60de438f41a786d20d9c022411f8352047c0d381ad1001047e08f87f887170fac1f786b086830d042ea860e818f0e2c063443b887612d425888ce8877230c25788c6880712c448942198ebe1c8c10c8780876b0ed4396850d0e510ed61da84cd0e550ed628e8728871b0de418282c908ca24bc1ba85d70806161c19043758592179c232410982120e3421d404180820dd21b2c18d0326083a06ac1f30355031e06a83a10a92031a191c41d05aa0c8a167c46108ba17da11cc1970bfe160411c429d8526260a09cc139053a04da11bc4bb046d07f624e83b482df106c10081fd12ba05ba0b0c161059e0d92262c4f10b5d0a06009801907960c1423f828109890dce13b8372828f051c0a48044898b0de444644ad894e25821efc25704a21d62183c2d5093e0fa4183837b0b420d22008c3df002112ae1ef886686d70f7c1b544a587be2542022c3df00890f8e2528596863712ac1f189110636242a1f1c31f07c512ae3ff87fd06321fea24bc14707490b6e01482da88f3120c4564409878e10220a9c02702a5080e1298202870f131c1c341dd89560772234c4830da10a0e241828288cf094c23343958906213a19dc2f5072905861ec833a813304a404c415382a605821dcc4ef0771119e264856c886f1204334436d89e212b218ac27306d90b6e04983148513097414440cf88d2119c27883790b4a0b6a05ec111104d02a61c180a9019e) (ReplayFast.packedGroup 6 0x17bc1ed400b800a133400080e907561354253808108de07ac4b184f509f20f3417a4005800213340748015000e13540028011001601ec1d582fb007200f40f788eb010e009613080c0802b1334002800b000203a4085400b8d560ab2003c4d9015d001626684d5000203a40f582af13f6001400a85c9000e13d41ec854503220bd435588de800f133400080e913f6135415780150b9210ec00281eb061a0eac17d8039007a14041cc840d000e273c2bb8299112a1234006816d009e075c00582e8802b0014266800101d20eac17d81eb07fe27ec26a82af007a032400c82cb02e610341ec808b0a8a064400a82f4800b133401c800101d2279c002401b93be273a002c4cd000203a41d582fb03d60ffc4fd84d5055e00f40648399003200140458173002a00b40c88058802b0b9426a810d0d56136405f80af004a08cc068817500b50016266800101d20eac17d84d5055e27ec01c81eb081a0ba407280e9077e0f4427c814b0d560012005c0db009a00a2002c4d51122124c22b82e908760ac4128804480031354002800b000213344b184d9064e0cec09a8101088d00060028031099a0ab426a800100160014071803f00360a5c26682af001e0cc4098803113ca029c064808502ee0b94020801501ae01444c480e1043e05d4013805b07fe07aa028c4d5099a0abc0008005007e006c26c810d0016029c01889e5010a1334098843b02ee0b9402889270155014600280310002279426a80c901c600fc00d8297001a13640b38027021a002c0538085099a003c198817705ca05d400a80d700b60ffc1f3404185ca10ec18d83670966044201fc0050002002c071809f02a100c63558326803713642f68989016604ea005c00501c613344fd84cd000a002c193812d0225002e266850708da13e40d64005800200fc002800b06660ca404b84cd0559004618085aa8017000401f84cd014201ac00d81bd036a015425482ac800b026c26680310246133426a8031055e0c5c0028001007e026c00880c900f604cc19580410376020c00580a109aa014405d80da808302f428f807100ca045408b80a9023100c600284cd000200fc050809b0022010425380308083028426a807b00fe105c2de89cb021d00c60188053082d00c60208030812f17b40e584a8807f026c0088001099a03b406e80ef09aa00fc4e382f3012e27b44b181cf057a272c1578190807f135401f40dd899a04cc09b8183026e129c09982ff0002133404d80dd0022135419b8102826f0004266809b01da004426a89c7007f0abc01f4133899a026c08941238306044e20b81ea81db1334008800109aa00140768337089203be19683f681db001400884cd01da07ac1ec82f481db000400280a701da00444e384cd013613541cc82af028a0b92076c0110a110016266809b0002135406e80ed05fe03bc064834d069e001400d885103d503be00084cd0136037400884d501da0bfc07784a7066e0404081c005003503be07682ff0002133404d80dd00220dc42fc82f481db026c00884170a11029e19682588137000404f80ed0022052a018c4d50062258a041c94d03d500d60b1843280230044266808303d500a60148914802300044f98011000204dc4e584cd0071004600080a70002026c04f80ed0d5613542668035007a0abc4b583ab10160ab425582fb05d205dc00d800900220f44448825108b60c641c1827f127903760ed80a3082d029e206832e81371aac097896313c9021e17a80db00150006266800104ca020e44a81ac80b30b0c2f882f4807f044c258800b807e210a000c001064e1354000800b00b2258c01884cd07ee00f41e789d9035900c622481cd03d207b44ca803080b3002c02c807f85fe029a02cc4d5099a0abc00582ad02d600040f5807b02660e6403f85f1020e016203fc4cd001600f4156816b0002136409980ef00f6021c106812305e901ee1d685ed0b4d016608782c2801704cc266800b07ee010402c80e309e90166266800b07ee04cc00084d500b20abc03d407d8a2a0ed203dc96309aa020c03d81ad1122094403e844f01b901ee11f82e080830bfc0204059899a002c17f803906e1002e0008327099a135415780010266083c132807b099a135401e803900b21e44005800f00f205ac081819100fb1474324405989b203bc172817701ae05e400984a712c60ffc04584d506a611bc155831100b210b40b581d1013605d4012843f020e01f203dc4cd09aa0abc26a80c9000204cc107826507fe022c26682e502f205dc00980d7007a00e42f9807b00fe064400584d90bda074401080ef02ea070a132c4cd03d5083e000832709aa133415784d5089204cc00084cd07320b940f58145835a17c416182b7022504ce00084cd01da042e01c814a809b12bc25a8953009a2132022c3b112a62512000c001099a07ac022840b010713f40d640458002135435584d9099a00f415782ad01de011417281ad0bd609440414001899a136401e80ef0d560ab426a82af007207ac00082ff08160dc44b1829305b6083c0ad81ad112214c413088d304a207842898803122e0c7c487400189aa1aac26c84cd007a02fc15782ad01de05d402281eb07fe00e4086841702f205dc04582e50026035c0a28555000217c413280b30216258c09984488217043406488e1004a0a4c02d810b0041)))) (q (q (ReplayFast.packedGroup 6 0x31608086da80630274071803107b20f1426684d70832015c1ae86ab0a62135426c80dd018a032c0cc80d508c2030c105839f01ce0c1c34440d589e21b0435186af0d7e0fa419140cb8d3a03a43c640c58d5614c426a84d912c609a403583470332030c105851d0d15030e27886f10d521a3437681e1060a11fc2b2406b822e1b0202bc4d90d560a4c26b825b12c603ec02b8603019604f2034c50b0d3900c601883e5006201ac07183d909a600e4268810b0a1a1a2c366869b04d6016e02d849d01dd00c606280e300d6027426986f501aa1a841ec86ad0d8e1a3c09984f704d6035c1bc830508fe13c41e280f5034615f4265803109d210642b980f106ba267c03480c30c0204e435c40f584961a84347826b0d8e1ab4131866303f210dc0cb897b02b621b42c0858301ea03dc2ef836d0a561ba42ca842f099e0aec377815309320422099c5eb13321ba4331819712f60db42c0412d8a1a19d2055c4cb04ee07c41bc80ab0b3901ae035811187ca0312076c47f09121972062c4ed0df101ae04e80e309a601aa058c50d0dc901ae1ec812300d6134428686cd0d160fac13b80ec80d70f141ea83d90162269c37a86c70cf6031420c835d09a21a3c265866303c60de418284f100d20dfc2ca80f1001a15a42988273099e01aa034c1f10b8216fc2cd81ab136a0c8437486ef058a01a2058c9a704ba274412189b70bd6167c23d826901e202c4298815b0222048e08586ac8223134427884cf02220f8c35d83950d9504460c2806a818b11fc2448734813b038c04e812309b203141ea86990d7a1a1c10584cd0dad03161ec80c50d461364348867f0416133435440c587b20f1406284d9099a06e2062c111025a161446e85250b7e17142ba855312aa136413780f309ae04cc130866d018a19c2099c26f01e6194432c80c583ee21bc1f680c5134a02fa096c4d90cfa135c34b83ed0b2a16fc2d98391099a1a72088c4d90d2a09bc07984d70d7604b41f682610221048e0718123013904b6351866f0d061aec1bd83ed135214dc2e8412387aa048c36a84cd0a3a1b5a091c3d5134e05ac29884d900ce048c32386310c6618d42d2819500ea1354322412382d60f544d3806709b2048c096813104aa14c40f484cd045e04cc11382230d1904ce0ef827911ea23dc4b888be826319d4266851d0ced04b64d3864f0ca2132c0f88223025a05ac298412d84ea0de427889f909aa196a091c6c10233133408bc51d0d8504563cd84cd0a3a1e72089c24b09f504463518657060a26344ad410f8a4a198a082c92b020a0ea204ec0e3013a043c071810307aa0f64080850d0d821a9c34d85850a4a19d4130865c821f0f641ea86a10d5a193436d86c70b0a14942be40fd89a60a7a04ec0e307b2027407e810b8a1a1a9a07ec3d501fa040e286864681fb03f4080c50d0da903f613e83f307ca03b6076852b0c2e07f428680ef899e1baa076c5950071027637a809d0a3a1be204ec0e307aa0f6435686c70db602742ca84d10181027607183d5134e019c32685bf0aea027406ac4d10da5027633d89a901a9019e12e82470bd6019c4db405780ae0272074c0530d25039e34084bb0d25039628e86cc81c7028426680e1835a0f0a06ec6cf0d0a1aec105869681b71d943d981690e79035e0fb80d589a61a3a064c751048e019a060c0c901821932035c6ad0db61a3c331806b0ddd0306060863f07d61902068c27d03f9032606086d307da1b6a060c3f307f21b2205fc275129102f6138867c8177006413886368143028414886fa810b145c37d408181020212054c3c7015102ce264816e815f0f640b040ab88be0b3a054c4c70719029e263837481471b0437282c90d4d028628687d8812f0f9c04b409f85c60b5c2c6836281370f642488338812f1bc404ac2410db9021e0f286f08107020c043875c81271144216409186f20dca045c6150f8d022639d874104161cda043c2250ea902163ab82250ec1020e11182270ecd020611182270ed501d6250807480ff134c1f2407b8552236203cc3d5126101d60b4827303e2088c1094071860a006a035c305032a1592034c4510bf5013e1ea804e80cb106c07e405b87d6167201ec03d099a015202cc7c1084e00f202ac6dd0dbd014e1bd83e905aa171c22c85c10bbe138c0444051878a17e200ec2d50039013e16d84fc809b155c0c54023804601d2022c1c5038e23ba020c041123a0acc4834041854e0a9447d4035891e00d201fc15502ae281201ec8ff0dc100e628686c0806307cc1268234805b13cc06a4029814601a2013c87511f60ad446c40258a421434370401d893e0b9a00dc2731295006613788628017002c0ea85e4802b254c201894480231434356400d801a0e2c35983f50d91003636986db07d21ae2005c1d5037e11d41a94007900a0c7418f891e800b001404980911225001646c809511c5000626a800101d2001c00284cd12c6129c0f58039055e27ec1d5880b08920bec04085ef08de0c4c005810d00f207340068173081a0642006c42d09ea13e4174801b02f2036c1ef831f08b5002e00284a7099a000407483ab010211bc0f5880b0bde0bec16f83ff13f613541578039007a001c005840d002213ec012801d138a039c0f7800d00320b94045816d02f9004600284cd03d6002c00080e90756129c04083111016) (q (ReplayFast.packedGroup 6 0x3628e806300c2003402c830300be042c2f886d70bd61b9c36184c70796046c26a86ec80c7147400680f680c3003402c805f062e011c27b851d0216018407b86c307aa1b5c1e28303093611fc26a80630b9617042cd85a310ba11e41a58349058a1b9c03682d30cce02340748209026d018e1f484d70d9d018612c89e30061011e0068059093614741f286f909f2224424986e70cbe106c023869d04ba19dc26c868d085213541284047907216044bd888e803b13e444884930769003600e84f9003a016402f8317078a1334042806107aa011c268800c808f0c0c24d847f0fe21fcc28686c70db60de42ca80730b82166c2d185390ab6217423c834b06920b14374806d05a617ec1e0809308821bbc25b82d505660a9c15b80470da624a441f88e3021a0e5c07580cc80c31334012401d899a007402c805f004a0f1424983d500c2018c278848b093611fc28686e90d8e000c0328197032a1a840648530810b0dbc12c8012803b122c23780590606017c26684d1077a003428686e909a21b4c26786ef08860072031c50d0cc5018628686da80bf0d7c02cc51d0d6e133428686b88097137c2b5800c809302b406340338dd2000c36d4017802e1b4c07284cd0d9d005e28686cc8027103c065400380061bd409a8084800704ec00b86a100261ab40d180030cf6189431080f5134e1bea00bc6ad009216a42cc80030066109433d815d0846005c0f980130346132418286c706f20f2c261838701b20e14190808f04020bbc312842b0a7627a4030804b10d9012633d81f309921b1c20d84f106f211aa019c00300660de41bd87bf09a2136c18540338cf607cc264841b09e211ac2e786ad08ca1b1a009c0030cf61324210841b09e203c410c8379002618b4315871b0ef212140af81f304a6065c024805910ee0d440bf80330172261c102405986f20162019c19704a6057c24283790a6a14f401981b300b300b42af40338066018a024c44d0f4d00ce129804906120512009c42101e208641bc80030cf613c424182c900b20ffc331835b0bae163c1c380330c4a02cc009403382fe060410186a080270d6c2eb858f070e02dc26480d909060c141e582c90b0e0c841bc815f014e0bbc141805f072a012400985cf125e106c1c980330a96149c0a58363089612cc25c845d07da065c07c405989920164241815f01521e2c129814680b3016439187270116101c20440f587960b2424183050992095c1db80f50c1a182c302859b0a661194192821701b2057402482ed011e25ca078c67b09921b1c356866302be0d6c1ca85d901e2158c2b882551382270c29889ad0d1d000e35686f50cf6132420d84f1060a1b1c1bc828105920f2c23483bb04220e6c2e785d7074e163c1bf8387009202dc09083ed07120afc23581f303ea189400141218d8e19ec37a851d09e20de423483bb07960e6c2648305068a023c1b082eb0422173c1d3837f0bae163c1c380d9059202dc024835f0502106c1d085b50b6e164c282853b07fa01842188121029a11ac0f881f503f6054416c82bf0a4618bc26e862882a308442ec858b0b9e11f42dc81a50571053623e80b282970e9c1bf830509e20fc41a180f9032e170a06cc37907960b241c380d90709051e0cb81f305920d6c22e83410b9e0a8c24a414586f2065c0f98467047616042c186050a56183c1c18170827b01ac346806b044e19b2068c0d1020504ee360811982321434363413984860a4c033413793722784018405987920f2c02c40958d561a7421c87750d3a04dc26c80950be2147434587030f0e08f43bf4095812a1a7209bc4d70d2d03ee24980fa826b2254012413386da16b41c340cf859a0ecc182811480af07c42658379060a11fc278841d0932263c02b84bd0b7e033c2bc821506fd022e20484050115046e2218344822b1e6c08a850d0f3d040e08b81030c99045e323851d099a1922044c089028d044e04481a6821302241b540fb87aa13e2045c48301f5022604486270a1a186a044c4cd0c3e147430d406b844a088c33b401b80aa022c266801b0de2225404a401b81161aac00d824b0112135403584fc8113135408484cd00aa1aac00d824b0de20894044829d02260904127878882271c4438c82070e5d006e26a811300aa042434d85f50daa1a9c27883050035044e08484d50112015437581c90a61022602a810909b2129c26685070d560a4c378808903be1c6410587208187077c32e401b8dd614c432e80ed0035015626a86ab0226015426684d9094e141c4a38269052614c41a381990a3a030a089c055021601ae04584cd0212136425383d50a0e14c4035826905260d1c10581990187030c36b410b8a4200f202ac08b099a042c44a851b00a9042e04584cd112a151a084c109099a136428e868c82131364345408b821212b426c810b01161112085c4730213145c266851d0ded03ee1bc8305117103de0a686f881eb121c0c640ef83261292074c33f102e0e042a140e789ae0004071c0310829037629480f304de08dc1d1403f807e05540c489208193269c14489d104ba122c27e859f07aa032206bc7a101ae14343d240d7899a1b643d140d58226046a026c4dd00ee013204ec6a104d61a3a02bc41d08c500c6071809d0062032c26c83d507b21a1c35e8419099a015c36b820b0d31032e01880e307aa) (ReplayFast.packedGroup 6 0x3c448801307b217ac1318103002a0a3c0088063007e01dc0328666802b07a40ff8004801f1bd433a828d11220f5436a801511220f5409d86d507b21a9c1e280ab09a61a2a002c023000a1034007802907b20f54088801f09d6134428680190d821a9c36a805b0d99007e014802307b204441ea800f000a007c010804308aa0b44486850d01450086088850d08821b0435386d50b2a0eec29586e50c2e114422986eb0112034200fc023005204441ea800f0a1a1b5400ac3eb09a21b32007c0230142008c37a80090d8e001420683d907aa0084275844109a61a3c007804111f6024c111845508a6011c04487e5053d003e01186f500120014206802109a613441ec86ad00c60f54270806107fe030424b8149001e0d5403b80ad0029003e27582c105ee176c00f84a5001e199c4e783650065008601186f507b200241ea86c7000a05040308221003200bc2688020805f1b6c35689130b2a12bc2e280930b16266c2f54021800a008c00c80eb0dea0f64356806300120f5427086c7081a01841ff80c1029200541aa82c101de0084013c4cf0ddd0056097812902560052010c5fb0dd20b24221845a800b008c01880050dea00242738023000a1bd400480610062008417282b511f212bc47e4021874a059427240058062018401183c507fe00a41ec83d50222059400283fb0a1a1b5436683eb004d001628686d50d821b341f58913000a01ec1f586a707320ddc2e8841f0b7e14ac37285b30c2e17ec1c781fd0b22008415d809e80530284011c4cd01c2133400483c507b217c437886c10d4e1b5401186b509ae258c26c86cd0d16082c11e869b0526040a011c5f100121b5426a86eb0de2014c26b86cc802b230448189050092227a004c51d0222151c00481ad067a225402c86a880130444004811700aa1ada004c009035a151c2f886d6801300241ee86df07da06b400a8110803b269c0334015821a135400e801504de03cc35b84d7011e1f4c06b841d09320c140118725049e08e2011c2610cee16143de401d89aa0ebc4d384d902d6021c00e871d0f661d9439e819500ea04e433b401d82d613644d384d509e2135c047876b0fa61c943a280d7090201c200ac4d70f09002608681ad0012143429086df002a1df43cb84d9094e023c2838777012a0a6a00ac5210dbe00240d6801500461adc079826f021a136426b80e7011e050400e867704c21c5c0228724803b13c40f989b10afe160c29580cf078a13e400e8493035206aa011c0f304de04340f1824f032e12044ad80dd0b0625542ae85890a5615440d881af00ba00a426c84d7094e039c26a809b0a0e00040a080cf0536049409382b9078a0704069806d02f6006c44884f90826050c011806b0102020c017835d05a60cd41ce82c705e100a613780f312b6160c29587ab0a4a0b340288798802b143437c4009821a06b400485210dbe269c08884d509b205ac3b8808703d2135c07380150fa5002600484d90221002621a81ad001214343b287b902d6036c39e89a703c207a438e88ef032a061c4a7831512b21ec2004c00902d60442004c10d035a002439c850d0a421d4c36f84d7134e039c3a2808703d2005606f895680131a3421a810d035a0a1c0b480090542269c043852c8013129c4d3808703d223bc0c3894f130a059c0ac80151232256447d8009005201f4035825d023d01160fb827506f60fb407982dd0a9e02fa01dc00d002100be286876f0a3a13343b64019803200bc01d809d045609c4034402f807609a401780a90033006401d8269013a02b4017c60704ba028200cc03b04d203ac1158229015e0064298826d04f21a84081819d014a198c0ef80b307a60a2c23b824508ea011426e802e808b14c4134809906ae012c022884a816709740f3401981d600ec11480af045609a40598019020602e405b807703160d5409f821b03b902e60598019020603ac01d8229015e08ac1348129016e062c1aa821d03b902de37c86f5001a1ab444a8230816700ec115828903cd02be08981090dea0034356403b8076134c088403b815a00ec04ec09d04ee02f2056c531015209cc34740a984f614c201dc0eb007609a44fb861103a6067c094824880930bac02440038fb6000c3f1403b807608b2053c25113ba1bc2049c6e90d5a0eec36d407b854e01ea047c3d9112202ba042c1310a1a19ea023c131025a19ea00dc4f908f613f412e85f909fe224400d86a70d361b9432e80470d1625ec2c0808f0d6a02144a386d4810b006c27c84fd04ba021444886e509fe1974023868b08f617e4353869b12f6160404986f50b0614ac0cb841b098a140c2ca86c08127106c34d85f1099a135c36a86f1002e12fc438408f832e106c27983030772201c37a84d50dd502361f2827109460fd42688016808f006c26c807f0de9006e00d84fd0bf2143426686ad008e02344a386da811b13f42fc84cd0d5a07e42be825d0d42065c44886e90d8e0db42c084d312f61a3a00dc08509fa17e427f889107ca147437c865f0d5217c40f180470dae135c26a80e70036005c22b8251022e00ec3c783ed1231021601e8241099a021401e408b8a6207fc0614085804a26ea024c11d0091013626f804c80e7140405d40138816004a030c40b00c10196160835480c3103c018405f831e07ba006c00d0142016628b851d0fd2))) (q (ReplayFast.packedGroup 5 0xbe400d84d901ce08bc09e80a308ae029c4924003801600140078009075e000a007c00f112a048a007c00f00120f2c09d400f800a00241d7800b00221344019850d001e1b3400280470012002c1f583690156170430280b106b6134c328400f80121434002804706f2002c4d3801706d216fc372802d0d350016002800b016200240028261003600e41bc8015001e004c44a841b098e007423784f70316167c01d869b0cba093c00c401d8072131c20d89d101aa0064286865c8033143434d819701fe01fc3454005801e006c00983c5112a0984004800b0dd2198c35686c7098e0b241bc80150dea00ec0f18077000a00dc4e886a1032e0db409985ad016a0e1402f83990c25003e44a826100120ebc00e800f00120ebc00e810307e601cc1d7810707ca143407e869b01e62322007c1030d421ab400786c680130064062400380120a340014019803e00640104007800e2024491402180160f5c07d802107aa006c01c83ef0a1a00e408186e50d4e1974051860f04fa09540af81470b9e1764037814f0ae207f44e186eb09ba1a2a010c3d50036011a00fc3d5003e17e4356401f8dea16ec0064019803201e41ea896500360b6a00cc6db003201e406240198032006c1ea81008033013c080400b8016004601c86c68017002c1308891002200560f4808b00090046448800b0032040c008801f09162744130801307b2005426e8295004201344d781d88043197434d86a701da1ad43758197083a023200ac8910032040c008801f00260f541e280150daa1a2c04886b4802b122c44883d90041004600582611122004c1ec848b002a0044031802180ee062c1aa830f058217ec1e082f701120d64071401f9122002c00c810309162744130801307b21a8433186ad0dea0054031807703160d5418782c1085e17ec0ad82f7086e013434740198016122c4e8826111220f541ec80190d42003c356401991220f641ea800b04c2122c4e880190d4e22442f5824b07aa1b541f985950b8a2554142869a8033004400f850d001f043c36d400b91220f541ec83c50bd6122c007800b021a006413181050232021400a8011135a018c330830f07520684134850d0db61a3c276822300ae009c37c4019801e17ac12f8019003f143435040198016003c44883d507b2011c28686db0d5a1614363400b8032003c44883d902060044007889100260f642f58063003e00a4160835513e6008421e800b05fa26540154021801e22442f583d90026018c00f80210a6100a600788910bd60f640098063003e14c44b38021836e0784002401f833601dc1aa82c111d6259c01a82f7036e013420085b08033) (q (ReplayFast.packedGroup 2 0x3426a889111a61044266801b0012136426b8449045e04f400089f3000e1a9a004c89100060014266800d09aa029c22b88d3003627840058008801b001400d89e10006133444884d9027a08bc20982f906fa04ea005c4d9027a08bc1f04005912a001420b40098d82003408a40058006133400184d51122) (ReplayFast.packedGroup 1 0x6133400080a080070384000c001007a0014001850f0de2133437a40058002009400084cd012d000e3a780018006008c44a8003000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13504 : (runProg 6 (evenMask 217) (s13504,get4 s13504 0) p13504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h96 h106 h111 h120 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s13504 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6826 u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1305,Z2456,Z3861⟩,⟨⟨Z333,Z7181,Z333,Z333⟩,Z1565,(R u53 Z2757 53),(R (R Z4802 u14 14) u78 78)⟩,⟨⟨Z641,Z7650,Z641,Z641⟩,(R u68 Z1864 68),Z3211,(R Z4933 u120 120)⟩,⟨(R u4 Z990 4),Z2151,Z3594,(R Z5550 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6907,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1394,Z2560,(R (R Z4045 u14 14) u78 78)⟩,⟨⟨(R u68 Z372 68),Z7232,(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1604 u96 96),(R u53 Z2819 53),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨Z721,Z7707,Z721,Z721⟩,Z1945,(R u64 (R u32 Z3284 32) 64),(R (R Z5153 u106 106) u120 120)⟩,⟨(R u117 Z1067 117),Z2267,Z3683,(R Z5676 u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6943 u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1487,Z2666,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z7334,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u65 Z1689 65),(R u57 Z2949 57),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120)⟩,⟨⟨Z758,(R Z7834 u111 111),Z758,Z758⟩,Z1984,Z3384,(R (R Z5273 u106 106) u120 120)⟩,⟨Z1129,(R (R Z2345 u111 111) u125 125),Z3738,(R (R Z5770 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z7037,(R Z249 u14 14),(R Z249 u14 14)⟩,Z1544,(R u53 Z2728 53),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u68 Z580 68),Z7451,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1822 4),Z3052,(R (R Z4888 u14 14) u78 78)⟩,⟨Z888,Z2044,Z3531,Z5387⟩,⟨(R u32 Z1191 32),Z2407,Z3792,Z5855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6835,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1331,(R u64 Z2471 64),Z3875⟩,⟨⟨(R u4 Z341 4),Z7186,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1590,(R u53 Z2763 53),(R (R Z4808 u14 14) u78 78)⟩,⟨⟨(R Z649 u78 78),Z7661,(R Z649 u78 78),(R Z649 u78 78)⟩,(R u53 Z1891 53),(R u64 (R u32 Z3268 32) 64),(R Z5025 u120 120)⟩,⟨(R u68 Z1008 68),Z2194,Z3614,(R Z5568 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6914 u111 111),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1422,Z2582,Z4367⟩,⟨⟨(R u1 Z389 1),(R Z7245 u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u64 (R u32 Z1616 32) 64),(R u117 Z2847 117),(R (R Z4846 u14 14) u78 78)⟩,⟨⟨Z733,(R Z7720 u111 111),Z733,Z733⟩,Z1959,Z3331,(R Z5179 u120 120)⟩,⟨Z1088,(R Z2291 u106 106),Z3707,Z5705⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6976,(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1499 u89 89) u125 125),Z2672,(R (R Z4748 u14 14) u78 78)⟩,⟨⟨Z541,(R Z7367 u111 111),Z541,Z541⟩,Z1729,(R u57 Z2955 57),(R (R Z4868 u14 14) u78 78)⟩,⟨Z793,Z1998,Z3422,Z5290⟩,⟨Z1151,Z2350,Z3754,(R (R Z5785 u106 106) u120 120)⟩⟩,⟨⟨⟨Z277,Z7112,Z277,Z277⟩,Z1553,(R u53 Z2735 53),(R (R Z4781 u14 14) u78 78)⟩,⟨⟨(R u68 Z587 68),(R Z7509 u111 111),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1834 4),Z3098,(R (R Z4893 u14 14) u78 78)⟩,⟨Z935,Z2065,Z3540,(R Z5472 u106 106)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2412,Z3806,(R Z5864 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6872,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1339 u89 89) u122 122),Z2498,Z3881⟩,⟨⟨(R u4 Z351 4),Z7194,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1594,(R u117 Z2787 117),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨Z707,Z7674,Z707,Z707⟩,(R u117 Z1911 117),(R u64 Z3275 64),(R Z5069 u120 120)⟩,⟨(R u68 Z1015 68),(R Z2212 u59 59),Z3641,Z5580⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6926,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1443 u96 96),(R Z2609 u113 113),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨(R u65 Z418 65),Z7281,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1623 32),(R u64 Z2877 64),(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z743,(R Z7784 u111 111),Z743,Z743⟩,Z1968,Z3351,Z5184⟩,⟨Z1100,Z2299,Z3718,Z5740⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6998 u111 111),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u32 Z1504 32),Z2694,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R u4 Z551 4),(R Z7395 u111 111),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1764 u106 106),(R u123 (R u121 Z3028 121) 123),(R (R Z4874 u14 14) u78 78)⟩,⟨(R (R Z810 u78 78) u96 96),Z2016,Z3465,(R Z5309 u120 120)⟩,⟨Z1172,Z2365,Z3776,(R Z5807 u120 120)⟩⟩,⟨⟨⟨Z302,Z7124,Z302,Z302⟩,(R u32 Z1557 32),(R u117 Z2741 117),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z599,Z7576,Z599,Z599⟩,Z1839,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4898 u14 14) u78 78) u120 120)⟩,⟨Z969,(R Z2079 u120 120),Z3570,Z5500⟩,⟨(R u57 Z1239 57),Z2416,Z3830,(R Z6661 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6901,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1373,(R (R Z2505 u111 111) u128 128),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨(R u68 Z365 68),Z7200,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1599,(R u53 Z2807 53),(R (R Z4818 u14 14) u78 78)⟩,⟨⟨Z714,(R Z7685 u111 111),Z714,Z714⟩,Z1935,(R u64 (R u32 Z3280 32) 64),(R Z5111 u120 120)⟩,⟨(R u53 Z1038 53),Z2242,Z3671,Z5660⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6936,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1471,(R Z2635 u59 59),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z456,Z7303,Z456,Z456⟩,(R u32 Z1627 32),(R u57 Z2927 57),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R Z754 u111 111),(R Z7805 u111 111),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1974,Z3359,Z5219⟩,⟨Z1114,Z2320,Z3729,Z5751⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7013 u111 111),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u32 Z1515 32),(R Z2714 u120 120),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u4 Z561 4),(R Z7431 u111 111),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1790,(R u123 (R u121 Z3038 121) 123),(R (R Z4881 u14 14) u78 78)⟩,⟨(R u65 Z849 65),(R Z2028 u111 111),Z3472,Z5328⟩,⟨Z1179,Z2388,Z3783,(R Z5833 u120 120)⟩⟩,⟨⟨⟨Z328,Z7161,Z328,Z328⟩,(R u32 Z1561 32),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R Z620 u14 14),Z7637,(R Z620 u14 14),(R Z620 u14 14)⟩,(R u68 Z1857 68),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z4902 u14 14) u78 78)⟩,⟨(R u4 Z980 4),(R u57 Z2089 57),Z3579,Z5531⟩,⟨Z1288,Z2420,Z3839,(R Z6803 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6827,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1310,Z2459,Z3866⟩,⟨⟨(R u4 Z335 4),Z7182,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1566,(R u53 Z2759 53),(R (R (R Z4803 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z646 u78 78),Z7654,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u53 Z1874 53),(R u64 Z3219 64),(R Z4975 u120 120)⟩,⟨(R u68 Z999 68),Z2154,Z3595,(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6909,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u32 Z1395 32),Z2573,(R (R Z4046 u14 14) u78 78)⟩,⟨⟨(R u68 Z373 68),(R Z7235 u111 111),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 Z1611 32),(R u53 Z2820 53),(R (R (R Z4839 u14 14) u78 78) u106 106)⟩,⟨⟨Z723,Z7708,Z723,Z723⟩,Z1948,Z3317,(R Z5156 u106 106)⟩,⟨Z1076,Z2274,Z3684,Z5677⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6944,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R Z1495 u89 89) u125 125),Z2667,(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z493,Z7337,Z493,Z493⟩,(R u65 Z1692 65),(R u57 Z2950 57),(R (R (R Z4865 u14 14) u78 78) u106 106)⟩,⟨⟨(R u32 Z768 32),Z7838,(R u32 Z768 32),(R u32 Z768 32)⟩,Z1985,Z3386,(R Z5281 u120 120)⟩,⟨Z1132,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3739,(R Z5778 u106 106)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z7038,(R Z250 u14 14),(R Z250 u14 14)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2729 53),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u68 Z581 68),(R Z7476 u111 111),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1825 4),(R u64 Z3069 64),(R (R Z4889 u14 14) u78 78)⟩,⟨Z897,Z2055,Z3534,(R Z5412 u120 120)⟩,⟨(R u32 Z1197 32),Z2408,Z3801,(R Z5859 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6845 u111 111),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1336 u89 89) u122 122),Z2491,Z3876⟩,⟨⟨(R u4 Z345 4),Z7190,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1591,(R u117 Z2784 117),(R (R (R Z4809 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z650 u78 78),Z7663,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u117 Z1900 117),(R u64 (R u32 Z3271 32) 64),(R Z5038 u120 120)⟩,⟨(R u68 Z1010 68),Z2196,Z3619,Z5571⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6915,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1424,Z2585,Z4509⟩,⟨⟨(R u1 Z392 1),Z7246,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1617 32),(R u117 Z2848 117),(R (R Z4847 u14 14) u78 78)⟩,⟨⟨Z736,Z7723,Z736,Z736⟩,Z1963,Z3337,Z5180⟩,⟨Z1090,(R Z2292 u106 106),Z3710,(R Z5714 u106 106)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z6979 u111 111),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1500,Z2677,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z543,(R Z7380 u111 111),Z543,Z543⟩,Z1734,(R u57 Z2956 57),(R (R Z4870 u14 14) u78 78)⟩,⟨(R (R Z805 u78 78) u96 96),Z2001,Z3441,Z5305⟩,⟨Z1157,Z2353,Z3756,(R Z5787 u106 106)⟩⟩,⟨⟨⟨(R Z280 u78 78),Z7116,(R Z280 u78 78),(R Z280 u78 78)⟩,(R u32 Z1554 32),(R u53 Z2736 53),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨(R u68 Z589 68),(R Z7528 u111 111),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1836 4),(R (R Z3104 u122 122) u128 128),(R (R (R Z4894 u14 14) u78 78) u120 120)⟩,⟨Z966,Z2067,Z3543,Z5478⟩,⟨(R (R Z1232 u96 96) u120 120),Z2413,Z3808,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1363 u59 59),(R (R Z2501 u111 111) u128 128),Z3882⟩,⟨⟨(R u4 Z352 4),Z7196,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1595,(R u117 Z2788 117),(R (R Z4815 u14 14) u78 78)⟩,⟨⟨Z709,(R Z7675 u111 111),Z709,Z709⟩,(R u117 Z1913 117),(R u64 Z3276 64),Z5070⟩,⟨(R u68 Z1016 68),(R u123 Z2223 123),Z3642,(R Z5582 u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6928,(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1445 u96 96),(R (R Z2611 u113 113) u122 122),(R (R Z4735 u14 14) u78 78)⟩,⟨⟨(R u65 Z424 65),(R Z7290 u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u64 (R u32 Z1624 32) 64),Z2878,(R (R Z4851 u14 14) u78 78)⟩,⟨⟨Z745,Z7797,Z745,Z745⟩,Z1970,Z3352,(R Z5187 u120 120)⟩,⟨Z1101,Z2316,Z3719,Z5744⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7006 u111 111),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1505,Z2706,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u4 Z554 4),Z7423,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1765,(R u123 (R u121 Z3029 121) 123),(R (R Z4875 u14 14) u78 78)⟩,⟨(R u1 Z814 1),(R Z2024 u111 111),Z3467,Z5311⟩,⟨Z1176,Z2376,Z3778,Z5808⟩⟩,⟨⟨⟨Z303,Z7126,Z303,Z303⟩,(R u32 Z1558 32),(R u117 Z2744 117),(R (R Z4793 u14 14) u78 78)⟩,⟨⟨Z615,Z7586,Z615,Z615⟩,(R u68 Z1848 68),(R u57 (R u53 Z3123 53) 57),(R (R (R Z4899 u14 14) u78 78) u120 120)⟩,⟨(R u4 Z973 4),(R Z2080 u120 120),Z3574,(R Z5503 u120 120)⟩,⟨(R u57 Z1242 57),Z2417,Z3833,(R Z6663 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6902,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1375,(R u57 (R u53 Z2512 53) 57),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩,⟨⟨(R u68 Z366 68),Z7220,(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1600 u96 96),(R u53 Z2809 53),(R (R (R Z4822 u14 14) u78 78) u120 120)⟩,⟨⟨Z716,Z7695,Z716,Z716⟩,Z1937,(R u64 Z3281 64),Z5137⟩,⟨(R u117 Z1053 117),Z2243,Z3675,(R (R Z5668 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6938,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1472,(R Z2639 u59 59),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R Z461 u14 14),(R Z7304 u111 111),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1659,(R u57 Z2928 57),(R (R (R Z4859 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z755 u111 111),Z7806,(R Z755 u111 111),(R Z755 u111 111)⟩,Z1976,Z3373,(R Z5231 u120 120)⟩,⟨Z1116,Z2321,Z3733,(R (R Z5757 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7025,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1531,(R Z2717 u120 120),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u4 Z563 4),Z7432,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1815,(R u123 (R u121 Z3039 121) 123),(R (R Z4882 u14 14) u78 78)⟩,⟨Z864,(R Z2029 u111 111),Z3495,Z5329⟩,⟨Z1180,(R (R Z2399 u78 78) u106 106),Z3786,(R Z5834 u120 120)⟩⟩,⟨⟨⟨Z329,Z7173,Z329,Z329⟩,(R u32 Z1562 32),Z2753,(R (R Z4798 u14 14) u78 78)⟩,⟨⟨Z637,(R Z7640 u111 111),Z637,Z637⟩,(R u68 Z1859 68),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4903 u14 14) u78 78)⟩,⟨(R u4 Z984 4),(R u57 Z2095 57),Z3589,(R Z5538 u120 120)⟩,⟨Z1291,Z2425,Z3840,Z6821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z6831,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1313,(R u64 Z2460 64),Z3868⟩,⟨⟨(R u4 Z339 4),Z7184,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1569,(R u53 Z2760 53),(R (R Z4804 u14 14) u78 78)⟩,⟨⟨(R Z647 u78 78),Z7655,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u53 Z1879 53),(R Z3237 u59 59),(R Z5008 u120 120)⟩,⟨(R u68 Z1004 68),Z2157,Z3596,Z5556⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6911,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u32 Z1401 32),Z2576,(R (R Z4047 u14 14) u78 78)⟩,⟨⟨(R u68 Z377 68),Z7236,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u64 (R u32 Z1613 32) 64),(R u53 Z2821 53),(R (R Z4841 u14 14) u78 78)⟩,⟨⟨Z728,Z7710,Z728,Z728⟩,Z1949,Z3323,Z5162⟩,⟨Z1079,Z2287,Z3691,Z5679⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6962,(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1496 u89 89) u125 125),Z2668,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z512,(R Z7340 u111 111),Z512,Z512⟩,Z1712,(R u57 Z2952 57),(R (R (R Z4866 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z780 u14 14),(R Z7840 u111 111),(R Z780 u14 14),(R Z780 u14 14)⟩,Z1986,Z3413,Z5282⟩,⟨Z1137,Z2348,Z3741,(R Z5782 u106 106)⟩⟩,⟨⟨⟨(R Z275 u78 78),Z7053,(R Z275 u78 78),(R Z275 u78 78)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2731 53),(R (R Z4769 u14 14) u78 78)⟩,⟨⟨(R u68 Z583 68),Z7477,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1828 4),(R u123 Z3086 123),(R (R (R Z4890 u14 14) u78 78) u120 120)⟩,⟨Z911,Z2058,Z3538,Z5461⟩,⟨Z1209,Z2410,Z3803,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6857,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1337 u89 89) u122 122),Z2493,Z3877⟩,⟨⟨(R u4 Z346 4),Z7191,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1592,(R u117 Z2785 117),(R (R Z4810 u14 14) u78 78)⟩,⟨⟨Z705,(R Z7664 u111 111),Z705,Z705⟩,(R u117 Z1905 117),(R u64 (R u32 Z3273 32) 64),(R Z5052 u120 120)⟩,⟨(R u68 Z1012 68),Z2207,Z3620,(R Z5577 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6917,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1441 u96 96),(R (R Z2607 u113 113) u122 122),Z4511⟩,⟨⟨(R u1 Z398 1),(R Z7254 u111 111),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1618 32),Z2865,(R (R Z4848 u14 14) u78 78)⟩,⟨⟨Z737,Z7728,Z737,Z737⟩,Z1965,Z3339,Z5182⟩,⟨Z1093,Z2293,Z3712,(R Z5721 u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6980,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u32 Z1501 32),Z2678,(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z544,(R Z7385 u111 111),Z544,Z544⟩,(R Z1760 u106 106),(R u123 (R u121 Z3026 121) 123),(R (R (R Z4872 u14 14) u78 78) u120 120)⟩,⟨(R (R Z807 u78 78) u96 96),Z2009,Z3446,(R Z5307 u120 120)⟩,⟨Z1163,Z2354,Z3763,(R Z5798 u120 120)⟩⟩,⟨⟨⟨Z281,Z7120,Z281,Z281⟩,(R u32 Z1555 32),(R u117 Z2737 117),(R (R Z4784 u14 14) u78 78)⟩,⟨⟨(R u68 Z590 68),Z7567,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1837 4),(R u57 (R u53 Z3110 53) 57),(R (R Z4895 u14 14) u78 78)⟩,⟨Z967,Z2071,Z3563,Z5496⟩,⟨(R (R Z1233 u96 96) u120 120),Z2414,Z3823,(R Z5871 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6886,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1364 u59 59),(R (R Z2503 u111 111) u128 128),Z3884⟩,⟨⟨(R u4 Z353 4),Z7198,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1596,(R u117 Z2789 117),(R (R (R Z4816 u14 14) u78 78) u106 106)⟩,⟨⟨Z710,Z7676,Z710,Z710⟩,(R u117 Z1914 117),(R u64 (R u32 Z3277 32) 64),Z5072⟩,⟨(R u53 Z1027 53),Z2224,Z3645,(R Z5583 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6934,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1469,Z2613,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z440,Z7299,Z440,Z440⟩,(R u64 (R u32 Z1625 32) 64),(R u64 Z2879 64),(R (R (R Z4855 u14 14) u78 78) u120 120)⟩,⟨⟨Z748,(R Z7800 u111 111),Z748,Z748⟩,Z1971,Z3353,(R Z5189 u120 120)⟩,⟨Z1105,Z2318,Z3725,(R Z5747 u120 120)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7009,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u32 Z1511 32),Z2707,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u4 Z555 4),Z7428,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1782,(R u123 (R u121 Z3036 121) 123),(R (R (R Z4879 u14 14) u78 78) u120 120)⟩,⟨(R u65 Z840 65),(R Z2025 u111 111),Z3470,(R Z5317 u106 106)⟩,⟨Z1177,Z2377,Z3780,(R Z5811 u120 120)⟩⟩,⟨⟨⟨Z304,(R Z7155 u111 111),Z304,Z304⟩,(R u32 Z1559 32),(R u117 Z2745 117),(R (R (R Z4795 u14 14) u78 78) u120 120)⟩,⟨⟨Z618,Z7633,Z618,Z618⟩,(R u68 Z1853 68),Z3183,(R (R (R Z4900 u14 14) u78 78) u120 120)⟩,⟨(R u4 Z976 4),(R Z2082 u120 120),Z3575,(R Z5504 u120 120)⟩,⟨(R u57 Z1244 57),Z2418,Z3835,Z6781⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6905,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u123 Z1376 123),(R u57 (R u53 Z2518 53) 57),(R (R Z4038 u14 14) u78 78)⟩,⟨⟨(R u68 Z367 68),Z7227,(R u68 Z367 68),(R u68 Z367 68)⟩,(R Z1601 u96 96),(R u53 Z2817 53),(R (R Z4823 u14 14) u78 78)⟩,⟨⟨Z718,(R Z7702 u111 111),Z718,Z718⟩,Z1939,(R u64 (R u32 Z3282 32) 64),Z5145⟩,⟨(R u117 Z1058 117),Z2244,Z3677,(R Z5669 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6940,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1473,(R u123 Z2647 123),(R (R (R Z4741 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z462 u14 14),Z7305,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u1 Z1663 1),(R (R u57 Z2929 57) u59 59),(R (R (R Z4860 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z756 u111 111),Z7821,(R Z756 u111 111),(R Z756 u111 111)⟩,Z1977,Z3375,Z5265⟩,⟨Z1118,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3735,(R Z5758 u106 106)⟩⟩,⟨⟨⟨Z228,(R Z7028 u111 111),Z228,Z228⟩,Z1533,(R u53 Z2726 53),(R (R (R Z4764 u14 14) u78 78) u120 120)⟩,⟨⟨(R u68 Z574 68),(R Z7441 u111 111),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1816,(R u123 (R u121 Z3040 121) 123),(R (R (R Z4885 u14 14) u78 78) u120 120)⟩,⟨Z879,Z2030,Z3527,(R Z5379 u106 106)⟩,⟨Z1181,Z2405,Z3787,(R Z5849 u120 120)⟩⟩,⟨⟨⟨Z330,Z7176,Z330,Z330⟩,(R u32 Z1563 32),(R u53 Z2754 53),(R (R Z4799 u14 14) u78 78)⟩,⟨⟨Z638,Z7641,Z638,Z638⟩,(R u68 Z1860 68),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4904⟩,⟨(R u4 Z987 4),Z2147,Z3591,Z5539⟩,⟨Z1294,Z2426,Z3841,Z6823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6833,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1326,(R u64 Z2462 64),Z3873⟩,⟨⟨(R u4 Z340 4),(R Z7185 u111 111),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1570,(R u53 Z2761 53),(R (R Z4805 u14 14) u78 78)⟩,⟨⟨(R Z648 u78 78),(R Z7657 u111 111),(R Z648 u78 78),(R Z648 u78 78)⟩,(R u53 Z1885 53),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z5017 u106 106) u120 120)⟩,⟨(R u68 Z1006 68),Z2161,Z3613,(R Z5562 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6913,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u32 Z1407 32),Z2581,(R (R Z4048 u14 14) u78 78)⟩,⟨⟨(R u68 Z379 68),Z7242,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u64 (R u32 Z1615 32) 64),(R u117 Z2846 117),(R (R (R Z4845 u14 14) u78 78) u120 120)⟩,⟨⟨Z729,Z7719,Z729,Z729⟩,Z1954,Z3325,Z5177⟩,⟨Z1087,(R Z2289 u106 106),Z3696,(R Z5704 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6964,(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1498 u89 89) u125 125),Z2671,(R (R (R Z4747 u14 14) u78 78) u120 120)⟩,⟨⟨Z515,Z7341,Z515,Z515⟩,Z1726,(R u57 Z2954 57),(R (R (R Z4867 u14 14) u78 78) u106 106)⟩,⟨Z791,Z1995,Z3420,Z5283⟩,⟨Z1146,Z2349,Z3750,(R (R Z5784 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z7079 u111 111),(R Z276 u78 78),(R Z276 u78 78)⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2732 53),(R (R (R Z4780 u14 14) u78 78) u120 120)⟩,⟨⟨(R u68 Z586 68),(R Z7486 u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1831 4),(R u123 Z3088 123),(R (R Z4891 u14 14) u78 78)⟩,⟨Z913,Z2061,Z3539,(R Z5470 u106 106)⟩,⟨(R Z1229 u96 96),Z2411,Z3805,(R Z5863 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1338 u89 89) u122 122),Z2495,Z3880⟩,⟨⟨(R u4 Z347 4),Z7192,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1593,(R u117 Z2786 117),(R (R Z4812 u14 14) u78 78)⟩,⟨⟨Z706,Z7665,Z706,Z706⟩,(R u117 Z1909 117),(R u64 (R u32 Z3274 32) 64),Z5065⟩,⟨(R u68 Z1013 68),(R Z2210 u59 59),Z3629,Z5578⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6924,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1442 u96 96),(R (R Z2608 u113 113) u122 122),Z4707⟩,⟨⟨(R u65 Z415 65),(R Z7280 u111 111),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1620 32),(R u64 Z2876 64),(R (R (R Z4849 u14 14) u78 78) u106 106)⟩,⟨⟨Z739,(R Z7779 u111 111),Z739,Z739⟩,Z1966,Z3341,(R Z5183 u120 120)⟩,⟨Z1098,Z2295,Z3713,(R Z5734 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6989 u111 111),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u32 Z1502 32),Z2683,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u4 Z548 4),Z7386,(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1762 u106 106),(R u123 (R u121 Z3027 121) 123),(R (R Z4873 u14 14) u78 78)⟩,⟨(R (R Z808 u78 78) u96 96),Z2010,Z3462,(R Z5308 u120 120)⟩,⟨Z1169,Z2356,Z3775,(R Z5803 u120 120)⟩⟩,⟨⟨⟨Z301,Z7123,Z301,Z301⟩,(R u32 Z1556 32),(R u117 Z2740 117),(R (R (R Z4789 u14 14) u78 78) u106 106)⟩,⟨⟨(R u68 Z592 68),(R Z7575 u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1838 4),(R u57 (R u53 Z3116 53) 57),(R (R Z4897 u14 14) u78 78)⟩,⟨Z968,(R Z2077 u120 120),Z3568,Z5498⟩,⟨(R (R Z1234 u96 96) u120 120),Z2415,Z3829,Z5872⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6898 u111 111),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1367 u59 59),(R (R Z2504 u111 111) u128 128),Z3885⟩,⟨⟨(R u68 Z361 68),(R Z7199 u111 111),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1598,Z2806,(R (R Z4817 u14 14) u78 78)⟩,⟨⟨Z712,Z7683,Z712,Z712⟩,Z1924,(R u64 (R u32 Z3279 32) 64),Z5099⟩,⟨(R u53 Z1032 53),(R (R Z2237 u105 105) u111 111),Z3660,Z5585⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6935,(R u68 Z163 68),(R u68 Z163 68)⟩,Z1470,(R Z2634 u59 59),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z450,Z7301,Z450,Z450⟩,(R u64 (R u32 Z1626 32) 64),Z2882,(R (R Z4856 u14 14) u78 78)⟩,⟨⟨(R Z753 u111 111),Z7801,(R Z753 u111 111),(R Z753 u111 111)⟩,Z1972,Z3355,(R Z5218 u120 120)⟩,⟨Z1113,Z2319,Z3726,(R Z5748 u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7010,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 Z1513 32),(R Z2713 u120 120),(R (R (R Z4758 u14 14) u78 78) u106 106)⟩,⟨⟨(R u4 Z557 4),Z7429,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1788,(R u123 (R u121 Z3037 121) 123),(R (R Z4880 u14 14) u78 78)⟩,⟨(R u65 Z843 65),(R Z2027 u111 111),Z3471,Z5318⟩,⟨Z1178,Z2382,Z3782,(R Z5812 u120 120)⟩⟩,⟨⟨⟨Z327,(R Z7160 u111 111),Z327,Z327⟩,(R u32 Z1560 32),(R u117 Z2751 117),(R (R Z4796 u14 14) u78 78)⟩,⟨⟨Z619,Z7634,Z619,Z619⟩,(R u68 Z1854 68),Z3204,(R (R Z4901 u14 14) u78 78)⟩,⟨(R u4 Z978 4),(R u57 Z2086 57),Z3577,Z5529⟩,⟨(R u57 Z1248 57),Z2419,Z3837,Z6787⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6906,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1384,(R u57 (R u53 Z2524 53) 57),(R (R Z4040 u14 14) u78 78)⟩,⟨⟨(R u68 Z371 68),Z7229,(R u68 Z371 68),(R u68 Z371 68)⟩,(R Z1602 u96 96),(R u53 Z2818 53),(R (R Z4824 u14 14) u78 78)⟩,⟨⟨Z720,Z7706,Z720,Z720⟩,Z1942,(R u64 (R u32 Z3283 32) 64),(R Z5148 u106 106)⟩,⟨(R u117 Z1064 117),Z2245,Z3682,(R Z5671 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6942,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1476,Z2649,(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z7332,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1680,(R u57 Z2948 57),(R (R (R Z4863 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z757 u111 111),(R Z7824 u111 111),(R Z757 u111 111),(R Z757 u111 111)⟩,Z1982,Z3382,Z5266⟩,⟨Z1125,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3737,(R Z5760 u106 106)⟩⟩,⟨⟨⟨Z244,(R Z7034 u111 111),Z244,Z244⟩,Z1535,(R u53 Z2727 53),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨(R u68 Z577 68),(R Z7450 u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1818,(R u123 (R u121 Z3041 121) 123),(R (R Z4886 u14 14) u78 78)⟩,⟨Z882,Z2033,Z3530,(R Z5381 u106 106)⟩,⟨(R u32 Z1184 32),Z2406,Z3789,Z5854⟩⟩,⟨⟨⟨Z332,Z7180,Z332,Z332⟩,Z1564,(R u53 Z2756 53),(R (R Z4801 u14 14) u78 78)⟩,⟨⟨Z640,(R Z7649 u111 111),Z640,Z640⟩,(R u68 Z1862 68),(R (R Z3208 u125 125) u128 128),(R Z4917 u120 120)⟩,⟨(R u4 Z989 4),Z2149,Z3593,(R (R Z5547 u106 106) u120 120)⟩,⟨Z1300,Z2454,Z3854,Z6825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13504 ok13504)
