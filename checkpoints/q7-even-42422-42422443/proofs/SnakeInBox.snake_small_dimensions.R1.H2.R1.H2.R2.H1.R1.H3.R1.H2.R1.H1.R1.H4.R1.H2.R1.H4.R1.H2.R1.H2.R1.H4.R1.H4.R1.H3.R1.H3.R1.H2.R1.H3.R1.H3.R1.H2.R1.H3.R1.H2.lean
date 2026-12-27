import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s26248 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107233392) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1144040763417215060) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1153003977508569102) (lf 14698504331) (lf 14698504331)) (node (lf 9224480056518695862450) (lf 7674728344649111994430) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1384593) (lf 11543543852) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 1022435872199081998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415303) (lf 8117396136133673811988) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606975708)) (node (node (lf 10403094675) (lf 14362771508) (lf 10403094675) (lf 10403094675)) (node (lf 16577405079) (lf 1022418281489170468) (lf 16577405079) (lf 16577405079)) (node (lf 57731139018789) (lf 8560027928508030550048) (lf 57731139018789) (lf 57731139018789)) (lf 3375413)) (node (node (lf 14832377997) (lf 116554944118860) (lf 14832377997) (lf 14832377997)) (node (lf 12416589985) (lf 1022431477776384068) (lf 12416589985) (lf 12416589985)) (node (lf 7584194637) (lf 8560081975002093977638) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 1335431) (lf 138553095938172) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 1135033558256894052) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226405969936) (lf 7305658328797149446158) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16980549813)) (node (node (lf 13624270987) (lf 9150620983040286703660) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 1022435872601735188) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441764553) (lf 693636810013884438) (lf 119311441764553) (lf 119311441764553)) (lf 17249018097)) (node (node (lf 14295408787) (lf 139652607934516) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289616048152) (lf 1022431475763118118) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076870067985174806694) (lf 855771894291857440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935)) (node (node (lf 270351) (lf 139653412601932) (lf 270351) (lf 270351)) (node (lf 8338874188302428700867) (lf 1022438076188426328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114734831) (lf 882802288551755824) (lf 17114734831) (lf 17114734831)) (lf 783720902088310828))) (node (node (node (lf 1613957) (lf 139654889177093) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 1022398488668962828) (lf 33538393350181) (lf 33538393350181)) (node (lf 8043744303020015894674) (lf 8560172033800502018062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872496543863466164312)) (node (node (lf 1171471) (lf 139649654292526) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 1022438071759241238) (lf 12148170899) (lf 12148170899)) (node (lf 1126020867820175514) (lf 1153018271696814102) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3260685)) (node (node (lf 5972893719) (lf 1135009369000869946) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1044959919931719728) (lf 34638710399003) (lf 34638710399003)) (node (lf 108807456308923179341512744) (lf 1153030366995988512) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211601)) (node (node (lf 2617548835) (lf 16644751480) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558448218118) (lf 5903633720499123699724) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 141303419347121) (lf 1153035865627951152) (lf 141303419347121) (lf 141303419347121)) (lf 139649654759470))) (node (node (node (lf 335889) (lf 9297969755648862617644) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 140752723214348) (lf 1433647) (lf 1433647)) (node (lf 134705007239381) (lf 6493974571253223391252) (lf 134705007239381) (lf 134705007239381)) (lf 9445854497302006923448)) (node (node (lf 5436219409) (lf 139649654489134) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1022413883174158368) (lf 99517816152213) (lf 99517816152213)) (node (lf 729169) (lf 8560081968405024210970) (lf 729169) (lf 729169)) (lf 3195173)) (node (node (lf 14564139161) (lf 1116994970223149114) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 114355853721660) (lf 1564735) (lf 1564735)) (node (lf 1958125) (lf 855774093315112996) (lf 1958125) (lf 1958125)) (lf 3539301)) (node (node (lf 810742502000967812) (lf 136355548954736) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047028805) (lf 140746884087820) (lf 7047028805) (lf 7047028805)) (node (lf 111830139851395718072385586) (lf 972881979022753852) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12483354682)))) (node (node (node (node (lf 155659) (lf 2080903) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1144052858045300820) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688525) (lf 8117261024846317568014) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121131093) (lf 1153042463637340222) (lf 8121131093) (lf 8121131093))) (node (node (lf 1646761) (lf 963886880033243180) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 140754333843470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 140747420958740) (lf 135804116066455) (lf 135804116066455)) (lf 1153061709118619886)) (node (node (lf 12013723795) (lf 131953475846196) (lf 12013723795) (lf 12013723795)) (node (lf 16577454247) (lf 1022431475628900388) (lf 16577454247) (lf 16577454247)) (node (lf 1892455) (lf 8560036935707285307424) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 120957017735316) (lf 139652204494924) (lf 120957017735316) (lf 120957017735316)) (node (lf 104465954111648) (lf 140752723673156) (lf 104465954111648) (lf 104465954111648)) (node (lf 7315693613) (lf 936839987327369254) (lf 7315693613) (lf 7315693613)) (lf 3449251))) (node (node (node (lf 1597579) (lf 136347495727111) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 1135043453861691492) (lf 3959791659) (lf 3959791659)) (node (lf 16107839632) (lf 7674638246268285353998) (lf 16107839632) (lf 16107839632)) (lf 17114800375)) (node (node (lf 1155085) (lf 9298276000423524368428) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 140754333892628) (lf 11879686313) (lf 11879686313)) (node (lf 136903762043033) (lf 6789122477532624715798) (lf 136903762043033) (lf 136903762043033)) (lf 3227907)) (node (node (lf 14295670933) (lf 1135006070466183220) (lf 14295670933) (lf 14295670933)) (node (lf 12416622745) (lf 140752723427366) (lf 12416622745) (lf 12416622745)) (node (lf 57731273498697) (lf 140748226265120) (lf 57731273498697) (lf 57731273498697)) (lf 3227973)) (node (node (lf 221207) (lf 139654620708940) (lf 221207) (lf 221207)) (node (lf 55531042086981) (lf 1044959922884509788) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718383) (lf 990888681219260464) (lf 17114718383) (lf 17114718383)) (lf 837764097616855084))) (node (node (node (lf 319495) (lf 783720898263105580) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1022407284762116108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51133264076821) (lf 8117504219226196017166) (lf 51133264076821) (lf 51133264076821)) (lf 136905775456441)) (node (node (lf 95667176464518) (lf 11677761582) (lf 95667176464518) (lf 95667176464518)) (node (lf 12550824099) (lf 1130491477735243802) (lf 12550824099) (lf 12550824099)) (node (lf 6241820749) (lf 140747555176470) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 3825475609) (lf 12483067962) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 124806918275128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 132506789404873) (lf 1153035864554209312) (lf 132506789404873) (lf 132506789404873)) (lf 3211609)) (node (node (lf 11476983971) (lf 16107913328) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 7674566187574735667212) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789224625) (lf 1153049059767681072) (lf 132506789224625) (lf 132506789224625)) (lf 12080685108))) (node (node (node (lf 598057) (lf 7822257251347178405932) (lf 598057) (lf 598057)) (node (lf 61027123601455) (lf 1022401787338113038) (lf 61027123601455) (lf 61027123601455)) (node (lf 134704738771093) (lf 7674566191972782178324) (lf 134704738771093) (lf 134704738771093)) (lf 1007675)) (node (node (lf 14026940559) (lf 1144050656471875630) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 1022421579755667488) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241853473) (lf 936833390257602586) (lf 6241853473) (lf 6241853473)) (lf 3162407)) (node (node (lf 12550627467) (lf 1144050657277182010) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 120952923586620) (lf 17114325179) (lf 17114325179)) (node (lf 1958115) (lf 140748494700580) (lf 1958115) (lf 1958115)) (lf 3260777)) (node (node (lf 88859811084653856798556166) (lf 17047683192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1153035863212032012) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 1044942872669356092) (lf 2007251) (lf 2007251)) (lf 622597)))) (node (node (node (node (lf 548883) (lf 1035944471588290644) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 139654084608112) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 720654009731645454) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389566517) (lf 1153040265016705092) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812045835) (lf 1135024765385277484) (lf 1812045835) (lf 1812045835)) (node (lf 62125695672361) (lf 1022408384810631188) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 7674728321559367811092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1148555360443678910)) (node (node (lf 7748434236364146507923) (lf 954862083760619572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270054) (lf 140752723410980) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 131407277777063) (lf 7969786161343779700768) (lf 131407277777063) (lf 131407277777063)) (lf 3309881)) (node (node (lf 2214813719) (lf 138553095848012) (lf 2214813719) (lf 2214813719)) (node (lf 140749837828256) (lf 1022438074980466758) (lf 140749837828256) (lf 140749837828256)) (node (lf 16980517101) (lf 7969930279830390702118) (lf 16980517101) (lf 16980517101)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 1135033558995271782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1144046262183395430) (lf 12550774955) (lf 12550774955)) (node (lf 14698586323) (lf 1153022669206519822) (lf 14698586323) (lf 14698586323)) (lf 17114783975)) (node (node (lf 81000834017446539126980612) (lf 981883686490636334) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 1022408384944848918) (lf 16174686377) (lf 16174686377)) (node (lf 977398781112287384) (lf 7674566193072293806102) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178761)) (node (node (lf 118207768879251) (lf 1144040761269731380) (lf 118207768879251) (lf 118207768879251)) (node (lf 2039993) (lf 124806381404208) (lf 2039993) (lf 2039993)) (node (lf 62129454243881) (lf 1153025968949411872) (lf 62129454243881) (lf 62129454243881)) (lf 3162439)) (node (node (lf 4228046863) (lf 14227898452) (lf 4228046863) (lf 4228046863)) (node (lf 97926681115943860034904068) (lf 5903597691702104670220) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13577312605488510992464) (lf 8560145030894435418160) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1035922481355735084))) (node (node (node (lf 1368199) (lf 1144009974406823980) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 76972458213388) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762089264516544363790356) (lf 1153042460416114702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303956185305)) (node (node (lf 2214731791) (lf 138550143057966) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 1022424877887946778) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766869) (lf 1153025968278323222) (lf 139103053766869) (lf 139103053766869)) (lf 3277077)) (node (node (lf 10805780631) (lf 17047175226) (lf 10805780631) (lf 10805780631)) (node (lf 1126002723126591642) (lf 1022438074040942648) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1117024664621465768) (lf 1153012775078117412) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 15435874404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 7674584201973245181964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8892402629997261095088) (lf 140749836877880) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 98964972798004))) (node (node (node (lf 1253511) (lf 9150422824656682041388) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 1022413881966198798) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003002018649834406084) (lf 7674584206371291693076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056379)) (node (node (lf 11879587985) (lf 963872586918740020) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1022431475360464928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1859683) (lf 8117504225823265783834) (lf 1859683) (lf 1859683)) (lf 3326247)) (node (node (lf 10805797013) (lf 819276) (lf 10805797013) (lf 10805797013)) (node (lf 17114325179) (lf 17180680252) (lf 17114325179) (lf 17114325179)) (node (lf 1859787) (lf 1153029267752779812) (lf 1859787) (lf 1859787)) (lf 3457387)) (node (node (lf 11745435815) (lf 1117012568583372884) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 5903624714399380570126) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 972891874627551292) (lf 2023635) (lf 2023635)) (lf 14630838348)))) (node (node (node (node (lf 1335429) (lf 139652204494855) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 139654084640880) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 1153009475066789902) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 1153042464845299792) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403029131) (lf 1116987273641754668) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 124804502355988) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973385289) (lf 1153035863748902932) (lf 5973385289) (lf 5973385289)) (lf 17249067257)) (node (node (lf 10182981044251920580612) (lf 1080981570393604148) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989973884518550) (lf 91266109374502) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135805189808295) (lf 828750296393383968) (lf 135805189808295) (lf 135805189808295)) (lf 3522875)) (node (node (lf 2214780943) (lf 136347495727180) (lf 2214780943) (lf 2214780943)) (node (lf 13624713411) (lf 1022438075651555408) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 7674674293757002055728) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 565253) (lf 139654083772423) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 1144052859924349040) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 7674701296663068655630) (lf 14430134467) (lf 14430134467)) (lf 2023655)) (node (node (lf 95117487743115) (lf 102266258800686) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840787) (lf 124804636573718) (lf 3959840787) (lf 3959840787)) (node (lf 1117012018828214424) (lf 8560027923010472411158) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3293449)) (node (node (lf 1253401) (lf 1144050656874528820) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 936845486160740400) (lf 16711622837) (lf 16711622837)) (node (lf 62129454227497) (lf 8560172043696106668064) (lf 62129454227497) (lf 62129454227497)) (lf 3342663)) (node (node (lf 1318945) (lf 17047388244) (lf 1318945) (lf 1318945)) (node (lf 116561655931012) (lf 5903624713299868942348) (lf 116561655931012) (lf 116561655931012)) (node (lf 132507192074449) (lf 1153030368069730352) (lf 132507192074449) (lf 132507192074449)) (lf 11678031918))) (node (node (node (lf 204807) (lf 963869287846936620) (lf 204807) (lf 204807)) (node (lf 8707655931444491223180) (lf 1022425976460066828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530437) (lf 7674521155976508391444) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302812360920)) (node (node (lf 3288473613) (lf 1117012566033236014) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 1044959918455324698) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138553297944788) (lf 1153009475872096282) (lf 138553297944788) (lf 138553297944788)) (lf 3211543)) (node (node (lf 12416393365) (lf 1080981570796257338) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 104460248924220) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117024664621220008) (lf 1153018272636338212) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391845)) (node (node (lf 99517413531813) (lf 2080868) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 7674638245168773726220) (lf 5973286983) (lf 5973286983)) (node (lf 958547) (lf 8560226100085774745656) (lf 958547) (lf 958547)) (lf 1116991672560844852))) (node (node (node (lf 1253509) (lf 94564711497772) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 1022421578547707918) (lf 105015240155279) (lf 105015240155279)) (node (lf 9003002017000365523092) (lf 792714902304587796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675216444)) (node (node (lf 1543675923) (lf 1144016572013559860) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 140752723378208) (lf 12416606359) (lf 12416606359)) (node (lf 811043) (lf 6125057710773940551712) (lf 811043) (lf 811043)) (lf 3211569)) (node (node (lf 14832328853) (lf 16912449612) (lf 14832328853) (lf 14832328853)) (node (lf 17248542905) (lf 1022431477373730878) (lf 17248542905) (lf 17248542905)) (node (lf 9224444023323630321834) (lf 1153049058962374692) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441009)) (node (node (lf 8486285992611741450374) (lf 1117009263874310228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 6789077437138304417806) (lf 15638077641) (lf 15638077641)) (node (lf 2056371) (lf 990910671452045372) (lf 2056371) (lf 2056371)) (lf 17046741068))))) (node (node (node (node (node (lf 155655) (lf 16644104312) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 9150666041026793046100) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 5903651735997144842254) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007157) (lf 7969930293024530235454) (lf 2007157) (lf 2007157))) (node (node (lf 1646737) (lf 136350985551916) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 1022438071222370318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 8560117993903508357140) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609606910172)) (node (node (lf 12013707411) (lf 14631206964) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 90166597746724) (lf 12819259543) (lf 12819259543)) (node (lf 107598678076773038304280644) (lf 1153011675298037792) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565)) (node (node (lf 14832279693) (lf 1035944469373550668) (lf 14832279693) (lf 14832279693)) (node (lf 17248493745) (lf 1022435875822960708) (lf 17248493745) (lf 17248493745)) (node (lf 7584194605) (lf 1153018272770555942) (lf 7584194605) (lf 7584194605)) (lf 3375481))) (node (node (node (lf 1597575) (lf 17047437445) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 139653412601956) (lf 15637881001) (lf 15637881001)) (node (lf 16107839688) (lf 8117315068041846112270) (lf 16107839688) (lf 16107839688)) (lf 16443416757)) (node (node (lf 11476885643) (lf 9298194935630231552044) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 1022438071625023508) (lf 11879702697) (lf 11879702697)) (node (lf 136903762043093) (lf 7010456384819777716246) (lf 136903762043093) (lf 136903762043093)) (lf 1157564759124410608)) (node (node (lf 117110136283283) (lf 1035926877187637300) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405189058262794264) (lf 1022435873809694758) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1908841) (lf 936836688792485920) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 516129) (lf 1117024657037197388) (lf 516129) (lf 516129)) (node (lf 1613893) (lf 1044959922616074328) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 891809487940714544) (lf 16175194287) (lf 16175194287)) (lf 810742499852582956))) (node (node (node (lf 1105927) (lf 139654889250940) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 1022399588180606988) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1153029266276384782) (lf 1744981) (lf 1744981)) (lf 13872496543863466164280)) (node (node (lf 9961448974183116652550) (lf 116559910174766) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1532083) (lf 1044959918186889238) (lf 1532083) (lf 1532083)) (node (lf 9224362949183415074970) (lf 7010591492808599076886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293453)) (node (node (lf 2214797333) (lf 139650459598906) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 140752723509296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108807751456828358694338600) (lf 7969930276531855818784) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424597)) (node (node (lf 11208532131) (lf 16913186940) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558381068294) (lf 7010438364923710062604) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057660081) (lf 8117540266714912718896) (lf 132507057660081) (lf 132507057660081)) (lf 837768495663366196))) (node (node (node (lf 598033) (lf 1144013272941756460) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 140754333827084) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510599237781) (lf 6789122476433113088020) (lf 121510599237781) (lf 121510599237781)) (lf 9445854496202495295672)) (node (node (lf 9731956877) (lf 1144040760867078190) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 1022418281220735008) (lf 101716973625493) (lf 101716973625493)) (node (lf 729121) (lf 1153018271965249562) (lf 729121) (lf 729121)) (lf 3260709)) (node (node (lf 1269787) (lf 139650459795514) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 124808529051708) (lf 4228341807) (lf 4228341807)) (node (lf 1941731) (lf 882795691481989156) (lf 1941731) (lf 1941731)) (lf 3359079)) (node (node (lf 810742502202318980) (lf 138554572243056) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973352521) (lf 1153025967607234572) (lf 5973352521) (lf 5973352521)) (node (lf 2023669) (lf 1044939574134423612) (lf 2023669) (lf 2023669)) (lf 102263507681338)))) (node (node (node (node (lf 286731) (lf 117661972357204) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 131956026818672) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 1153006176531857422) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121131061) (lf 1153049060707205182) (lf 8121131061) (lf 8121131061))) (node (node (lf 7379454317793767374980) (lf 981901278542725164) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1022399588717477908) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068102) (lf 7674701299961603538964) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445881521099734106302)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (node (lf 16577454231) (lf 1022435873675477028) (lf 16577454231) (lf 16577454231)) (node (lf 57731273252903) (lf 1153012774809681952) (lf 57731273252903) (lf 57731273252903)) (lf 3211577)) (node (node (lf 120957017735308) (lf 14630551628) (lf 120957017735308) (lf 120957017735308)) (node (lf 140750240546992) (lf 140754334285892) (lf 140750240546992) (lf 140750240546992)) (node (lf 8389501005) (lf 140748628918310) (lf 8389501005) (lf 8389501005)) (lf 3473785))) (node (node (node (lf 1335443) (lf 138547391594596) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 139654620708964) (lf 3959808043) (lf 3959808043)) (node (lf 131955422724240) (lf 8117360104038119899150) (lf 131955422724240) (lf 131955422724240)) (lf 16712130791)) (node (node (lf 42334217707533) (lf 1144050656337657900) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 1022401787874983958) (lf 11879686289) (lf 11879686289)) (node (lf 136903762026697) (lf 720658407778156566) (lf 136903762026697) (lf 136903762026697)) (lf 3416479)) (node (node (lf 7822230218758660702340) (lf 139650057142324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 140754334040102) (lf 16711622837) (lf 16711622837)) (node (lf 57731273498665) (lf 7674701306558673305632) (lf 57731273498665) (lf 57731273498665)) (lf 3260741)) (node (node (lf 4228079631) (lf 139654889177164) (lf 4228079631) (lf 4228079631)) (node (lf 97926090784102505085681668) (lf 140752723869788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974385) (lf 1044931877553012784) (lf 1974385) (lf 1974385)) (lf 11543814188))) (node (node (node (lf 581639) (lf 8486285994806401679404) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1022408384273760268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972254741) (lf 8560226076996030562318) (lf 48933972254741) (lf 48933972254741)) (lf 136905775325369)) (node (node (lf 95667109314694) (lf 126455514972206) (lf 95667109314694) (lf 95667109314694)) (node (lf 12550824083) (lf 84669039607834) (lf 12550824083) (lf 12550824083)) (node (lf 8389369941) (lf 7231979443291280621590) (lf 8389369941) (lf 8389369941)) (lf 3178773)) (node (node (lf 5972959257) (lf 126456320278586) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 1022424879901212728) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136905372803273) (lf 1153040262600785952) (lf 136905372803273) (lf 136905372803273)) (lf 3277145)) (node (node (lf 1351717) (lf 16644784248) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 1153009474932572172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141303419117745) (lf 855785088431390776) (lf 141303419117745) (lf 141303419117745)) (lf 12080701492))) (node (node (node (lf 79791760605869320014184452) (lf 963872586381869100) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1022405085873045518) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330671253) (lf 8117288049742616723476) (lf 121510330671253) (lf 121510330671253)) (lf 2072827)) (node (node (lf 10805715085) (lf 1144052855495163950) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 1130507970812559392) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241787937) (lf 140747823611930) (lf 6241787937) (lf 6241787937)) (lf 3211559)) (node (node (lf 14698111115) (lf 1144052856300470330) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 124809334456380) (lf 1564847) (lf 1564847)) (node (lf 2056431) (lf 7674701308757696561188) (lf 2056431) (lf 2056431)) (lf 3309929)) (node (node (lf 10847144904496058220550) (lf 17047715964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1153040261258608652) (lf 14027399367) (lf 14027399367)) (node (lf 2007219) (lf 140750642249788) (lf 2007219) (lf 2007219)) (lf 1089612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009263874179079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 126458467762276) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 7010483402019495477262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564565) (lf 1153042464039993412) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812062219) (lf 1117012565899018284) (lf 1812062219) (lf 1812062219)) (node (lf 62125695672337) (lf 1022413882368851988) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108004270018969750) (lf 1153029266679037972) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304359002361)) (node (node (lf 1220629) (lf 9150539922645040398388) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 140754334023716) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135805324288199) (lf 8117360113933724549152) (lf 135805324288199) (lf 135805324288199)) (lf 3326265)) (node (node (lf 2214813711) (lf 17047437388) (lf 2214813711) (lf 2214813711)) (node (lf 4765294659) (lf 1044959921408114758) (lf 4765294659) (lf 4765294659)) (node (lf 16175177901) (lf 8560226090190170095654) (lf 16175177901) (lf 16175177901)) (lf 3391869))) (node (node (node (lf 106501) (lf 139653412855910) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 9298276032309361573990) (lf 11611234443) (lf 11611234443)) (node (lf 14295916739) (lf 855761998687207438) (lf 14295916739) (lf 14295916739)) (lf 17114783959)) (node (node (lf 9887797121270128132100) (lf 810743597149618222) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 1022413882503069718) (lf 16174686353) (lf 16174686353)) (node (lf 1117012018962530456) (lf 8560009908611962896406) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3211529)) (node (node (lf 14429659287) (lf 9150666023434607001652) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 138000520937520) (lf 16711622825) (lf 16711622825)) (node (lf 66527500754985) (lf 7305793446681575456800) (lf 66527500754985) (lf 66527500754985)) (lf 3211591)) (node (node (lf 188431) (lf 131955623329876) (lf 188431) (lf 188431)) (node (lf 109964384813188) (lf 7674485122781442850828) (lf 109964384813188) (lf 109964384813188)) (node (lf 13577312605488510992432) (lf 1153025970023153712) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1080958476085460999))) (node (node (node (lf 1630343) (lf 810742496027377708) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 124803965485068) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 1153049057485979662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303956185273)) (node (node (lf 3288473615) (lf 17047076910) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1022425977399590938) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853205) (lf 8560226081394077073430) (lf 14832853205) (lf 14832853205)) (lf 3293461)) (node (node (lf 12416393367) (lf 981901279482249274) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 1044959920468590648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080992019110232232) (lf 6789194542823244169252) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490145)) (node (node (lf 88255274378863047984037892) (lf 16107044964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1153011673955860492) (lf 1646665) (lf 1646665)) (node (lf 9445818464107209818288) (lf 8560145035292481929272) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 98962757812231))) (node (node (node (lf 1384583) (lf 1144016571476688940) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 1022418280012775438) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117540287063797563540) (lf 8560027921910960783380) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2072701)) (node (node (lf 14027071633) (lf 981886985428222004) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 1022435873407041568) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 827491) (lf 1153035864151556122) (lf 827491) (lf 827491)) (lf 3440941)) (node (node (lf 10805797005) (lf 15435874380) (lf 10805797005) (lf 10805797005)) (node (lf 17114325167) (lf 17181728828) (lf 17114325167) (lf 17114325167)) (node (lf 1859755) (lf 8560226089090658467876) (lf 1859755) (lf 1859755)) (lf 3539307)) (node (node (lf 11745419427) (lf 1135026967092887636) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 1153002877996924942) (lf 14564270277) (lf 14564270277)) (node (lf 2023603) (lf 990906273405468732) (lf 2023603) (lf 2023603)) (lf 9060515916)))) (node (node (node (node (lf 1597573) (lf 14362402916) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 139654621511800) (lf 12416524453) (lf 12416524453)) (node (lf 7583965261) (lf 738668408241160206) (lf 7583965261) (lf 7583965261)) (node (lf 16712114389) (lf 1153049061915164752) (lf 16712114389) (lf 16712114389))) (node (node (lf 11476770955) (lf 1135001672419672108) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 1022424877485293588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120901717) (lf 1153042460818767892) (lf 8120901717) (lf 8120901717)) (lf 17249067249)) (node (node (lf 83418980840614172431630340) (lf 119858847842356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 124805710315558) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266394310) (lf 8117396142730743578656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244349)) (node (node (lf 4228128791) (lf 138546787418188) (lf 4228128791) (lf 4228128791)) (node (lf 14161584323) (lf 1044959922079203408) (lf 14161584323) (lf 14161584323)) (node (lf 7584211047) (lf 8560118009296671146032) (lf 7584211047) (lf 7584211047)) (lf 3506557))) (node (node (node (lf 1155205) (lf 139654083960944) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 1144052860461219960) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 8117423154432903200782) (lf 14430134419) (lf 14430134419)) (lf 2023639)) (node (node (lf 11610988683) (lf 9297996778346138517550) (lf 11610988683) (lf 11610988683)) (node (lf 1482931) (lf 1022424877619511318) (lf 1482931) (lf 1482931)) (node (lf 121510733373595) (lf 1153011674626949142) (lf 121510733373595) (lf 121510733373595)) (lf 3326217)) (node (node (lf 1677910037) (lf 1144052855897817140) (lf 1677910037) (lf 1677910037)) (node (lf 16711622825) (lf 1022431476434206768) (lf 16711622825) (lf 16711622825)) (node (lf 66527500738601) (lf 1153029267484344352) (lf 66527500738601) (lf 66527500738601)) (lf 3342667)) (node (node (lf 270353) (lf 1753188) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 666609714691473420) (lf 1630279) (lf 1630279)) (node (lf 141303419363505) (lf 7969930285327948841008) (lf 141303419363505) (lf 141303419363505)) (lf 11678048302))) (node (node (node (lf 204805) (lf 981883686356418604) (lf 204805) (lf 204805)) (node (lf 1062946280693907596) (lf 1022431474018287628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 1153003977911222292) (lf 119311307530389) (lf 119311307530389)) (lf 9445854497302812360888)) (node (node (lf 5435957261) (lf 1135026964542750766) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 140752723329050) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 761945) (lf 1153011674895384602) (lf 761945) (lf 761945)) (lf 3277079)) (node (node (lf 14563877013) (lf 1080983769819512890) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 107758783856700) (lf 68723570810925) (lf 68723570810925)) (node (lf 893003) (lf 828752495416639524) (lf 893003) (lf 893003)) (lf 3424613)) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 1153018271025725452) (lf 7047028807) (lf 7047028807)) (node (lf 974931) (lf 1153035866164822072) (lf 974931) (lf 974931)) (lf 1116991671687872519))) (node (node (node (lf 1384581) (lf 1116987273641558060) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 1022424877082640398) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002018649834291348) (lf 7674638249566820237332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 114852565098911132447113276)) (node (node (lf 1812111379) (lf 12080218164) (lf 1812111379) (lf 1812111379)) (node (lf 12819308711) (lf 140754333990944) (lf 12819308711) (lf 12819308711)) (node (lf 1892579) (lf 6789140497428692369440) (lf 1892579) (lf 1892579)) (lf 3244337)) (node (node (lf 14832328845) (lf 2080844) (lf 14832328845) (lf 14832328845)) (node (lf 12819243169) (lf 1022438074443595838) (lf 12819243169) (lf 12819243169)) (node (lf 1941613) (lf 6789194543922755797030) (lf 1941613) (lf 1941613)) (lf 3457393)) (node (node (lf 1384489) (lf 139652204626004) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 675618013457858574) (lf 15638143177) (lf 15638143177)) (node (lf 1859795) (lf 140751984590908) (lf 1859795) (lf 1859795)) (lf 1753223))))) (node (node (node (node (node (lf 286727) (lf 16912523388) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 1144046260975435860) (lf 3288670245) (lf 3288670245)) (node (lf 51132458688581) (lf 693632411967373326) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389599349) (lf 8560226103384309628990) (lf 8389599349) (lf 8389599349))) (node (node (lf 1384601) (lf 138550008840236) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 1044959917650018318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415255) (lf 936830091722719252) (lf 135804250415255) (lf 135804250415255)) (lf 1139548161054703836)) (node (node (lf 14161191059) (lf 12080414772) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 124805576097828) (lf 12013854871) (lf 12013854871)) (node (lf 107598678076773038304280612) (lf 7674593220167616217120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717)) (node (node (lf 87971266199692) (lf 1117009263874179148) (lf 87971266199692) (lf 87971266199692)) (node (lf 17248493729) (lf 1022438074846249028) (lf 17248493729) (lf 17248493729)) (node (lf 8389501029) (lf 8560118003799113007142) (lf 8389501029) (lf 8389501029)) (lf 3408249))) (node (node (node (lf 1204363) (lf 126452763508836) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 1135039055815114852) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027391120) (lf 1153012773601722382) (lf 14027391120) (lf 14027391120)) (lf 1135043461982617780)) (node (node (lf 13624369291) (lf 1144040760732860460) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 1044959918052671508) (lf 11879702673) (lf 11879702673)) (node (lf 119311441764505) (lf 1153006177068728342) (lf 119311441764505) (lf 119311441764505)) (lf 3162371)) (node (node (lf 12147957909) (lf 1080962874132430900) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289616048152) (lf 1022438072832983078) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 62129454243941) (lf 972865486348320800) (lf 62129454243941) (lf 62129454243941)) (lf 3178821)) (node (node (lf 1812127759) (lf 139654083772492) (lf 1812127759) (lf 1812127759)) (node (lf 55530505183301) (lf 140752723837016) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114718439) (lf 936845484885508144) (lf 17114718439) (lf 17114718439)) (lf 810742494416699399))) (node (node (node (lf 122887) (lf 139654889177095) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 1022401787203895308) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972369429) (lf 1153030365788028942) (lf 48933972369429) (lf 48933972369429)) (lf 13872496543863466033208)) (node (node (lf 783705509597364358) (lf 14362722350) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466531) (lf 140752723296278) (lf 1466531) (lf 1466531)) (node (lf 1126020317460381850) (lf 855766396733718550) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326221)) (node (node (lf 3825410069) (lf 14362820666) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 140754334122032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108807751488355205353373736) (lf 8117504229121800667168) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490133)) (node (node (lf 11476967587) (lf 2080982) (lf 11476967587) (lf 11476967587)) (node (lf 118210990497987) (lf 6493974566855176880140) (lf 118210990497987) (lf 118210990497987)) (node (lf 141303419314385) (lf 1153040263674527792) (lf 141303419314385) (lf 141303419314385)) (lf 98964972601396))) (node (node (node (lf 335897) (lf 837764093791649836) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 1022398488803180558) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771141) (lf 720657308266528788) (lf 134704738771141) (lf 134704738771141)) (lf 2056315)) (node (node (lf 10805715087) (lf 1144046258425298990) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 87967574491168) (lf 134702591025317) (lf 134702591025317)) (node (lf 663585) (lf 1153022670011826202) (lf 663585) (lf 663585)) (lf 3309861)) (node (node (lf 12550627475) (lf 1144046259230605370) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 118753900298300) (lf 1564859) (lf 1564859)) (node (lf 1941707) (lf 936838887815741476) (lf 1941707) (lf 1941707)) (lf 3457383)) (node (node (lf 1368103) (lf 17047617648) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 8117504218126684389388) (lf 7047094345) (lf 7047094345)) (node (lf 2056437) (lf 140750239547452) (lf 2056437) (lf 2056437)) (lf 102263641899066)))) (node (node (node (node (lf 548875) (lf 119860995612756) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 17047437526) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 6493974567954688507918) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566565) (lf 8117504248913009967172) (lf 8389566565) (lf 8389566565))) (node (node (lf 1138699) (lf 1144030865128063020) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 1022405086275698708) (lf 62125695688749) (lf 62125695688749)) (node (lf 972895731106496662) (lf 8560145015501272629268) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153061709118619838)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (node (lf 16577257623) (lf 1022438072698765348) (lf 16577257623) (lf 16577257623)) (node (lf 108203214782563847118798918) (lf 792721499374354464) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227961)) (node (node (lf 120956615032972) (lf 126458467762252) (lf 120956615032972) (lf 120956615032972)) (node (lf 140750240546976) (lf 1022431477910601798) (lf 140750240546976) (lf 140750240546976)) (node (lf 8389500973) (lf 8117423167627042734118) (lf 8389500973) (lf 8389500973)) (lf 3187075))) (node (node (node (lf 1597587) (lf 138547525812324) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 139654889177188) (lf 11745468587) (lf 11745468587)) (node (lf 131955422724240) (lf 1153018271159943182) (lf 131955422724240) (lf 131955422724240)) (lf 16712130775)) (node (node (lf 9887652990688889487364) (lf 1144052855360946220) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686381) (lf 1022405086409916438) (lf 16174686381) (lf 16174686381)) (node (lf 136903762026649) (lf 7010483406417541988374) (lf 136903762026649) (lf 136903762026649)) (lf 3514795)) (node (node (lf 1252013892092182534) (lf 8855473082258443518004) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515689) (lf 1022418282294476848) (lf 1515689) (lf 1515689)) (node (lf 66528037642343) (lf 7969849211738563002400) (lf 66528037642343) (lf 66528037642343)) (lf 3293509)) (node (node (lf 221199) (lf 14363033684) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 140754334482524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722499121) (lf 140749300006960) (lf 62129722499121) (lf 62129722499121)) (lf 94566926286892))) (node (node (node (lf 1171591) (lf 9150368781461153497132) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 1022413881831981068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132995510293) (lf 1153035863346249742) (lf 51132995510293) (lf 51132995510293)) (lf 136905641238745)) (node (node (lf 1187857) (lf 131953073193006) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 124804905009178) (lf 1482805) (lf 1482805)) (node (lf 8389369933) (lf 7674701301061115166742) (lf 8389369933) (lf 8389369933)) (lf 3195157)) (node (node (lf 5973155865) (lf 131953878499386) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078618) (lf 1022431476971077688) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136905372803241) (lf 1153042461624074272) (lf 136905372803241) (lf 136905372803241)) (lf 3293529)) (node (node (lf 29140078338083) (lf 16913219708) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035937878814244998) (lf 738667308729532428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445818464107210014928) (lf 936849882932019256) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 954862085975212084))) (node (node (node (lf 1106053) (lf 981886984891351084) (lf 1106053) (lf 1106053)) (node (lf 61027123585039) (lf 1022407284896333838) (lf 61027123585039) (lf 61027123585039)) (node (lf 134705007206549) (lf 8560009907512451268628) (lf 134705007206549) (lf 134705007206549)) (lf 2089211)) (node (node (lf 11879456909) (lf 102266661453876) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 1022424878290599968) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973352481) (lf 8117423161029972967450) (lf 5973352481) (lf 5973352481)) (lf 3227943)) (node (node (lf 14698373275) (lf 14227767372) (lf 14698373275) (lf 14698373275)) (node (lf 2089151) (lf 127550328954940) (lf 2089151) (lf 2089151)) (node (lf 1958091) (lf 1153025969217847332) (lf 1958091) (lf 1958091)) (lf 3342697)) (node (node (lf 10847144907794593103878) (lf 119860995326036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 1153042460281896972) (lf 14564270279) (lf 14564270279)) (node (lf 2056439) (lf 936857579513495612) (lf 2056439) (lf 2056439)) (lf 622599)))) (node (node (node (node (lf 1138821) (lf 1117009264881107028) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 136354072559716) (lf 12416524455) (lf 12416524455)) (node (lf 100344237589254090412032012) (lf 7674566188674247294990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852564533) (lf 1153049061109858372) (lf 7852564533) (lf 7852564533))) (node (node (lf 5033385995) (lf 1135026964408533036) (lf 5033385995) (lf 5033385995)) (node (lf 11215841098488869093392) (lf 1022418280415428628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108003719927611542) (lf 8117504222524730900500) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249067261)) (node (node (lf 46732801122323) (lf 1144030865664933940) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107986675349635222) (lf 1022413883576811558) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 128108608413863) (lf 8560081971703559094304) (lf 128108608413863) (lf 128108608413863)) (lf 3359035)) (node (node (lf 4228128795) (lf 126450683117644) (lf 4228128795) (lf 4228128795)) (node (lf 5033746499) (lf 140752723689542) (lf 5033746499) (lf 5033746499)) (node (lf 16980484269) (lf 1153049059096592422) (lf 16980484269) (lf 16980484269)) (lf 3416479))) (node (node (node (lf 172037) (lf 139654083772421) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 1144050660229972070) (lf 11745452195) (lf 11745452195)) (node (lf 14295916691) (lf 936826793187835918) (lf 14295916691) (lf 14295916691)) (lf 2089207)) (node (node (lf 9887797121270329483268) (lf 9150395804158429397038) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8855234388183685070992) (lf 1022418280549646358) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9150562459341049888920) (lf 1153009475603660822) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3227913)) (node (node (lf 14429642899) (lf 1144046258827952180) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 1022424879364341808) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642341) (lf 7674728328156437577760) (lf 66528037642341) (lf 66528037642341)) (lf 3227975)) (node (node (lf 516119) (lf 136353669906516) (lf 516119) (lf 516119)) (node (lf 954873085387358340) (lf 8559928838321111941132) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13577312605488510795824) (lf 7674728336952530599984) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 139649520541740))) (node (node (node (lf 57349) (lf 98967589650476) (lf 57349) (lf 57349)) (node (lf 792728653582860428) (lf 1022421578413490188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400518164) (lf 5903633724897170210836) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 141303956054201)) (node (node (lf 5435957263) (lf 981901278676942894) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 1022431474957811738) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353243) (lf 1153035863883120662) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 14563877015) (lf 1144030866067587130) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504365) (lf 140752723574840) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117020816129196200) (lf 792723698397610020) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 16643981412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 1153012773467504652) (lf 4899528773) (lf 4899528773)) (node (lf 9445818464106941382832) (lf 1153025970560024632) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 98965107015732))) (node (node (node (lf 1646727) (lf 11543347244) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 78071969841166) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002018649834406036) (lf 1153011674492731412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14020088513050675347548)) (node (node (lf 14027202705) (lf 837768493448773684) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 1022438072430329888) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 843875) (lf 1153040262198132762) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 14832378011) (lf 16107044940) (lf 14832378011) (lf 14832378011)) (node (lf 12819308721) (lf 17181925436) (lf 12819308721) (lf 12819308721)) (node (lf 2056363) (lf 1153040262869221412) (lf 2056363) (lf 2056363)) (lf 3285391)) (node (node (lf 15503515811) (lf 1035944469373681748) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 5682272792713718054926) (lf 15638012101) (lf 15638012101)) (node (lf 2056419) (lf 1044949469739221052) (lf 2056419) (lf 2056419)) (lf 126452897726540)))) (node (node (node (node (lf 1138823) (lf 126458199597158) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 139654889947260) (lf 15637749925) (lf 15637749925)) (node (lf 7583965257) (lf 8560027918612425900046) (lf 7583965257) (lf 7583965257)) (node (lf 16712114357) (lf 1153042465382170712) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624254603) (lf 139649520271404) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 1022425976996937748) (lf 11879702701) (lf 11879702701)) (node (lf 8120901657) (lf 1153049057888632852) (lf 8120901657) (lf 8120901657)) (lf 17249050873)) (node (node (lf 10182981059645284720644) (lf 1035947773143072820) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 66524279119897) (lf 1022424878693253158) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076870068535266394278) (lf 8560118000500578123808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277117)) (node (node (lf 270359) (lf 1080990361923141708) (lf 270359) (lf 270359)) (node (lf 14161600707) (lf 140752723771472) (lf 14161600707) (lf 14161600707)) (node (lf 7584210991) (lf 1153022671488221232) (lf 7584210991) (lf 7584210991)) (lf 3539325))) (node (node (node (lf 1220741) (lf 139654620815480) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 16845135932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 8560145012202737745934) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 11611021453) (lf 11677564974) (lf 11611021453) (lf 11611021453)) (node (lf 12550840499) (lf 1022425977131155478) (lf 12550840499) (lf 12550840499)) (node (lf 1126020867820241098) (lf 792716001816215574) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195149)) (node (node (lf 2214797335) (lf 12482871354) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 1022435874480783408) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642313) (lf 7674737335355692335136) (lf 66528037642313) (lf 66528037642313)) (lf 3457357)) (node (node (lf 1319065) (lf 15436791910) (lf 1319065) (lf 1319065)) (node (lf 1468213065706651654) (lf 7674512144379207122956) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 132507191877809) (lf 8117504237917893689392) (lf 132507191877809) (lf 132507191877809)) (lf 117659422220334))) (node (node (node (lf 335877) (lf 810742497637990444) (lf 335877) (lf 335877)) (node (lf 1062944631225090188) (lf 1022438071088152588) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 8559982885914686996500) (lf 117112149942421) (lf 117112149942421)) (lf 9445854497302812229816)) (node (node (lf 3288604689) (lf 139652607885358) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 1022407286104293408) (lf 101716973740197) (lf 101716973740197)) (node (lf 761937) (lf 792718200839471130) (lf 761937) (lf 761937)) (lf 3326231)) (node (node (lf 12416458905) (lf 1135026965348057146) (lf 12416458905) (lf 12416458905)) (node (lf 1423205656064114732) (lf 124807723647036) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 909387) (lf 7674674287159932289060) (lf 909387) (lf 909387)) (lf 3457381)) (node (node (lf 774711505958748292) (lf 138553901154406) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416069) (lf 936825693676208140) (lf 5436416069) (lf 5436416069)) (node (lf 974899) (lf 1153042463234687032) (lf 974899) (lf 974899)) (lf 1135006071204577332))) (node (node (node (lf 1646725) (lf 1135001672419475500) (lf 1646725) (lf 1646725)) (node (lf 105015105872015) (lf 1022425976594284558) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 1153018271562596372) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513900345131228)) (node (node (lf 1812127763) (lf 119858847645748) (lf 1812127763) (lf 1812127763)) (node (lf 12819308695) (lf 1022408385884373028) (lf 12819308695) (lf 12819308695)) (node (lf 1859779) (lf 738678303845810208) (lf 1859779) (lf 1859779)) (lf 3260721)) (node (node (lf 10805747853) (lf 117661971939404) (lf 10805747853) (lf 10805747853)) (node (lf 17248542897) (lf 1044959920871243838) (lf 17248542897) (lf 17248542897)) (node (lf 7584194661) (lf 792724797909237798) (lf 7584194661) (lf 7584194661)) (lf 3482023)) (node (node (lf 2751782949) (lf 8855473099850629562452) (lf 2751782949) (lf 2751782949)) (node (lf 1486229663507824650) (lf 7010438366023221690382) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 1859763) (lf 140752253059132) (lf 1859763) (lf 1859763)) (lf 15436144742))))) (node (node (node (node (node (lf 548871) (lf 2080901) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 1144050659022012500) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 7010456380421731205134) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121131109) (lf 1153035866567475262) (lf 8121131109) (lf 8121131109))) (node (node (lf 1646745) (lf 17047060524) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 140752723230734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 1044916484390223892) (lf 118211661586583) (lf 118211661586583)) (lf 141304358953151)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 1022424878559035428) (lf 12819161239) (lf 12819161239)) (node (lf 107598678076771388835266596) (lf 7969741125347505913888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522869)) (node (node (lf 990879889287708812) (lf 1135023662652096588) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17248428193) (lf 1044959921273897028) (lf 17248428193) (lf 17248428193)) (node (lf 7315693645) (lf 1153022670817132582) (lf 7315693645) (lf 7315693645)) (lf 3424633))) (node (node (node (lf 1335435) (lf 126452897726564) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 139654083772516) (lf 3154485291) (lf 3154485291)) (node (lf 131955422724240) (lf 792711603769704462) (lf 131955422724240) (lf 131955422724240)) (lf 8121147495)) (node (node (lf 7453250302387237781643) (lf 1144046258291081260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 140752723279892) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043081) (lf 6493974572352735019030) (lf 136903762043081) (lf 136903762043081)) (lf 3195139)) (node (node (lf 14295441557) (lf 1116991671688265780) (lf 14295441557) (lf 14295441557)) (node (lf 1515701) (lf 1044959919260631078) (lf 1515701) (lf 1515701)) (node (lf 66527500755045) (lf 1044923081459990560) (lf 66527500755045) (lf 66527500755045)) (lf 3195205)) (node (node (lf 4228079639) (lf 1135043453861691468) (lf 4228079639) (lf 4228079639)) (node (lf 55531042054213) (lf 140754334449752) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 972874282441343024) (lf 16040911023) (lf 16040911023)) (lf 810742499986800684))) (node (node (node (lf 188423) (lf 139654889267324) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 1022405085738827788) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133264076869) (lf 7969930266636251168782) (lf 51133264076869) (lf 51133264076869)) (lf 136905775456473)) (node (node (lf 79174434898054) (lf 14631157806) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466515) (lf 1022405086678351898) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 936831191234347030) (lf 1810525) (lf 1810525)) (lf 3162383)) (node (node (lf 5972893717) (lf 14631256122) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 101161714024504) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136905372803303) (lf 8560226086891635212320) (lf 136905372803303) (lf 136905372803303)) (lf 3178841)) (node (node (lf 12013838499) (lf 15436824678) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 7231844329804901122060) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419314353) (lf 1153042462697816112) (lf 141303419314353) (lf 141303419314353)) (lf 98965106819124))) (node (node (node (lf 598041) (lf 102266124582956) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 1022399588314824718) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311307415701) (lf 7231844334202947633172) (lf 119311307415701) (lf 119311307415701)) (lf 1024123)) (node (node (lf 11879456911) (lf 9298276001523035996206) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 124805307662368) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241853521) (lf 855768595756974106) (lf 6241853521) (lf 6241853521)) (lf 3326245)) (node (node (lf 14698111123) (lf 9298276008120105762874) (lf 14698111123) (lf 14698111123)) (node (lf 12819325103) (lf 124809065988156) (lf 12819325103) (lf 12819325103)) (node (lf 1941675) (lf 1044925280483246116) (lf 1941675) (lf 1941675)) (lf 3211625)) (node (node (lf 10846892702916925472774) (lf 138555109113976) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 8560226075896518934540) (lf 7047159881) (lf 7047159881)) (node (lf 2007267) (lf 936856480001851452) (lf 2007267) (lf 2007267)) (lf 139650460065850)))) (node (node (node (node (lf 286739) (lf 116557293060180) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 139653413519462) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 6789122473134578204686) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389566549) (lf 1153035866970128452) (lf 8389566549) (lf 8389566549))) (node (node (lf 1006739467) (lf 1117010366875762732) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688745) (lf 1022407285298987028) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108004270019068054) (lf 1153025968144105492) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153061709118554302)) (node (node (lf 14161240211) (lf 17047126068) (lf 14161240211) (lf 14161240211)) (node (lf 855785096216887446) (lf 1044959919126413348) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 108203214782563847118798886) (lf 7674638256163890004000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277113)) (node (node (lf 120957017686156) (lf 136354072559692) (lf 120957017686156) (lf 120957017686156)) (node (lf 140750240481440) (lf 1022435875957178438) (lf 140750240481440) (lf 140750240481440)) (node (lf 7315497005) (lf 1153025969352065062) (lf 7315497005) (lf 7315497005)) (lf 3219847))) (node (node (node (lf 1597603) (lf 17046741092) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 9298240003512342544486) (lf 11611234467) (lf 11611234467)) (node (lf 14430150867) (lf 8560117990604973473806) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 9887797105876965343236) (lf 98967723868206) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030833297) (lf 1022407285433204758) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117012018962530504) (lf 7231844335302459260950) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3383707)) (node (node (lf 10268893331) (lf 9150620987438333214772) (lf 10268893331) (lf 10268893331)) (node (lf 1515673) (lf 96763667513392) (lf 1515673) (lf 1515673)) (node (lf 62129454243913) (lf 8560145022098342395936) (lf 62129454243913) (lf 62129454243913)) (lf 3342661)) (node (node (lf 516123) (lf 14631469140) (lf 516123) (lf 516123)) (node (lf 97926681115941660810297348) (lf 140753059471464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454063665) (lf 8117423173124600873008) (lf 62129454063665) (lf 62129454063665)) (lf 94567060504620))) (node (node (node (lf 1237127) (lf 9297942734051098345516) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1022418279878557708) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 1153040261392826382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641107641)) (node (node (lf 1140973581) (lf 136351119769646) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 1130507970409906202) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556749) (lf 8560145016600784257046) (lf 68725718556749) (lf 68725718556749)) (lf 3227925)) (node (node (lf 10268893333) (lf 136351925076026) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998013082) (lf 1022435875017654328) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117024664621465800) (lf 1153049058693939232) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342681)) (node (node (lf 55528894341157) (lf 2080986) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 7231862344203410636812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445818464107210014896) (lf 1044936275599523896) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 954862082686615559))) (node (node (node (lf 1187975) (lf 837764095402262572) (lf 1187975) (lf 1187975)) (node (lf 97318524510375) (lf 1022408384407977998) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704470204565) (lf 1153009475469443092) (lf 134704470204565) (lf 134704470204565)) (lf 2056411)) (node (node (lf 14026940557) (lf 7822257255745224917044) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319124) (lf 1022425977802244128) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1585317652275527712) (lf 1153025968546758682) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3309863)) (node (node (lf 981886983751221386) (lf 1753164) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325167) (lf 127558583386172) (lf 17114325167) (lf 17114325167)) (node (lf 1958059) (lf 7674728330355460833316) (lf 1958059) (lf 1958059)) (lf 3359083)) (node (node (lf 11342766243) (lf 1035947775290556500) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 1153049057351761932) (lf 15638012103) (lf 15638012103)) (node (lf 2023651) (lf 140750776483900) (lf 2023651) (lf 2023651)) (lf 14362402892)))) (node (node (node (node (lf 1204357) (lf 139652204896340) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 17047437412) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114897932) (lf 7969714093854136991758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852433461) (lf 1153040265822011472) (lf 7852433461) (lf 7852433461))) (node (node (lf 9597722763) (lf 139652607868972) (lf 9597722763) (lf 9597722763)) (node (lf 91882494582086001678942224) (lf 81370504724500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 8560226080294565445652) (lf 1777753) (lf 1777753)) (lf 141304358969585)) (node (node (lf 10182836929063844724740) (lf 119861130199092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974287171734) (lf 1022418281623388198) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 131407143297191) (lf 1153018272367902752) (lf 131407143297191) (lf 131407143297191)) (lf 3473723)) (node (node (lf 270363) (lf 131948912345164) (lf 270363) (lf 270363)) (node (lf 13356277955) (lf 1022435876628267088) (lf 13356277955) (lf 13356277955)) (node (lf 138554573168812) (lf 828759092486406192) (lf 138554573168812) (lf 138554573168812)) (lf 3441021))) (node (node (node (lf 303109) (lf 139654083944560) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 1144052859253260390) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 140747018305550) (lf 14698602707) (lf 14698602707)) (lf 16577781975)) (node (node (lf 9731940491) (lf 1144013273075974190) (lf 9731940491) (lf 9731940491)) (node (lf 3959857203) (lf 82470016352278) (lf 3959857203) (lf 3959857203)) (node (lf 1117012018962432152) (lf 7674584207470803320854) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260681)) (node (node (lf 963853893275631750) (lf 9298276004821570879540) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 1022425978875985968) (lf 12416622761) (lf 12416622761)) (node (lf 62129454227529) (lf 7969876233336327274528) (lf 62129454227529) (lf 62129454227529)) (lf 3293511)) (node (node (lf 516111) (lf 138552693194836) (lf 516111) (lf 516111)) (node (lf 116561454579844) (lf 1152999579327774732) (lf 116561454579844) (lf 116561454579844)) (node (lf 13577312604388730732592) (lf 1153029268558086192) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 810743599364210734))) (node (node (node (lf 139271) (lf 7822230229749414133804) (lf 139271) (lf 139271)) (node (lf 1062946280693907620) (lf 1022424876948422668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237843) (lf 6789077440436839301140) (lf 121510599237843) (lf 121510599237843)) (lf 136904835801273)) (node (node (lf 2214731789) (lf 1144030865262280750) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 1022438072027676698) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980353237) (lf 7010483408616565243930) (lf 16980353237) (lf 16980353237)) (lf 3162391)) (node (node (lf 10805780629) (lf 119861130248250) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 140754334187576) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150666052579047833768) (lf 8560081973902582349860) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375461)) (node (node (lf 99517413499043) (lf 16912449636) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 792710504258076684) (lf 5436416071) (lf 5436416071)) (node (lf 9445818463007429755056) (lf 8117504242315940200504) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1080962875541815348))) (node (node (node (lf 1187973) (lf 119858310774828) (lf 1187973) (lf 1187973)) (node (lf 131403519221927) (lf 124804099702798) (lf 131403519221927) (lf 131403519221927)) (node (lf 9002984002601856041108) (lf 1153012774004375572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347516)) (node (node (lf 1204243) (lf 9150422829054728552500) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 1044959918857977888) (lf 12416606375) (lf 12416606375)) (node (lf 811075) (lf 1153042461221421082) (lf 811075) (lf 811075)) (lf 3522861)) (node (node (lf 10403094669) (lf 16643981388) (lf 10403094669) (lf 10403094669)) (node (lf 12819308705) (lf 1022424880303865918) (lf 12819308705) (lf 12819308705)) (node (lf 1663147) (lf 1153042461892509732) (lf 1663147) (lf 1663147)) (lf 3408241)) (node (node (lf 15503581351) (lf 1080980466318475348) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 5903633721598635327502) (lf 14564335817) (lf 14564335817)) (node (lf 2056403) (lf 140751447654460) (lf 2056403) (lf 2056403)) (lf 136348502523980)))) (node (node (node (node (lf 1204359) (lf 136353804247160) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 1117019159478976612) (lf 12416589993) (lf 12416589993)) (node (lf 7583965201) (lf 1153011674090078222) (lf 7583965201) (lf 7583965201)) (node (lf 16980549845) (lf 1153049062720471132) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403045515) (lf 8855473077860397006892) (lf 10403045515) (lf 10403045515)) (node (lf 97318524526737) (lf 1022431474555158548) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691900403601361141784) (lf 5903651740395191353366) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 17249050865)) (node (node (lf 12147925139) (lf 1135026964945403956) (lf 12147925139) (lf 12147925139)) (node (lf 1405154423310975000) (lf 1022425978204897318) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076843046387410583718) (lf 1153022670414479392) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309885)) (node (node (lf 4228128783) (lf 1117019159478976588) (lf 4228128783) (lf 4228128783)) (node (lf 14161633475) (lf 140754334384208) (lf 14161633475) (lf 14161633475)) (node (lf 16175194343) (lf 855780690384879664) (lf 16175194343) (lf 16175194343)) (lf 3383707))) (node (node (node (lf 1351813) (lf 139654620708871) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 1022395190134030348) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1153025967741452302) (lf 14698569875) (lf 14698569875)) (lf 66527500640313)) (node (node (lf 774698310208405636) (lf 119858444992558) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 1022431474689376278) (lf 12148170915) (lf 12148170915)) (node (lf 1126020867820241050) (lf 7674638250666331865110) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244301)) (node (node (lf 3825410071) (lf 119859250298938) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1022438073504071728) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 8560181050895361425440) (lf 66528037642281) (lf 66528037642281)) (lf 3490125)) (node (node (lf 1319057) (lf 16107880560) (lf 1319057) (lf 1319057)) (node (lf 12027736542807803314182) (lf 1153002877862707212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057856721) (lf 8560226095687728234544) (lf 132507057856721) (lf 132507057856721)) (lf 95666437914670))) (node (node (node (lf 204817) (lf 9150395803058917769260) (lf 204817) (lf 204817)) (node (lf 1062946280693858444) (lf 1044959917515800588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 6051252713483388846100) (lf 121510599237829) (lf 121510599237829)) (lf 9187586568371679461560)) (node (node (lf 5436088337) (lf 1135002771931299886) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 1022408385615937568) (lf 101716973740181) (lf 101716973740181)) (node (lf 761889) (lf 7674638252865355120666) (lf 761889) (lf 761889)) (lf 3178789)) (node (node (lf 14563942553) (lf 139652607983674) (lf 14563942553) (lf 14563942553)) (node (lf 1423205656064065580) (lf 108858295500860) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 109412288176133264657432618) (lf 8560118002699601379364) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506533)) (node (node (lf 810740302977712260) (lf 17047535718) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973286981) (lf 972854491232043020) (lf 5973286981) (lf 5973286981)) (node (lf 679987) (lf 936853181466918972) (lf 679987) (lf 679987)) (lf 139650057412660))) (node (node (node (lf 1253521) (lf 139649520074796) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 1022431474152505358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 7674674278363839266836) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606975724)) (node (node (lf 10134659219) (lf 139650056945716) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 1022413883442593828) (lf 12416508055) (lf 12416508055)) (node (lf 1859747) (lf 7674584212968361459744) (lf 1859747) (lf 1859747)) (lf 3309873)) (node (node (lf 14832378005) (lf 119860995194956) (lf 14832378005) (lf 14832378005)) (node (lf 17248542881) (lf 1022425980218163268) (lf 17248542881) (lf 17248542881)) (node (lf 8389533805) (lf 8117360117232259432486) (lf 8389533805) (lf 8389533805)) (lf 3424627)) (node (node (lf 3288670247) (lf 9150621005030519259220) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 7674521152677973508110) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 140753058463804) (lf 1728691) (lf 1728691)) (lf 16107217008))))))
set_option maxRecDepth 524288 in
private def p26248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8675187a08f5300ec01f8ea30f511f0e01d803f1d461f8c3e1835b0f513a9e753836d0fbd3ab60a28e6e9d4f0cc47534547803600ec01f8ea30c22199c3d087a90f5a1c542c286ae80db17a423f865c803701b403d801900fa006c2a34eab89e61d5c380850505ae148c18d865a8cef199c33b45478c5e0cc4161836511ea0c4c74081f90a8e167c330851b09060f2a754c62911351c1638286f58efa1bd2753c03d007e38be6b48c8905a6374233cc6670cf11c561158e2e8d5f1abc38a4ea3855a097a750c2d70ebb1d743be87048de71d6c3c486f29d3f0ce41754e53839e2c125d6c501175d2e2e0fe8b2696af2d5c0354b2b80d62d5c05a48f586620d94188489b8b421a2a3d7c59f0a3915d6198862f0cb50a0e141803b007e1ebc2ba889b0b9209642e488f49553128c24548f58cda1ed401d803f11e9298e3be875c91eb2d14589824314c5226e141866d0ff200ec0208b9f1716103453146b58f021ad403547d580d63a7c0e8456b8eb61e243cb433d82a6022a141c7af05060cf42b585d30faa17b42f282b31d320cec554865c8fcb09cc0fc46d78f1a1b5a3dec15d0fc90cf65d686570bee013c02985ed09221fea141c7af0faa0cf42f685e511ea19742e4828306751b3622586b78d6e01aa141cb450bee17b42ba856b009e0134028805315122cac141849104ca1ef2332c78f0d990cf63ea833d0f5e226c47a85c90a46033407780f301d2199235ec6bd1ca60a6a5d3c86313e70d5c43946658c1a16142798665168a2e9c57d8a631512052c019808f008a27cc33a87990efa1d742828503040a090c1ef806b015a2d5e43786b293e713a45d348f58cde2d5c07989f30946136447a8afa96af195c2a68b57175b014402785ed0bf20c525abc08b155312a44f9c66f0cda28324c8c991099227ca47ac4df17591dfe0278051063117863c4877f0bc11b1e3c686c6913719b43378a1c8e831d04437c78f0d7920ae0af87e581e2022a3f1c35906ae1e8a3d7c5e50bda0cc432d433d8faa15ac3d7833d043e15342e747d58bda15ac2f2854b0b9a0fdc32c433d8f5e0cf43f1882b0ce22dd415987d48fc71ebc19e85750ad619c42e9889b16ea1f54077825b06721f8c43788f48fc70d5c75147d586721f5419d87e306ae1f423eac7e506ae1f5244dc66d145920b6079808a8f5f0cf42f685e50cb615342a587ae905720ac4168e988f5f2d5c5ba8ea10f5e0d541ab82d111363a9c5544ea18ad619c43f287e31d423aa404547af8bf215d42b585e51d460bbc01e87af105a022c74c8ea98ba603cc1c847af86b200f475387af01163a640df83909d4f15d415683911d4b05f412d4ea38faa24a43e8835901163a6442e80bd04b50cf62fc85ed0ce217945ba833d0cba2d5c0af815b05de2aa4168892911ea0e441ac82ad10b921be1ad886e9d431f943f18e989d3f1b8435946b78d6e04643ba86d09d3b0abc0454e9b82c2022a74cc2b30562022a150c2a11d2f168c1424e958cd6135c712447b86320c440838153026d11ce23985e908f53a2e33784c1097e15b47454e9386ce130c2bc843f087a08cc11780309d2319b431885a50d150d2e1a5868a9d1f03d404547198e461c623b2c77d0ec93a3621487909d1717c43484e89848a16d21b3c5710bf6130a11bc671046e0d9a743c0e7018d3a162c8869f0cfd3a0e1fa808a9c7b19c434086830bd638f2735ce6b00d51c363c0870c8e9b1d34388c7510e2139f628a8554869717cc1a547718ee2157a736c5a10d11244e3198688859719c42ff82c9059639f426247938c1e244a355c6ab0f251abe35787910ced1d4e30f84d70d011ab61b2834d8ce20b0c1a644b38d5a1d4a257c06b1cda0c921a7c671069d124e2578087096510ce21984350061123624985f109193a0627d84ff03f11dbe357876f0abd39fe33d855f0f221e7c3b743518ce20d4273ec3ff00610e7e052839f021e00c2718c4fd09fe00c239ec77d0e790d9e1b38e309cf71e4c3ca87769cf315bc2b082569cef15bc2b5834a9ceb0ab412b4e7381fe04aa738c62f0662197a737c32300d639b63878e6b8eea1ada734c2c70c02042c1894e67872e0f3213bc0510a2209dc0fc42f5807e08440e181de85d70bac2f582f49ccb10dc25f4103820a040c300405d80c2017404880ac857b0af41a54e638c7604da730c2bb0625388631c8e209cbf070c0ee4e5d85de0bac30e821d0aa9396e17786230769396627e83b29a7f084c10882569a73396469c83dd1a8d34ce6998d3f07aa34e2699c3db07c234ca72cc3e507c234d267cccf91a1207f46804cf98406082467c4e5780a208540454e5584160c7a729c78f0df139461f5842a9c9f17142164e4d80a60fbc0454e4b86f20dd468b4e4982fa0bca370c78f0dc1391e1bb83811b3d1cc63c687309c8b16a41b7868a86770cec19e808a9c870fe40454e4180fe12c271fc62d094e122a214c79f0e2907be162832d03de0c42211c423010610a2711ce23098938b627986150b1238b271ec567069538ee31d86009c6f186433584d51c6d38e61f986589c6f1a743404e3583b2022a719c6110b1a0d6c33b4e3185860d2a717c2b7068538b60e785069c570b0c714c6710695389e1cb83e90c360ed2712c61f0d09388e21e843f0061388627d85a703ee14822a8c6350d21153e2a780890aa1) (q (ReplayFast.packedGroup 6 0x2e3c591850b17451516359871f0a89344e6898dc309da36f27a7c6090c1624523c3c3e90f0d3d360e081d09e9709440ee4f49954a0b545874f478ce20b0c71d4f4581ca03227a1c1170cca1b627a0c1a518253cfe2c38f209e7b1b0436847419cd61d2c24f40b18e8202c279dc107026d39de1958e769e730b0c3004f378c46180279ac5950cfd3cce16183651c513cc60e786150a093b361ab87149cef0aec766434b8d2a0da473b834b0cfd3cbe19886190cb93cb6310867e9e570b140fc4f29864e0aec78f4f278662198a792c2bb06560bb2791c22d05093c861d485069e3f04a47824f1d8df61c341924f158c22163478a4f1b8d3218a43464f19812e00c277ec5a91df93c5e31585209e2b0d6c33d4f138e361b3c08b4f118112021425c4f0f837e022a786c6051d250d2e2b08567069539de2f185eb1cee1a2a785c5651c493c26311812908e93c1e1f483b29e0b188c1774f03847238a2780c6330d213bfe1be86909dfb0dbc3484efb8cca1ac277cc07f09713bde2ca86849deb08c47144ef38b0a183433a4ef187360ed2777c6310b4a1a22776c43108e10d1615b835706893bae1cb83ca868b19dc74683449dd3169431883ed07f6146a773c5a50c62148428d82170ab13b960c88cd09dc7041c731478387561cbc03547558eaa1e0a770c09f01893b7e30c87e507f6197276ec61b0956197276dc6ab0f093b6630385270c853b5e0e787809dab027c0654ed38d661bbc14c4ed18a4e1e362c3878c9d9f10c426984bc9d9b18741774ecb825a1b5c3544ec9813e3a1a763c09f018d3b1631486888d1f0dbc2d4868e9d57140c751c44f0e8a1d7a749c4cd1cb7162c33a4e4b8c663912711c0e901912cae60c819b180123d61058e6e8fcb186432d47bd8442154a3d0c2ab0552022a3cfc609093619023cac6b30dde0a6a3c7c43709791e361d485028f13039c0644787872e0f3a3c0c6151d551dfe0198b2a8efb19bc749477b8082396a357c2c70d5d11ee3bf847a8eeb19bc711434b8cda0d2a19ac62d066901b62f8806c8ee719bc3d047158cd21c523b8c5931d451db602887e48ed7087c3de4769858623d23b1c3771c95140e2798502822f00d408b450d89ea14320e9c03703a5075601b81d483a300dc0e843ad80720eb21d5c03907550ebe01c83ae816300cc05840b3806602ca056c033015902be01980ae816b00cc05a412d808e04b208dc0350235030e02280c283d301240f441eb809207aa0f3c04903cd07b602481ec823b00d408e43b180720ec208cc03502310efe02583be877b012c1de43c380960f0a1e0c04b0781143e27a850e8eb31e543ac47558f3e1d8a395c7750e551b8e3ba86e28d831dd436047358eea1da237ec7750df9004e3c080128e531e0439446ed8f021bb2367c7810d9d1c8e3c087348e0f1c8c38346f78e461bda3a2c7550e891cfe3aa873e8eb71df43b847518efa1dea3a7c7890f0d1c0e3c487028e871e243a147218f121d6a1fec72107f91cbe390872e8e771c843b647398e421d3a393c7210e711c7e3a8876a8dff1d4438f46ef8ea21bfa374c7510ddd1b963a886e48d4f1e3c35346bb8f1e1c9a352c78d0d491ae63c686e88abf1dcc2af43fd8e760ff2035c6bb00d51ace35c806a8d631acc03546a98d6201aa009c6a900251a9e3538012868719a41a143498cd20d221a2c66906890d1e33483468ceb199c33a467b8cce19ea282c4f30a09141e27985068143013405047c389fa1f0a44dc66d11353a1e0268e868f5f13ec3d742a1845a0a82742c66b1d0939b63368e6c922719b44894e63809e398a13bc21304ed38963358e248ea719ac3a94e73807a39ca733c0531ccd39963378e64857b19c415e4e5f8422397a722c66d1c8907e602881f8879f014c1e743d180a60f421e6c05307990f2e02983ca8d1b19b4346468b8cda1a2a347c66d0d1d1a2633686888d2319b434845518cda15420eec03f03b9130633784c0897f19bc25f43538ce20d4a262c66f098912f633784bc898719bc26146818cd61a021d0c4fd0741032e02680ca8a4313ec2904137809e04da064c04d0191031602680c4818f013406340bf807602fa095c03d0255147e27d851e8a3b13ec28e451b89f6146a0edc03f03b5078e01f81e283bf00fc0ef41e1807e07821d9c04107650ede02083b6876b01041da43b980820ee2719c6671c651a1633586848d0719ac341467f8cd619fa33ec66b0cf93ac60268eb08a8f00fc2a343678cde0d9a740c0511d0139660208e589c4f01047134ec3848a09045e946a58d4a004a760c06b022e19943594ebf879e13f41ce86009d7b18040888eb49d7715cc11d82390c023ae621c843b00613ade6948df709da37ea75ac5730ae2029c7184eb3831e062404c80be9d6303a40504eaf8bce17bc32c40a18142031a754c589039e0922753c4ff0ae6077c12c47e3987e09946c74335866a04cc18a46638c5a186c251865c8cc319842f186628f870fb41f983a08f5305540a9865c8f43186c21886008d5f1dfc015810703f20c622a3c0730042077a141c6670d5d006e00d82a706620dac1c5401b807a00fc74f82830fc63aa43ef82830fc63aa44178283100a006c3e187e30a8e3aa43e082831d521e841b187e68f4300fc0e78d6c8a8f00ec01f87a10036151c1b187a88fc7201400d87c31d4d) (ReplayFast.packedGroup 6 0x114537501b812e031214bc5af052d2c5658a8b4103fe2c9a58ac20d04062c5280ccb9715e613845784b9789ca138c5cb501782c20fb425c49db89f62a9454f8a93152216bc54e850b13b540561328a8493ff2e642d78b3e93f313ec501898593f214944ff4983930a260c2938980a02724bc49389338a4a24ca3e9c4ff0fa540465a8863f17411c062148700a01f14045764abd8096011c55e500d81ba1e52805c5ef0bf613ec27e83cd0921402627f9007843a077a755c58707523aaa802cb8908962e92801caed08962bca157c2af0ba5400627e8ffd88be0ed2753c077010203bc07a8ea6852f099414b4ff987e20eca32cc03d0cb13f062928f77961e2a941698b529dbb0b4c5864e7d87e23e7a414c4fb13f628142928a0090270bd414047db81de10923e9c21b03bd1e1e5718add05a62a323a6c21303f1196608080991c61146627d8087010a154a28bc16b02ce00c2174c04705d23002244c3230e9a127a174c04b0092311461284890a2a145c28c878705d219647e0865a8e27150c39d871306450ba64098049184a0bfc618804b188a122428a8c5305ea307c1748c4f0c7e1f6c331c2cf186d0ba60248c2510260bd460f8a871512012c62284890a321e1c28a8c5305d20c143008f8908b6198a3c3c04b188a012461284890a2a314c28c881305d22a2454385eb05fe0bd46188c1f1eee313c7c484690cc7310c7fc8bf28913204c1748049184a012c622804f15122a1c186830505fe30c43c384830912198c62782f51dba307c7bb8c528f0f30c40248c25009631143c38c431052186c17a8c1f1dba314c7bb8501189e1f4c2348e7c9dbb085c7fe4829809631143c38c31009230945448ebf07da0fbc76e8c4f05ea314c6218829183d3ff61f785549eef186c414863f18861f6c2378e7d85a62fca409c049184a2a1c544804b188a0ba43118f7710260ba43118049184a2a245438307061a0bfc7348136902705440aa87cf98320f462718c4e85d30124612804b188a0f4417f8c310f9e18747fd8c4f10260fbc1f48c5305d2310a409c61d009230940258c451ffa310c73e8c5305d318fc4148813183e112c1748bf29ff7055424183ed09691f3e0248c2505fe30c41e8804b188a39cc5f987cf189e055424183ed096a389c3268c4305ea3fec62947cf9ce62fcc0248c2505fe30c40258c450f9e112c62183e920011f3e0248c250f9e0b4c17a8c1ea003012c7fe8c449fff03cc2124e7d842e39f2414c63f0a0220a27fec39707691d2e395874a9ff7307c7fcc2d30a021f4a1e8c049184a012c6228a8907a2055424183ed096a013c186830505fe196c28a8ebe8913121c244860087a30124612804b188a2a2454383d11eef121c2448f76907f199408b43d1989e0124612804b188a0f4428a8ff918a60c1c17f8e91186218fc41f43d1809230940258c4515122a1c18683050c020e741e84ff98a2a146432c4ff79cc63dda739c14f1ce53fd60e181da9e070b0c31c831285930b247814ff3883622f27e8c6071fa13fc61c685cb07111dd60728ee0859717fc165423b8aee08e411d87749e6f0ab42e745d7885e3cda2eac5d70ac217527f7c6191d093fb60a881369fd71a643454fe98cea3b6c3204913922616c27f3c7990ea216c2165c4c508020b2a7f2c5350c813ce63388f389fc707e418845e181b20a54056886f0df11116381874f0bc20b6422286449fc3190c489c74f0ef116862d089129c730ee41fa8e389fbf08740f14fdd87ea0ee27edc3f507653f6615d86009faf08a41a14fd58c7218023acc7590eed3f4e1fc842a9fa314d428147858eb21e127e7c2c1023e0bba119c25f04b6075c11980309f9b14942814fcb8c5e0cac7304fc98c220d5c33b4fc78996183c33a488b9116132c44a4fc58a9a006c0454fc38212042c323c64d0c8e18027e0c6570c960bfc28e4fbf82160424300472381aa02bc35f87230779169e2d382809f7b3eb43544f7d82aa3df27ddc44b01f2046a78bc5531e2e15627dcc1171f6f0c7c7dac7110da53ece1ea839302323e741d541e98a1607a27d8c02f07653ebe00080ae8783142c0f483c10e4e1bc27d6c6b903ce09840624fab8066036c35444818a2612041e745b987f210b42df85b90af13ea6171812a8dbb1c9c36e4fa788960e4c1d546ef8b4a1a4214bc6b30dde0a5a7d2c3ab0e5e1b127d1c0f508593e8603f84b69f3f03bc215488f911e126c4444f9d8e5e1b527cdc15f096d3e66044808108553e5e32b85569f2b0f6c35a4f938c72169c0fb851c9f2315942bb82569f1f165418bc6210d090c3e18b85f3061d3e360a38f8b81f204b2190c05f00c218fc190462b896e12c430d862b0c013e2622c84650c013d560718f549f0f08fc0ed4f85821a18027c1c6470aaa18dc25b4f81838e077a081c21d0056040c17481de8dcb019c031806903a21b9436986c31eff045c00480ac9ee3019c031800b001e3dc27bec483026d3dee28985549ef30c0417c86009eef0c143004f758dca1b0a7b9c6bf01593dc60568f6f9e7a04627b6c0fb02313dae33281189ed307547b3c1eb0d721b7a7b2c08f01853d8e23283b49ec3025c07180c69ebf17f42f783149ebb08640ef4f5b8c4604a417782f31eb3086c0ee4f578c5e0c42741c0411d053d5604b80be9a4b37c42728d249ea7037c06a8c0c9ea3))) (q (q (ReplayFast.packedGroup 6 0x3e9c205840d1b522f5c0c08d0d215f428c856c0c7184d42ae16680ff18f2041c66e810903f6007c00b85e305de054c854808b210606fc68650a980d2019407b83ef07f20fec1fa8da31b4a369c6d0844b02361b443958fa7081610346d48bd7030213b468650a7821600ac17281dea14b309c851c199032632f40838cdca143110c22583b51b41427e1cb83e90769427606d840d015d426e04880aea1330f5c1de50978446022a84ac4d3212710c42615091881e10346d4845f1b41423e6cf837f1b5942361c28daca117309c844c0e5018d421e7b08c26a10b3efc09b50838322065465e82fd1b3d42061fb87daa0ff0c0c1858600a0fb03fc09b507b843a393283cc3cb1b4541de31a868ca0eb10c425f4f9580963e52839c017003e022a838c015003a022a172c2e505ba18027bfc86f1efd41be0a282d11caa3ed67da811ca0db004400484111f4a02ba835c411015d3ffe1fb8ffe87330e641d94e4f87f2393a834c2dd03bd0b9e111855485bf04ac16f82e70c0102760a18f6c8137026c04e8578a0cf0fd41da4ff584223fd2832c085011204dc25b862f1f7d1ade01a86b6a0c700d40a383e30d6d41861c9850b077d0abe2c982aea0bf055479d4421885e1252075c03b01d6022a058c3dd01aa103404780b1084141761fb842c93231aec399497f9322132c266897e84e309c413d8578a0b703ec2268fb29eeb02cc7ba8f4ca0b303ec1698116a0af0fd42ac50558092414e3598711063d414602483db0a161acc827c6e903d5413601781de9c83020c720504b885e128c30d84769dd70fa47754e4381ea390a824c27503f2009c062504780720f7c73550359a7e1db418950318b5e4032817c4e3174540ae04f8e30a0430ea45c346ff8ae61bfa801c32b0fa53c4e02780511ebd3b068188b0116920b5454a4b1b81a229fa574c3d31f3e2b324fcc69d0cfd1bfe12e8f5d04b51b362d78af08d87051c579435d8b2a179c33f869d0b2a179c33f86850ae613f411f84d7076e1b341ae86c315da1bfc0c1825b148e1c7457885cb08451bfe36686c315ce0d742ca85e70d0a135c26a867f151a27e437f82cd05aa0b4456e87d315c527e627e83b715da15cc27d823f02f6096c52389db15ee1c7457885cb1f46268c4fc83f7200627dc4fac52d13e91c7620680db01691bfe36686c3151a16542f3868509fa135c1db8aed0cfe15cc27d8ac7030a03ec05d86ff15ee153c2e289db15e2095c57083dd163608740708adf0aaa01240ff83fb15e6051c76046ff8d86061405d86cd151a2b1c07d85950bce1a1427e84d7076e2bb4573867f0bfa08fc339869f06be268c38d871d17161b3c37e82f305de045c1288b1b06f2019402f8ae115be2ba413182948d8716542f386850ae619fc0c0838704b50d7636685950bce1a142b9867f047e19cc36186ff06ba3fec12e825b1eba0e1c1668f129ff705ec0c08ac686bb1afc36786cd0b2a179c33f86850ce63fec0c0818315ce2a3407d835d15c6404e1688145022d0d7657386c30dfe08fc1bc835d06822ba27fdd0130d861bfc36685950bce19fc52383851ff5404e36186ff0b2a179c2b9867f0152096c1c18ffb8b2a15cc12d825d1eba0b342f385fd0d9a1a1411f867305de05fc789c35f15cd2bf61fb8fa293f328544d1c4fb15fa27e41d489a3133f14944cf4afd8a6a149c4ce83a913f91b362ca85e70cfe2bf43664b8b89f6249649189270a5a249258bc70b063d2bf62fe84fb0bde13fc1c1829d05520df47f14acda0562e1c1ee8b9a95432bf45c58b0e95230b547a649db8b8e153a366c5950bce1a1427e84d7076e15cc821867f09f608fc339825b04ae05ec05d818316361b3434f854e8d9b404c5668b1513b61b345a98aa504363c4a4edc5690272052c09e814315422a2c25c8ffb07ee17444ed46cda0421b3454a8a9b15222a4c3e983e10092037416686b50e360d7a366d0211e2602240398085043638c425c8b2d16962c5c07b86cd169d3c4e27f81df059a40bc78980fb01f22aaa817c04f1c6203dc7894b1b8ae6410c2fd85fd0bce014417a8e3105de0bfc0884acda0422dbc5988b49159a2a645ae820d01ba1f4c0a180fb07c20b3408b86d11cd601240238b1b05fe2ae2809d0210bfa13fc2f3831b02920bbc0ef854705ea022404281fb1c6212e407b901316de2cc454c8b5d16362d9c366c0dd07c20124366501382920c6c810904720920b448179013152601241f380dd0f2a16ac7cf9034a0930d7c38d870d0d9e0c9408b863f1541411e0a4902116822e1c5528b2717460374168811700920f7c77d504581c6406a821c03f00760972789cf1306bd40de2b985fd09fe179c12d82570cb240da820ce6b0c7e1c3c192503f81ae40f604880ac9ebb13fc7ae503b82b6118c25c503981c2034c53f503785de077a81ad02109f6153c0a6902f009240d454f8aa515260f9407085af0f2940d627d854f05a22dbc5ae863f089627e2809cb4f16ce0b44550493389f618fc809492f926624ba819c2d5122140c68188a99059e2a3a818c2d105a62c12817cb1b05a22a42816cb6309da2d9a57ec20904062bf2815c3e507c22e023eac1c10fa9409681286b0a053035c06f8a5aa04f1ad435886bf1eff19947bf50258cca0472811c46b076d408601a803915353b0601a8ec0a03f0b8c3e9501d8092) (ReplayFast.packedGroup 6 0x4292289c1611b2e0b4c07b8d9702063ee2240cc792186097c016851301ee040c2408da520c6037c68685b98302139c6d44481825e097c63c90c3005a144c3918025017e3e4407b81190da2125c240810307f241cc3bd8da1208e16e42df82570ade08b472e85590b8a19fc3be81811a1a034480d8c268efb009405f801f002e36a47b181730efa25fa72ecf6b1cba3d8a2dfc3f90b7e15627b5c5eb0bd205440b981109ec734340c480d11dc2309a72ec025030234340688f7a8b73009405f8b31166611cc0c08d0d0b720344846477b805a0eca391c10301ee033407790631b49144e22190c8890304bc6aa8c79005a120422190cf0c7a040c07b90a6890304bc31e90c101ee31e408c86d30e2235540818d9705a60c9212fcc7921862f5c72e825f0a26369c0a38f6301ee040c01687230ef6120435b83d920f13d8e08180f707a60fe47e986b68ef72f5c72e80f718f2097c2898da7028e046436586d70e4641cc098812d19791c8e07b814702321b448618103005a033482383b31b41144e861810301ee007c00b802d07f619347b18da10a2632f409d90c50116033435b83dd218d144e1fd90c3020603dc00f801702aa022c06685130d6e0f546d18483096d144e0838cdd0122005c1fd801f02aa022c0338143028a34346cb90bb0ef6039485a8da5184e120c6d183930e45097e63c8b311666097c09d8147028a32f46d38d971f8643447df425f97ae097c0668481819e309c219c025018d097e72e80f718f2430c0818025003e005c015802d16622ccc35b83d304be0f7c1ec8da11b460ed421985131ed5097e63c8bd71cba097c86180f702061adc1e9802d1b4e12046d083b52122117c6d290bb031d12061e9802d16622ccc1ea83dd1b46369424090bb1f7e34340ce8cbc84bf430c07b81030d6e0f4c08c86d10d8200940168b31166602bc0068091011e3374613810f021a180412f8da70902368c1eb8da521af03a4063425f81ee040c35b83d3023200b412f8da30a27144c1e64e5d98f200b42218e5d219f369c864c44b20ce3682861c047219e32f272ec443025e355463c83fb16622ccc72e8cbd020e3f0c66e8649032e343272ec10301ee04ec72e863d214f195c6cb82d3022e1b4c38883249cbb0fec861864982be12e21dec3fb1cb9097e1ec83bc84ab09542b3825e825f31e40978cbd219234343248151005a2cc4599844320ce36842258da71f861b6e1fd84b88c9331e40978cbd214e433c8648d0d02a21b6c08180f7003e005c32486b71b4203340458e4d07f2368c6d28fb301b643562058bd721a706046d450a796622ccc0a381451b4e365c7e190a721a3121485a50cf805a012c0248da31afa04d41f78515079d19260978cbd219234340a886db18f2040c07b801f16622ccc3248e831b460334866c04b0d6d432e06f8143020603dc012844b0d6e011485650c9825e32f441fc107032e337236dc12f197a00b45988b3307a61b6c6d186491b420f7c6d38483079504be5988b33107e368c1f786491b4204bc1ef83dd1b4e431e6d290c32177057c0799072a11b08b47bdc0c5184d1dee03f80eb01e62f5c2068da48c930fbc012801f002e00ac01690670866077c16086230ef618043248f7a9fa7036c6d243bd8d961cc41de483f825e1b6e1ec83d51b4e20fc6d0412f98f204ec01a812f1b4e0fec023810301ee007c00b812d0db639ac066808b02be343406f8da51fa617146d646dd825a1b741df483f87f6009400f8017005600b45988b3320ce10cc0ef82c11f12191c184c6390aa904be09d80f7005600b47c686d90cca04bc6d090670886077c166811a825f3e3436c8665027620fc7dd4103805607ec0978cbd211a365c103820f1aaa36ac18483ef07f60fd46d18da71b42040c63c90bb107f0b340ef4103825e32f48468d97041e36ac1038d55040235f45988b3302050c268468d97041e36ac1038d55040235f40978cbd16622ccc41f81038202040c66e8309034e367a41fd08d1b2e081c6aa81fb005620fc0ef4f05834a309a72ec15f01d520fe016908d1b2e083c6d58f0520ce368463c82011afa01a403280f7059a0b0472e85090a2a368c1c9883f077d43160af90c29e0b423486282c11e094316015908d1b2e081c6aa81fb03bd3f5601581f9058e3f527b5c2c70c01144628881f90b46155a3a4c49f1ed61d22861c19d1a1942ee0328fbb0d961cc485d508d825e32f48468d0d033636b41bc8d9ea183194c6d650bf89da42ca857c025215d42f628a83ef079942ee03490b987260ef285bc44320cd42d60b083fb096d422e012819b0362422c68650b39b4a0fac1e550ab82c2195c1fd84b4825f07ec5988b33025e365c17f8301216504be0978201040e35f417a8d54a153007c00b83f11059420e3278fbe907f20fc399412f83f603fc85582eb0056042417781dd047e00b48418dab0c46419c6d08d97040235f430e82cd18f2041c66e812f060e367c85481951a1942a60fd90a9003e005c045855901d6039407985ab17ae309c0588da4a15742ac0fd8b3116660bfc31c90b39afa429c0fe8d54a107041c66e820f1b2e420c858d08d1a1942ae8558dab0406083c6be82ff1b2d42ae16680ff18f201a403281fb01ee00945988b3321563efc30e855501060fbc1fc83fb07ea368c6d28da71b42112c08d86d10e56)) (q (ReplayFast.packedGroup 6 0x5342444fc38a963f123a4c1470e913dd60fe8f7485bf080c828415982b20b7a7ddc563206d3ee60a28fb887830f6c1e04f8387e63e0a75dc6711d753afe0298ebe8e970f643a54e43829a390a7d4ce811fa91bbe31986ee9b2f05146cb4d5587e23552416c04f10592cce1938b328e47087c3914fa7828a4162288c2170a212a460fe8a909f43039c8244f9787b23e9a7c6c1411f753e161118f969e5f1a747974ed98c4e3b627bdc21b20d13dc60a7907c9ed7087482b4f6587e63ff27a6c1fd1e993a9e2b18ea69ec715f47e846ff8ac61bfa7a9c1591f513d2e0678f649e1f08647a54f0581c23d4a3b6c2130ed91da6317876885d301141744e6787e6400272fc6310ddd2f5e1f48e668e3300fc72f42c185822f5a33cc7190f3a19e20b4c62902d13a6e31c85209cdb087c74d4e5d8432076a723c3f90b9208842ac474b82820e4c1d7874b093d11be1f180e10d51117622e846f0c01390e31f83228a3f18dc28f41d38382074a061c00d018536a60748ec69b4f00e439486b5000e0eaa6d1c0e71dc136867b886e49b2f0b4c08e4d7d843a019c3328d7d047e3f7c0ee82cd005e42dc08e4d7d843a019c03183d31efe0b347d881de9aab0104077808b00460eca686c62d0929337607780be814b088472140a3814a028c2bc4cbd83422fea63cc3970765309e079842c97af0afc018489b81d21092416c15110591a5e319889a82d31a5c736416582d20594718444f8936132c32285db089d2cce15d82ec907f17a42f8865c80db1234316806d09151df627e84fb0bf617bc245877b87d60f32391c21b04a90a1e0418fa084ff0a1c2b7827e8c9716a42d288ca8c5713d42cd876e83d318bc0f445bf85860d9477a45b98f32298c283451389fa0ed225ac57d1f990ef60728ec6864317ac189425f870e17420f4c331062507362bf8fc8825f1a6c44d4017825e32f40838cdd002e020401280c7035a309a087c10f1f0904c6207808f026104be0978d0d2116423a098c0cf015d04be00b8081215d03ae01c83dd1cd5005e00b810101fe337465e80eb03223432081c3ed011503ae00b815701d641cc0808cdd01fe32f40728f0481d7005c07f8cbd0106040466e8025034a42b200bc10301ee007c00b8c79025e36ac075825f1b4e0f9c25a8131064205440e68da501e642a40458da107d6112c8668da2839b12d4190815104be369c63c8513089636840e6804b008a368c61383e901ca41ca0e6cc7904be369c289802d039a020c85041cd98f203dc01284b5020e3374190825f1b4e144c2258da1089236a4075812f1b560f9c0818131006a39ac3688117059a1ac443786a90d72054400f80170056022c0c083e917ae368c04880ad047e076c6aa82d3039a365c72381ab184e031413081e90779144e25a832102a204c40978dab04be369c1f380eb18f2040c07b801f002e1adc08c804b008a000400386d11b46309c360872b01ca022c1f48da1213a43541d54321896a20fc6864131896a097c6d38c79005a04c422584491b4236a41908d0d01be16fa190c151215206043914131819a12d400f80170262022c0a88d0d01a2035c325413184be369c0988da501be036c68685b917ad04c61f88da118f203ac12f8da7025e36ac0988da3072603dc015811907ce1b44369872b0e220ebc2808d5503be0b3419083271b2d04c606684b5004a18ac098907307d6369406385128e473f4c5eb462b819a12d412f8da7003e005c016862b1b420fa40458151217e3432315c0cd025e36ac12f8da707ce31e4016862b1a1a432c859462b896a03340a8872320e512d60978dab04be369c1f380eb18f2040c07b8cbd008e12d46d0844b0c561ada391c3eb1b4a036c06a864ba10e2f5a315c3e70e9218fc0dd90b11b2d12d612f8da70c56343427684b48c5732f4023812f1b56097c6d383e701d631e408180f7005a3e3436c86d70cca04642248da903022f5c7d585bf9b4a0fc4850451381aa309a1d6c5ab0845097e12f8d0d075a12d66d280252146435c61343ad84be1394686425f81d604bc6d58c79003e005c0af85131b4a0eb465e8047096a368c78780f707e6368431580db17ae097c2df462b87ca00d408180f71f2a1adc35f844d1b5206040ba8bd719ba024484e45bf83023ecc2268da8896b0eb465e815f003e005c1f6808b01ca06cc61343ad82be00b45988b33021604241d68da307da120c31583ce875b04bc6d585131b4a0f940af80eb18f2040c07b801f002e00b402583ad1b420fcc04580cd09031adc22183b4875b012c0838cdd07ca00d408183ad17ae024406d8b5721390eb60838cdd04be416c86940eb825e36ac63c802b0272019c0a1813b028e05146868cbd1b4e365c083810b19ba03ac5eb8091096a36842408da307260eb46d2851387ee42ea240cb3116660fb42418481210612da25ac10916622ccc1f984811f7e3e243278135096912063258485096d0eb65988b33081a427435f8729075a0eac28084431aaa077c172864b090a124a075cc79027632f40a28d97028e369c0a18d0d00ce04e40978dab003e03ac1f683f307ee368c6d08da50726097c24087330d760eac22690d2890341841dec2ff1af9097e20590d2825f31e400f825f025e050c0a38d0d077a369a097c25f025e355463c801f002e12046d383fb077a3434289808b01c6) (ReplayFast.packedGroup 6 0x187429389df089e188c4dc47438b263cda267c5cd21ca173a227d15f211e133c30e84530b0a3f1c3cb86030e9e0ea43a18f21089d457e31089eaa1cb03d4212508f869225ea845c56b1f093d0e12680d904911cf6786896c8c3b187439e89e893af16147e349b582c6422a39ed0d30e7926c607c813b1e85220e371870e8e7b1cf4310861d13cd1cf639e861d0c4626d239ec9b108a6161430e84cb1f8e1e64531873d0ea225dc229861d0752106c79f84170826072c054855d0b6a0a2c1218255110526c630e89e088a7114c30e89d488a7188c22989b08bbf0fbc10e85588bbb15fc7e3445393b2275c1a4c36d1cbd0ae624d87970f221d0c3a784290692177c2ee82b908a61e7c87286449fd317ac2f1908e93af27644eb90d313a5275e24d89d70996180c50189d0857b0da415e856f0d21280e313857f0a5a3fa24ebc62113ad27f609f905293ef1c3c18f49f593ee280c29389fc930b27d44c246ed8df61bb40f3515d8a5a1494514515b87da0f3a8acc62d0cbd455e1d18470a1c70ab4871515585f20e228a9c47102fe11da8a8c5610d11453e083809f02dd45367b08c36a2970db483b509787f2425a8a4c4d50d05451e198862f0cb9451621784a3091d1f560fe87d4a287186433e514187e6010402680e71cd944fe327847f0c0144f66e28c7d089636da89dcd3b1a96112c63747af828e03ec3d75139a00215ac779513796ae40fa86ac7510e2d434607c86b6a0ab17f486a4e43841e390a2d3c36b0b4d3cfe3098f3e9f0b183c868478d8c261e324cdc57f13353cc62c48f309ef70fec7c24f2f8c5e3cba0e3c1c71ef53ef60248fbc9db300dc82a4917853a245a2c3c5270b0e3b62750c5891e62073c7504e2589ae1654712513582861ada899c56d097944c61fb8424a16318c4858512f86aa22b276dc21907211e1676d8ef28c13149c30487850f3d3b6e2938edaa25b06846264ef981063be2895c4c91355244e2cd852d122544a62cd85b09db73b6c3cf491392261e7a2c3c7850b0d449e2b58674a24b106c2c085b4a247160443e5121848a178243cc58b0b0a21e288fc4cd10ed44762699074a237070c80351198c423a1288bc6210d013f963038fe4a22b106c4b85113883623ea888c3f308f1443e1d184788b0f181c2c38504a2031654796491d8c3e3a1248bc22d04ad1ebe77d811a84a7245c3d7891c849f093c12985788a93152431b859f078e146a746c01f22010d0e1a18e8d0cf5443626a910b8d2a44262ca8682a11b14d484651078a6a406a882c57f0ce9440e1f8842aa20301c409550ff80fe0ad27e9c69509aa3f4a791c22d1e4543f626a90f4a1f70fe42124ed181a61e52304c6091da11436296850ca1f313ec2a78baea1ef1c6418a46f38de63aa23aec1cf1e621d7416d4701856e08a40e783470e020b6a87ac5910d3e1a0a879c34721e310a43ab50ef85760c9c188468d8c6a0db434a868ca1db3c042b6878ea1d7068461950e98ade096a873c59304b13f8621e8fe1097905ae0b58401098941460f99050a1cb083c7dc50e38b26096a791c29d04b63d8479150cf855a164c150822d219d43860b686aca02f123c80b8494a1bf08b42d4829d050a0a047b081f103e6077c12a467986ae19e22d3c22d053a169a86ec0fb1f71367e1b18d9ea1b706240c7809902dd3e861098fa0a1b30d8c76650d781e2084c15a50d58bce1c6417650d38c6a04be1b6812ea1a3133c72d5091858a4242867cf6104b543366fd8dff0c7e3742790c5871e413e3e26a8f8ea19718cc30050c9886e1312863c03f007a0bca862c5a91e013c8618d83a90c121c843a18f210f1a072c31f82eb0226115238ac21103f119e633c8714a18730dc0d08d28a18337ec6f5844b19113f562d18fd4a17f0fcc25c50bb8bd2125285bc6330d1942d661b90b3836633226ddc4eb1b750ca615d812506520bba858c5a50a353d8e1f983b89d47132424d86091ec614d47518a630bb61e2c32050af8c66122a751c60907523a8c7b150ada0ba0fdc77c50a9845a3c8c8288f610386096221dc1350876044275dc63b1d75429e2b88600a14b227429288a4a147014402985209c57070c0fc450f8b3614b4313850e8c8714b4313864286e30dc47154f258c3a3c92850c4370c01424616380309ec70ea47b1508f83ee0c42824cf9320923882846cf630eb31d642d8508b8152044c0c650878a5a2882222c6090889420e1f983b4a0fb15942bb825ca0f300fc01d8254997b397c2a743738b520dcc2a84403880616d21cdc39b20cd266e2c0857d13351ebe31b87ae981f03b405f41d783ae09725fccc11036632aa5f8c19d197928be5178ca90366303a517c19d03422fe2165cc5503662fc211dc23b05960d42512ca250a4e28ba839c535146541a60c780ed1d6541860ad812aa0b7149451b505982aa04da2d3c1f70b4d415e2968a22a0a30a0474382889c5738ac2b7855086a708ec1658352a093088c1f78558a06f0ab42c985d2a037298c3a88505048216ca800c5850c1a14127fec43d0a2e12fc260843f1fc31004018443d887a0ffc25e481189f620447184fd79f2209540bb84c2846308c47154fd5845a164c2bc4fd38d061a042b085e30d153f467f085b29f9b0d6c113828d1c663aa43cec6f70f393b367e48e8d1d993f1615b83551fad27d629a89f48913)))) (q (q (ReplayFast.packedGroup 6 0x13ec2a78f271ee120a609286731052458c01e8f130bce39c4231908f1752238e26689929053049429484fb146a458429284a3141d049609285290bde15cc2fe856309f613fc73983131ebe43241b5876d05ea07e404080850256009408080c504ae20a4292908b12623f34471482995862b640d28a84824b14a43398125146a458a092c5e70bfa0bb40e581251e523c4c2f7856922d220a42ba865d20f6429c10e89ad07f63c5a414cf290c1a19cc294882922c24004390879713ae3a4c4c44829807a13ec3289173211e25fc5d48b850a4a20a41d489a0a11f13fc27e908ea2e717bc2fd85fd0bce45c60bc916f8ab613628b4d05722d145b62ce859b11c545ae49585251261449e8938502a2d33c4c2f38e710a32429c741821d1e49459e19385ef0ae617f42b184fb09fe0c4c7af836b20aa34fc0fc51658b6216cc102848909da2b8a864c5ef0bfa0c4c7af836b2191458e35190f8a2c314a42f385231ce228d28abc7770d561de439085fb0bce18347798503098e455a16bc2b706ae0b5a8afca9308962cd289bc5630bce06043424ebd80fa01d42f785fb0bfa17d42f3817f02ea3af2872c1cf161d2d0e5888b4304862982864c2171d01429e27d80830102154a852c0ff006128d627d8a34a11f145c1b3508b89f6429282bc3f30a2528d682b85350a4a28d282bc4fb20ae28aa7f3c5af16853a962f785fd04f209d41884a39843207724ffc9ff17511b3657b86cd15c120ee0e788a68e0b0adc30a8229039e3aa438282d690732c342808b84906b17ec27e85e707e611d41db474d95da295c56880d7028644da294ca2709f628c42b9856309fe3a947998965211e1d34294832d064e43240ef8fe68a53289c41a883909f628c441d8b4915ce2cc45b7820f0292037429385291cdd20ee41d893506aa0d5c453835d147120ee1c88a27107620dc27d8a310ae6158c2f3908b0a4e278434e8a3906b2229c12d8fcf017638c2845c5fd0bce0bbc166856315ee2d4c5a081490416037472a870f0dfa0a6c1ac82451472297c0c186848e9b423c51384fb146217bc2f390a70e9a0dd41be908aa14f15cc7998965144e13ec51885fd09fe179c151829d03ba229c86482ed126a0d54729474d8ae63ccc4b28a2709f628c42f785fd09fe429c45390c90e9a0c42864c31b06620c9c4f089350c0e149c1aa82b71d41429e84785731e66259451384fb146217bc2fe835d055228e4740831121de0cc449a89e106ae149c5b7508f8ae63ccc4b28ea50bde17f427d854f0662423c85383110712085c858c29d1d01429e27d854f1d4a0cc48538a270ae63ccc4b2908f06ba28e430685230ac60df412b81cb20021c843cb8e931349429e27d854f0bde179c1c890a18cba0fec3de502b820e40aa845c65b13c2149c5d7507b8bde13ec2f3854f042e197480ac3fb0aa53a960dc90150bde15cc2fe856309f6179c799907b12ca2784845908f214239dc17681d90aa60fec32e83871d49428680489350dfe05f4760508f8a46289c27f88a70c3a162479289350c2a3b0415b835502261d72845c1b9202a41ec4f085731e66259451385ef0bfa179c32d869d06fe0e1c51c83112116229c38c905506b22c140e78934a11715cc2b184ff04ae096c69f81df02fa39da83dc5731e66259451384fb146217bc2fe85630bce18f4293854f16de41ec1ae867f114e0dfc1aa831120aa24d283dca3906ae24d479487851409405651384fb146215cc2b18331064e153c4f087d3126a149c5878af7039e0e047f3c257114d3f9680a8b269f8f15cc7994e1f87f2192a709c9391256149c4984bed940a281c29a89fa8163386470f8dc71aee384c5f68c510b5e090c0584f859a9a139470c4f379a9a38742768e189e0313ac2748e169c77424471d4e5b8b1618142968fe71cb53aae2a5854d0115280e3028a029d3718cc21b8e028c63169431890a2935b00fc83d411b8236003c0ea46098d4215d21b4c6270c1108ee4d683690475380e0278053092908ee41d8837047526b64b28369929a0da44a689bf02da26424d5c4e11a551dce31787728207014c081423b82da08ea1a9c16d06a52646864856d1e011f560a98f3a8d931a543a940c380d61ad439386c901860efa3c6c6350d111d564c883be8e7b0fac1e746ef856e18441a1455b8cde429c262441783ea3a6a141c283068d105620b855b0829192e27d85548ad73e142b58f3e8c471a5488046218afe19da30ec21d03b9180e6648199186d177e04c80308a4319bc850450f83ca00fc01e82f088a71c6429085df0a39113e2728e0280271b3c0098059022d0af629185352162289215cc0490fa907963c681e50c3a188c227845305721e1472f89bc857318844e141e5857a0ae430e86230936114c31085e30e7a43bc0f289dd13c6189c28787551fc90af6377844e8573113c72f84530c3a188c4eb8785089e0b3430185e30aa215b415e894b138e43240b1864b06c608ac26582b88f1b0db4227473da1a6113a311c44f21a61cf431189b28e7b113c39e85a90c4626b41b78f008e7b1e3430e84530a6a161431189ab11861cf420d859d1fcd26ae311896c8f1b188c31089b6889f188c4dc844f08a61e34790897a8f0b189c26587848f1b188430e860308a6113c4d585db8f1a298c3c5849b09921e7c2ed8eaa9e43422c3c6444f88a6) (q (ReplayFast.packedGroup 6 0x3f144b141d9913a22b4431885110e6161476640b99e260b6409285ab0bde15a42fe856309fe13f401f80b91eba077c0f082f5201207ec11f8311062a2d4c2e78b4106fe1bfc5b78af7108e052437d870d063e0b4405d90a5154902e609284ff0a0617f42f382ef017200fc78982d9024a16ac2b485730ac6143c5a985d116822dbc278820b029e03fc71882af0a9a21044228a3b0b6208fc12d81d91312025c1e98ba3150a127476845b185b217bc2fe8719115a0c44122836b14be23ac04b8fe48a9b3c4c0e59139007e16c2157c5731e66158c516896306b2238c44e40b98bde179c157865f201202e42f38328817304942f785e7055e197432f85c709fe18742a59009007e3c4c2fe82ef023e02e2157c9f9024a179c304803f1e2617bc2b4856309fe179c2a5854d0c3a194415785d301161ea43c549f9807e3c4c09285e7141e27e4079815f1d561822507c5ef0bce197c2e2865c93f304942f386090d42277e2e4839093130fdc2fe85e705de056c0ec48478416037414d42d9824a179c291860905b1076601f85730ac6096c0ec80ef011507c60f88224906713fc01f82191d3a07721e7c4fb09fa120c1e74705899613344c442d985b22762322c46720ad140e10c82ad03b90b6627d864505b23c4c2f785fb0bfa13fc27e85e70e0a149c2818a1a8e0b13ec4ef46459066149c41e40b99c62158c27e8233017238d2278cf5f22ce0bd216cc8470e0a0b644fc85630ae613ec27f832d064e077c709825709e20d6c72944f19156149c45244459c663f2443942d98a4604942f386090e0a211c27d8a231456189c30285230ac604942b485d10636199c2fd857309e213fc2f3832d064e0cbc0ef8e131e66095c4b1889d06ae0adc7198b0516621e5c12187030e9e111452982d90c8a27ec6aa8113092e11da382c31b108e049427d828b13f20c9c1c182ad1c263f1c382889d06b62dca382ca0f0a4e252c38288a4941f22ac4b4870586b61c12500ca010a4e281a4fcc523024a179c304416582ca0d42423c1250bce148c51684fb146e149c3048a3a8f1717bc2fe84fb09fe0c4c3b68f5e8ed3403c56e452982fa05c475a4519a05a2b9a092c4fb0bce14a409285190a4628d42ba869d20b628b228cc51909fe1e2c166876916a6211c1ae81e11359211e28c876916a61e2c16685ef0bfa211c18882f5135b2c3c1678b6e908f04941b2896b024a210c28c876916a61e2c1668f130bde17f427f84fd16de0b441678355154a2c3c45682f50dfe0c5405d90a48ed31e2c1668519024a17bc2b985fd0ac613ec2a790c92012211c18887691d8239cc4d68e9506fa25ac12b89f78ce622b44ebc3551609211e16690090a3243247608e7313ae3dc23c5c5190bde17f427d85e70f16153c42389f704421ef41fd865d06fa0c44858905493ef1464287cf130bfa143c2b9856309fe179c1768fcf0c3a38c4471c0bb04b5211e27d854f024a158c2f389f912751e2e28c81250bde17f427d84ff0bce1e2c49d82ef05da211c0ec88e3053a07e4188837d0aea458a471c1250ae63ccc4b5884316de146478985ef0bfa158c27d84ff1682096c7dd8ad906822df41b581f911d60c547f280ff012e38c2423c5e70a3217f417681250a5217bc27f88ad20aa0774188821906d62d0414688ea8f172dbc28c8b530a5217bc2fe856309fe13f42f3835d0cfe1a1434e878b05de0bb482a81dd06222c9c04481fb04320dfc02483b320762d0457b8b87174603740a4904713ed1e2e2b1835d09f624ac4988863127215f42cd86070c4e406c3c58e950f3e245228cc1250a52158c27d85e706620c9c3e9854f146a2c3c28c893b06ba218c5b7867f04820e0c5a0451989f60cc42a78529146a0c9c3e98b0f024a15cc2b185e71e662dbc7a485190ce619fc3428379070605e45be8b4115b209041a088728ce728b40e788ac8a332dbc2b9856306ba095c12e884712d60dd432c8b7d06822b62092c5290ae6158c27d857f024a0c6c19883270fa6153c51a85190c223ccc5b7835706b6252c4b488730b36189c12b828b1fa1146651a84fb0a9e1f4c18d857f0ae6158c4958931127218342cd90f90c860e0c3c58b6f04ae441c43141258a5213fc27e8f13024a20a428c867311c62d4c5528a0f1eee2c3c1038fb901f62b6428b8920941f13fc27e8f5d03be2d040448b6f20de0b441d988ff204224aa471c529024a20a428c86731e2617bc2b985fd0ac613fc27e8a0f11c63d740f082f504b60c5405d8031026a2712507c4fb22d5238e0928ec08ce713ec01f87df105e3f04419451989f6146403e807b0aa5146609288292012432428c84fb0a9e148c2f785e7164619741fd8b4f09623c4c33985fb026a38c40b58a0f09b2238c5518edd16a138fe1698fb8969f13ec2a78f2713892c8e27d854f024a17ec27e85e70ca22c8c7ed84769647049441490090a463b04507c92b122a3c8447f48298bfa179c1774125824a00f478985ef0bf617f427f84fd0bce285c281c5170ab5049601e8f130a5215fc2f785fd09f6049422188290a46153c864863d135a19448ab8f7113ae0c441b5837f22da140c39087971de616c6263908f11c5140e291857f0b6616c4070860d2002140c10283dd22ca2d3c5b38af316460b3c0a48ed893af429c27d854f007a049c2fd82170aa6393471f49ada192) (ReplayFast.packedGroup 6 0x5cc5ae8a57048a0364056808f0e9b36a453d44f18502079c33284ff09e2295c01d80991e1e2c1c5ae82d502e62bb40a1811701ee03e4718804f157513c60f3886f0e9a13c453d808f015a08fc28c8b95160d13c63a684f103ce39c4583838115da050c7bf8b95848e2d723a6c0d71c2513c616687d309e1194e13c8ee08503194c57681e710de2b441408a570e9a0e0459a474d81b2394c81e465395a2050c5ca428195a20a043298b350e9a2e565ae80fb03ce199408b82cd05aa1f4c583474d82ba0854077803b03ce1b840a3813b17062aec1fb8e57105a2c7410d8b0716ba09045484653842a00ec07d81e70cca087c3298117028e04ec5c18abb07ee20b2329c4ff1e1e13c658382d516b90a065768ad11ec2064c53d421583ce1b8401a8215163a012471a8b95166a07fc2788aed02860a04130826514f6411474e84f1042a2c745ca8b3503fe0124329803514ae394c3a64e9d972a2cd410a8b1d006a01240f386e11c6a07fc2788aed02860a041328a7b04c23b52140cb810502194c769428185022e22278cb95166a079c3708215163a38d443781130bf6179c2788a5702e644dc0c08b8508f20d9c4bf44f18152394c81e80b515a213c40ba8b849ca713fc11f82431eb22c1a5cac1e70dc2085458e8e3510de2e5453d8e9d14ae023c056823f0a32394c5834e9d89fe3c3c5838215163a079c370866516ba0b54548823f181e026456880fb022e050c7094b9583ce1b8410a8b1d1c6a39c45ca4e7585aa045a738c04d043e079c43784ff007e1f4c0ee8f0f059a08fc52b8f7f207a04ec568902b15752e560f386e1042a2c745838b9514ae394e5ae824715212e567aa8b9516b938d65c084ff01c2035406d8b3514f6295c7878f5516ba2c1c5cac23f1521194e1e98652842b0bec5bb82ff1576085474085690ae62e5471a41e78ad215cc0f3821505fe0bec5ca8e8115762ddc71ac2850336069c57683bd15a1384e1c08aec974f088c32b8e1e8ca713ec5c083e3159a2e0c32b82e6850313ec2d585af170e194c2a741e7963a1bac5d382fd05022e1c1018e1303ce070458383270fa5384e5bb8b8904c60e0c59a428196ee17bc2b48b89163a17ec2b984fb0ca60b9c4ed83ef07f62cd4140848b04c623125d3c6d915762e8e09d8f8a972b087c17d8e8105fe09d45bb8abb036229ea5a7c04904061ac25a4c38717112c9e00580ac96470f3c5bf4b018bfa179c1778f5c9557091c7a649ad935a2d4a538c0d101ba29c2294c03d0a51293e27d854f13c228cc454915d21c928e6293852513c127e64fc81910326299a51bc5b31cf6188251ac5690ac6174c0798fc2945b17bc27d85e72142196a4fccaad034a29aa4fbc03d09fe13f404f81010061227644e896b225e24ea4f9c989171924e649c8aee93af13f47fc49899736142c590493995be142c57b48ad915a2eba2dcc5850c1a16e477948e389f613f41e648ad9652142c5ca48738a022c2a431cbaf1712140458848518ed22bda41dd15f16790596513883b126904962b985fd02c902e609280b90bce3a12309c6f7049915561fd85548bb7184c2ed46738446387a2aac2210c95146627f8a3889e3295c2078b8085b32b841208ae6817302e416c8223024a15a42b9856309f60cc419385551c3e1f4c1fd88ad1e6613c444e8b6316ce14642e9838109da2b9a28cc3850a3113c605c832712761f4c0928573115a3ccc27842d981720b643398863064e21445b7486381720b642b98863064e2dbc799889c90c702e409285730ac60c9c15687d304ad19ce05c82d9024a15cc2fe8b6f10e61f4c587886302ee0d44456889d0ce624ea44ec89d174d22b62b985631ce922761ad835911f1218e16c80b90fa62c3c5b785730ac6297c12e8247115a218c79989f290e70c9c05c48518fa63d2449d484794a62d742068b62908b13f41db4841a00a2a9a3d4cac303222b623c2ca4715c2090c56e46ef84b607722d8caab14d20664563449d95ba2b8c1678ae6855f0fec32541d98106020432540b9824a0abc24e81d9017215cc2fe85630bce0bb47998257127613c64fb896a893b17bc2fe849d06f60c420ecc2af01723c4c16c81250bde17ec2b985fd09f6179c0de81bf03b20c4c18885b10d420bb479984f10c1224e4495893111f21e141ac891516de085c2aa8e8307f6454a278c5630ae6095c2f385fd05da218c439889d0f6a3b041ab858501fe05f45828b49166243647188a53040e02342f041d9855e02e42b985fd0ac6179c1b0837f06d60d94176825703b2179c2fe82ed09e21826760835b02fa171e5828b310486294a2d8c5690ac613ec2e985cf07f203cc10b8fc30aa9153659f8b0d04862972287cb2d1602090c527449d89f613fc24e4503874611da24ec2b1054e07e2157c0b91e260b6409285ef0bf615cc2fe85e705da3ccc24e878b05620ab415382b31d020c441b082af113a22b43da886310a221cc2c28ec104560d5c739814f0dde2dbc74c84c71d060fec23842af8bfa17bc092849d054e0ac4740831106fa0d8415685731e6602e415785e7017217f4176893b09e323e41ac8b72893b15cc79985e7017217f41768f13024a158c27d825707220e24350836106d60764157893b125624e44988785122a248426987df211d0abe157896b0ce6275a157ce3306b61e445828429039e))) (q (q (ReplayFast.packedGroup 6 0x51c1428af28fa7013427e84ff0082025c01880f7151a2bc457b87af15ba08243e980e115c22ddc56f81c1120e045c36886e303a208fc7aa490787061e1a482cadd16ee2b7c0e080f7012e038c5468fad15ce1b2c73a47d38fa6013427e84ff0082025c01880f7151a2bdc57883e50f5e2b7410483b708861ada3e9c4fd00963c1c57747af920a20d448287af15c62bdc4eb85ef09fe179c32286d715e6197c31f87d31e1e062a482caf70f5e2b8c4eb85ef09fa179c7338af30cbe18fc3e9902316011f4e2b485630d9a17444f047af95ee275c57883e509fe13f410d87d3203e07741668a8d006a21145798147106a241478783b707662b8422183e91ff603841068aef00961eba482c035047e0f942b98563148e096c06d8f7f169e2c8c56f40c183ce21140608ad0919313ec4978b8a90ab15f4846484589fa0a161f983b28183275c0f3401183ce13ec00880c117ae2bba060c1e709fa3fe40f388ed01820eec142818110690a160608b07153a0a1406a8045008213f452c808f076620d403a808907e62e3c0a38ebd02ea3ad4569812501ee0edc22184d71eda2154368823f0d8202b2142c4fb17ae2e32008c0c103ce00444228285077705fc294428591da275c1dd8569018215cc27d89bb16f20a1446489f316420a2413588ca91930bfc0d88abe850b2de454f803517360f6c2b480c1008a15cc5a6820f028a241459d82852072099c0618ed30a4a2322482cb4d153e2e6c02085ef0bfa13ec2f38b0116120bc41698907120a1f2c4c485270426242c32f83f3105526f622183b693770dfc5ce4885827643423dec4fb0f79211627e8ff915e11ef62e487bc80230eec02281e70bde17ec27d80d507ae2c744428af51cce2bcc4768af7108a110c2358011151a2ab4248814721a226ec29589bc802322140f38b1d15ea0eec4768af71cce2bcc2f784fb0bce00444e8893905fe2b8c32f863f13a900460f383bb163a221457a846b151a135c2218e6711da2bdc57980d5008a17bc27d85e70022277449c852713ce0bfc32f4011828e00d41eb85b90412418c03580110e4e4262476c4fd1fb522160f385710182035402280410ae617f42b184ff09fa179c59a85291cce05d40bf80a706a20edc1d984d700ea02241fa8ebd006203dc42a86ff1692096a42ac4430bfa13fc0ee8f5b110a23b45828b0b10aa418c76082ff154123b64768b6716de0824831488594822a64547824710aa22141ab886696930e041774b3583022cd258ec0c103ce131c2948b1c966b05f441a48ed85aa2156476890d06b2215241ac5fb09fa179c1db83b307e611d2294c4fd076e0ecc03a8835024214a258ec4fd07660fcc2738af2960f13ec5eb4aed975e3f9c5ce45858c1a16148934ad1973a13845d24abb82a23cea2efc04f020e177a54dc6510a9d0f3e1f683ce94f717bc2fd804f00a6124252bd11f10f927de2b185e70d09238e0268f188df7172c7d146e587ee40ea140c5c50a9d079e14085630bce1a142b882810dca295c5c285fb097a079c54d84ff12fe04a437d81e1160e2d74123873da23e225237dc1e7153604a437f86e585022e140f38a9b02fa137c57646d7809a27da1afc4fb09fa1cf2140c1e715360a040bf8aec85030a040cb8ad0852f21bc81e428183ce05e454d41e78502079c5a581130416081c59a8b01160d0a060f38b4b028a0a0455d80f90df6045c07c81e71696051436586d702590a061408b8103ce2d2c0a28035009e0d7c47186d116921b9453d80450d621b8414b8b0705a63e9c08b8ad101ee003c0e885df172a295a2efc4ff09fa00ec2ef429785022e045a4835f03ce1b9453d81130bfa179c17781e702262c0459a80451696051401a84ff05ea40240f08b1d170e08fc14b46e591c61b4402781e7169605145bf8b07007e40ac56880fb0dca045a5bfc8e30da22dfc59a828117022d241af804f03ce2d2c0a2803505a63e9c08b8ad10006003c81586b100761b8452b824303a12dfe0f38b4b02262c045838fa715a23a946d14b4981c2037c59a8b4915d9238e1408b810dc6238c07080d51c6a2cd453d8b1d16ef084c591c2751d01238e1408b8106be079c5a58145006a17bc2b485630bce39ac0258049008a2dfc58e8a7b11c602241f683ef1d022e0c5c3865f04ea18fc59a85d10b5e2782471c03505022e041af81e716960514735804b11c62dfa1afc3d307c60f5c5918b828503079c1408ad101f62d2c37d835f1f711d36121871b8122036405646fb83ce1b945a5428183ce2d2c37281e7022617f427f84fd0bce0a0452b86fb160e0bc45ae86ff048e1e9c3d1851710b51bee14081e7022615cc2b184ff1602394c12d81e085030a040b98aec85030a04068874c8503079c5a5835f05021b961688b5c86bf13ec0fd820f04162e1c59a85c907f2154a140ce1316ee0a0435f871b0df6395c1af837d17110d7e0f381130bfa179c1788b07169605142fd8b351ce21b9452b817b170a11e45ae824106be132c42b46e5806a090c0568f7f0f4a002c37286b09ce315cc2b182569caf079c08984ff16022cd472981e105ea08fc7538b1d052a09841328ee114f5394e0f3811310510a060f38b4b0e1a051418f4215828a081c169831e83cf085414081e715da2e241bc8b771c27067c3a644f1811e02b20f3c4f1166a0a0410a81e710de) (ReplayFast.packedGroup 6 0x101c1264885807600fc3b848618dea3aa242ec047110918363068e929077011c7654825807601045f78e15081a386a403cc8305aa373a3cfc1a917ed1db667d82d51a311bce2ff84788dbf178c2f884788dbb335c7a08cac8a4333fc6a385011a691276313852d0f3d122679883550de50fa631d81e5057614821afc3a91c590a261b9880684e7079415d90c680af014402685770ada0a2202ad0bd04e6145401781f88027085c1f785150aa5001e1f48c788007015400380050006000402b82d500263dca142c5af07ca3b4a0c3c21306f60c3a069ce7308b611a4300406385a6321a030c0c100220e8c2fd85fd09fe179c0318061155a06040be817315822a2c23c8111157211340558a6701a6061c5598ac31e1e2abc72485012065061e03080d501a62afc3de8ab2823f18fc244406180c6030400885710bf613fc030817d02ee060c57a84c3030e3c3c1428af101aa102c53580ab023e2be447e838309390a16060806300c205f40c38177050a13fc7878011074605f43de88510bfa05dc2b9835115ce158c2f381830d0a13ec5bb80ab0ef624e408f894b12460d5c510418780c601840bb80c102fa17f42fd85710306130c2f78ae101a629ac0558121023e061c2b185e70d0a2bd42b9825715ba0b644454187a03e0bd418a406180c6030400883a30bf6179c1af817302f62a3457a8479089a018457080d31ec229aa030c0c115ce2a340318011074617f427f85e71e1e018456e82f3030e29aa1afc063018217ec2fe811101560a142fd85fd0222018c2b88181226e130c1af86dd034a2b5a36ec0110746179c2fd847912fd0d7e2fd85710302130c00883a30bce11e489b80ab12fe2a0a142c9f9158d061e16a80d512222bc43de885080c313fc0318f0f0182017c03085fb0bfa02ac0888173120902ae01d84ff09fa238a031c0c100be00441d185fb0ae6158c2f3818701b2209436f828506be018c59b8ae115662cf48a986dd02fe2a4c41d825b01f23ecc05588888dbb00443b68b3e80c71e2c0c380cf0182018c5bb838114d5018e3c586df0f7a2094142835f0182017c0318061002221741c08adf12722bbc1c983bf0dba1cdc007904e90bb1e2c060838115590a162f785fb050a1242412c18701b620945ce80db01822bc406c8387167520967ff83f7030e036406080cd15c210ac2e58af88dbf061c06780db157e1b7c53f476d8822111c4be46df819a06a47638ad4850b0fac8054187948603340d481b3148a3b1c51f40c181ae03440609029147e0a145218da9030d0a1606b80c1050a40a43de8a5f01a228fc5bb8a4b0ef62964285876d009a40ac36f476d802213ec01f88250a02292236fc0d70182291406080d7050a034451f90290dbe065452a46df84f2388a060c28501be03343b680c1009a025c5bb8b6316421b7c4308ad510ba06545bc486189fe3c3c5848659153e2a4411f80be8dbf037c3b684ff050a3c3c58480c116ee2c840e0809700c203347d686de8edb13fc14280d109f63d84430876d14f222642ef819514d1226653c819b14cd21860688f6121021dec53e8011050a1ef454284ff1e1e29b42808a6f0a1621841c18a8690c32a0454285ef09f6179c32f8a730c7e287a3bdc4fb09fa1dea42ec27901891ef61fc87bc850b0a147b08a708ddf07ec10682090ddd079e27d81e6850313ec140484589fe07ec10281df1619079e2e28a9a8023079c4228010906b3cf484d482987ae39aa3e9c3db1cd51ece13c90448ddf15cc2b184ff0dde2bfa329c0e70ca51ebe07d86b6802300440f389d7172d182627d86090c951b36106820504162c3c80f8b528d87088c7414609941e154a2c2c20f04122d3480f8b088a2718543ae42bd8dfe0782142c0dd01ae29320c3c1911489031e0258049163d030606f8b1a8023079c27d80c1030e16140088285070a2f5c02680c7106a05f436685630bce1a14020908f0bde15a427d84ff0cbe144c0f083870d8626b472c83f10ba21a8c30487af144a0af484347af949e28a2304c4fb0c121ebc4f088a10a4a22623d7d11f20211b362fd84fd0dfe3c241db45138bf617f427f85e71e120bb4289808903b91b0e41a817d018e17ec2b9856309fe0e1c12d86c303ba07840448f090a251b0e2f780c70bce17ec2fe82ed09162402322c20b1f71031e0728645018e0eee04b809f03190a160c380c103ce275c73384c70b0a17bc2b4856309fe179c0c0817f1cb202241c383851052174432f81df1d820eec2948b4114be2d4c5b78b0f048a0a14552452989f62e2c4648a390a6a24b21ddc56309fa3a541db40118b0a061c060801103ce0eec2948e6713ae2a045328a850bde15a42fe85630bce0e1c1c28a7705de1744539865f05a224ca2c2c8ed03cd061e0f380c10022061c53542858ae617f42b185e703960b4c178825910c2161442e418789fa3f6c4eb81870c8a2bcc57884fd076e11ac2738af4830f2bdc57883e5151a0a1452380db030e1b0c0a2814715c6450457946c38f5e2b745bb8adf0382012457b8209006e13f435886650d862b1c4de8f6c8d872ddc56f80e7013e3ef20c3caf1050a291c06d8a8d15ee0f943d78add041200dc02680410ad215cc2b186cd0ba21e1412c87b3030e40ac55684fd137a22120c3c7b3148e2a34563903d0d7e061c35a8e670d850a1654684fd0fa6)) (q (ReplayFast.packedGroup 6 0x226a2c8c5910d05221634e86190fca1974345838c90c305348294843842238aa04dc09b017d20f607682b4906f195c1c8482f86c20cc41c5471b81b207fc5ab871a905b2a4416a86e30da2045a00ac0152055049600a8124905700548474829802a3aaa081c0150205209600a8e3a904700548484819802a3f8240bc0151d75204600a9068901b00547fe4807802a2042402c01510590b0600a82c08fff00547364517802a145a052c015014908ce00a82328ff3005475c47eb802a3aca3f3c0151d691e8600a87a0873f00541cf47df802a20aa3b5c0150ed51f6600a8e988faf005471847d1802a3932018c0150061022e00a808a8f9b09143ca47c9848a09045e847c597c2090c6b447c18bf6443c00847bf8cda432a2d2c5a90b4a07e23dcc01507ee3a3a3dbcb2b0362067c65a47b58c5a44fa33ac04b0ce90ae601b82b88a271624289460987f21822380c3550e01045e09d81168f5f03ec80947ad87aa42e2001c247000510ee163843a8653079419447ab83ca2cca3d1c1e51f9d0bce0f282f285df0794177462583ca18923c9c1e5200d17962f285e70bd2178c23481588f030dbc86f475d804e42a2381c62712251c0630a87008cf3184433c46fb934600421e0c20307811a2e00a83fb044220aa08bc0f9022d00f62068da70d7e02bc000800d0079145628a8ebe8cf7079417a467581be20a22b3c5670cfd18de31b8d31036e306231bc1a3034230fa1a9c01506a5184e30c86848c0f18dc85145d9901a132c41045d789920ea4706450580a2013c282459f8bc617a4248455980a6013c21b8d0c8a0b0dfc1c2830e89130c0c30042f183ca0bc2236c1e508da39ca222c2bb08891156122871a8677005419d4451802a425a222c63b0bad105e1c983d5075d0b9610d82e5200e1564173859f082d109e1ee803901be052435844078066033c354440581ae037c5f4433386663d5a1d2c42f0c5a2aa21a1c63b09150cf61878f2b06250bb630286110f250b5e1fb86fa8513091c7ba427384ce09946c6426d9856308c1318c3a838b27ec0e786150b120b3411f8819056e08a41aa81c51e6212243ae8ea10eae1d840a2820b08521bdc1a38f43049a03ec7b686b70da20f4c360909b074a0ee46b18fdf1bd107160e289fb0b1208fc504833f103211141aa8229056e073c30a85890f321e5c3c88a630dea1c0c2148e2d04923d0c16b82db068e0f8410581450f5d0716291835513f6073c166823f038a2fb450085910b3e1a7c2e782b103c635a20e2c5230d3a18642ba407d83ca0bb203dc4550bb2114203bc59504aa096c0e281de8083005407a80a51cda196a01fc015009e0cf201ec039081a0f743c1401584e6005201dc5610ade097200cce0b04d6365200ac7eb002a1ffc20d803b0f5609b403b807d002a109c3e4803d007e01042028019100a1f2400a807700fa109c03d87770d560d0a03dc2890f7200543ff859d003220142c585b480770a243dc80150ffe167400c88050b161f24308866700ee01f4213803b008201ec11f822706b60a3415a8bd91b6a2ce420884071cfd10166b78c9105aa379a1a1c58b0c2219dc33a8411007a00ec01f8bbd05aa2f42136c28b20f109a62bf90d880f318a47f5401b9f8a073c2148780802b005403c80190d42006c2b3803b007e1dc400c90d31e66210c3da87e70c2209a200ac01521a620f200ac07921a600ec01f87710032210c3da835b06860d9441781cf1ac200ec01f87710f6a073c14487c1044e0064421835b0cce01dc00a80c50ff2306c1368404868700ec01f87710f6a182c3f38269856e0a243e082270032210c1ad858d0cce00ec01f8041105e073c6b18bcd0ff21014208867b06861e64134886080f3434c3ef4019807a00fc03c8e9f00ee01e47f7828900f6181c30c867f0b2a0ad400c87b70f461f5c40340798c0e141403c81e5218e3cb42f9915080f300643038079008201f43e887d90d1612e43e6849b0c263842345c6070ea500663038505051201dc00a8019007e010403d807d102e1a2c6b48deb21a60db42ac8e911bca37fc0fc85011b1603143df826b186d1a2e3d688170c0e141414480770076005400c803f00f601f416a8bd30c6a434c1b685591d221a2c6b68d7903f215842b78d512086031410182b5183e3564133808f0f8a17823d6c8170c0e141401e803b007e010403d807d192631d45df8c89048e18d4869836d0ab21a2c64e85610ade140482187ac902f141431486070c32454433f48078c0e00ec01f88888c0f1a54282c82f102e1a7441e86070d3e20dc29a857d05121f042ce807b00fa156401e82730fbe208c3da907905160e0c2d987790e421414031c063100d208e1448077007e01ec11f828d039e0ad46ab48178ff223243ef8823107a20bc01f8041104a20dc44287b5039e35c43a98816904b01dc03d807d0b5614d42ac842d10492326411883d105e01dc03d807d2232156421688370ff214d441248239c6e208a40bc7f90752205a3ebc7d7051a1e8a444cd5911122f6a44cc2d118e522261238dac8f8b00ec01f8ec28edf0b3c1688c748c270ea43e24063859e018a2afc6190d3a3cd2204c4cd08363862202c35b0b1613cc0e784091c5a101478a87990dea22243ad4405880a1044309855e88130d6c2c587570ec21c843b786f70f2e09342048f149113) (ReplayFast.packedGroup 6 0xdb41c4408386fa303c72f80290106128431983cd0841020e07685970f3e020c2ae84b68f3f19b42d48efd0bde026a363c63514b110660d08bf4821f10643cf40b78d8e31a2042c3a3002211941f9845908be119c34c866d016e02ec0c4836d010a12dc31990ed021e3d1c0b7408587e602dc2d5869906da02140b08389053a3ec40038ee703f20c3a143c6331cbe0a1a1cbc14314cd0a1e5eb8494816f119422c8699157e01bc05b82870c660e8c00887bf092a0e5c4114abf88be119c3f54ab985a626f21d8ccb10366305205ac3e10a020ec405a47839b4e2ae400646b5841a081410589531abd003601c86b50d7e1044835800d0f052ae635f8fae93af254c4eb4a6d89fe18024a9c2f512a5275e103820f1aad26ee120888088ef32dc6b984771add1b1e63085af18d9106620c89bb0b5e29b2203c4070d8e3d2a3cfcd3910ba32c201ec03d155e34741048cfa807b107c20c8d3913761e7c43b89d710ba00f46574ab38dc20752557c207041e3402554c0510426022a3b6c76d05a20b4c67e4aa1840e083c65c819918392a760228b5686df0dbc82243b187621afa3dbc7b7187e34c40cc8cd087631ca41d84a9b90ba2a2c0228bf695332174545804517fd2a4606d80cf18992a2e01a902493ab083c4ea4a8799c236ac1a08db09503036c06f8bca949f16ac5274a77804e00ac0b74a5581be295243bc145028604ec654453f8332067c43b8cc28a730f741d745318a7e14e42988a1e8e3b2fa42788c4c811f1c74056808f18850afe02682be8f3f31a469c8c6318aa2ee46368c67027e29da36ec6dd0f3e067c0cd8bf494f3069465f4a77841e00f210fc219043e0baa05fd071017d29ce53980d701be2f62539cbc501b6343a538ca7114e6036c06a8bb094e72f240678c1494e3035c06f80d1176529be66c8c19034a32d2536cd0f1a2a329c1f2885c94d71394534c19d17fd299e0a4813d18ad18de17e863694cb137c2728dbc94c719b409b8a290c6a39a252ccefd208929560688c4c93f727ec6374a4f8f9214d488a4a4b949636ec6e14a4b89da13a46de49f387e227ca522cc0d0366329a51bc57f0c0a28da4f9c0ef13e5290e20d88749483082c5204a3f883621f2425ccf3147e3522424c84f109a212c7f98e5b109129060a28fb5064928fe0c88cd4945319b409b86871f7d2896669819b1c092806645819b18b10f2e44085350a4a228205ac24301690ad612182b4873b3bac1e5839d08f127ee62d819917e527ce8388cdc8fa7012c3e949d797822f1c23bc3e110b910b60df842d220611da4eac3e72081000643780010159109e332842693a33e7c73e847787ee11da1b7c38907220dbc35149bd828a3edc08e49bb98da217465949ad87da120c0aa84b693470cb404549898cde19b44e7490587ba0e4c482497d81a60794244497583ca0b84300495784a2303a4a9c95312ae08340ff8d8492af254c6bd82031b35254e100820f04163602444cd8703fe3672442c08f120921de0228bc31996333c666808f041e42744378426902f055408147e58586205a3e4c9e10f8b106c4bb479f9946335c0cc8c068dbb1b740d58195034e2fda36ec6dd032606445fe448988fe12223bcc1970ebf1d7c0d6879e8ebf300c0d98c9e8e7f051435b472187ba00f2362c8891d861f1234ec15d01e6114233ec6951c89046e0a282d3023518a601a90268c3b1c9c3624399838609dc1fa87190732093a2bac6330d2216a476a45679f7e3fb22afc15f0961157604290fe8aa7305468282651a1d11f62b1867c882b38146b585011c01104e2768cf2857f039c04541c5809e0144187407980a2085c045401b9c6e1a7400d86190cfe158403c8a168037157c15f847d0aa6186434e867f0af63fbc0e787530036159c209401b839e3f1400d87170c52298c79f81c48827186433f857b0d02131c4ad895307523cfc20d875f0e421cfc3bc8413082a15744ab862d1c723a246f5455f8abe1a7430c867f0ac23b1444b42bf857e240a23ec2bf0aa621dc47e401b856e0d5400d407986da01e2220c7c911090cde2ce859b11950afe34e87531e4a1a7430c85750d3a157c30c868106720afc177817f066e00bc1c882190e321e8c71b867f0ac615847f7866b1e5e191c1fd844108fa3c5a15fc5f3057e18743f2494d848e0ad628088808107020c04482b4926718b48a2492f929a223620d893c910b35941218bdc905f245444681c512a9181e27284e31c2d154e34e87530c320d8433f85611fde20bc797862f066215d41c68edf110a08842a981bd0c0e12c2496c039006e00cc5e748779fde21dc34e8619125a0adc1aa8fc5085225d42c1897b0c523b5c4b8492d869624f243bc55f0d3a186434084d510ed1d160448085096101ee1d4875f0e8a01ea2a2c50107c2151245bc363116d248e1ff84010061244e15f81dc88e3180423883a30021114e2b08452866f077419b8eda90ff229c20d887e8b6f160420d85b6910b1a74442838a86970d2c3acd0e1139d159e34e86190ace3cca25aca390eb212d2479c581083644a2376c85b06b223ca23ad11108e90a5684984c3020a04aa005c26301ae07fc2f0829500161bb2488c0fb1c7d1d6e07c9012880716043a884030eb5241e26a8ef6920b42742068fa491db0aec03e48e3806a050c06e86a8850b083414248c987d6))))) (q (q (q (ReplayFast.packedGroup 6 0x121477e80c90d2215bc2b685690106397c027815f0942022c2d5842b0d920e1c2a7803c814f14fc29e4083885e013c234846702e205f41d080a7104900f61d884850d2215bc2b081fb135a057c7948443007a17ac71480830622084469f81bb086a0b2c64b8dd920de37d2041c99b0b56444c4978ff321b2106c4bc403da1da1a442b481fb085e397c3368f291f7e11e47fb83a31e72089401e808303960cdc06181ef10aa246c4a48357051e237a0f7c99b07960bdc49381ef0b710f2e1e58357051e239a1e5c5ab1296258430a84b4851f0d8c1ab83cb1c09030e67481ad1869020e22185ab125e3fcc2108a4f051e0d8c6f1906f150d00f6041856f0ac23ca4221816302e6096c01e843508ae030c29088b10a7f0a3442d45218a4214f41ad8355117514f619b8849223e213a290c28d10ce0d5c44a40c38106377c5ee8df51b1237346f68c85186a00cc067853d0a5a098c0a280c288af115c244893710be0d6447b448988ee0d6c14688e688ef22a41ab887088af2f746fa8dcd1bda321461a8033019e0f6c756443598f636946cc83c185a226f201ec4350b5616b4889892f1fe600f43e4852d1b3e0d541ab88a287633e6c7f680890c6a154401581090b4a0c4204cc45708be060430083a1014e208a005c09900163ca433682f90c6a0bf42a8856f0ada15a406983b10312118422b8f7887630be408387d5085e1efc230878f1e66436a147ca4f1fe6374c6cd8267185d07be266898e81330db40058f2901321a6414784850942055402785b303c207bc0f1428f82aa12dc04481df005604da04cc36d0d3216ac72f854f051e1a640058155009e16ac04c846908b6118c4d684770942121421185b3091214fc348866d0ad2180418285ab0846148452c83b11a0a33fc6958d3d182a070413583c08a4316ac2118521076215d40c545219a6a35145e48521082225c2244c6c90d2216a42b48f29149e3fcc4cd85ab1e8e24bc2d68363007a065c6974477801602640909058813316ac2118098869f1db462f8c63059e319204cc099001611840aa834f0bde18cc531434f8132135c4cd8699098e3ca43488599069e444c1c4828b0b6a1ddc355890d220a3bcc3028926869f0264230800b0d2215a422b86990ade135c77e8e5f02aa013c7948a63094216cc244834f0376018e0318a4f08ed12264cd816307120a2c0dd8a4f1e8e00f20ddc489037632141698d648a7f38140d18d468133002c0aa804f0a7e128404c85b38f420e2229fd05f031112260dd82d1059e31c2031c06307960d5c1ad886680c7018c44c8d5e88ef018c6b3428f80160a3c1d1801108ca116422f846702aa19b4531848521da3efc7a390da886b15fc2c19122879745748398a2085ef24dc42a892885970b2c14688810a6a217a165c8b30a6a22d2147c3a3002211940aa866d0d0e1224514422b8c2218820ddcd5d18fe0b546e64083809601240228c2080173ca4041800b0376086c1b683830aa215842b7825b03c506ee1b68f290016043e17a830e816f077c7c08a6c807b444c446803d06aa0d5c51f403da22622347f982b70b3a08ac2d990d5068d002e0418699007a11dc08783830376118c0c2845708c2118c2d58e5f1ef619b4221863506e615442b484230c020bdc05b82cb09ca002c1478a011daa10d205bccf9016d06ee0dd818e876306841d841bb88b611a412a85ab1cbe3dec33684430c6a0dcc2a885690c02108c17b81bb09ca002c5328441079514de29a88a0801738146df8be71b26110400541bb8b56108c0dd85371a1e35146a38bc919fe34d405ac411016914de5278ff31a5e34541318d08821f0de401e40b7837634e408780b6883f1ad44eb439788221e0a165c0dd14e506ee53980e101b22f2201ec0830d32110c2d5836d1cbe153c29b82cb08c6117c1c482d7007a06ec1c485ab1cbe153c29f8a251d92037c1cb8a2f18822ed455087208377397c1c4844303760a3c2d5854f149e28047648434807b110c01e8d2b036a32c2165c5ab06da0b2c57e838885970db41c4869906da14dc04182cb031e119c2d58e5f0a9e14fc2728ec90763137c62442cb831e119c2d58e5f0a9e1b7420f86af00760aac14e86911dc217cc1d88ef505951abe0c78467149e348c69a8bc9129a33fa20fcd39125a351c6938d011966347420f82cf008e27f229bc0830a6e118c0c245378106062a298c8510f0a2202297c01104aa29345988b41129a2bfa23bc46708be063a21ac143149e14c454c885d08ee0b54663428f8a6e14f42978a1e813320441c440858bce1f02041c085010605dc0bd80990dbe3bf41b7828f06f2397c348856f0ada38a421a84bd02de0cb4357428f810a020c0bb817b051e1b7c379c31306df17ac37942cb8b56153c4468ff3149e0d8c69781a118790a3e2d5887d0b561b2434c837d06de0a3c1d881a114d10a3e041817b010a05dc2d586c90d320df41b786df1dfa110c7f9828f034229aa147ca2f1e0a0b2c5fc8a4510ee0b44147841d153510d621a843121b5020e04183790f3d21f6077905c90a7137c5cc45ad8b5a22347f9828d083621f486c88528f3f3d842ae46dd8b56153c55785311a390f3631a833c8107020c1e6411182221f5a041c37d01060a74822855d8dba1d7a210c5ab0a9e293c4468c8718ba0d0464640838b561a643648083079b) (q (ReplayFast.packedGroup 6 0x11c55847159cc223b418786390e29249e4318b431101246e2b485631236173a325c07500e6192a491c92315c604fc5564923827a052455a491b8ce6174a46ccf8d1f3a3e5a45dc4630925222645d888891630c3c78181f88827104c67a44e789ce043a3e9c20b040a356a18ac63b0629042609b802b02123f8a3e8c2030fa501b603687d10cc1224e1e688b5179520fe449828d11b1098e1318db31b0609ac616462d91622faa248c62d107e1242489cef90c0d12de4898149096d244e68d814518d50cf631d833c8b131624692490d921a350c1ef8d34921b0f8c1ee8d368c930fdc32448f79bc2372c31f8de2894f12a4253808a8b13138c2708d22849b444c48441cf839e162412648ef92de106c4df485d87f621722c1c6052209092e2c1828d044e092a39ac7350a85239e29a8f3080af10041ff8057006111c62f7847091bf14b451b4407808a101a46dc5650ada173242ec5e90be2196a268c4d110b9180e4338cd7036a327a0e2c1c50c05235601a8efb0f5d22ee100820b1b0521de43b8dda916b0f340678c188a07179c2fd8503002122ce01a8033177511c62f385fd0bf611c2451cc951bae0b446f946078c0e228a209c41319b122c65e584ed17d1204e116881290ef2fa46e08c991bee09bc67945e184161782303c60710ed228e3038d4a8cbf179c2f7865e8f9b082c3e648a181b2082c35e489987e23bc243ec09101262eda35ec2450d7a1152322c0fb0c8909be3d78f3d08a9025e04b904503e600c211ec2bb05dd07260e4826f04791916168864490f30a9c6d1487789c23522433c1a9035e32b242fc95704a2009c72e409b8b7a026a278c0c10dae196454184f114b921561c485c10719213e1c4838f06621a8a1dcc3b9076e022482645f9841e3e522f6c5ed0bf20c4a273c84f10aa13ac2738c1704ca341a04dc5c3055a026a3b8c2d108962902391c2ad0b261dc412d8723045e077a42ecf0b2125213e5258d13109e343a42ac553149613a46c88265188d213e2738d1090931aac4f2483583ee0c3a3f1c1e51fb11c16382912b14111f560a689d48f930d641ad88ee8f83163443c45c58b8a277a197c32f13451efe1eb90528f533dc47e5432b85760cac792862f21ed1e7e3cf8f368ef31de43d445458c363bb2104c2090a891ea66a684e31c391e7e7808d4b09ce352204dc0ef01351de626d84df1a951dde00884110816296a3b6c9f10992263a39fc58d0e7d1d7e1fd83f70ba11cfe11482828e4300441f083d517251bce1b186788dbb135441546c9931a0ea450946b592ca0d8c47246af8f522bda138c0a104e109ee13d87888d57106c4bd46878942129483844dd9f0a137426f8d4884cf06b460942638fc6098c1338c2483631a1c0d881a7035630020d8cc0b03623292343cc3f19a20694677462187260f541df45b18e620efa20cc5b10ebe067420c445f88be42fa2d2c5a5159206bc575447d88fa18662f98baa886b110421a46158b5642b2301c823062517ce415897e8b73036c39045b397e22fe22d8c1630ef101561108054830f0cb40c341d383fa074a12ec21104b90056026801480830fdc020428581c20a122d6cdb3035e338a2d2c19703462b3a2bac97f175514f629e88d488fb179c23e453f8c5a14fc32d839b0ae916662f190ba8aeb427c24a453f8c5a17a47138494844b254c112453d8996236a244c0db106900f601e84888a430d6c1aa8940896f050c64044b59246424a257c0f320b9107e20f8cd9035232d220fc197083d12264cf899888af05dc1364441834206746004287850e452a21accb503663062216cc2d036e36ca210c2070402354220fc19d194910563018d28879b034406b8bb687630ec46e443cb93f216c21d8cd830a1636e217bc33106da0bda1d0c6191e690cde13c8788832b065466c8cb5034e34c217bc68f079906560ca8cef033632920cac1951dc90afe03a8071096d09b6537826d18160664652426d83260644600410f821e09b415f8dae850f002c14342eb85de0b2e48982ea857f09ac6bf41118bfa17ec08842878d32124a139c07500e212c212ec1c30b49089620f86b51aa608246cd41f19a662b8c39f8a8c83df088415f410f84e609b205ac149095d029e2b1857304b902662b1857304b5020e83684111f65018e2b090e8807b14d429689948017002c1c2800b02be16ac01e8225085e128c04184d709a6118c230818102ea10b41c3837f037e32f404c86ad1cbe12842518f2905ee110c165806322250266794810e8107002c1bf800b044a128401e815f010606fc19b4083844a002c143817102fa119c01e815f1e5216ac72f80b5070e1b240df905d0d5a0bdc72f90ed0c66128425184430106026477e80c903de110429e8881082a099c05384890a6a312a041d113149e020c0e285ad03e2022a05ac78101690cde03c830e85ef3fd418742cb83760c3c028808b03f610d4220885a850f002c01e822506fe18cc21782870de5089634c8224851f2e6c584894d14b50896005837f007a3e6c774808906e60f32087c10f04a907be66f8a79185102d61e6830f0426084412a409997ba37d46b28de71be6369406c80b48107355c6d582cf1b3500f6027800b0cda1a641bf81bf135a0ec42428efd0d2203242b7856d0ad200f42308175013100f6336800b0d3226b41bf83b1037e) (ReplayFast.packedGroup 6 0x3cc22883851d5d082600a85ef0bce12a4104868b0ab212a400a82090ae220ac2b186130caa1dac2558574841315c44158563095200542b985fd09fe1824104865106fe1a6425685df02fa096c0ee87190665177e2f785fb0bfa17d42f382ef016e0bd419944ad8ac6184c02284ad12fd08262b18613002a15cc10482570bbe05f45d587770d8a295a304c571105612a432b8655002a182480f817d124d182632a85630c26177e04285748ae3005425485ef0bce093434584f10ab30e1c32d44f187020052126c24d096f1a6405c424d802a060425b85690ac6174c0bf84ff030215cc12d85fd05de07847608175049a21da25bc5730ac6096c32a8657101616ba254c0150bde179c198865d0952049441583870022158c30985f508e2179c2f7865d002a18f42b9837f12fe2dec5d08b6b17322d4459f8771154605f40b88a5d04b62b5c1228341881a0d0443244a9802a17ec2f380110746454c0ba801b0ae217ec26284d8884f15cc2b182590a9a2202178cb3f164a0994541401586623c4c00a40b580222c142808b6e802b18242138651066200540088039074617f42b184ff016a056c1788613095201f478782190a321ee411f8acd025220ac0c5897f0dae2bd45d48b51150613c45388149041e2a72254c0b505e2182441584270d3212a40809061095b128c50644a989520bc40c544a9802a109c1be82f1016a18240ad882b0ac6184c19885fd01da05dc25484ab15523d5a254ce730ab10bc630480b5066200542fe817903060bc403e87a304321f9c07384a71ee21e2a178c0b50c12118c739801506621e2a05ac609084e005416b8331002a2c0476085fd0c12109c3288011074617bc2b9856309f613fc56680b50c26021441581891022063c4bf85df047e40d458684b7164a018415c40b580361824213865100220e8c5668331002a2c04760863d09f613f4178904b22b602d2178c5ef0bf617f427f84fd0bce267a05ac9710d4217f41788011007209343c38b4d1612030410380b4884f005427f83310bfa109c03e8f0f0ae628b48718518884f00542f785e70662196c3de84270c12007c254906108c626545d544a9802a3d7419884271d821f2a213c0150bde179c198865b0c120fec51684a9084e12b40ad87d8895b158c2f3867f010a1862254c5fd05de01f40ad8832884f00547ae85ef0bce0cc432d87bd0ac619fc30484fb09fe13f43db84ad0952056c26c915b0a2e109a3dbc0150bde179c198865b0c120fec3ec8a2c814f029c2d746cd807e0dd43db45af80222dcc5d78a61129a2c42287cb73154e0b5458842098bde15a42b184fb0bce174c49b865a802b00544b08836808b15cc2b1825700220e8c5b58b3f17522c3441c89ba802b143c00a808502520054287808509fe01140f085470132048405d87d6808b182441b86510caa13ec27e850f0946456c2b180150c2618f42b98257041201142978777056a16bc4ea8a568b5f00542b885fb0979011630484ad094602140bb8f5502420112104c7ef002200e457a8ba916a227fc5c88b0d0292012c104450f906e25842b180150c26182441b86550ca218f40088039074617f427f87ef159a143c2d782cd00fa1b3482a81dd162a01cc3f5882b031625fc36b8af516a2407405a47eb802200e47aa882b203a25fc57a80b516a11b363f7823f013205dc1b3897f15ea2cfc5a889ff0d9a0a6c0a48f1c8b5f143c3048563002a184c73990611d1a20ac080855992fe254a287c5630c1220dc32880150c2619542fe84ff05de143c0f081df0a8e084411f809900220e8c2fe82ef044a2b343f78039031220ac2ef897f124624a459f89ff0f29143e2b180150c2615cc27f84fd04ae1fac0c4806f0a2e25fc4a04273802200e4060898f226a1e545494015906e258400d86090bde17ec2fe85e7002a118c8b840158c1220dc328801107462b343f78655007217f427d84ff09fa0bbc11282730886412c8ad801503c2077c2a38211047e026406380bb006203dc0f89135131e2a4c5529031153d011609b83ca802b00441d18609106e194432a85fd05de089456685630ad217443f7863d0ae63b0412b80451eaa0614497852f002a263c55e8a8b0a1e2a942d78a9e808b01143c3824d131e2a2c54f42738c121364139898d09b215644d6498d8bde17ec2fe85e702f6156a139c4d90bde17ec2fe84ff09fa179c139899a906f20dc30485ef0bce196c4c683f70ac615a42e785731f3e268a4eac241048a29224d6c4ff09fa136428b81849347096c4058926933f13644cdc5170ab5263641b85ef0bce196c8018aed0ad2158c2e9898d13a520de41b8608933300441ea83dd1719265657c84eb17391e1e2fe82f10f0d263e0a181491529109e4b8801115f22e745888aa715b62d5410384271f4d249e2b9856304b200441d18926931b00445d68b108c130cc4304901892e301145bb80c68f0f2bc43c3824c90a32b7442882d911012586350842292a72bd456b8191158124be053892f00210ad60088a53160a0ad45b7494b89c62d9a4a4c0c115c20364523477d8efa2832405c4ff1eb11fbe0608af101c22b821d4c0110fde202c1d4881a808b012c0228a7c8a1f004401c86b30e220c94596850f0f2925065cc84e515e924de10e9014925f2b745738a47129a2bda304c65f141e3e6430449298092))) (q (q (ReplayFast.packedGroup 6 0x400883d507ba2e443bd8b9881db000457a80c10132005477c8f1101da022c1fb894081db004400080c717520f8401c813902b605840aa8aa316a22b0407c820f1075031e00a82ae813313ec2fa800108e2031c07680ef00fa13240888099025f27b429389ee813317d4000847101da1b74077407d8002004427d807d022220ac04c4111802a1b743b640ef800217ca076c00115ea138c5d040c7818e17d40008471175220ac4bf800113ed031e2fa800108e2005480c828108f902e600f801d002a201c40a8527101d02de00a84fb0fee1fd429387f2814f005427d803d132e28e44ce40998d92149c4c5407d802a13ec4c140039756000600080030bf617bc03e801500ea380c7cd407d800229ec00180150c96014c028807300220e8c2fd85730ac613ec27f85e700fa06048a9838704b6077429782b513aa1ec44478f508007000c000407d800229ec00a864b00a6014427d88ad1039000e00a864b00a601442f785fb09f6380c15f881f10362074293902f1271000600a85ef0bf617f42b184fb0bce0004001818302f205fc2ad809906ba19fc26b851913b624bc05385370dca01f434a8e73091e2832053c35d0ac6179c33f869f002202d4272828e813317f42f385fb0bde00040bc855b000600542b480a70dca02642f785690d121df2053c00102fe02da04cc5cb0131000e000817f00060d7400080150ac6179c05384d7030605e4092867f018e1b9434f84ff01723e640ee40c7802a13fc1a084b703ba3c4480c40b980220e8c298852f129612b481740a78006005427d85e71d0a153a001c00102fe000c00080150bde17ec2b985fd0ac613fc2f3817904b6156c05b86e50172029c0f08f5b09b1029e2b9856304b6114429782b513aa029c44040b9816e0054140842a816f17f42f385fb0bde00040bc855b09b2118c80c40a7802240bc27188728007060c000c5630bce00040538003070e19fa001c0a70002000c05b8381070e031a05bc0a70002005400883a30bde17ec2fe85e70aaa454c0ba916e814f00042f785fb0ae617f42b185e70006096c09782090a5e0bcc15a89d5014e05d42ad83851d82216a053c5690ac6173c28740038302000605b80010bde15a40018eff0171000e00180c70006004401c8af9154e2ebc53080c102860f840538f5d0a320b3411f8f7f169e067459482ff1589031e58080a6816f00040bd80c70bce3a14000817b016e031c076824d0a063d54607802505621a1c82c83ca818f13fc78780030bfa0bcc00a80c71d8214a457b819715b1031e27f8f0f0706143a05bc001055a17f42f385fb0bde05ec2ad835d000213644e880150bde15a42b880999dfe1a8a001c0150aaa1ef480c4001802200e42b98563025e026412d89490412114429782b513aa220400183e10dde12ac28085ab14922a3c14d81430df20004806400393aa00445878aa514be3d241028003028618a41d38da0813304bc04c85ef0bf617f42fa85e70aea0bbc11280ef041202dc17a823f06ba02240bd80bb0ab613643eb81110886140c07b83cf0e42031c0f885ab04e62b9c5468ae312720b4412941f18e42140c221801500220e8c3518f9f00161fbc13981f081df04bc2f385750bfa02642f785690bf6158c0bd855b04821744077869f09b244c428142419d8215cc2b182570bfa0bbc00a801107462ba42948b4116de2c3c2ac82410f4915d604c84a98bde15a41bc8691017104be2f7801509f6153c09780b8849b17f42f385fb0bde05ec8b741d9802a076204cc5690bf6158c2f385710952173c2878209013203bc4e8905d049912a600a84fb0952153a2b8cb9d09ca2be229bc5630bce14da2accb6f15ee2d4c5878aa515b203044c7820711a9143e5d7801500220e8c2fe84fb10c60bcc28789248a6f0e0c33f44f181ea0fdc3ff44b78ac615a42e885fd0a5e02d403e89d51ce612ac35743418ac615a42e88011203e14bc05a89d506f212ac5be8b9b14be0d0456c44ad93aa12ae00a84fb110228e429b889e895319cc2e244518ae6158c12b801107462142104c5fd09fe08240f0442b802a13ec2a7891b0ad2158c2e285d286a30bf420c424d802a00441d1884121f2010600a84fb130a0102104c80b05dd02d600a8011074613ec42380b516de00f44cb4041802a13ec4fa4015808201d40378351041209342b18613049a00521d4c821099a1fc21a8c04106a201bc898845086a309342b19143002b010400a8351075205c41b3842b088612a43bb87f0895301040298999049a01340088b9115062e6452e8393110910ae126836700820134027842a87530934228804100ea00542f785fb010a380c2af4351849a0104026804f002a05f40b9808506ce25fc1d4424d88a2010412686551e2509360208f13002a06041268451174e0e042b1804100e615cc27f825b03ba16ba126c5630bce19fc22885730bfa00540ba8351049a01043f0818102fe00441d184f105de2c0437f8ec10f8e1f743d38359108d114600a85fb0bce00441d1915306660102215c5d907532b5c56081a515050cce53d83a884131a842154041802a08242f785e708a2057c199838700810cce25b8333002a11440af820901e617bc2b185e70cfe196c51a905c88a30ccc00a820901e617bc2f3865d1c9e197a199c015041203cc19983f706750cce00a815d0412) (ReplayFast.packedGroup 6 0x30b46e38dad02621afc386835d1b3a0bce0a282f286bb0ef417e842c85e70c6c168838b05e60c7a1a0c25500c6204a199c17106660dac0df8341019230b21a0c1ad19c50cce1c5817119c60bf40d78db280f30fe403c431d9ede04c217bc2f7033a330217bc1a1032e068c6168ce31b6606e4140c2fd05010bce183888885e30b446d642ed81fe3dc418082f90bca11fc077408f95221c74548808e85cf118c0c542e5867604cc24842d9809e09b2051c0a302dd0b5e6fb84e51a510a3e14786ed06b60d5c436428f92ba22541aa891e84931634147879d04910afe0f287e51e650af67b8808484bb09743d542b5855a40dc1c887db0e450abe2cd88de854310bc077429b864e1c52147c58d0ced0a061c686530721096e12d841e813317ac188406181320182139c7c910d20d5c42b427182b23ac415042678b02163c453425f885e42ba12dcee108690006000907e84b300044ba409b8002026a129c0010fc5093e0009084849b00044be42418002159a112c001073108260008444840b000412741f180020b920f3c0011ef1034e00080d283c300041f441df80021dca0ecc0011049065600087b481470004051415980023f52097c00108b904960009064824700040ac41218002191a08dc0011f110446000857881df000430040ed87260efa063c6050c1e281a060c0011dc6421205cc883042902d631380b4816f1e2400080e704e102d62cd850c81570bb488240a784da0cdc0ca406180c2180c0ce8ca28133068c3014097812e06bc0d181b71805025e04b826719ad025e0cb81a1180d0216193823c80fb013404b4061832e219a021c0a911690106019871a802b24cc29f40118d320bda006c2070235000e10389108003179c2b1801500020034001807500e2010425c8085002205c434280aa8023000400a800300ea01c402084b9010a192c0298721009e01840288043002200e41d184fb15822c945c88ba904060e4c2858827077e20e4398901f0d5204fc5a84041800617d400084710665000e00680411ffe000c03e800d0ad2158c12f85cc8007000404c89f70005026600684af0081000e000882b00fa000c00684ff12fe0214094817d0dfe04943bb8a5703c223f429080b480fb0034020815f0006000400a80110db602140be807d08221ddc0f38a6080fb00042b18015008200340af86db010a05f409285e70d0a04a437f882b018e08742aa800311fa295c29085c6808300044fb8003000220ac2fa847112fd000e0068001008201f45d480a70b56000c05b817102fa026456b40b78006010400080a7001a057c00a85690ac6021425c83870ebd029e000807d1752003400880b702fa297425780a7081a2e6205bc01500022ea4006815f010a12e41fb8b99014e1bec20d89d280fb00340af8001002a13ec2a7855507f61b6c2d58b3f05ce02145a8817102fa2dac56b88a114b90106000882b174217d4238800d00fa2ea405b817102fa2b5c00180410b5602661c3800114ba2dac59f86ef0131010600a80410df6126c50a40b7802a17d40008471105601f45d4801117422a8c2258003095240444f8407d80022e84006807d02e205f456b8a5d016e13845cc40b780022dac00a84fb0a9e16ac3de8e1f167e07ec04cc0d90d7901f62918001174217d423880150022158c27d8aa30896051c03e8a5d00060a044ed8b99167e10342dc8981108a081418b9139130d01f60008aa3002a13ec006817315ae2dac00189db167e0e143228b50801b000400a8011074613ec27f800d00e60144029864b00fa2bd449c8af7104e1da40ee835d106213343fa407d80fa003404c806f00ea02dc05c84250eed02e6000800d013201f405b84c901720214038806f00e601d405f817706ba02ae1b383a880fb01f40064099802a0034325804f009a2b0c0cc8a8480fb005432580530e42013c030805100860004008803915822c945c88ba9027a080c1c9850b008b16c4354400d808a000427f800d0a4601f40428129013202ac15e892e8157137c022409981324204022800d00fa000404281290886148c2b4856301561ddc05385cd0ba20e0c7ae892f0eee00441f080c109d6161452d8b4d02921e0a055c4ff09fa0004022800d00fa02140908031025220ac00885630bce196405580bb0d0a049439e80ed15e22b9c205852111f903b62758ad5032629fa03ec00109f603bc03e84c9022220ac097400d808a003426f8af6801b00340ec90fa801b026400080ed010a056c2218045002a00442b9856309f613fc27e812315ee2bc42aa81d907f6031c03c83dd08161fbc17381fb043a2b7c5718add009220ac0908031011a077c523878504b200347ba831d10f5077e00085630bce02ec34282d914ad048e00084eb10a503b60228099002a3be478880c715ee13ac8988b9a808b000404c80ed010a056c0f884ff09fa08240ef8123024204a40188045017607820efc00105ae2eaa091c00114ba0824008809901da02140ad81f117520f8457a80c100722cfc112901f16a2052409180810422417459285ab00921f345b54123800202142b184ff09fa077c0ee8123046508960008011074620e42134209800225020f8c00115ea030400a8011007213ec2aa854f03b20fec0638b3f0b560b9c03c81fb043a2d445928149009207c43ca8ed30a9a098482282f083e3)) (q (ReplayFast.packedGroup 6 0x286400d89e1120e13542f185e90bb60da42918a31226614740fa80be857f1a4c1d042b9864e43bc187863b1ee10a6e2a78e0a852b07844d7424986b208a41244239855a0e2c1c781810e45030611b81e50ce23ccc3568365052a0ca411c80c105350ad631a90ee814305540ec40098012028214fc00905c90a5600482be85130024278424d80121a72123c009094d08ce004832e83c7002425a41dd80121b0a0edc00906a5076600487b8838300243454157801220a2096c00903b1045e004882281db002440c40bf80122032059c0090a2d029600480a481170024119407580123a0a039c0090ff1014600487a0809f00241cf404d80121f7a018c0090fb1007e0048030803b0024045401980120cea008c4e3089d0026404801f003a200402680090c621ff4028804f00e601d4347801106da1eec2ab88030a5a006200fc01d0ff61684404401d9012141400e83710fc10076027804d0832007c00e833f02de3a6c3fd40ad89460e9400384d30a8902860f282c101dd023e7b08341053e3a1c76480a10776062c0ab829480e319ec077406f861609347b84053835e06a466240439a3e065c672404188fe4162011d0370e860fe487d81bf056900861708259025e0e6a004cc37001230640108173008630c40278377036100860048c1900a631140288c25009e3004010807305d22edc019806f02e205fc6058c5110fa03f40118c4307aa0e4c20880411d1a110c1d587250e521a9435f81c101663e1c60f4041976e002460c806f02fe31440118c43082205c4605887d008630c40288c25059a0b8c1448c1e804701bc0118075008204a41da4041809e30040048c1900de05c46058bb7008630c40298c4500a230941748e8d03b6119c62781410702020c122804080df2fcc037802300ea0eca037c04f180201446128bb700de002460c8043186201c4166808f048a0e040414071809e30040288c2500de01c2047c053188a310c1ea804f180204ec5db8043022e1b2c36886d50e621b043958739011e3ffc627844b11b2127c0768587082d01be123882c8013002403780718a8e307a037c04f180204f40298c4500a230940388073006e07f40378c43015a02fc5f9882d05aa08fc36889f30cea313205fc04f180205dc0f140ad80de310c0288c250012013c6008bb7048e20b45f98e8d08d6119c62884e9189d01be0288c2503fa00dc0278c01027a014c62282e907aa01bc5db83cd048e1dfc358882d082221bc5f98c51207e05e4605406f80de04b45f9406f80a230940278c0100e201bc0398075017d00260288c25009e3004038806f00e601d40568bf300120f3406e808303ba307c05fc82d047e02fa0eec01d12ad0026166804f180202b45f981170da21b043328035027a06e40218c3100a631140288c2500460ba43e88c530572307c16e82d90d623f6c0288c2503fe020c0218c3100a63114010807303ba3c3c11f8bb7011e00247238657189d0b660298c4500e2008c0398a8907aa0f646218c4f20ce3e0c08d42b9859a013c60080ad17e6045c36886e3006a04f40298c4500a23094038807305d207f455586751cd62edc62683d51aaa310a056c2cd009e300409e80431862014c6228051184a008c03a82e30252307c056812d176e091c15c83d5076a310a096c04f0372115a056c1b9079a05dc16c4043809e3004056812d00862fca096c04f180204b40be817703c630620edc3d507b2310c2338c4e815b0c6c0108073059a198c60f81db015a094461b82d117e605f41c840ad825a02b45f9412d976e013c600813f05ee30640b88c37181603f409686d910de11540d3808306f630fa17bc04f0881078e0c88c0a815b0b4461b404393622e8a004c1fb001207fc618808307f203d4366400987b20804004844308963f74621400985d2010c60c814300661ac44378e6b0da2365c35b8a8b183e0024166821d015a08fc0f142d585aa045a179c3e3029a1aca178c18b08da0612041c2f71a2e020c66082f10352338a178c2f71a2e020c66081b3077a30b2126c303049904c60ad8f7101fe39cc731847f04a504960679052810704c46e080f3066631f40a88125020e05cc1de817517b630b46e380cf05e20f4c1fb83f107d637146db913d1b72051c04142f19b5a2f6c027808b065e07ec6ce838b028a0bcc16883070e121c2c7dc89bd1b061ae47bf800f08921b140f58dc5043a3df41d84125826237041998c7d024a051c0a28dc51b3a0fdc1ae4125866631f467180fb0262370402781251b3a1a746e4835d07ee0bc21aec1311b8203cc027832e85e337141f38c7d07e20fac6db913d1b72046436586d10e621cac20b87490a4e03b2092cce3026237041ae86d30e2204941fb83f91b8a390c6e4412599c60d743658731026237040798151009e2d1404582f11b6e0d9c09284830f5a36e21b3c151009e04c46e080f30116338c1ae86d30e220ccc1b38c7c85e3054402781311b8203cc0458ce306ba1b4c388833318fa0bc41b3cdc50006390c6ac821d1b910bc60a8804f02623704079808b03f6338c1ae86d30e220ccc63e8b45024a0d9c25c863d05e20c921b3c485168a046c18185ac824b3e6c3a2861b02490d761998c7d0f5e36b2098c35d066631f40dc87631b3a36b40988ce30f5e1b4c38882f286bb16b4098c17317b60ccc63e83bd02ea) (ReplayFast.packedGroup 6 0x12c02c84f709ea00e4022404185fe2d1c1038b0300e228f41058b2f038609dc1838b590e32081402781af159500b602d802d00822c6417f8b47047a081c02fc2f5160501060168041147a08040fe820300be2d1c5818b6d0c7611fc24182f9032a0fec0f8405f8402080c5a390ab16d900b6034806709f213d402f8b1903d61ae4024804100b6417c5728a97006a055402c9059005a06247b28b5b013a2d8406f83dd0d5102761fb84b080d313e427a805f163207ac378872709ee01a2033c4f909ea017c58c81eb0de21c9c27b806700d3120c1e18b5e80cf13e427a805f163207ac37586650092010402d8a97006a13dc55d8acb01f61a9c0488a51030241645b480bd005a11348418b5a80bf010417f8305061a2d1c0338ae500be28f403485e9048101a602c8a3d09ea13cc249855f0c7a04841e9832316da1cd4387405f80ce2b9417f8b470082016c54b803500b213e427b84f509062d7c0258f6316b60f541df87330e6e1aec388805f089a2da40ba8181063e2b2c528811501221a9a033c30700d1010651e806715ca01042328459000201a60d18b588083019c572844300b62a5c27c84f509e62d6c02082ff163202cc04e404196b60104034806715ca110c02d8a9709f213d42798b4700e203dc58c809d83d61bac33286bb013a105c5658b5f0906417a07bc2f515722c0a038ca3d0402081c58c8b03060a0c34038404182160102059c1ff015f2cbc1c18b7080d3110c02d8a9700b213e427b84f509e60b3411e82ff1632047436586d10d721cac0f58069075d019e0aa8a3d00ce08240fa40678886016c54b8059147a13e4279806716da070459780af0e5e017c5ad846508b200bc0f38b030fa62d1c16981d511063952057c06716da110c02d8a97147a13cc36a86e7017a2b2c55d847f015e2d6c232802f03ce2c0c0068b46815f041c7be8b5f09ee13d402f83d50ea9019e057844300b62a5c0598b5b00be1c9439786d5017a1cc45658067157502f602c8f6c816728f427c84f508ca11640f38b47041e07ac58c8305061a03ba057c44300b62a5c02c8a3d09e61bac37886650dc21aec393805f16b6119422c81e7168e0034581802f16da019c55d80939eda2b2a033c4f709ea120c5af83db077d00be803802f1fb5017e0aa84f709e60ebc29c841707a60f845b08b5f16da03cc613848302ae3e6a02dc05f00b62d1c0aa8a3d03f60804107820716322db4581830d00ce0fec12c801d08b611fc720405f81fe28f427c84f509e6017c739844308ce2d6c0338b1903d61bac35d84171efa2d7a033c305061a034a02fca3d025204c202dca3d05d9016651e84f909ea019402c8ae50286052c0a4813d152e2d945a38ab705f20bfc18080d316323d9c27c84f300cd016602f806509f213d402c8b65028e05040a68a97156e2d1c0b880ff05f20bfc1808acb163207ac375886f00b5019e16682e30125016e51e817f02fa2da45288091015e41ac2078b5b16c204bc44c812280b3016c02c806509f213dc27a8067156e04ec54b80bd163207ac3758171016502f60338ab7027e2d1c09d8a9705f62d640b881a7159502ce56580fd0d4e02440be8a5081270754581406780b6016403284f909ee13d40598a7500ce03dc08380ff15962a5c04981450d4e2d1c37582ff03d62c62033c06700ca04e451e84f909ee13d47f68f7d1cc611fc5af8253077e1cdc37481eb017902ce0338065027228f427b84f501ca10cc7f68f7d1cc611fc5af8253077e1cdc37480b3017b2c6417f8305168e034c0a28a96816713e427a81ea811f33140d98c32811708ec4ad4009886e05ac00440778b02106c381403d8bc60c82011c03d0046165479683170166060c05e817f02f219ac4b782c100e6022c14e837d0f12025a011c023007a01dc7c78e250036023c4d78ea3143502f611781d68167021401e408b8052009405d808a811f00f403b8f8f142d01de311803d8b7e0b5401e823900460aec011803d04720b5471282bf1dee17ac2f49109011e09842d588490846043c03b837906fe0df44e280b305ea0c54739818911463b5426f855281673f5c0dd4077804600f411c82d50b2a389404782bf22123bdc2f185eb0b56043c1308423109217a44e282dd00ee0b841c1825504ae3e4405e9045045e130c11980b3078a1f0c2cf82ff09cd0b862f585e3062639cc0dd410f92563a8c47f4077807a08e404782d500460afc8848ef70bc617a42f585ab05ba108c42482f500ee0e0c188407785ea09841c4821b00ee41142a984df021d0b761c2838705b20bd418842d984aa3e440b984c285ab00f400d89e8811f00f411c80230b5638942ca808f0036286c51588e909aa245c4d4884908460ee42eb408f807a008c2d58849011d0a6e7518942811f008c01e8239057e165414d8a1711c20a7448b836b05ea023c13f429b8afa3a8c381829a857f135415dca171d46264a14dc8c10b4e268211cce25137100f68858e2509aa26bc15f8023047200f42c0841b0e063a8c26a86951dde284a01ec4d512de24fc31985ab0d2a19f41b688bf1d220d8c01e829a8473135415f89ca83eb0aec0f28f71049e0c04177402383ea446434f90f5047215bc011423984720dac15690e3208a06040bd835107210b0631d825283eb38940fa89af221a28120fac1f5221a27220faca27134a)))) (q (q (ReplayFast.packedGroup 6 0x124664804f833a34a2025c04f1a5101260248d292186068c0cb8de5050233aa024c04b1bf601242708df6809301a4675806702fe322407d804b1bf6051c0c08be101e6016c126838105fe08cc6ff80831b160f4c1f880d9041a012486086b680b7012c6fd806702a205fc6448147030222cc5f0806919d603cc6e8805b000635a4038880507a60fe41f88dff2182047a038cdd11bf6084410c821d1b16020c6ff90cd009203641f388f480cf012c0338dfa80d3012c6fd817500cf136c6fe404b80ce012c0b9914b030239944e7404b80d2322403384831bde012c23f8b7517c200cc0388dfd00f233ac03e8df707ee201419681fb1ba205140018d6904320874041838b1bfe036400083db1cde118431e864880fb01e46758be10122019c2418def00fa37ac3d6861d213901f60a8806708fe120c6f78be100e237f40348c8907ae012c5ba845f0c7a01f432781e680fb036c0198dd1008a3ab203cc07100eb05d46fe407197c201a4263818d00d2322403384831bde11fc242815116ea0ef461b81b71bca0bf4181830700020dec6e88d8b010622240a28265080e0f4c1ed83d51bfe37ac326811b097101a65ba806f02e237940d78cea80cf054409b8abb19d6009484481ad186d017e7b882c11ce5016e0fd820f003a0fe46ff40599bd6430448240459ba2081c0228d68809f035c068914d17c101360a08deb1bfe0f6c0198047009a36b402c84170e961c9439787310c42142428585331b16013c0354059808e37fc6f58141009a36b424b83db006601643988747093e433429d86a901ae0e046944059809a36b41ed80330c42142428585270a56362c3a0804f9f42033c61b404d87b600cc06c820d0d621aa43a086bb0e62105c2938620808b37445ba82010416083c6c58dad044a37fa01fc89b186d00e61de8c36805b12247b6402184320132006c00d156e00840d98a7480430084572802d077a2b2a016c00d156e069c5ac837f16e10086006819d156d00360068b190042054c17e8b5900722d6c01681fb040607fc5b68b2f00ea03c4073805b15c900b60228a97006a00e45ad8021001a2c64024802d16ca016427c84f503d61ae4374804f0436017c597803f16c20f8c7d586b314a203547b08a74807f0fc407a803e80bf0084027821b09f213d40068b1903d61ae40228a97006a00e45ad82fd16b201240168b6500b211bc5b083f1100a00fc57280e900b7067c53a404f89f213d40068b1903d61bac370803916b600840a9802d16ca13cc58181d3047e013c1f183e716c22db40528223165e27cc1218a50809f13e427a800d163207ac37586e109e62c0c0e98021008a1bc439d86e9152e00d401c8b5b02a6012402c86b3019a07745b68541052602ba022c03916b6008418082f9001a2c6451e84f909ea13cc07f812f1ce63d4c1668b0303fa3da201cc02105fa2d640a9800d163200b45b284f909ee13d427983df008a2a5c07f803903fa080c0ff8b0316da2cbc7a98443075e1cb439286e90e6207b41358a7503de0fbc1df8b5e808b00b45b283df00420bf45ac800d1632016427c84f508960114396872f0dd21b540f581ed03fe09841358b2f14ea039c77080928043003458c802d16ca13e427a8b47040207ac37586bb00422a5c0278b5b07be0112027cb47001a2c6410084f909ea07ac37586e100422a5c02d8b03047a00b45b286f10e76013c0178b6c80b713e427982d303a900860168b65168e13e427a800d163208040f586f10e76013c5b686eb10de28f40a7803916b60fd40108e7308d62da42748ae502e205f45658a510066016c110821d165e1d34581405b89f213d40068b19040207ac3748049005a2d9400e8805019a0bcc5b04041844201d2010c3f511da008410e862f061100e627c84f5001a2c640f586eb0d761ae4024802d16ca016427b84f300720f7c35483af088e2da40bf818315ca035c528400d947a0c141868041001a053c02d867b01de10bc127405b805a2d9417f8b470082110c27984f7060a0c3451e800d025e2d6c1ef83af0e5a1c7c0278b6d029e0c1c5ac8b03040e016c0d18ae480b701640bf817d16d229441cb85b9019a01e45b0400d80820bfc5a3802d16ca2a5c11e800d0e161d9c0278b6d22360854581404f89ea13cc31f820f07ce150a006ca9708862d1c27986650dc2003402f404185fe2d1c0168b6500b213d4279804116da18fc10783e70e25011627b84f308960eba020c2ff168e0c341828a3d09f213cc0208071061a0c1451e85e900b6019c0278b2f0082085c0348b6101c20112034c3f9100a2b9406e8045808a0e6c5ad405b809e2cbc020821705fe2d1c0168b6500b213dc27a848716be012c1ec83bf0e6e1cc43888e55059a39cc54b803511c611bc5728b6107f22012027c05b026a04cc0528b6100d2121c21c8b5f009e035406d8a7500fa2942034c05b00820bfc5a3830d060a28f427c84f3058201a4077405b80820bfc5a3830d060a28f427c84f300b601c6077825300d319ec7398b03152e0b4c05c81d480b70c341828a3d0bd2016c027806796be0fbc28a405b861a28f402d8b6101be0904572405b842e0fe44028ae501ae03445288a7504ea4112027c02d16ca0f64025804105fe2d1c02c8a3d09f213cc0228b5b044a23b45818e73006e2a5c35882d3156501160168b6507b2) (q (ReplayFast.packedGroup 6 0xd2c036807b1e9e01a44b289350046229c1aa8229056e281450c8a2702ca13541af87570ec210a437b8707068e073c4da82da80d31a34026834b0d3e008c87e8897124201a44af407b923a01343468079069601b44b289350046135c30582b7114e099c513816504520d5450c84d100f6058c089870080f7187c21884d108f2058c1d1834721e2141a026c68d00f201b488c807b144e3ca45028085064e23b4264849b009901ee794868d137201e400d841b0046160488c81e50d1a01b47518703057e288c342832711da18e4229404d8226072c026407980f21a344c9407992f60db47e94075856e239c114835521e501b600d806d0d2a27a2038c1e103e901b603684d52292159434085e9097901b600d89ca80d30d5400340678332307a02ecf6104fd01661c2800680970acc025805d00aa3dc4153801904b5012e15882a700ba015434d85c10b760df41c18f7108b611a402c90f5055a00644c4806700960c3c7d480a30831019e7b89075020203b41648129113a16ca02ec15b00620ac4153803d00ba0e0c1be84930a922624098833c80bb056c15881d900b2006426e405982b60ac41598103007a118c45d80590cd604c42cc8e8480b3056c018803d1176118c0bc83fb0562076400c84d90cde04c402c837d0ab9016621b817911b6131202ac4a5094200c2008c011135634b2029c6a3000d013e7b88f3b030900f60b4803c809b01ec79f40098cde0022024c36d056900ee01d838a8083091c036403d8d420ac41598331007a271402982470bd619840ab854b053e015419a403d86621a8401dc38d00330e1c8a5838100760dec01e818701e206f400e8019009201040b8817508e901061bd838700760104078804e80830e1c1bd838100760134187401980b200ec0c3837b0702012c01e83870032019c0ba868100820a7444e4041870e0dec1c080190076061c025805900ba019c0ba8041007a1a043824067861e03c40d882750191017602c81bd06f60e0401d8187061e17b401e838702e204ac082804d1f5101661bd803b07020c3c1c380851cc21eac0b88639009a210a027c0c90361012e1648237116100ee01d8381009500ee02c83810076012e3d18fed03c2273a01dc151053a00ec1c380190096013c1c0837b00ba131c03380691276133447f406980d237541ab82d1059e323c6b68a1d01fe39cc17a81e31cc60b14188406980e201a2033c96b099a250a02ec23f00ba01a4038895080bb37547048cef02fe06046478be30f5e0b4486e86d10d820172029c247228d00ee0a883870032012c027838106f605c40ba808500a60a74154805100760106704807500d100ee0a88ee3077a05cc033815102ea05cc7718abb0076070c53b907d0f1d00ee078817502e605c40fc83c700f2128417a84730076010428d407982ea02fc4bf406787a605d40b88019008a0c442ff847500ce1c1403acc9b05a23772038c36306ae23aa033c06700d322dc47c406785d2323c6ea8d8f17c630fc01a81450402049202cc3870032012c027889c80a70e1c00c804b009e05c4042889c809f0544078838106f60b24356823704620b0c55d8ee30622084c55490d70a9207e2025c38706f60e04027801b0ea6012c26a89ce8097008c0258e3d0d021a0c2c8857b0032011486b81f7105e014c02c805b06aa258c14d896480b7043c49a4059914a21fc38188a680a7242c4b483551155013e0a8838701fe05fc3a991170255012e10f804a809b09d40d8404ba2020baa024c5e90bee17fc2f8842f04820c4a022c5e3013100fe0db81af180900be0298ce7036a3282016c1b5036e2fea010c36d0aa1001e003804b0033001c0248cc9003230dc06781a500d22f8200cc3bd00f1001e0038c37009242ca003c0151bf6001c1e983e3113637da003c015000e37bc00c8df71d6e039400a80491992016c64490891e8a3d84014808d17c20164010802d03f601140ae801c805b03e409d80470901008613080491992016c64480f9027600d402383f51bfe0a146d68381008a20ea00cc0151bf60124664805b1ec2226c5f083f107f243040264007802a012466480071a52019c75b40079ec20ef45f08ceb119237dc00380150092332402d8c89027637ac860840d0059005600a803f1bee0124664805b191203e409d8021005e00643ba8173186e2f8418e8074803300bc0108049003100be0248cc919d600bc0c88d28807341140c2402f99d600840248cc9034a3d1461b4021802a00fc6fb80491992016c64480f90276011c017803919d606940d38c371bca0dec1bb827d0106374444480e10d6e04644de83d300421b4201cc02f02e62f840ba8dfd0092332402d8c8901f204ec00a803f1bee0c7401c402f802a00fc6fb8049082a0124664805b191234a406f826101f204ec02381190da2066c37e8de504f209f40418d8b03fe44d420e8298802b01246648015009d006676a8414802b057c221805b191200bc6fe844d1bd60fcc2af84b907e6012485a80e500320052017c049199205d40384021859a0124664805b191204ec01a80471ba238bc010808301c2082c73580eb07ca37ac0178dfe807f0fdc03e8ceb009200fc664407d9ffe36a4861407980923324038c1a919d5016e02d8071009206a4664407182e233aa01fc1a5007d01a60b98cea80cf36a40c88cea80b7) (ReplayFast.packedGroup 6 0x8fc003814f003a0f4c0028b131ee20c0c037806d1aea11b42748d76800b052401b82cf063e1c2c37081d11e9a001482980d101ae30943d98bd4802708fc021837d000e0dd400c8afb1a060b3c10380130f560c0c183830b1a1600940698f4d1a961b840a68b168027010c1be8019196a04fc6818207000e0b3c01b8003088608fc18f89bd0e1631bc3708f4d1a16004c0534003847e010c1be80070032000c3298047010e32d4681813f006e0b3c103831f0e1619943708f4d1a16004c3ad89fa8027194c1be801918320ba400980cf02ee2f2a009c2ad00860df41ba801920a60f4c028815b1a96014c1ec80131a81021e00182ad06fa006404e81010f5604ac8308179010e3e8c3cf409d808e000c329823f0086003e1be80070032052403382cf040e0c7c38586e103a2003c7dc89fa80cf019c65d404786fa000c32982e9047e010c003837500321eac1838e73084200940a48029183e31d4068803505a226f482983d3093201440aa8d7480530b3c18f870b0cca1b8404e40259a06342c637834f01723d32001c7ab055a0aac14e823f00860df40038019000609b482280c5005200941db892d007204ac830808702723e8c0468cb51a062f2c69d8d4b1a92243402382070b72126c5408e6e811b101404682cf040e0c7c385862d052e104a001ce73060e000c0a4876f08420c7c38586650dc2027463a87af19b502760e88f4d001e404c63b400398de33640018d02811b32ec0c88cda80870dd41be80191a3e010c0d08653186101ce0638c1880bb16ac07040539a3e352c3ea8d4e803f0274435835710b100567ff8377070a007c02e8331064e005424980731f360fcc07880e7141a10c426980530dbe0dbc25f82f508f501ce8708a0c80bb0ddc1c29076803f007c0df8232803f0cc425083ed064e18ec00f80db070a00641bb8f4500ba071c039808d06323fd4421851b0ada03f40318181098102362ea849705fe098c28f88c3016e233c46688cb0996280a039d077139d017600c838500ba095473c8f9102e606043c684c1139d01761c2801f1e8a128400c837700e605cc0c0805d0362098c23f808d097e03aa039c385002a007c25083f3064e036c00c83770d8a42dc7a280e700320d34870817501ca02c200fc0db070a00642ea83771c960c9c1988237003606fc119801f01cd017617f8f610361007e00c834102fa05cc05d805d087607cc039801f0f8615942b68f2281b7088c0df80ee81ab0d6439f40cd8d32452a024c0cd0091032e4c8817521d901c6337832900e1031e62784ed189903060608c09035e30ea060c1b7035a33b2006c83f001a037442690e110e209a448581e1138101d61ad835501a9003603a80db044e167414680cb0cce0304485835b04561e6437a824b001a100c4d440c18196030479487ab12d2031c0e5824881b723a403ac075119d033612e802080eb18d41b68075019a0c9c87788ed1cbe210a066c90b06aa0d6c066407586da397c03a8371129d03361b880d480eb1674146866901fe242c08180cd09ea0d8c7e2871700ea036a081c59d051a07343cc8751224a25da07fc63506da43bc42187aa81fb05cc03140fb9a4206d465540f98a4a23cc73d860c80d3077c034807881ef0dfc00340a99e5226bc19388ed039602a450b856b132503d63198efd1e8903c607880f51e3603d47b8817102fe03c407b85ff03d103de25f8a0c81eb05c40bf849308b603d483a8a0c81eb0a1c8a5869b097e282a078c36d01e103ce12280910bc103c60b8817f06ee0dfc506911d097e124c42e855e81df0fec0b0801c80a7006416c401b8036014a076c01b0e0903ae00d853c81d3006c23b40e780362272072c01b1115038600d86a281bf006c4e140dd803622a206dc01b134d036600d89e681ab006c4b340cd803628ca065c01b147502f600d89dc816f006c46840b58036278a059c01b13d502be00d89cc8153006c50e40a3803625e204ec01b1121026e00d89b6812f006c31240959be237e42078bde810334842768dde80c3025472f85a5012e01842a883730d8e09ec06480cb030a020403f802703f20ae48aa809c812b025c7b085a500c2025404d838902a60c9c17c809d830a0bc402780ff00da04aa04dc2a70f11025604c801b012a025c2d2829d0b2e02da04cc01b109d025600d80970f12213a049d0d31389023667b81ad18a101f600d828e80d71d3c3a887650b1a08a414186670c4e14b4157862b016a190c32088f305220a4c1ca809507b205341fe806a80f7006c26c40578aee15b420083ff20a2045c02b843f01dd01e626981df058e0b140f14075844e1bd4201824a80db18ec15040698bfe0b1408680ec80b73264707844b1c2d0026319843d001101362ce88ae8047094410c809b1079006e036834b0d1a013403480230036254474a856500b624ac440807d02c6425450b405b8d1a008c443806900da0d2c346804d0036254426b890f045214d415b835511ce01d4289876102c6044c37b818d0152073a00dc02300f201a4026868d069601b4417801b1d46258a00dc0230d1a0d2c026882f00d201e4036801b1d46285a00dc07b00461a341a5804d105e01a42d5807900da006c26a805b0836132424d83551be642b46fc407d80ea276203dc0230d1a0d2c026882f00da01a403c8ea3110101a6026868d00f2))) (q (q (ReplayFast.packedGroup 6 0xdc04a400d8006016472f8f1b003206f4336802d0c6a0dcc0108f450ac215bc0088287049e3cec7f68109008a00ac00b80891a7e1444006803f11ed00461b98f450006001c02c8e5f1e36032c4e580110016097c5eb803908e623dc0ba803e805b000c01683bd005d00c604280311e5205fc0b88e8b002100c607b80038092000a008cf1b0085000e028800302f606041b6806080070dc4001803100a21e04029801109a6131c01485810012013405587990ea216d4145806300410146018837100a600842b685a90f1e23144a282691201013634c8f1b1d8a0004031403180060dc43c08053118e007e4a38269120500462ce804d06ae22e2001c371019a014c001801f00d61e6c2598029099a106c00881b909de126c03e803104e500461b8807d06e2014c001801f0c663bf4035879b096600a4266841b006209cc24d84ef0342068c1b68051075a004200fc01f06b60d64478406b80523c3402940678f5239da02bc0b300a7037c014836d1e3602bc06c80311cbe026c03b80bc8053028c014897a806b06bc7e2402980aa00a2018c4d3006900a6023896f0c663bf42bf893d009223ec86c88bc8013011c00484c7019a1f141b68029008e106c05185830f2e1d3c24e8e5f12e500a626980568013011c20d80a300a6015c79491130c220024023841b014615fc3f687e900a6015c1b8888d059a0adc0e6835721b21e643cb87911fe600c41b08f1b0f0200a43e2887500d625ca018c0470836028c1b8888d039a1e442148fc51486106c0518371111a15fc86c8ff3059a1e02004c0470836028c2bf805300ae10c41b8888d21da00240568361222612fc01881630689015e20d896c80a7011c1b8888d00ae014c21b8009222612fc30b81630836028c2bf834480af0d84876805380a6011a02ac3710eb1010e02180ae80a33be430a80c91871010e4e589af0936132c5018349138d00ee21a8ed5083d00de27080c28067027c767816e805b00b40474005800a0dac116866f008600f4028803b00aa00dc7b0875d00ae1e4c03340298b5600ca011c5ab00450016002802880d3433c014401b8b56006a033d0e700510156138802880a716ac47740519d2e00a2025c5ab0131011e86980288087056401440418b56394201ec5a3005100ee2c98028807316ac2a740378ba200a2018c6050c22242a013c235004e4142014c029139200c4269803521c2078405a803706d623944b2893500761bca01bd0e109a600d405a803901c200dc35a8e09007713344d2403989a601a201bc4d3006a43844b284d3006a078405a89350c220adc01b807902c6008c06a88a6806f02d41ab801a806b0db487640298052282a019c36b1c423e4c8248fe9106a0fbc7b8839c805300c47948919006202d4269802906ae25bc21188ef099a37ca018c9b313ca0dc404589bf0c663bf405a84cb0092242437988cc805328441b88958804b0e44000803a80470dac14e834102e60262009c6330d2216a40308ed5001f00d469081b718210016019800103b6024c01e8005055a10dc0b58c0f00320a9c011866f21a60ac40f080e7004a017c099818f006212ec01483830026003c16b4029855a000400c803b1fe221542dd858902221f0c0e480450259009631d9017067a12541e481c48047000400c80608027004c00c86068027004c21b800100760acc11983eb0051004e000803b000a006403d801305121de2009c019055a20443cf804b1eaa004a002c0010032018400c809300aa008c00283830c0e17242e185bd07d6133a002c0010126009402a8005055a00647f8803302da039c2c44035834643aa019c093000200944e74029891a0c0424540258d361a5a011c09300aa10bc1a1401390f2062a007c00100320a247f84005855a0ac4002838302520b2c78f400580020c9c01d40038026003a000c3370006009410c837d06ea00640118029000a05541b2830300de0bbc019905f08fe000401a82ab00a201042508096806b0df4003836d01cd00ce001801910be0612002c04300320df40198d4b029a000c01283071a16080400382e900460dd40d68cd9006e31bc01a82d1137a001418f913b1a9a1c2c0bd88931796014c6be8860806f05e43bc40338342008a014c1a115f5008e1b5801906fa000c60c8a890052008c0218025060e3094100814905d20864003803700de02840198bf3189a311401a82d10f7d00de00c87ce8047224c0118a548067120c7be82bd00563972014c37d00323064012800304320aac0148c45102e0f42014c04306fa000c0128307184a08041288bb70032224c156823f18320524003802917e60b447bf870b05d218a419283db07aa18f46298f6b188500a61be800304a22edc00c8893047e010c60c814915120094037814f060e30940148c53014a01ca014c0330bf20b7c35f8b26804b0dac3c4837d003210d2001c37d000e000c1b683650f56039a009c0751215003e074890a800b0b4422489bc8007003c3d9804306fa001c14e8013000a003c3298149000608fc00c8e23011a0b9c01c400f800a010c009800305560aa41be80070032003c03382e9029200dc1678207063e1c44093801d07a61acc22b83cc801f00140218013047e003a002c3070086004c0a48003088608fc1be80070842001401483c118e90016021837d0842004c00182ab0552) (ReplayFast.packedGroup 4 0x17a008cd49007212ec008912c8033011c6a44015808206f40df8019030205d40bf808317d233cc64c801b0122115413791210d7e376c0fd8065041a1b3c00a801d1c363db41fa805a800700a420d83ad0082000c00c8f45030205d40bf8083189a2fa46798c99003606ac1378e0706ee376a001c04100060eb401d803909a62e7c01281530026017c6a48025008a011e679818503263d8462640459daa18da001c0030d55010e00180ec8037000c00d40418006017201fc003015100e600189ce806f000c469403580062542019c00311b900c600180b2805f000c487402d800624c2015c0031255008e00189148043000c4aa40178006235a009c66f0bd217c421b824e802305b40b38ec71b5200cc489400f8006015400786111c661e442148951056e00d406a400f801a000c443400d800600a426682cd053a00341b5802300960d040c08f61018100361b580688013000c4e2400780e20caa001c04706da00240038003001d0026009800901c63b1a004c01306e23b547638da900fe00248a7800d000e000c00881a301f500260038003001243146ef8d23009e066c6634013800e0182008c0811bc10036143800700060db4009400b899a00a2003c00301ee00c40df8003000e00340bf817102fa00bc7b88e7301ea002c12f80410052)) (q (ReplayFast.packedGroup 3 0x15401a4003803600ba000c057001a01540098001000e000a000c001002d004e02a8001006600fc00f40018002003c01740019e52010c00c800100263ca414a81e500060ce400c82a50546091c8ac8523051617743cc87510b6e00a200cc36b010a000c19c838902e205fc0be800306720984014841b075a37cc6de8dd719e203cc5f2401380ce000a006c0090032169c006801b005a004c01540198032006e0f080388033015400bc57f002b00bc01a90d9006d004e07c80288023008c01086f3002d000e0208029075a000c204805680070104014841b075a00e4269800304c20054008884b173e009400c81530026) (ReplayFast.packedGroup 2 0x9000200e400184d3000a00f41b58027017d0016002803100361f0402a8014800b000400d8031007218ec02a80050052162c00a40038062006c017800300aa00d40078363006d000e02a801b0006003c003800b0021001e001800f0996001c33c8036800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26248 : (runProg 6 (evenMask 217) (s26248,get4 s26248 0) p26248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h91 h94 h96 h102 h103 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u48 (R u47 (R u15 Z2405 15) 47) 48)
  have u43 := (R u48 (R u47 (R u15 Z2408 15) 47) 48)
  have u39 := (R u48 (R u47 (R u15 Z2410 15) 47) 48)
  have u63 := (R u48 (R u47 (R u15 Z2411 15) 47) 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26248 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4540 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z5782 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),(R Z6916 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2945 121),Z7770,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R Z5142 u39 39) u103 103) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z6082,Z1177,Z1177⟩,⟨Z2223,Z7124,Z2223,Z2223⟩,(R Z3207 u94 94)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5364 u39 39) u43 43) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1377 91),Z6358,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2576,Z7409,Z2576,Z2576⟩,Z3563⟩,⟨⟨(R u78 Z693 78),(R (R Z5666 u102 102) u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1649 96),Z6606,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2756 53),Z7576,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4644 u45 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z5855 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2053 u39 39),Z6964,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z214 65),Z5184,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1212,Z6150,Z1212,Z1212⟩,⟨Z2270,(R Z7178 u94 94),Z2270,Z2270⟩,(R u96 Z3308 96)⟩,⟨⟨(R u78 Z473 78),(R (R Z5396 u45 45) u63 63),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1418 u27 27),Z6426,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2665,(R Z7444 u94 94),Z2665,Z2665⟩,Z3613⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z5701 u63 63) u102 102),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1706,Z6674,Z1706,Z1706⟩,⟨(R u117 Z2834 117),(R Z7644 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4122⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4729 u63 63),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,Z5958,Z1087,Z1087⟩,⟨Z2131,Z7014,Z2131,Z2131⟩,(R Z3073 u64 64)⟩,⟨⟨Z281,(R (R Z5257 u63 63) u102 102),Z281,Z281⟩,⟨(R u121 Z1271 121),Z6218,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2345 u111 111),(R Z7237 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3376⟩,⟨⟨(R u4 Z555 4),(R Z5530 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,Z6486,Z1450,Z1450⟩,⟨Z2689,(R Z7473 u64 64),Z2689,Z2689⟩,Z3690⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5722 u39 39) u43 43) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1790 u39 39) u43 43),Z6749,(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,⟨Z2900,(R Z7677 u64 64),Z2900,Z2900⟩,(R Z4250 u63 63)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5086,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R Z6026 u64 64),Z1129,Z1129⟩,⟨Z2174,Z7070,Z2174,Z2174⟩,Z3103⟩,⟨⟨(R u4 Z353 4),(R (R Z5302 u63 63) u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,Z6302,Z1322,Z1322⟩,⟨(R u48 (R u47 Z2459 47) 48),Z7341,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3489⟩,⟨⟨(R u68 Z592 68),(R Z5574 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,(R Z6545 u94 94),Z1553,Z1553⟩,⟨(R u117 Z2737 117),(R Z7522 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3783⟩,⟨⟨(R Z915 u114 114),(R (R Z5747 u39 39) u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1834 4),(R (R Z6847 u64 64) u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2929 57),(R Z7736 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4380 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4552 u39 39) u63 63) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5788 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1933,Z6928,Z1933,Z1933⟩,⟨(R u57 Z2949 57),(R Z7793 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z5148 u43 43),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z6100 u64 64),Z1181,Z1181⟩,⟨Z2235,(R (R Z7136 u64 64) u94 94),Z2235,Z2235⟩,(R Z3258 u111 111)⟩,⟨⟨(R u65 Z427 65),(R (R Z5369 u39 39) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1385 91),Z6378,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2613,Z7421,Z2613,Z2613⟩,Z3581⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5671 u63 63) u102 102),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6626 u64 64),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2760 53),(R Z7591 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4683 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z5860 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6976,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,(R u121 Z3026 121)⟩,⟨⟨Z228,Z5190,Z228,Z228⟩,⟨(R u96 Z1219 96),(R Z6168 u64 64),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2278,Z7191,Z2278,Z2278⟩,Z3321⟩,⟨⟨(R u78 Z485 78),(R Z5406 u114 114),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u91 Z1423 91),(R Z6446 u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2669,(R (R Z7452 u64 64) u94 94),Z2669,Z2669⟩,Z3635⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5706 u63 63) u102 102),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1729,Z6694,Z1729,Z1729⟩,⟨(R u117 Z2847 117),(R Z7648 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5061 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z5974,Z1098,Z1098⟩,⟨Z2149,Z7023,Z2149,Z2149⟩,Z3087⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z5262 u39 39) u103 103) u114 114),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1279 121),Z6236,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2359 48),(R (R Z7256 u64 64) u94 94),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3385⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5536 u39 39) u103 103) u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R Z6494 u94 94),Z1473,Z1473⟩,⟨Z2698,(R Z7478 u64 64),Z2698,Z2698⟩,Z3726⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5728 u39 39) u45 45) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z6787,Z1805,Z1805⟩,⟨Z2904,(R Z7687 u64 64),Z2904,Z2904⟩,(R (R Z4270 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5105,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1138,Z6038,Z1138,Z1138⟩,⟨Z2178,Z7076,Z2178,Z2178⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z367 68),(R Z5311 u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,Z6314,Z1334,Z1334⟩,⟨(R u48 Z2467 48),(R Z7356 u94 94),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3498⟩,⟨⟨(R u78 Z633 78),(R Z5585 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1583 96),(R Z6553 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u117 Z2742 117),(R (R Z7530 u64 64) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3797⟩,⟨⟨Z940,(R (R (R Z5751 u39 39) u63 63) u103 103),Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z6873 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2933 121),(R Z7746 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4469 u39 39) u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z5813 u43 43) u63 63),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R Z6936 u94 94),Z1942,Z1942⟩,⟨(R u57 Z2953 57),(R Z7811 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z5163 u43 43),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1195,Z6118,Z1195,Z1195⟩,⟨Z2239,Z7146,Z2239,Z2239⟩,(R Z3263 u111 111)⟩,⟨⟨Z436,(R Z5376 u114 114),Z436,Z436⟩,⟨(R u91 Z1389 91),(R Z6398 u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2646,Z7429,Z2646,Z2646⟩,Z3586⟩,⟨⟨(R u15 Z706 15),(R (R Z5685 u45 45) u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6638,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u117 Z2781 117),Z7618,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z5865 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2115 121),(R Z6991 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z251,(R Z5200 u45 45),Z251,Z251⟩,⟨(R u96 Z1226 96),Z6182,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2290 u112 112),Z7196,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3351⟩,⟨⟨Z523,(R Z5411 u63 63),Z523,Z523⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6454 u94 94),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2673,(R Z7460 u64 64),Z2673,Z2673⟩,Z3642⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5711 u39 39) u103 103) u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1738,Z6716,Z1738,Z1738⟩,⟨(R Z2880 u64 64),Z7658,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4172⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5072 u63 63),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z5989 u94 94),Z1114,Z1114⟩,⟨Z2158,(R Z7033 u64 64),Z2158,Z2158⟩,Z3095⟩,⟨⟨(R u4 Z339 4),(R (R Z5266 u39 39) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,Z6262,Z1300,Z1300⟩,⟨Z2380,(R Z7264 u64 64),Z2380,Z2380⟩,Z3417⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5541 u39 39) u63 63) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1498 u94 94),Z6518,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2714 u114 114),(R Z7500 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3756⟩,⟨⟨Z885,(R (R (R Z5738 u39 39) u103 103) u114 114),Z885,Z885⟩,⟨(R Z1817 u103 103),Z6800,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2908,(R (R Z7696 u64 64) u94 94),Z2908,Z2908⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5112,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,Z6054,Z1158,Z1158⟩,⟨Z2183,Z7089,Z2183,Z2183⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z377 68),(R Z5331 u43 43),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,Z6326,Z1338,Z1338⟩,⟨Z2507,Z7384,Z2507,Z2507⟩,Z3506⟩,⟨⟨(R u78 Z679 78),(R (R (R (R Z5657 u39 39) u102 102) u103 103) u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1592 91),(R (R Z6565 u64 64) u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2747 117),(R Z7545 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩,⟨⟨(R u91 Z948 91),(R Z5765 u45 45),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),Z6886,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2937 121),(R Z7754 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4484 u45 45) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4587 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z5834 u45 45) u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,(R Z6945 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2973 121),(R Z7839 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z5180 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R Z6130 u94 94),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2253 48),(R Z7162 u64 64),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u96 Z3297 96)⟩,⟨⟨(R Z462 u14 14),(R Z5386 u43 43),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1393 91),(R Z6409 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2659,(R Z7434 u94 94),Z2659,Z2659⟩,Z3596⟩,⟨⟨(R u15 Z710 15),(R (R Z5695 u102 102) u114 114),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1692 65),Z6658,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2806,Z7637,Z2806,Z2806⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4719 u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5871 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),Z7003,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z257,(R (R Z5224 u39 39) u103 103),Z257,Z257⟩,⟨(R u57 Z1254 57),(R Z6194 u94 94),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2294 u112 112),Z7213,(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3357⟩,⟨⟨Z546,(R Z5416 u63 63),Z546,Z546⟩,⟨(R u96 Z1433 96),Z6469,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2679,Z7466,Z2679,Z2679⟩,Z3651⟩,⟨⟨Z758,(R (R (R Z5716 u39 39) u63 63) u103 103),Z758,Z758⟩,⟨(R (R Z1764 u102 102) u114 114),Z6733,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2891,(R Z7672 u64 64),Z2891,Z2891⟩,(R (R Z4210 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5079 u43 43),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1125,Z6002,Z1125,Z1125⟩,⟨Z2164,Z7047,Z2164,Z2164⟩,Z3099⟩,⟨⟨(R u4 Z346 4),(R Z5289 u45 45),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,Z6286,Z1311,Z1311⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7306 u64 64),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3424⟩,⟨⟨(R u68 Z586 68),(R Z5555 u43 43),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,(R Z6533 u94 94),Z1509,Z1509⟩,⟨(R Z2718 u114 114),(R Z7511 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3776⟩,⟨⟨Z901,(R (R (R (R Z5742 u39 39) u63 63) u103 103) u114 114),Z901,Z901⟩,⟨(R u4 Z1827 4),Z6823,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2917 57),Z7721,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4302⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5132 u102 102) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,Z6066,Z1163,Z1163⟩,⟨Z2187,(R Z7108 u94 94),Z2187,Z2187⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z5339 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),(R Z6346 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7398,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3546⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5661 u39 39) u102 102) u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1639 96),Z6578,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u117 Z2752 117),(R Z7566 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3828⟩,⟨⟨Z966,(R Z5776 u114 114),Z966,Z966⟩,⟨(R u68 Z1863 68),Z6906,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2941 121),(R Z7759 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4510 u63 63) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4544 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z5783,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,Z6917,Z1928,Z1928⟩,⟨Z2946,Z7782,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z5145 u39 39) u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z6086,Z1178,Z1178⟩,⟨Z2224,Z7126,Z2224,Z2224⟩,(R Z3208 u94 94)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5365 u39 39) u45 45) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),(R Z6361 u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2581,(R Z7410 u64 64),Z2581,Z2581⟩,Z3566⟩,⟨⟨(R u78 Z696 78),(R Z5667 u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1650 96),Z6610,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2757 53),(R Z7577 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4646 u45 45) u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R Z5856 u63 63) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6967,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z218 65),Z5185,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),Z6154,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2271,Z7179,Z2271,Z2271⟩,(R Z3311 u112 112)⟩,⟨⟨Z476,(R Z5403 u114 114),Z476,Z476⟩,⟨(R (R Z1419 u27 27) u32 32),Z6430,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2666,(R Z7447 u94 94),Z2666,Z2666⟩,Z3620⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5702 u102 102),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1712,Z6682,Z1712,Z1712⟩,⟨(R u117 Z2836 117),(R Z7645 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4126⟩⟩,⟨⟨⟨Z88,(R Z4730 u63 63),Z88,Z88⟩,⟨Z1088,Z5962,Z1088,Z1088⟩,⟨Z2136,(R Z7015 u64 64),Z2136,Z2136⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z304 u39 39),(R (R Z5258 u39 39) u103 103),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6226,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2346,Z7239,Z2346,Z2346⟩,Z3378⟩,⟨⟨(R u4 Z557 4),(R (R Z5531 u63 63) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,(R Z6490 u64 64),Z1469,Z1469⟩,⟨Z2690,Z7474,Z2690,Z2690⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5723 u39 39) u43 43) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1791 u39 39) u43 43),Z6755,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨Z2901,Z7678,Z2901,Z2901⟩,Z4258⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5087 u63 63),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R Z6028 u64 64),Z1134,Z1134⟩,⟨Z2175,Z7071,Z2175,Z2175⟩,Z3104⟩,⟨⟨(R u68 Z361 68),(R Z5306 u63 63),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z6306,Z1328,Z1328⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z7342 u64 64),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3493⟩,⟨⟨Z599,(R (R Z5576 u63 63) u114 114),Z599,Z599⟩,⟨(R u15 Z1567 15),(R Z6546 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u117 Z2738 117),(R Z7523 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩,⟨⟨(R Z916 u114 114),(R (R Z5748 u39 39) u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1836 4),(R Z6855 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2930 121),(R Z7739 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4398 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4556 u43 43),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z5792 u43 43) u45 45),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,(R Z6931 u64 64),Z1935,Z1935⟩,⟨(R u57 Z2950 57),(R Z7796 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z5149 u45 45),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z6102,Z1182,Z1182⟩,⟨(R Z2236 u111 111),Z7139,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3259⟩,⟨⟨(R u65 Z428 65),(R (R Z5370 u39 39) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1386 91),Z6382,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2623,(R Z7422 u64 64),Z2623,Z2623⟩,Z3582⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z5681 u45 45) u102 102) u114 114),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6628 u64 64),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u53 Z2761 53),(R (R Z7596 u64 64) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4686 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z5861 u63 63) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6978,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u121 Z3027 121)⟩,⟨⟨Z244,(R Z5191 u63 63),Z244,Z244⟩,⟨(R u96 Z1222 96),Z6170,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2282,(R Z7192 u94 94),Z2282,Z2282⟩,Z3331⟩,⟨⟨Z490,(R (R Z5407 u63 63) u114 114),Z490,Z490⟩,⟨(R u91 Z1424 91),(R Z6448 u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2670,Z7455,Z2670,Z2670⟩,Z3637⟩,⟨⟨(R u15 Z719 15),(R (R Z5707 u63 63) u102 102),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1734,(R Z6698 u64 64),Z1734,Z1734⟩,⟨Z2859,(R Z7650 u94 94),Z2859,Z2859⟩,(R (R Z4146 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5068,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,Z5978,Z1100,Z1100⟩,⟨Z2151,Z7025,Z2151,Z2151⟩,Z3088⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5263 u39 39) u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1280 121),(R Z6253 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2360 48),Z7257,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3412⟩,⟨⟨(R u4 Z564 4),(R (R Z5537 u39 39) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1495 u94 94),Z6502,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2709,(R Z7482 u64 64),Z2709,Z2709⟩,Z3729⟩,⟨⟨Z864,(R (R (R Z5729 u39 39) u45 45) u103 103),Z864,Z864⟩,⟨(R Z1813 u103 103),(R Z6792 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2905,(R Z7688 u94 94),Z2905,Z2905⟩,(R (R Z4272 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5106 u43 43),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,Z6042,Z1146,Z1146⟩,⟨Z2180,Z7078,Z2180,Z2180⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z371 68),(R Z5312 u63 63),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1335 u94 94),Z6316,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u48 Z2469 48),(R (R Z7361 u64 64) u94 94),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3500⟩,⟨⟨(R u78 Z634 78),(R Z5586 u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6554 u94 94),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u117 Z2743 117),Z7533,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3799⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5752 u39 39) u63 63) u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R Z6877 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2934 121),(R (R Z7747 u64 64) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4470 u39 39) u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z5823 u45 45) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z6937,Z1945,Z1945⟩,⟨(R u57 Z2954 57),(R Z7814 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z5169 u45 45),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1198,Z6122,Z1198,Z1198⟩,⟨(R Z2240 u111 111),(R Z7151 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3291⟩,⟨⟨Z440,Z5379,Z440,Z440⟩,⟨(R u91 Z1390 91),(R Z6400 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2647,Z7430,Z2647,Z2647⟩,Z3587⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5686 u45 45) u63 63) u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1663 1),Z6646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2783 117),Z7621,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4706 u63 63),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z5866,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2117 121),(R Z6992 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z253 u14 14),(R Z5202 u114 114),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1228 96),Z6186,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2291 u112 112),Z7200,(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3352⟩,⟨⟨(R u91 Z529 91),Z5412,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1429 91),(R Z6456 u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2675,Z7461,Z2675,Z2675⟩,Z3644⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z5713 u39 39) u103 103),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R Z1761 u102 102) u114 114),Z6725,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2881 u64 64),(R Z7659 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4175⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5076 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R Z5990 u94 94),Z1115,Z1115⟩,⟨Z2159,(R Z7036 u64 64),Z2159,Z2159⟩,Z3096⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5267 u39 39) u63 63) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,Z6266,Z1302,Z1302⟩,⟨(R u78 Z2381 78),Z7281,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3418⟩,⟨⟨(R u68 Z580 68),(R Z5543 u45 45),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,Z6526,Z1499,Z1499⟩,⟨(R Z2715 u114 114),Z7501,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3762⟩,⟨⟨Z887,(R (R (R Z5739 u39 39) u103 103) u114 114),Z887,Z887⟩,⟨Z1818,(R Z6805 u64 64),Z1818,Z1818⟩,⟨Z2909,Z7703,Z2909,Z2909⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5114 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,Z6058,Z1160,Z1160⟩,⟨Z2184,Z7093,Z2184,Z2184⟩,Z3158⟩,⟨⟨(R u68 Z378 68),(R Z5332 u45 45),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u94 94),Z6330,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5658 u39 39) u102 102) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1597 91),(R (R Z6566 u64 64) u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2748 117),Z7555,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3809⟩,⟨⟨(R u91 Z954 91),(R Z5766 u45 45),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),(R Z6900 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2938 121),(R Z7755 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4492 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4600 u43 43) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z5836 u45 45) u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u48 Z2044 48),(R Z6949 u94 94),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2975 121),(R Z7842 u64 64),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z5181 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),Z6138,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2254 48),(R Z7169 u64 64),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u96 Z3299 96)⟩,⟨⟨Z464,(R (R Z5391 u45 45) u114 114),Z464,Z464⟩,⟨Z1394,(R Z6410 u94 94),Z1394,Z1394⟩,⟨Z2660,Z7440,Z2660,Z2660⟩,Z3601⟩,⟨⟨(R u15 Z711 15),(R (R Z5696 u102 102) u114 114),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1694 65),Z6666,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2807 53),Z7641,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4720 u63 63),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5872 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),Z7005,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z262 78),Z5233,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6202,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2330,(R Z7214 u64 64),Z2330,Z2330⟩,Z3359⟩,⟨⟨(R u4 Z548 4),(R Z5417 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1438 96),Z6470,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2681,(R Z7467 u64 64),Z2681,Z2681⟩,Z3670⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R (R (R Z5719 u39 39) u43 43) u103 103) u114 114),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1765,(R Z6738 u94 94),Z1765,Z1765⟩,⟨Z2894,Z7673,Z2894,Z2894⟩,(R (R Z4212 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z5080 u45 45),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1126 u94 94),Z6006,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,(R Z7052 u64 64),Z2166,Z2166⟩,Z3100⟩,⟨⟨(R u4 Z347 4),(R Z5290 u45 45),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,(R Z6290 u64 64),Z1313,Z1313⟩,⟨(R u48 (R u47 Z2455 47) 48),(R Z7319 u64 64),(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,Z3427⟩,⟨⟨(R u68 Z587 68),(R Z5562 u45 45),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,(R Z6537 u94 94),Z1518,Z1518⟩,⟨(R u53 Z2724 53),(R Z7512 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3778⟩,⟨⟨Z911,(R (R Z5743 u39 39) u103 103),Z911,Z911⟩,⟨(R u4 Z1828 4),(R Z6828 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2921 57),(R Z7722 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4303⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5135 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,Z6070,Z1165,Z1165⟩,⟨Z2188,Z7112,Z2188,Z2188⟩,Z3183⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5352 u39 39) u102 102) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1372 91),(R Z6348 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7400,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3547⟩,⟨⟨(R u78 Z687 78),(R (R (R (R Z5662 u39 39) u63 63) u102 102) u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1640 96),Z6586,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2753,Z7567,Z2753,Z2753⟩,Z3829⟩,⟨⟨Z970,(R (R Z5778 u63 63) u114 114),Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z6907 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2942 121),(R (R Z7762 u64 64) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R (R Z4520 u39 39) u43 43) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4546 u39 39) u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R Z5785 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1929,(R Z6922 u94 94),Z1929,Z1929⟩,⟨(R u57 Z2947 57),Z7785,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z5146 u39 39) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z6094,Z1179,Z1179⟩,⟨Z2225,(R Z7131 u94 94),Z2225,Z2225⟩,(R Z3209 u94 94)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5367 u39 39) u103 103) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),(R Z6362 u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2582,Z7417,Z2582,Z2582⟩,Z3568⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5669 u102 102),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1651 96),Z6614,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2758 53),Z7586,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4674 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R Z5858 u114 114),Z1018,Z1018⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z6970 u64 64),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,(R Z2998 u114 114)⟩,⟨⟨(R u65 Z219 65),(R Z5186 u63 63),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),Z6162,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2272,(R Z7187 u64 64),Z2272,Z2272⟩,Z3317⟩,⟨⟨(R u78 Z478 78),(R Z5404 u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1420 u32 32),Z6434,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2667,(R Z7448 u94 94),Z2667,Z2667⟩,Z3632⟩,⟨⟨(R u15 Z716 15),(R (R Z5704 u63 63) u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1724,(R Z6686 u64 64),Z1724,Z1724⟩,⟨(R u117 Z2843 117),(R Z7646 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4127⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4731 u63 63),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z5966,Z1090,Z1090⟩,⟨Z2140,(R Z7021 u64 64),Z2140,Z2140⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5259 u39 39) u43 43) u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6230 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2347 u111 111),(R Z7248 u94 94),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3380⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5533 u39 39) u43 43) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,(R Z6492 u64 64),Z1470,Z1470⟩,⟨Z2692,Z7475,Z2692,Z2692⟩,Z3713⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5724 u39 39) u43 43) u63 63) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1793,Z6781,Z1793,Z1793⟩,⟨Z2902,(R Z7681 u64 64),Z2902,Z2902⟩,(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5103 u102 102),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,Z6030,Z1135,Z1135⟩,⟨Z2176,(R Z7072 u94 94),Z2176,Z2176⟩,Z3105⟩,⟨⟨(R u68 Z365 68),(R Z5309 u63 63),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,(R Z6309 u94 94),Z1329,Z1329⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z7352 u64 64),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3495⟩,⟨⟨(R u78 Z631 78),(R Z5583 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6549 u94 94),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u117 Z2740 117),(R Z7525 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩,⟨⟨Z917,(R (R (R Z5749 u39 39) u63 63) u103 103),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6870,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2931 121),(R (R Z7740 u64 64) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4400 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4560 u45 45),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5795 u43 43) u45 45) u63 63),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6934,Z1937,Z1937⟩,⟨(R u57 Z2951 57),Z7804,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z175,(R Z5156 u63 63),Z175,Z175⟩,⟨Z1186,Z6110,Z1186,Z1186⟩,⟨(R Z2237 u111 111),Z7143,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u65 Z430 65),(R (R Z5371 u39 39) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1387 91),Z6386,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2634,(R Z7424 u94 94),Z2634,Z2634⟩,Z3583⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5682 u45 45) u102 102),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6630,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u53 Z2762 53),Z7601,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4688 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R (R Z5862 u63 63) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6981 u64 64),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z249 u14 14),(R Z5192 u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1223 96),Z6174,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2284,Z7193,Z2284,Z2284⟩,Z3337⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5408,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6450,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2671,Z7456,Z2671,Z2671⟩,Z3639⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R (R Z5708 u39 39) u43 43) u103 103),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1735,(R Z6700 u64 64),Z1735,Z1735⟩,⟨Z2875,(R (R Z7651 u64 64) u94 94),Z2875,Z2875⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5070,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,Z5982,Z1101,Z1101⟩,⟨Z2154,(R Z7026 u64 64),Z2154,Z2154⟩,Z3092⟩,⟨⟨Z334,(R (R Z5264 u39 39) u103 103),Z334,Z334⟩,⟨Z1288,(R Z6254 u94 94),Z1288,Z1288⟩,⟨(R u48 Z2362 48),Z7259,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3413⟩,⟨⟨(R u4 Z566 4),(R (R Z5538 u39 39) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1496 u94 94),Z6510,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2710,(R Z7485 u64 64),Z2710,Z2710⟩,Z3730⟩,⟨⟨Z869,(R (R (R Z5730 u39 39) u45 45) u103 103),Z869,Z869⟩,⟨(R Z1814 u103 103),(R Z6796 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2906,(R Z7691 u94 94),Z2906,Z2906⟩,Z4274⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5107 u45 45),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1149,Z6046,Z1149,Z1149⟩,⟨Z2181,Z7080,Z2181,Z2181⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z5329 u39 39) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u94 94),Z6318,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 Z2472 48),Z7366,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3501⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5653 u39 39) u102 102) u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6561 u94 94),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u117 Z2744 117),(R Z7538 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3800⟩,⟨⟨(R Z943 u27 27),(R (R Z5762 u45 45) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1853 68),(R Z6880 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2935 121),(R Z7748 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R (R Z4471 u39 39) u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4580,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R Z5825 u45 45) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1946,Z6940,Z1946,Z1946⟩,⟨(R u57 Z2955 57),(R Z7817 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z193 1),(R Z5170 u45 45),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1203 u32 32),Z6126,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2241 u111 111),Z7159,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u96 Z3294 96)⟩,⟨⟨Z450,(R Z5381 u63 63),Z450,Z450⟩,⟨(R u91 Z1391 91),Z6402,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2649,Z7432,Z2649,Z2649⟩,Z3589⟩,⟨⟨(R u15 Z708 15),(R (R Z5693 u102 102) u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u1 Z1672 1),(R Z6650 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2788 117),(R Z7632 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4717 u63 63),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5867 u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2119 121),(R Z6995 u94 94),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z254 u14 14),Z5205,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1231,Z6190,Z1231,Z1231⟩,⟨Z2292,(R Z7201 u64 64),Z2292,Z2292⟩,Z3353⟩,⟨⟨(R u91 Z535 91),(R Z5414 u63 63),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1430 91),Z6462,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2677,Z7462,Z2677,Z2677⟩,Z3645⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z5714 u39 39) u103 103),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R Z1762 u114 114),Z6729,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2883 u64 64),Z7661,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4186 u63 63)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z5077 u39 39) u103 103),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z1123 u94 94),Z5994,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2162,Z7038,Z2162,Z2162⟩,Z3097⟩,⟨⟨(R u4 Z341 4),(R Z5269 u45 45),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z6270,Z1305,Z1305⟩,⟨(R u78 Z2384 78),(R Z7282 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3420⟩,⟨⟨(R u68 Z581 68),(R Z5550 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1505,(R Z6530 u64 64),Z1505,Z1505⟩,⟨(R Z2716 u114 114),(R Z7502 u94 94),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3763⟩,⟨⟨Z888,(R (R (R Z5740 u39 39) u103 103) u114 114),Z888,Z888⟩,⟨(R u4 Z1822 4),(R Z6817 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2910,(R Z7704 u64 64),Z2910,Z2910⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5127 u39 39) u102 102) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z6061 u94 94),Z1161,Z1161⟩,⟨Z2185,(R Z7094 u64 64),Z2185,Z2185⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z5334 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),Z6334,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5659 u39 39) u102 102) u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1637 96),(R (R Z6568 u64 64) u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2750 117),(R Z7560 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3823⟩,⟨⟨(R u91 Z958 91),(R Z5774 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),Z6901,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2939 121),(R Z7757 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4496 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4604 u43 43),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z5837 u45 45) u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u48 Z2047 48),Z6957,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2976 121),(R Z7845 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z5182 u63 63) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1210 96),Z6142,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 Z2261 48),(R Z7172 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u96 Z3303 96)⟩,⟨⟨(R Z466 u14 14),(R Z5392 u45 45),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1410,Z6418,Z1410,Z1410⟩,⟨Z2661,Z7442,Z2661,Z2661⟩,Z3602⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5698 u102 102),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u65 Z1700 65),(R Z6670 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2810 53),(R Z7642 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4726 u63 63),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1070,(R Z5914 u94 94),Z1070,Z1070⟩,⟨(R u121 Z2126 121),Z7007,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3052⟩,⟨⟨(R u78 Z268 78),(R (R (R Z5247 u39 39) u102 102) u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1268 121),Z6206,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2342 u111 111),(R Z7228 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3373⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5521 u39 39) u102 102) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1439 96),Z6474,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2683,Z7468,Z2683,Z2683⟩,Z3675⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z5720 u39 39) u43 43) u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R Z1787 u39 39) u43 43),Z6742,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z2895,Z7674,Z2895,Z2895⟩,(R Z4220 u43 43)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5082 u114 114),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1127 u94 94),Z6014,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z7066,Z2171,Z2171⟩,Z3101⟩,⟨⟨(R u4 Z351 4),(R (R Z5291 u45 45) u63 63),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,Z6294,Z1316,Z1316⟩,⟨(R u48 (R u47 Z2456 47) 48),(R Z7333 u94 94),(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩,Z3430⟩,⟨⟨(R u68 Z589 68),(R Z5564 u45 45),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6538 u94 94),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u53 Z2728 53),Z7516,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3780⟩,⟨⟨(R Z913 u114 114),(R (R Z5745 u39 39) u103 103),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1831 4),(R Z6842 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2922 57),(R Z7729 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5136 u102 102),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1172,Z6074,Z1172,Z1172⟩,⟨Z2217,(R Z7117 u64 64),Z2217,Z2217⟩,Z3205⟩,⟨⟨(R u1 Z398 1),(R (R Z5355 u45 45) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1373 91),Z6350,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7401 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3548⟩,⟨⟨(R u78 Z689 78),(R (R Z5663 u43 43) u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1641 96),Z6594,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2754 53),(R Z7568 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3830⟩,⟨⟨(R u4 Z973 4),Z5779,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1893 u39 39) u45 45),Z6908,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,⟨(R u121 Z2943 121),(R (R Z7765 u64 64) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4536 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4550 u39 39) u63 63) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z5787 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,Z6923,Z1931,Z1931⟩,⟨(R u57 Z2948 57),(R Z7786 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z5147 u39 39) u63 63) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,(R Z6098 u64 64),Z1180,Z1180⟩,⟨Z2230,(R Z7135 u94 94),Z2230,Z2230⟩,Z3244⟩,⟨⟨(R u65 Z424 65),(R (R Z5368 u39 39) u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z6370,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2585,Z7418,Z2585,Z2585⟩,Z3570⟩,⟨⟨(R u78 Z700 78),(R Z5670 u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1652 96),Z6622,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 Z2759 53),(R Z7587 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4676 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z5859 u63 63) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6972 u94 94),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R u57 Z3001 57)⟩,⟨⟨Z225,(R Z5189 u63 63),Z225,Z225⟩,⟨(R u96 Z1217 96),(R Z6166 u64 64),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2276,Z7190,Z2276,Z2276⟩,Z3319⟩,⟨⟨(R u78 Z479 78),(R Z5405 u114 114),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6442,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2668,(R Z7451 u94 94),Z2668,Z2668⟩,Z3633⟩,⟨⟨(R u15 Z717 15),(R Z5705 u102 102),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1726,(R Z6688 u64 64),Z1726,Z1726⟩,⟨(R u117 Z2845 117),(R Z7647 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4128⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4732 u63 63),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z5970,Z1093,Z1093⟩,⟨Z2147,Z7022,Z2147,Z2147⟩,Z3086⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5260 u39 39) u45 45) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6234,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2348,(R Z7251 u94 94),Z2348,Z2348⟩,Z3382⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5534 u39 39) u45 45) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,(R Z6493 u94 94),Z1472,Z1472⟩,⟨Z2697,Z7477,Z2697,Z2697⟩,Z3725⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5727 u39 39) u45 45) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z6785,Z1799,Z1799⟩,⟨Z2903,(R Z7684 u64 64),Z2903,Z2903⟩,(R Z4268 u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5104 u39 39) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,Z6034,Z1137,Z1137⟩,⟨Z2177,Z7074,Z2177,Z2177⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z366 68),Z5310,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,(R Z6310 u94 94),Z1330,Z1330⟩,⟨(R u48 Z2465 48),(R Z7353 u94 94),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3496⟩,⟨⟨(R u78 Z632 78),Z5584,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1581 96),(R Z6550 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u117 Z2741 117),(R Z7529 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3794⟩,⟨⟨(R Z938 u27 27),(R (R Z5750 u39 39) u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z6872,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2932 121),(R Z7742 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4418 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4568 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z5810 u43 43) u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,Z6935,Z1939,Z1939⟩,⟨(R u57 Z2952 57),(R Z7807 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z5162 u43 43),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1189,Z6114,Z1189,Z1189⟩,⟨(R Z2238 u111 111),(R Z7144 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5372 u39 39) u63 63) u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1388 91),Z6394,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2635,Z7428,Z2635,Z2635⟩,Z3585⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5684 u45 45) u102 102),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6634,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u53 Z2763 53),(R Z7604 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4690 u63 63) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z5864,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2112 121),Z6990,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z250 u14 14),(R (R Z5197 u39 39) u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1224,Z6178,Z1224,Z1224⟩,⟨(R Z2289 u112 112),Z7194,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3341⟩,⟨⟨(R u91 Z522 91),Z5409,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6453 u94 94),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2672,Z7459,Z2672,Z2672⟩,Z3641⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R (R Z5709 u39 39) u45 45) u103 103),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1736,(R Z6710 u64 64),Z1736,Z1736⟩,⟨Z2878,Z7656,Z2878,Z2878⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5071,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,Z5986,Z1103,Z1103⟩,⟨Z2157,(R Z7030 u64 64),Z2157,Z2157⟩,Z3094⟩,⟨⟨(R u4 Z335 4),(R (R Z5265 u39 39) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,Z6260,Z1299,Z1299⟩,⟨Z2365,Z7263,Z2365,Z2365⟩,Z3415⟩,⟨⟨(R u68 Z574 68),(R (R Z5539 u39 39) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1497 u94 94),Z6514,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2713 u114 114),(R Z7488 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3732⟩,⟨⟨Z882,(R (R (R (R Z5731 u39 39) u45 45) u63 63) u103 103),Z882,Z882⟩,⟨Z1815,Z6798,Z1815,Z1815⟩,⟨Z2907,(R Z7695 u94 94),Z2907,Z2907⟩,Z4275⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5109 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1156,Z6050,Z1156,Z1156⟩,⟨Z2182,(R Z7081 u64 64),Z2182,Z2182⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z373 68),Z5330,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u94 94),Z6322,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7369 u64 64),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3505⟩,⟨⟨(R Z651 u79 79),(R (R (R (R Z5654 u39 39) u43 43) u102 102) u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1588 96),(R Z6562 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u117 Z2745 117),Z7540,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩,⟨⟨(R u91 Z945 91),(R Z5763 u45 45),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),(R Z6883 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2936 121),(R (R Z7753 u64 64) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4480 u43 43) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4586 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5827 u45 45) u63 63) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1950,Z6941,Z1950,Z1950⟩,⟨(R u57 Z2956 57),(R Z7836 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z5171 u45 45) u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1205,(R Z6129 u94 94),Z1205,Z1205⟩,⟨Z2242,Z7161,Z2242,Z2242⟩,Z3295⟩,⟨⟨(R Z461 u14 14),(R (R Z5382 u43 43) u45 45),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1392 91),Z6406,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2658,(R Z7433 u64 64),Z2658,Z2658⟩,Z3594⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z5694 u102 102) u114 114),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u65 Z1689 65),Z6654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2805 u102 102) u114 114),(R Z7633 u94 94),(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4718 u63 63),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5868 u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2121 121),(R (R Z7000 u64 64) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z256 78),(R Z5207 u63 63),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 Z1242 57),(R Z6193 u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2293 u112 112),Z7209,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3355⟩,⟨⟨(R Z541 u79 79),Z5415,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1431 96),Z6466,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2678,Z7463,Z2678,Z2678⟩,Z3649⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z5715 u39 39) u103 103),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6730 u64 64),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2885 u64 64),(R Z7666 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4190⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5078,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1124 u94 94),Z5998,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2163,Z7042,Z2163,Z2163⟩,Z3098⟩,⟨⟨(R u4 Z345 4),(R Z5276 u63 63),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,Z6278,Z1310,Z1310⟩,⟨(R u78 Z2393 78),Z7298,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3422⟩,⟨⟨(R u68 Z583 68),(R (R Z5551 u43 43) u45 45),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,(R Z6532 u64 64),Z1507,Z1507⟩,⟨Z2717,Z7510,Z2717,Z2717⟩,Z3775⟩,⟨⟨Z895,(R (R (R Z5741 u39 39) u103 103) u114 114),Z895,Z895⟩,⟨(R u4 Z1825 4),(R Z6819 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2911,Z7719,Z2911,Z2911⟩,Z4298⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5130 u45 45) u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1162,(R Z6062 u94 94),Z1162,Z1162⟩,⟨Z2186,(R Z7106 u64 64),Z2186,Z2186⟩,(R Z3180 u64 64)⟩,⟨⟨Z387,Z5337,Z387,Z387⟩,⟨(R u91 Z1369 91),Z6342,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7394 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3534⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5660 u39 39) u102 102) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1638 96),Z6570,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u117 Z2751 117),(R Z7563 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3827⟩,⟨⟨(R u91 Z961 91),(R Z5775 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),Z6902,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2940 121),(R (R Z7758 u64 64) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4504 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4612 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z5854 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u48 Z2050 48),(R Z6958 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2978 121),(R Z7851 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z212 65),Z5183,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1211,Z6146,Z1211,Z1211⟩,⟨(R Z2266 u43 43),Z7173,(R Z2266 u43 43),(R Z2266 u43 43)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u78 Z472 78),(R Z5395 u45 45),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6422,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2663,(R Z7443 u64 64),Z2663,Z2663⟩,Z3603⟩,⟨⟨(R u15 Z713 15),(R Z5699 u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1703 65),(R Z6672 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2833 117),(R Z7643 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4727 u63 63),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z5954,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z7008 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3072⟩,⟨⟨(R Z277 u102 102),(R (R Z5250 u45 45) u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u121 Z1270 121),Z6210,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2344 u111 111),Z7232,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3375⟩,⟨⟨(R u4 Z554 4),(R (R Z5524 u45 45) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z6478,Z1447,Z1447⟩,⟨Z2684,Z7472,Z2684,Z2684⟩,Z3677⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5721 u39 39) u43 43) u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1789 u43 43),(R Z6747 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2897,Z7676,Z2897,Z2897⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5085,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1128 u94 94),Z6022,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,Z7068,Z2173,Z2173⟩,Z3102⟩,⟨⟨(R u4 Z352 4),(R Z5301 u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,Z6298,Z1317,Z1317⟩,⟨(R u48 (R u47 Z2458 47) 48),Z7337,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,Z3488⟩,⟨⟨(R u68 Z590 68),(R (R Z5565 u45 45) u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z6541 u94 94),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u53 Z2736 53),Z7520,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3782⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5746 u39 39) u63 63) u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1833 4),(R Z6843 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2928 57),(R Z7735 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4310 u63 63)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5137 u63 63) u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z6078,Z1176,Z1176⟩,⟨Z2219,Z7122,Z2219,Z2219⟩,(R Z3206 u94 94)⟩,⟨⟨(R u65 Z415 65),(R (R Z5362 u63 63) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z6354,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7405,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3550⟩,⟨⟨(R u78 Z691 78),(R (R Z5664 u45 45) u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1642 96),Z6602,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u53 Z2755 53),Z7574,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3837⟩,⟨⟨(R u4 Z976 4),Z5780,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z6911,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2944 121),(R (R Z7768 u64 64) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4538 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26248 ok26248)
