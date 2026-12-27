import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s34978 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3326211) (lf 846764695037116448) (lf 155659)) (node (lf 720663361889681550) (lf 1035930177802911802) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 42336097181763) (lf 9298140896832749518900) (lf 42336097181763) (lf 42336097181763)) (node (lf 6376054815) (lf 7305577264003856629774) (lf 6376054815) (lf 6376054815))) (node (node (lf 5033271307) (lf 3227961) (lf 8191345251910836518950) (lf 5033271307)) (node (lf 3825606697) (lf 1135043454599921784) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 1117018059967332430) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074083391570215076) (lf 7305793436785970806798) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403094675) (lf 3441003) (lf 999913472794427454) (lf 10403094675)) (node (lf 130853629149326) (lf 6641602572536254922782) (lf 130853629149326) (lf 130853629149326)) (node (lf 14430134419) (lf 1130525562596212762) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 7674692292762348781588) (lf 16980484325) (lf 16980484325))) (node (node (lf 120409073868939) (lf 981871589245796382) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515689) (lf 9298077842039919706156) (lf 1515689) (lf 1515689)) (node (lf 15101272265) (lf 6936696424625011425292) (lf 15101272265) (lf 15101272265)) (node (lf 16980549813) (lf 720660606935629850) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 3162383) (lf 8191237162221244547104) (lf 1597579)) (node (lf 1008894837821472912) (lf 119855693643854) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 1135009369000886330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 5903651735997144842254) (lf 6510338137) (lf 6510338137))) (node (node (lf 42334217805837) (lf 3342661) (lf 891820483057057840) (lf 42334217805837)) (node (lf 11611234467) (lf 1135001672419213340) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 9298276023513268551766) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755045) (lf 8191029990041315360788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12147957909) (lf 3219847) (lf 8191345275000580702288) (lf 12147957909)) (node (lf 12148170899) (lf 7527109338470707314718) (lf 12148170899) (lf 12148170899)) (node (lf 16443285653) (lf 5460875833932270125068) (lf 16443285653) (lf 16443285653)) (node (lf 16040927441) (lf 8191345242015231868948) (lf 16040927441) (lf 16040927441))) (node (node (lf 18143888187405) (lf 918828887084204039) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834533905444192282) (lf 9298185928430976794668) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733439131) (lf 747674507178983436) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023639) (lf 990876586591256602) (lf 2023639) (lf 2023639)))) (node (node (node (lf 319495) (lf 3522845) (lf 972867685371478052) (lf 319495)) (node (lf 88255274414891845003001860) (lf 1117010364392734806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 9298185936127558189114) (lf 7047028807) (lf 7047028807)) (node (lf 123710025179345) (lf 7674566188674247294990) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81605370651179753903570950) (lf 3342673) (lf 1044936275599540280) (lf 81605370651179753903570950)) (node (lf 59927477755949) (lf 1135006070465789980) (lf 59927477755949) (lf 59927477755949)) (node (lf 52232104534087) (lf 1022398488668962828) (lf 52232104534087) (lf 52232104534087)) (node (lf 892971) (lf 6936696429023057936404) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 138547391594503) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740181) (lf 9150548917749667250206) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 6124985642184786214924) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 7674566193072293806102) (lf 811059) (lf 811059))) (node (node (lf 18144022454287) (lf 918829990421299246) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 1116988373153202222) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 8560117989505461846028) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521802424) (lf 990876586591371290) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384583) (lf 3440941) (lf 7674728330355460833316) (lf 1384583)) (node (lf 10847144907794660253702) (lf 1117015861816655968) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663051) (lf 9298167931624653324364) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 6936804512115580141582) (lf 1892579) (lf 1892579))) (node (node (lf 5435957261) (lf 3408225) (lf 8191246184813662093372) (lf 5435957261)) (node (lf 1433647) (lf 981902372551442460) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1130524462279262222) (lf 15101206733) (lf 15101206733)) (node (lf 1859755) (lf 8117315071340380995604) (lf 1859755) (lf 1859755))) (node (node (lf 14564139161) (lf 136347495137285) (lf 14564139161) (lf 14564139161)) (node (lf 16577405095) (lf 9297942734051098345516) (lf 16577405095) (lf 16577405095)) (node (lf 9076798001593970114710) (lf 8191029985643268849676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 882787994900611094) (lf 1859763) (lf 1859763))) (node (node (lf 52228882882575) (lf 963869285229969460) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685090977) (lf 837768491972378676) (lf 12685090977) (lf 12685090977)) (node (lf 1826911) (lf 8117504218126684389388) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 738678303980027936) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 8117414157129253093408) (lf 548883)) (node (lf 999887088878010510) (lf 1135009369605242938) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11953832472922519257092) (lf 9298185932829023305780) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025162911) (lf 5682272792713718054926) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10403029131) (lf 3359035) (lf 990893079265738800) (lf 10403029131)) (node (lf 12416524455) (lf 981871586225405980) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 8265123247394833252438) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798886) (lf 8560181040999756775438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013723795) (lf 3285391) (lf 999920069864292414) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 8412490003615593103390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 1130525562998865952) (lf 14564352197) (lf 14564352197)) (node (lf 16980484269) (lf 882786895388983316) (lf 16980484269) (lf 16980484269))) (node (node (lf 981886983952621706) (lf 1026907585385365534) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416622761) (lf 8043744281021662281772) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930377) (lf 7969714092754625363980) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 8191075029336124031002) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 8560181050895361425440) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 125353251864654) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9150548933142830039098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338081) (lf 6936669404126758780942) (lf 6510338081) (lf 6510338081))) (node (node (lf 81000834017453136398098436) (lf 3244363) (lf 972886377069330480) (lf 81000834017453136398098436)) (node (lf 12550791339) (lf 963865983540641820) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 9150612001129799385178) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835916005) (lf 6789095454835348815892) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84023517438318590189256710) (lf 3441021) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 9297996769550045495326) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070428668052) (lf 6124958620587021942796) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 130857723298000) (lf 6789095455934860443670) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 51129505521677) (lf 1026915281966759980) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126003273486450842) (lf 6862999539014284247086) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 120410684874907) (lf 76969975087116) (lf 120410684874907) (lf 120410684874907)) (node (lf 8120901689) (lf 7969822186842263846938) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1368199) (lf 3244321) (lf 828752495550857252) (lf 1368199)) (node (lf 99517413531813) (lf 1135024762902249558) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 981896874993238092) (lf 5973352521) (lf 5973352521)) (node (lf 123709890961569) (lf 7305649321597894688782) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 6420178585566483398790) (lf 3227993) (lf 8191327247407931654200) (lf 6420178585566483398790)) (node (lf 90673421238059478307651596) (lf 1116994970222805020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 747674510601535500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 7969714097152671875092) (lf 614443) (lf 614443))) (node (node (lf 3825475609) (lf 95666437472284) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 9298140884738121613342) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 666609714825691148) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056437) (lf 8191093041535610290198) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121431) (lf 1008901982968873006) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107373) (lf 9298122879135705120814) (lf 12685107373) (lf 12685107373)) (node (lf 68725718491165) (lf 8117414146134136815628) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056411) (lf 8117459189826991996954) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384581) (lf 3457327) (lf 8191345250811324891172) (lf 1384581)) (node (lf 11745419427) (lf 1135030260460388448) (lf 11745419427) (lf 11745419427)) (node (lf 5302214723) (lf 9298194953222417596492) (lf 5302214723) (lf 5302214723)) (node (lf 57731139018789) (lf 8191183109130111352846) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731956877) (lf 3424613) (lf 8560262131081817030716) (lf 9731956877)) (node (lf 34637904994319) (lf 1008926169741606940) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 1130524462681915412) (lf 15101206673) (lf 15101206673)) (node (lf 9224444023323630321834) (lf 972858889278455828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 50029859676187) (lf 138547391594524) (lf 50029859676187) (lf 50029859676187)) (node (lf 101167016493206) (lf 8264952087519248678956) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287348761) (lf 693631311650439180) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389599349) (lf 999881586957074454) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550798350) (lf 1026919680013271092) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1540256) (lf 9297996781644673400884) (lf 1540256) (lf 1540256)) (node (lf 53332690001999) (lf 8560262104693537964044) (lf 53332690001999) (lf 53332690001999)) (node (lf 909407) (lf 747685503234785312) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 891800691847708704) (lf 1335429)) (node (lf 18144022470673) (lf 981896877879017548) (lf 18144022470673) (lf 18144022470673)) (node (lf 13490495683) (lf 8265060181606887161914) (lf 13490495683) (lf 13490495683)) (node (lf 123160269373598) (lf 675618012652552206) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 11476787339) (lf 3506491) (lf 936852081955274800) (lf 11476787339)) (node (lf 15637881001) (lf 783720896249823260) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 9298140915524447191126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805324288199) (lf 8191327224318187470862) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7748434236364146507923) (lf 3473779) (lf 8191291225207982391364) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 1130524465366270012) (lf 16443482329) (lf 16443482329)) (node (lf 7449927759) (lf 990873288056487956) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537319477275) (lf 1116979578067157022) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614280857) (lf 8265123224305089069100) (lf 136901614280857) (lf 136901614280857)) (node (lf 12765570287955625001034) (lf 6936714439023520940044) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 974951) (lf 8191093043734633545754) (lf 974951) (lf 974951)))) (node (node (node (lf 303109) (lf 3211543) (lf 8117540257918819696672) (lf 303109)) (node (lf 12013887651) (lf 138547525812302) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 9150566947541339553850) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510288977) (lf 8117261024846317568014) (lf 6510288977) (lf 6510288977))) (node (node (lf 774698310208405636) (lf 3539277) (lf 999920069864292400) (lf 774698310208405636)) (node (lf 6862972516324592599178) (lf 1035923578652311580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 9298276025712291807322) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016101) (lf 7969687075554907602964) (lf 16712016101) (lf 16712016101))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286629) (lf 9298077834343338311710) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 7305550241306580729868) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 7969687076654419230742) (lf 974965) (lf 974965))) (node (node (lf 51131384569877) (lf 1116987273641295879) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 9297969756748374245422) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 999876089398820876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905775456441) (lf 7231970438291049119770) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 335889) (lf 3260709) (lf 7674692301558441803812) (lf 335889)) (node (lf 8412490009117514285188) (lf 1117012563281772634) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 8043744298613848326220) (lf 14027399367) (lf 14027399367)) (node (lf 8302034753247350751392) (lf 8117315068041846112270) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 783713206178758790) (lf 3359067) (lf 882808885621538876) (lf 783713206178758790)) (node (lf 103915460059277) (lf 1008918473160097820) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523156041) (lf 990868890479984652) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056429) (lf 738671705970737172) (lf 2056429) (lf 2056429))) (node (node (lf 10805780631) (lf 102263507337244) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 9298167906335885885470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 8117234002149041668108) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056439) (lf 972859988790083606) (lf 2056439) (lf 2056439))) (node (node (lf 52231030448159) (lf 1135002771930857477) (lf 52231030448159) (lf 52231030448159)) (node (lf 16980091061) (lf 8486511175887282241582) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 972854491232059404) (lf 14832853197) (lf 14832853197)) (node (lf 8389566557) (lf 8191327230915257237530) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1646737) (lf 3260721) (lf 999890383049981990) (lf 1646737)) (node (lf 1384489) (lf 1135032459349426276) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 1026938369496236110) (lf 14698520779) (lf 14698520779)) (node (lf 130307766132933) (lf 7969840194643703595022) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14026940557) (lf 3359079) (lf 972885277557686334) (lf 14026940557)) (node (lf 91277957943850287122169894) (lf 1035951066443415580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 1022405086678351898) (lf 6107586627) (lf 6107586627)) (node (lf 7315693613) (lf 6936804515414115024916) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738740763) (lf 810734803405406238) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252279607446) (lf 8264979109117012951084) (lf 135252279607446) (lf 135252279607446)) (node (lf 103972048137830297584074776) (lf 7674539165976971395084) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566517) (lf 8117540252421261557782) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326811) (lf 1135006071204577332) (lf 122606352326811) (lf 122606352326811)) (node (lf 4765294659) (lf 1116991671688085556) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 5682263785514463297550) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024121) (lf 846764694902800416) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 999887084515213344) (lf 1335431)) (node (lf 10805829777) (lf 1117004866834595916) (lf 10805829777) (lf 10805829777)) (node (lf 13758963909) (lf 963872580610670650) (lf 13758963909) (lf 13758963909)) (node (lf 53332690051161) (lf 7674521152677973508110) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 118753161887792) (lf 7453250302387237781643)) (node (lf 3959791659) (lf 1008900880973791260) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 9150611998930776129622) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394310) (lf 6789077440436839301140) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182728842672787832836) (lf 3408249) (lf 8560262136579375169606) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 7896017198347805163550) (lf 3959840787) (lf 3959840787)) (node (lf 16443449493) (lf 138003608223806) (lf 16443449493) (lf 16443449493)) (node (lf 7449731119) (lf 8117504222524730900500) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129237069845) (lf 810742499852582956) (lf 51129237069845) (lf 51129237069845)) (node (lf 11584834534455804051498) (lf 8412724198492798189612) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287405265141786) (lf 7969732107153134878732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16712130775) (lf 8191102050933888303130) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1351813) (lf 3277083) (lf 8560280130087163756576) (lf 1351813)) (node (lf 29140078370853) (lf 1026938371710943318) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 9150593969139103825978) (lf 1646665) (lf 1646665)) (node (lf 106389051217826615441096736) (lf 720654008926339086) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 918828891648401540) (lf 3457359) (lf 8560136028093227171896) (lf 918828891648401540)) (node (lf 33538393350181) (lf 1008905279020367900) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 9298194964217533874272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016041) (lf 6051252713483388846100) (lf 16712016041) (lf 16712016041))) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 1116979577060179998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 8190993956846249820172) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 6125039690877872898070) (lf 974947) (lf 974947))) (node (node (lf 85837127663780156267462668) (lf 810743599364210734) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 8265060175009817395246) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057755) (lf 7674674273965792755724) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641107641) (lf 8117414153830718210074) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 79791760605869320014184452) (lf 3260711) (lf 972867685371592740) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 1026943869269082208) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 8265123241897275113548) (lf 15638012101) (lf 15638012101)) (node (lf 1013430876934635680) (lf 891790796242944014) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 3288473615) (lf 3490139) (lf 990895278289043516) (lf 3288473615)) (node (lf 1062952877763674276) (lf 119852807864348) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396644407632502259728) (lf 1130488178395004942) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056431) (lf 7969732111551181389844) (lf 2056431) (lf 2056431))) (node (node (lf 12416393365) (lf 123154228576284) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 9298194927933650157598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 5903633720499123699724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056419) (lf 7305757412386998288406) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870927) (lf 837768495663366196) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 9298185929530488422446) (lf 4228341807) (lf 4228341807)) (node (lf 16980386013) (lf 8191237151226128269324) (lf 16980386013) (lf 16980386013)) (node (lf 14020088509751603462204) (lf 8560289133987883630618) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 7379454317793767374980) (lf 3424565) (lf 972868784883220518) (lf 7379454317793767374980)) (node (lf 7046766631) (lf 1135033558995271782) (lf 7046766631) (lf 7046766631)) (node (lf 981896882577490058) (lf 1117012562409111630) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108474179749) (lf 936826793187852302) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1543675923) (lf 3506535) (lf 990900775847247934) (lf 1543675923)) (node (lf 131403384938639) (lf 1135032458745249820) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 846761398985261082) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 8117396136133673811988) (lf 1941733) (lf 1941733))) (node (node (lf 102815008776331) (lf 86870478929950) (lf 102815008776331) (lf 102815008776331)) (node (lf 1405189058262794264) (lf 9297996777246626889772) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711885015) (lf 8559982881516640485388) (lf 16711885015) (lf 16711885015)) (node (lf 2040053) (lf 6125039693076896153626) (lf 2040053) (lf 2040053))) (node (node (lf 87421577519247) (lf 981886982274367546) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 9150548929844295155764) (lf 13624729795) (lf 13624729795)) (node (lf 52232909873183) (lf 6789068429939049660430) (lf 52232909873183) (lf 52232909873183)) (node (lf 3162371) (lf 999887084515098656) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286731) (lf 3416479) (lf 7231970441589584003104) (lf 286731)) (node (lf 8191075032088930599054) (lf 1035930177937129530) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55530236715075) (lf 9150593965840568942644) (lf 55530236715075) (lf 55530236715075)) (node (lf 6375989279) (lf 7969660050658608447502) (lf 6375989279) (lf 6375989279))) (node (node (lf 1812062219) (lf 3277113) (lf 101159230963760) (lf 1812062219)) (node (lf 7046832169) (lf 783713199668314140) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 1135032458745249870) (lf 51132458688525) (lf 51132458688525)) (node (lf 1892455) (lf 8560172033800502018062) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3457387) (lf 990910671452045374) (lf 12013707411)) (node (lf 130853629116558) (lf 6862963501421172195358) (lf 130853629116558) (lf 130853629116558)) (node (lf 14698569923) (lf 124805307678752) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 7969840197942238478356) (lf 15906676941) (lf 15906676941))) (node (node (lf 837756402512576650) (lf 1008893186875850782) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1515673) (lf 1026915279751987244) (lf 1515673) (lf 1515673)) (node (lf 16711950553) (lf 720652910354235404) (lf 16711950553) (lf 16711950553)) (node (lf 2007269) (lf 7674566195271317061658) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335443) (lf 3244303) (lf 8560172043696106668064) (lf 1335443)) (node (lf 1335331) (lf 119855827861582) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8043744288718243676218) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 6125012664882062114830) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 80999653353768227677749252) (lf 3211591) (lf 972885277557686320) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 810743593928343580) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 8486511200076538052698) (lf 114912724033677) (lf 114912724033677)) (node (lf 57731273498697) (lf 5903651739295679725588) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 810731505810817156) (lf 3375485) (lf 8191345279398627213400) (lf 810731505810817156)) (node (lf 1532083) (lf 8264979101420431556638) (lf 1532083) (lf 1532083)) (node (lf 1098999269854691524) (lf 5534662810227242549260) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 15906709713) (lf 8560280123490093989908) (lf 15906709713) (lf 15906709713))) (node (node (lf 33537319477269) (lf 94567060324396) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648923) (lf 9150620983040286703660) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 747674508118507532) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 999883785980215322) (lf 2039929) (lf 2039929)))) (node (node (node (lf 581639) (lf 3408159) (lf 990882084149395492) (lf 581639)) (node (lf 88255274414894044227608580) (lf 1135024762163740677) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416069) (lf 9150620990736868098106) (lf 5436416069) (lf 5436416069)) (node (lf 123710025179297) (lf 8117288046444081840142) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 87420906365067) (lf 3424599) (lf 8560172056890246201400) (lf 87420906365067)) (node (lf 33538124849165) (lf 1008908577555300380) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 675616916563476492) (lf 43435743043599) (lf 43435743043599)) (node (lf 909387) (lf 720657308400746516) (lf 909387) (lf 909387))) (node (node (lf 2214797333) (lf 86870478536732) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995733) (lf 9298122870339612098590) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 666609713886167052) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 8117288050842128351254) (lf 679987) (lf 679987))) (node (node (lf 34636831121435) (lf 95666571952174) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810909) (lf 1135002771931119662) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057741) (lf 846753699920838668) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531562716496056) (lf 999883785980330010) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1646727) (lf 3457325) (lf 8191237164420267802660) (lf 1646727)) (node (lf 11342766243) (lf 1117015860944044039) (lf 11342766243) (lf 11342766243)) (node (lf 5302231115) (lf 9150611993433217990732) (lf 5302231115) (lf 5302231115)) (node (lf 1859779) (lf 828740400922951694) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 3514795) (lf 7969930291925018607676) (lf 3288604689)) (node (lf 34637904994347) (lf 1008923970718318620) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085556881) (lf 1130525561790906382) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056395) (lf 846758097833033748) (lf 2056395) (lf 2056395))) (node (node (lf 7969822190145161576596) (lf 136348368306204) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577405079) (lf 6862999537914772619308) (lf 16577405079) (lf 16577405079)) (node (lf 1777753) (lf 5903651734897633214476) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 936831191234363414) (lf 1728691) (lf 1728691))) (node (node (lf 52231030431767) (lf 981883683739484212) (lf 52231030431767) (lf 52231030431767)) (node (lf 12617973920) (lf 8264979113515059462196) (lf 12617973920) (lf 12617973920)) (node (lf 53332690034775) (lf 8191291194421656813580) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548160517701820) (lf 8117306070738196004896) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 8191201133424225517600) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 1135009369739460666) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940559313576148996) (lf 9150620987438333214772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 122610245099679) (lf 5903633721598635327502) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 11476770955) (lf 3391803) (lf 999900278654697520) (lf 11476770955)) (node (lf 15637749927) (lf 1008893184392282140) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 8412697199984778100822) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563297027211302) (lf 8117504219226196017166) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161207443) (lf 3482023) (lf 1044956066809086014) (lf 14161207443)) (node (lf 11215841098488869093392) (lf 9150359766565317345310) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352149) (lf 1130524463755657252) (lf 14564352149) (lf 14564352149)) (node (lf 15906480301) (lf 891794094777942036) (lf 15906480301) (lf 15906480301))) (node (node (lf 981886983751221386) (lf 1116979577059786757) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 8265105209906579554348) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 8117288045344570212364) (lf 136904298930329) (lf 136904298930329)) (node (lf 991351) (lf 8560009910810986151962) (lf 991351) (lf 991351)))) (node (node (node (lf 1089541) (lf 3277077) (lf 7969930276531855818784) (lf 1089541)) (node (lf 12013838499) (lf 136348368306254) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 9298122885732774887482) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510321753) (lf 693632412101591054) (lf 6510321753) (lf 6510321753))) (node (node (lf 95117487743115) (lf 3375437) (lf 1044943972181000240) (lf 95117487743115)) (node (lf 11745452171) (lf 981880382318559260) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 9298185953719744233562) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016103) (lf 6936669407425293664276) (lf 16712016103) (lf 16712016103))) (node (node (lf 10256777027746147745798) (lf 3473789) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 8043699237328807100446) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269451923604) (lf 639588116121894924) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 15973843152) (lf 6936669408524805292054) (lf 15973843152) (lf 15973843152))) (node (node (lf 51131384602653) (lf 1026915279751708679) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126003273486385306) (lf 8043591159733843034158) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029675210) (lf 891789696731316236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 8117396139432208695322) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1630343) (lf 3277089) (lf 7231952429390097743908) (lf 1630343)) (node (lf 125906229469349) (lf 1008926172224684122) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 1008918473160114252) (lf 7047094345) (lf 7047094345)) (node (lf 123709890896033) (lf 8191093037137563779086) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 711647915559436422) (lf 3277145) (lf 8191345261806441168952) (lf 711647915559436422)) (node (lf 90673421238057828838834188) (lf 1135009369000722460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929432590) (lf 846753702403866636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13355938164704931299370) (lf 8117288049742616723476) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5972959257) (lf 95666571690012) (lf 5972959257) (lf 5972959257)) (node (lf 103915996881045) (lf 8412724190796216795166) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 7305577262904345001996) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007267) (lf 8191102048734865047574) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165847) (lf 1026916381478387758) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980091067) (lf 8265123225404600696878) (lf 16980091067) (lf 16980091067)) (node (lf 15101305051) (lf 8191201122429109239820) (lf 15101305051) (lf 15101305051)) (node (lf 2056379) (lf 8117504225823265783834) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646725) (lf 3178801) (lf 846767993437683750) (lf 1646725)) (node (lf 15503515811) (lf 1035953267547095140) (lf 15503515811) (lf 15503515811)) (node (lf 6107553867) (lf 9298276018015710412876) (lf 6107553867) (lf 6107553867)) (node (lf 107598678076773038304280644) (lf 846754799432466446) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715087) (lf 3457381) (lf 8191345264005464424508) (lf 10805715087)) (node (lf 34637770743847) (lf 1117012562409111580) (lf 34637770743847) (lf 34637770743847)) (node (lf 1008921229187940496) (lf 1130524462816133142) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941613) (lf 990873288056373268) (lf 1941613) (lf 1941613))) (node (node (lf 50029725442067) (lf 138547525812252) (lf 50029725442067) (lf 50029725442067)) (node (lf 135252279705766) (lf 9150395803058917769260) (lf 135252279705766) (lf 135252279705766)) (node (lf 12691900407449987498056) (lf 6789095450437302304780) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121131109) (lf 8191237156723686408214) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572064459407374) (lf 1116991672560844852) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1507488) (lf 8265060178308352278580) (lf 1507488) (lf 1507488)) (node (lf 6510338135) (lf 8191345237617185357836) (lf 6510338135) (lf 6510338135)) (node (lf 909375) (lf 7674593220167616217120) (lf 909375) (lf 909375))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 936836688792502304) (lf 1597573)) (node (lf 53328528793629) (lf 1008918475643289676) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758931139) (lf 8486421110491804434490) (lf 13758931139) (lf 13758931139)) (node (lf 123160269340830) (lf 6936651389728249266190) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624270987) (lf 3522875) (lf 990895278289027120) (lf 13624270987)) (node (lf 1400875) (lf 810742494416699420) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 8486511197877514797142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805324288167) (lf 8191345238716696985614) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1220629) (lf 3506547) (lf 8560262135479863541828) (lf 1220629)) (node (lf 3959857203) (lf 9150368773764572102686) (lf 3959857203) (lf 3959857203)) (node (lf 14832836757) (lf 138002668585022) (lf 14832836757) (lf 14832836757)) (node (lf 7449927727) (lf 999880487445446676) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129505521691) (lf 1134993976442454046) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 8412697176895033917484) (lf 16711622825) (lf 16711622825)) (node (lf 12765570287955625000986) (lf 738667308863750156) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 974935) (lf 747682203760377882) (lf 974935) (lf 974935)))) (node (node (node (lf 565253) (lf 3227927) (lf 8191327234213792120864) (lf 565253)) (node (lf 8338730055520019054755) (lf 981902375437156438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 9298140900131284402234) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332287299617) (lf 8191048001141289992206) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918813498284261508) (lf 3359055) (lf 846777889176649784) (lf 918813498284261508)) (node (lf 1417261) (lf 1116988373152940060) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9150612004428334268512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241481) (lf 8117261028144852451348) (lf 15638241481) (lf 15638241481))) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286613) (lf 963857187447881758) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 7674485122781442850828) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 8117261029244364079126) (lf 958563) (lf 958563))) (node (node (lf 51131384569869) (lf 1116987274648551468) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 8264979110216524578862) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956382669815962) (lf 1044912086343614476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775325369) (lf 7305757414586021543962) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 598033) (lf 3309861) (lf 8117414159328276348964) (lf 598033)) (node (lf 8412526037914533249156) (lf 1117012563415990362) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 8265105227498765598796) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976714764448) (lf 8191102044336818536462) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1187857) (lf 3391835) (lf 891816085010497596) (lf 1187857)) (node (lf 103915460010125) (lf 1026932871938015260) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1130524462145044492) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941707) (lf 6936714443421567451156) (lf 1941707) (lf 1941707))) (node (node (lf 12416393367) (lf 102263641554972) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 9150611968144450551838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 8191020978444014092300) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 999881586956959766) (lf 2023651) (lf 2023651))) (node (node (lf 17044242358287) (lf 1135002772535476270) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 9150593962542034059310) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 990868890009976844) (lf 16980353243) (lf 16980353243)) (node (lf 8389501021) (lf 8560262112390119358490) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1384601) (lf 3309873) (lf 7674692302657953431590) (lf 1384601)) (node (lf 2751782949) (lf 1135032459483644004) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 1117010363385823310) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132901) (lf 8117414147233648443406) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14027071633) (lf 3408231) (lf 990899676335603774) (lf 14027071633)) (node (lf 91277957943850287122169870) (lf 1117015860944044060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 1130491477735243802) (lf 6107586579) (lf 6107586579)) (node (lf 8389501005) (lf 828743699457835028) (lf 8389501005) (lf 8389501005))) (node (node (lf 85232590831888008332066826) (lf 837756401035460638) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135251876954262) (lf 8412553061706957799468) (lf 135251876954262) (lf 135251876954262)) (node (lf 12691900407449987383320) (lf 7969687071156861091852) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7852564533) (lf 8191327228716233981974) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357582479) (lf 918836587491065914) (lf 88521357582479) (lf 88521357582479)) (node (lf 5033746499) (lf 1135006070466002996) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 5903624714399380570126) (lf 6376087639) (lf 6376087639)) (node (lf 1024097) (lf 87965091364896) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1044923081460006944) (lf 1597575)) (node (lf 15100813471) (lf 1135019265209892940) (lf 15100813471) (lf 15100813471)) (node (lf 125907840344261) (lf 981886979388588090) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051153) (lf 7969669057857863204878) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1155085) (lf 3195205) (lf 120952453578800) (lf 1155085)) (node (lf 3020251147) (lf 1026915279751708700) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 9298185951520720978006) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394278) (lf 6936651393026784149524) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182836929063844724740) (lf 3424633) (lf 8191345269503022563398) (lf 10182836929063844724740)) (node (lf 1482931) (lf 8264952079822667284510) (lf 1482931) (lf 1482931)) (node (lf 16443482309) (lf 1130524467245318232) (lf 16443482309) (lf 16443482309)) (node (lf 1958119) (lf 8117540251321749930004) (lf 1958119) (lf 1958119))) (node (node (lf 33537051025421) (lf 810742499986800684) (lf 33537051025421) (lf 33537051025421)) (node (lf 11584834534455804051482) (lf 9150593961442522431532) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610379350227) (lf 8117306059743079727116) (lf 122610379350227) (lf 122610379350227)) (node (lf 2040055) (lf 846761396367917082) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1613957) (lf 3375389) (lf 8560036937906308562980) (lf 1613957)) (node (lf 55528894341157) (lf 1117010363385823237) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 9298167921729048674362) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212121) (lf 6936696425724523053070) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1171471) (lf 3490127) (lf 972878680487870520) (lf 1171471)) (node (lf 26941055082509) (lf 1026919677798285340) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 9298276029010826690656) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150634525732254580904) (lf 6125039689778361270292) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1677910037) (lf 3506559) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 1134993975838097438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 5682263784414951669772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 720658406972850198) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736230924) (lf 810743599498428462) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 9298077843139431333934) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555816989) (lf 7969822179145682452492) (lf 53332555816989) (lf 53332555816989)) (node (lf 136904835801273) (lf 8191201130125690634266) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1106053) (lf 3309863) (lf 990882084149510180) (lf 1106053)) (node (lf 10846892702916925472774) (lf 1026943869403299936) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564335817) (lf 9150566957436944203852) (lf 14564335817) (lf 14564335817)) (node (lf 827491) (lf 936826793187737614) (lf 827491) (lf 827491))) (node (node (lf 5435957263) (lf 3539291) (lf 999902477678002236) (lf 5435957263)) (node (lf 1062944631225090188) (lf 123151745400860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632368042000) (lf 1130491476929937422) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958091) (lf 747678905225494548) (lf 1958091) (lf 1958091))) (node (node (lf 14563877013) (lf 123154362794012) (lf 14563877013) (lf 14563877013)) (node (lf 12416606375) (lf 9298275992726942973982) (lf 12416606375) (lf 12416606375)) (node (lf 9076798002144061571222) (lf 675616913140924428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 7969840199041750106134) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 918833288956182580) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 9150620984139798331438) (lf 4228341791) (lf 4228341791)) (node (lf 139103322218701) (lf 7969885229540465754124) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664395965) (lf 6125057710773940551712) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1138699) (lf 3473717) (lf 990883183661137958) (lf 1138699)) (node (lf 3288670245) (lf 1135043453861691397) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1135026961187029070) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229124) (lf 972855590743687182) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812111379) (lf 3309929) (lf 999907975236206654) (lf 1812111379)) (node (lf 96218677297294) (lf 1117019159478976540) (lf 96218677297294) (lf 96218677297294)) (node (lf 1728659) (lf 137999044558874) (lf 1728659) (lf 1728659)) (node (lf 2072813) (lf 8191183112428646236180) (lf 2072813) (lf 2072813))) (node (node (lf 120407194820747) (lf 963857190602063902) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511308765289616048152) (lf 7896125292435443646508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384921) (lf 6125039685380314759180) (lf 14564384921) (lf 14564384921)) (node (lf 16712114357) (lf 720660605996105754) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076311) (lf 1008908580038639674) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161600707) (lf 9298122882434240004148) (lf 14161600707) (lf 14161600707)) (node (lf 6376087583) (lf 6936642382528994508814) (lf 6376087583) (lf 6376087583)) (node (lf 3195139) (lf 828750296527601696) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 7674692299359418548256) (lf 548875)) (node (lf 999887088878043286) (lf 1116994971095728186) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 55530505150531) (lf 9298167918430513791028) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025195735) (lf 8117234003248553295886) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5033385995) (lf 3309881) (lf 882806686598234160) (lf 5033385995)) (node (lf 7046897705) (lf 86866653331484) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1135033558256894030) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273252903) (lf 7969885230639977381902) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161191059) (lf 3506539) (lf 999917870841004094) (lf 14161191059)) (node (lf 1071952929991475342) (lf 7895981169550786134046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14698569875) (lf 137999447212064) (lf 14698569875) (lf 14698569875)) (node (lf 15906676909) (lf 8117414150532183326740) (lf 15906676909) (lf 15906676909))) (node (node (lf 981871590588432522) (lf 1008893184392282119) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 2039993) (lf 1116987273641574444) (lf 2039993) (lf 2039993)) (node (lf 16711885001) (lf 7305631306099873546252) (lf 16711885001) (lf 16711885001)) (node (lf 16443547829) (lf 7969714100451206758426) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3260687) (lf 8117459193125526880288) (lf 1597587)) (node (lf 2617548835) (lf 123154228576334) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 8265105217603160948794) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338129) (lf 693632411162066958) (lf 6510338129) (lf 6510338129))) (node (node (lf 81000833945388945089052676) (lf 3227975) (lf 1044942872669356080) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 918829986595848220) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 9150593986731289870426) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282196222757233557544) (lf 6125012668180596998164) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1237015) (lf 3391869) (lf 8560289168072744091736) (lf 1237015)) (node (lf 1466531) (lf 8486340030305348829214) (lf 1466531) (lf 1466531)) (node (lf 990910679371776148) (lf 5682236762817187397644) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 130857723298000) (lf 5903651740395191353366) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 51129505521685) (lf 981879285692973100) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399583387) (lf 9298194935630231552044) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 8117315066942334484492) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121032793) (lf 6936804518712649908250) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1171591) (lf 3490079) (lf 999889283538354212) (lf 1171591)) (node (lf 99517145063587) (lf 1135024762768031830) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286981) (lf 9298194943326812946490) (lf 5973286981) (lf 5973286981)) (node (lf 123710025113761) (lf 8191075022739054264334) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 96217938927759) (lf 3473751) (lf 8117504242315940200504) (lf 96217938927759)) (node (lf 90671650296583557193433100) (lf 1026922976333217820) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232104501263) (lf 1022401787203895308) (lf 52232104501263) (lf 52232104501263)) (node (lf 909355) (lf 7305631310497920057364) (lf 909355) (lf 909355))) (node (node (lf 3825410069) (lf 94566925828124) (lf 3825410069) (lf 3825410069)) (node (lf 99517816152213) (lf 8265123216608507674654) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 6789068428839538032652) (lf 122610110881991) (lf 122610110881991)) (node (lf 13651122103079349665842) (lf 8191075027137100775446) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 52229017165851) (lf 963865986695086126) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 8265105211006091182126) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555702301) (lf 7674692288364302270476) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121530463204868280) (lf 8117450182627737239578) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1187973) (lf 3522861) (lf 8117540260117842952228) (lf 1187973)) (node (lf 11745435815) (lf 1117015861950873696) (lf 11745435815) (lf 11745435815)) (node (lf 5167996995) (lf 9298185946023162839116) (lf 5167996995) (lf 5167996995)) (node (lf 1859747) (lf 7305739393590442262542) (lf 1859747) (lf 1859747))) (node (node (lf 5436088337) (lf 3375461) (lf 8191291220809935880252) (lf 5436088337)) (node (lf 34637904994343) (lf 1117010363385823260) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432081) (lf 1022401787740766228) (lf 14027432081) (lf 14027432081)) (node (lf 2056363) (lf 81368021598228) (lf 2056363) (lf 2056363))) (node (node (lf 1269787) (lf 136347495137287) (lf 1269787) (lf 1269787)) (node (lf 12013854871) (lf 7527082324569524437036) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348809) (lf 6051225687487578062860) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 972859988790198294) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030431759) (lf 981883683873701940) (lf 52231030431759) (lf 52231030431759)) (node (lf 1540280) (lf 8486340042399976734772) (lf 1540280) (lf 1540280)) (node (lf 6510338139) (lf 8117540246923703418892) (lf 6510338139) (lf 6510338139)) (node (lf 9335178535360133824700) (lf 747685502295261216) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 8560136014899087638560) (lf 1138821)) (node (lf 1318945) (lf 112159246368844) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 9298194940028278063156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123160269373654) (lf 6051207674188580175886) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 13624254603) (lf 3440955) (lf 1044936275599491120) (lf 13624254603)) (node (lf 12416524453) (lf 1116979577059786780) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 8486484176279750525014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407277777095) (lf 8191291195521168441358) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013756563) (lf 3359091) (lf 1044957166320730174) (lf 12013756563)) (node (lf 1369121227842846736) (lf 9297933719155262193694) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832787653) (lf 120952923586608) (lf 14832787653) (lf 14832787653)) (node (lf 1957999) (lf 936830091722735636) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 1116979577932939294) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 9150548925446248644652) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 8191075021639542636556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147495) (lf 6936714446720102334490) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 106501) (lf 3293461) (lf 8117504229121800667168) (lf 106501)) (node (lf 11476983971) (lf 136348502523982) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8265123232001670463546) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510321745) (lf 7674539167076483022862) (lf 6510321745) (lf 6510321745))) (node (node (lf 112711552835723) (lf 3457357) (lf 990906273405468720) (lf 112711552835723)) (node (lf 12550758563) (lf 1008901980485435420) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 9150621008329054142554) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 693635710636474388) (lf 15638257865) (lf 15638257865))) (node (node (lf 10256777031044749778950) (lf 3506557) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1482805) (lf 8265060166213724373022) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 6936615359831718608908) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 15973810384) (lf 693636810148102166) (lf 15973810384) (lf 15973810384))) (node (node (lf 33537050976269) (lf 1026915282100977708) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224218816401005428890) (lf 8264952088618760306734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 972854491231944716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643491687329514818043960) (lf 8191183115727181119514) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 598023) (lf 3195173) (lf 8117396144929766834212) (lf 598023)) (node (lf 125906229502117) (lf 1026940570734198874) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 1117004865827618892) (lf 7047159881) (lf 7047159881)) (node (lf 123709622460577) (lf 6936723447322287325198) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 783705509597364358) (lf 3293529) (lf 8560280143281303289912) (lf 783705509597364358)) (node (lf 90673421238059478307602444) (lf 112155421147164) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 76972458229772) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 8191075026037589147668) (lf 1958125) (lf 1958125))) (node (node (lf 5973155865) (lf 98964972404764) (lf 5973155865) (lf 5973155865)) (node (lf 134702322458773) (lf 8486511167091189219358) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 7674512144379207122956) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 82467533226006) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121423) (lf 1116988374025961518) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 9150566940944269787182) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890977997) (lf 882782497342472204) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 8191291202118238208026) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253521) (lf 3211569) (lf 972868784883105830) (lf 1253521)) (node (lf 15503581351) (lf 1117018060839911524) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 981902372551442510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 107598678076773038304280612) (lf 7305757407988951777294) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14026940559) (lf 3506533) (lf 8560289152679581302844) (lf 14026940559)) (node (lf 34637770743823) (lf 1135026961187029020) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728595) (lf 1022439171270885398) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 999880487445331988) (lf 8389501029) (lf 8389501029))) (node (node (lf 50029725442059) (lf 774706006386376734) (lf 50029725442059) (lf 50029725442059)) (node (lf 135252279705750) (lf 9297969755648862617644) (lf 135252279705750) (lf 135252279705750)) (node (lf 12691792317210438467608) (lf 6936669403027247153164) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121131061) (lf 8191246163922941165590) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357615255) (lf 1116991672695062580) (lf 88521357615255) (lf 88521357615255)) (node (lf 12617973920) (lf 9150503893848021368884) (lf 12617973920) (lf 12617973920)) (node (lf 6510338127) (lf 8560280119092047478796) (lf 6510338127) (lf 6510338127)) (node (lf 778303) (lf 8117315077937450762272) (lf 778303) (lf 778303))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 972865486348337184) (lf 1138823)) (node (lf 10625756950164884619280) (lf 1008918475777507404) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 9150503897146556252218) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610177982622) (lf 675618013592076302) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 11476885643) (lf 3211583) (lf 999902477677985840) (lf 11476885643)) (node (lf 3154485291) (lf 837764092583575580) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 9150593984532266614870) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 29139004465171) (lf 3252619) (lf 8191345268403510935620) (lf 29139004465171)) (node (lf 3557187603) (lf 9297942726354516951070) (lf 3557187603) (lf 3557187603)) (node (lf 16443449541) (lf 138003205521470) (lf 16443449541) (lf 16443449541)) (node (lf 909391) (lf 8117459186528457113620) (lf 909391) (lf 909391))) (node (node (lf 15944730714125) (lf 1134993976576671774) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 9150566939844758159404) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287955624935450) (lf 7231862344203410636812) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 7986798679) (lf 747682204699901978) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1155205) (lf 3277079) (lf 8560262115688654241824) (lf 1155205)) (node (lf 1351717) (lf 981902375571374166) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 8412724206189379584058) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 6510288929) (lf 6051252710184853962766) (lf 6510288929) (lf 6510288929))) (node (node (lf 7527046280383705464964) (lf 3408207) (lf 7969840217733447778360) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1135002771930857500) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 9298185957018279116896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241449) (lf 8191048004439824875540) (lf 15638241449) (lf 15638241449))) (node (node (lf 14429708439) (lf 3408255) (lf 14429708439) (lf 14429708439)) (node (lf 31339638464533) (lf 981871586225799198) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 7969633027961332547596) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 8191048005539336503318) (lf 958547) (lf 958547))) (node (node (lf 85837127663781805736280084) (lf 1135001673023848492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 9150422825756193669166) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 6936804511016068513804) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 7674692296060883664922) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 598041) (lf 3211559) (lf 8191201135623248773156) (lf 598041)) (node (lf 8412526040113556504708) (lf 1135026961791287386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 9150548943038434689100) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976714698912) (lf 846754799298150414) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1140973581) (lf 3440987) (lf 936852081955291196) (lf 1140973581)) (node (lf 130304812884133) (lf 1117004865827602460) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553310987325458780586000) (lf 999876089734742028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941675) (lf 738671706910261268) (lf 1941675) (lf 1941675))) (node (node (lf 14563877015) (lf 112159112134684) (lf 14563877015) (lf 14563877015)) (node (lf 9002839869819446395028) (lf 9298185920734395400222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 8559955859918876213260) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 8117396137233185439766) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870935) (lf 1135002771930857479) (lf 34636696870935) (lf 34636696870935)) (node (lf 1135011022429913260) (lf 9298167915131978907694) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103053766861) (lf 999876089398935564) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389369917) (lf 8191345245313766752282) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1646745) (lf 3375413) (lf 8117414160427787976742) (lf 1646745)) (node (lf 3288670247) (lf 1117019160485757030) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 1135024762163740750) (lf 14698504387) (lf 14698504387)) (node (lf 134705812644037) (lf 8191201123528620867598) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 936836693155233932) (lf 3424615) (lf 999906875724562494) (lf 936836693155233932)) (node (lf 91277957943849737030778894) (lf 1135030259721961500) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 137999044444186) (lf 1761491) (lf 1761491)) (node (lf 8389500973) (lf 7674674278363839266836) (lf 8389500973) (lf 8389500973))) (node (node (lf 102815008776339) (lf 837756401169678366) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 8486340038001930223660) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 8117261023746805940236) (lf 15101272279) (lf 15101272279)) (node (lf 16980582645) (lf 8191345243114743496726) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326807) (lf 918836587625283642) (lf 122606352326807) (lf 122606352326807)) (node (lf 13356277955) (lf 8043744285419708792884) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938719) (lf 6124985643284297842702) (lf 52232909938719) (lf 52232909938719)) (node (lf 991329) (lf 936836688792387616) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1204363) (lf 3260685) (lf 7305793446681575456800) (lf 1204363)) (node (lf 15100813465) (lf 1135019265344110668) (lf 15100813465) (lf 15100813465)) (node (lf 15369576645) (lf 1035930175722340410) (lf 15369576645) (lf 15369576645)) (node (lf 6510338141) (lf 8117243010447808053262) (lf 6510338141) (lf 6510338141))) (node (node (lf 24740957888523) (lf 3227973) (lf 122052099424304) (lf 24740957888523)) (node (lf 3959808043) (lf 1035922479140667420) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 9150621006130030886998) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870067985174806694) (lf 675621312126959636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182836931263069331460) (lf 3449251) (lf 8117540284307098763344) (lf 10182836931263069331460)) (node (lf 12550840499) (lf 9150395795362336374814) (lf 12550840499) (lf 12550840499)) (node (lf 14832672917) (lf 999920070199853148) (lf 14832672917) (lf 14832672917)) (node (lf 1958063) (lf 8191327227616722354196) (lf 1958063) (lf 1958063))) (node (node (lf 51129237069837) (lf 837764097616855084) (lf 51129237069837) (lf 51129237069837)) (node (lf 11584834534455803985946) (lf 9298167914032467279916) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610379350219) (lf 8191093036038052151308) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577781975) (lf 84666556481562) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 122887) (lf 3391773) (lf 828752495148138532) (lf 122887)) (node (lf 88253503491431971867082756) (lf 1117010364258517078) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 8486529196882861523002) (lf 5436416071) (lf 5436416071)) (node (lf 123710025212113) (lf 720654009865863182) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 43433863667727) (lf 3211601) (lf 990893079265787960) (lf 43433863667727)) (node (lf 59926672416805) (lf 1035926877187244060) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523106831) (lf 9298276031209849946212) (lf 44535523106831) (lf 44535523106831)) (node (lf 893027) (lf 720657307461222420) (lf 893027) (lf 893027))) (node (node (lf 2214797335) (lf 3539327) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593222676) (lf 8043744273325080887326) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 5903624713299868942348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 6936696430122569564182) (lf 974899) (lf 974899))) (node (node (lf 1302559) (lf 837765197128482862) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 963865983540903982) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 8117396131735627300876) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531563521933528) (lf 936833390257618970) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1187975) (lf 3375405) (lf 999889283538468900) (lf 1187975)) (node (lf 88859811084653856798556166) (lf 1035951068523839584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 9298140910026889052236) (lf 15638077641) (lf 15638077641)) (node (lf 843875) (lf 990869989521489934) (lf 843875) (lf 843875))) (node (node (lf 2214731789) (lf 3318163) (lf 8191237177614407335996) (lf 2214731789)) (node (lf 1062952877763674252) (lf 136347495546908) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 78071969857550) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958059) (lf 6789149498030877360148) (lf 1958059) (lf 1958059))) (node (node (lf 12416458905) (lf 125353251864604) (lf 12416458905) (lf 12416458905)) (node (lf 12416606359) (lf 8264925065921484406828) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 675616914080448524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 8117414151631694954518) (lf 2056371) (lf 2056371))) (node (node (lf 52231030431771) (lf 98964972617780) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 9298194936729743179822) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 8117459182130410602508) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 738678303040503840) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1006739467) (lf 3178809) (lf 999890383050096678) (lf 1006739467)) (node (lf 3825541157) (lf 1135043454465704056) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140427) (lf 1117015860944044110) (lf 51132727140427) (lf 51132727140427)) (node (lf 9003074085041039229092) (lf 990869989521604622) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812127763) (lf 3359083) (lf 972891874627551294) (lf 1812127763)) (node (lf 130853629149350) (lf 1135033558256893980) (lf 130853629149350) (lf 130853629149350)) (node (lf 14698602707) (lf 1130522264061280282) (lf 14698602707) (lf 14698602707)) (node (lf 1941709) (lf 8560117993903508357140) (lf 1941709) (lf 1941709))) (node (node (lf 120409073901723) (lf 963857190736281630) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515701) (lf 8412634126500250615852) (lf 1515701) (lf 1515701)) (node (lf 136904298930391) (lf 720652909414711308) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549861) (lf 6789122479731647971354) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076303) (lf 1008908580172857402) (lf 122606218076303) (lf 122606218076303)) (node (lf 8338874188302428700867) (lf 8265123228703135580212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376054863) (lf 666610814337318926) (lf 6376054863) (lf 6376054863)) (node (lf 3227907) (lf 7969822190140798730272) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 7969840204539308245024) (lf 286739)) (node (lf 999887088878043278) (lf 1116994971229945914) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 55530505183301) (lf 9150611980239078457396) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195679) (lf 8191020979543525720078) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 9597722763) (lf 3326265) (lf 972878680487821360) (lf 9597722763)) (node (lf 11342766245) (lf 963857187447488540) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1135043453861691470) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798918) (lf 8117459183229922230286) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403111059) (lf 3539307) (lf 1044953867785797694) (lf 10403111059)) (node (lf 26941189365801) (lf 8264916051025648255006) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832836819) (lf 1130524463487221792) (lf 14832836819) (lf 14832836819)) (node (lf 16980484301) (lf 8191201126827155750932) (lf 16980484301) (lf 16980484301))) (node (node (lf 981886983952621714) (lf 1008893187010068510) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622825) (lf 1135001672419491884) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 7674566187574735667212) (lf 16711884953) (lf 16711884953)) (node (lf 2007221) (lf 8117288053041151606810) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3195157) (lf 8191246169420499304480) (lf 1597603)) (node (lf 11208532131) (lf 123154362794062) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 8486466146488078221370) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332689952801) (lf 6789095451536813932558) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017446539126980612) (lf 3260743) (lf 936857579513495600) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 95662746484764) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 9298167939321234718810) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257893) (lf 693635709696950292) (lf 15638257893) (lf 15638257893))) (node (node (lf 10256524826167014998022) (lf 3416479) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466515) (lf 9150422816960100646942) (lf 1466515) (lf 1466515)) (node (lf 1098999269854691476) (lf 5903597691702104670220) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 15973843176) (lf 693636809208578070) (lf 15973843176) (lf 15973843176))) (node (node (lf 33537319477261) (lf 1008900883457245228) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126003273486450858) (lf 9298276000423524368428) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610245001371) (lf 846753699786522636) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121032761) (lf 828746997992718362) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1237127) (lf 3522847) (lf 1044925280483147812) (lf 1237127)) (node (lf 99517413499043) (lf 1135024762163740679) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 9298276008120105762874) (lf 7047028805) (lf 7047028805)) (node (lf 123709890961617) (lf 738668408375377934) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938911371) (lf 3178841) (lf 8117540271112959230008) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 1035930175722176540) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 1022405085738827788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811051) (lf 7674566191972782178324) (lf 811051) (lf 811051))) (node (node (lf 5972893717) (lf 94567060045852) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447573) (lf 9150566932148176764958) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653084887) (lf 6936642381429482881036) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023669) (lf 738672806421889046) (lf 2023669) (lf 2023669))) (node (node (lf 18144022421519) (lf 981880385204600878) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107381) (lf 9150548926545760272430) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057693) (lf 7969840193544191967244) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072827) (lf 8191237158922709663770) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253509) (lf 3408175) (lf 8191327236412815376420) (lf 1253509)) (node (lf 15503532199) (lf 1135030260326170720) (lf 15503532199) (lf 15503532199)) (node (lf 6107537483) (lf 9150621000632472748108) (lf 6107537483) (lf 6107537483)) (node (lf 1876069) (lf 7969822180245194080270) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 3391845) (lf 8191327249606954909756) (lf 5436219409)) (node (lf 26941189316623) (lf 1135024762163740700) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 1022405086275698708) (lf 15101206729) (lf 15101206729)) (node (lf 1663147) (lf 891794094777827348) (lf 1663147) (lf 1663147))) (node (node (lf 32437673631771) (lf 136348502523932) (lf 32437673631771) (lf 32437673631771)) (node (lf 16577257623) (lf 7896017206044386557996) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 6125012663782550487052) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 990874387568115734) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 1008905281503756340) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12617973920) (lf 9150422829054728552500) (lf 12617973920) (lf 12617973920)) (node (lf 53332690034719) (lf 8191327223218675843084) (lf 53332690034719) (lf 53332690034719)) (node (lf 974911) (lf 6936723457217891975200) (lf 974911) (lf 974911))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 882793492458749984) (lf 1204357)) (node (lf 18144022470681) (lf 963882479503720524) (lf 18144022470681) (lf 18144022470681)) (node (lf 11953940561512800755716) (lf 9298276004821570879540) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1008928926708973726) (lf 6124994650483552600078) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 10403045515) (lf 3473723) (lf 103358254252080) (lf 10403045515)) (node (lf 15637749925) (lf 1134993975837704220) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 9150566962934502342742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 8117540248023215046670) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161240211) (lf 3424627) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 1369121227708629008) (lf 7895990176750040891422) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832836805) (lf 1130524465097834552) (lf 14832836805) (lf 14832836805)) (node (lf 909415) (lf 972858889278570516) (lf 909415) (lf 909415))) (node (node (lf 18143888236557) (lf 1116979577059786759) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614280873) (lf 9298122878036193493036) (lf 136901614280873) (lf 136901614280873)) (node (lf 1794139) (lf 8560009903114404757516) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 8117306067439661121562) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 172037) (lf 3162391) (lf 8191291205416773091360) (lf 172037)) (node (lf 12013854883) (lf 138547391594574) (lf 12013854883) (lf 12013854883)) (node (lf 963880284776317062) (lf 8486484160886587736122) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6510321697) (lf 7969687072256372719630) (lf 6510321697) (lf 6510321697))) (node (node (lf 112711552868493) (lf 3490125) (lf 990910671452045360) (lf 112711552868493)) (node (lf 12550758539) (lf 1026916379263352860) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 9298194960918998990938) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257833) (lf 7674539170375017906196) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 29140480991253) (lf 9150503881753393463326) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 639588117061419020) (lf 1761367) (lf 1761367)) (node (lf 15839592656) (lf 7674539171474529533974) (lf 15839592656) (lf 15839592656))) (node (node (lf 51129237020685) (lf 1116987274514333740) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126002723126591642) (lf 9150395804158429397038) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 990868890009862156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456473) (lf 846761396502233114) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598021) (lf 3227941) (lf 846766894060372004) (lf 598021)) (node (lf 6641602578041397330052) (lf 1026940570868416602) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 1135019264605536332) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714764496) (lf 7305658328797149446158) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783713206245908614) (lf 3342681) (lf 8560289150480558047288) (lf 783713206245908614)) (node (lf 103915460059301) (lf 981896874993221660) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 972854491970469900) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 8560009907512451268628) (lf 1941731) (lf 1941731))) (node (node (lf 10268893333) (lf 98965106622492) (lf 10268893333) (lf 10268893333)) (node (lf 6936804533563976614036) (lf 9150593953745941037086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 7969660049559096819724) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 936831191234248726) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 1116988374160179246) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058221) (lf 9298140893534214635566) (lf 12685058221) (lf 12685058221)) (node (lf 139103322218715) (lf 936825693676224524) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566573) (lf 8117540254620284813338) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1384593) (lf 3244337) (lf 990883183661023270) (lf 1384593)) (node (lf 8486285992611741450374) (lf 1117018059967332359) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1008923970718318670) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076771388835266596) (lf 7674692289463813898254) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805715085) (lf 3539301) (lf 891820483057057854) (lf 10805715085)) (node (lf 34637770711055) (lf 1026943867054456860) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 1130525562327777302) (lf 6107619411) (lf 6107619411)) (node (lf 7315693645) (lf 1044916484390125588) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738724379) (lf 783713205641134110) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986675349635222) (lf 8043618180232095678508) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691900407449987498008) (lf 693631312589963276) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389566565) (lf 8191291199919214952470) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615247) (lf 1135006071070359604) (lf 88521357615247) (lf 88521357615247)) (node (lf 1597507) (lf 9298077846437966217268) (lf 1597507) (lf 1597507)) (node (lf 6510338079) (lf 5534689832924518449166) (lf 6510338079) (lf 6510338079)) (node (lf 1720439936224313406) (lf 8191102054232423186464) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 990879885126254624) (lf 1204359)) (node (lf 10805829785) (lf 1117004866700378188) (lf 10805829785) (lf 10805829785)) (node (lf 15369543875) (lf 9298077849736501100602) (lf 15369543875) (lf 15369543875)) (node (lf 1843297) (lf 7305586271203111387150) (lf 1843297) (lf 1843297))) (node (node (lf 13624369291) (lf 3350935) (lf 114354578505776) (lf 13624369291)) (node (lf 3020251171) (lf 918828887084204060) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301387) (lf 9298167937122211463254) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143297191) (lf 675621311187435540) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 3375481) (lf 8117540278809540624454) (lf 29139004497941)) (node (lf 3959840803) (lf 6862999530218191224862) (lf 3959840803) (lf 3959840803)) (node (lf 14564237461) (lf 138003473989694) (lf 14564237461) (lf 14564237461)) (node (lf 909359) (lf 7969930269934786052116) (lf 909359) (lf 909359))) (node (node (lf 33537051025429) (lf 783720902088310828) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 12765561280206010400794) (lf 7674584201973245181964) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130791) (lf 8117315074638915878938) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1220741) (lf 3293463) (lf 8191345248612301635616) (lf 1220741)) (node (lf 29140078338083) (lf 1008923973201428566) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575395639430) (lf 8486511182484352008250) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6510223393) (lf 6125039686479826386958) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828891447050372) (lf 3440975) (lf 8191201146618365050936) (lf 918828891447050372)) (node (lf 26941055131661) (lf 837768490630152220) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9150621011627589025888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016073) (lf 8559982885914686996500) (lf 16712016073) (lf 16712016073))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 1008893184392675358) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 8117206980551277395980) (lf 52232641470535) (lf 52232641470535)) (node (lf 958515) (lf 6051252714582900473878) (lf 958515) (lf 958515))) (node (node (lf 85837127663781805736280076) (lf 1135001673158066220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 9297996778346138517550) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817037) (lf 828739301411323916) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238713) (lf 7969840201240773361690) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 598057) (lf 3227943) (lf 936838887815757860) (lf 598057)) (node (lf 8412526040113757855876) (lf 1135026961925505114) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 9298122895628379537484) (lf 14027399365) (lf 14027399365)) (node (lf 1013431976446263456) (lf 78069486714894) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2214731791) (lf 3473755) (lf 972880879511126076) (lf 2214731791)) (node (lf 130304812884109) (lf 1135019264605519900) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 1130525561656688652) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958115) (lf 7231862348601457147924) (lf 1958115) (lf 1958115))) (node (node (lf 10805780629) (lf 119855693643804) (lf 10805780629) (lf 10805780629)) (node (lf 9002857884217955877012) (lf 9150620975343705309214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 5682272791614206427148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 846759197478977558) (lf 2023603) (lf 2023603))) (node (node (lf 52228882915351) (lf 1135002772669693998) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576082975) (lf 9150611976940543574062) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305037) (lf 8117450174931155845132) (lf 15101305037) (lf 15101305037)) (node (lf 68726792364093) (lf 8560280126788628873242) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1646761) (lf 3391797) (lf 8191201136722760400934) (lf 1646761)) (node (lf 3825541159) (lf 1135033558861054054) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1008926169741606990) (lf 14698504331) (lf 14698504331)) (node (lf 134705812644005) (lf 882783596854099982) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1204243) (lf 3457383) (lf 936857579513495614) (lf 1204243)) (node (lf 96218744414351) (lf 1117018059967332380) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794259) (lf 1130504671874973722) (lf 1794259) (lf 1794259)) (node (lf 7315497005) (lf 7969822183543728963604) (lf 7315497005) (lf 7315497005))) (node (node (lf 120407194820755) (lf 86870344712222) (lf 120407194820755) (lf 120407194820755)) (node (lf 1405154423310975000) (lf 9150422824656682041388) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 8191048000041778364428) (lf 14564384969) (lf 14564384969)) (node (lf 16712114405) (lf 8560289131788860375062) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326799) (lf 102263641718842) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624713411) (lf 8265105214304626065460) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 666610813397794830) (lf 6376087631) (lf 6376087631)) (node (lf 211114555015264) (lf 990879885126139936) (lf 211114555015264) (lf 211114555015264))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 8117450185926272122912) (lf 1335435)) (node (lf 15100813457) (lf 117656670355534) (lf 15100813457) (lf 15100813457)) (node (lf 15369609413) (lf 1116994970222968890) (lf 15369609413) (lf 15369609413)) (node (lf 53332690018385) (lf 8191029986742780477454) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 24740957921293) (lf 3260741) (lf 127550328651824) (lf 24740957921293)) (node (lf 11745468587) (lf 1116987273641295900) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 9298194958719975735382) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 8117243013746342936596) (lf 1908841) (lf 1908841))) (node (node (lf 12147925139) (lf 3187075) (lf 8191327260602071187536) (lf 12147925139)) (node (lf 12148170915) (lf 9297969747952281223198) (lf 12148170915) (lf 12148170915)) (node (lf 16443482261) (lf 1130525567025397852) (lf 16443482261) (lf 16443482261)) (node (lf 16040911023) (lf 8560262109091584475156) (lf 16040911023) (lf 16040911023))) (node (node (lf 51131384569883) (lf 837764097751072812) (lf 51131384569883) (lf 51131384569883)) (node (lf 11584825526706189451290) (lf 9150611975841031946284) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610379350171) (lf 8560027917512914272268) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023655) (lf 972862187813339162) (lf 2023655) (lf 2023655)))) (node (node (node (lf 188423) (lf 3490077) (lf 90164114620452) (lf 188423)) (node (lf 88255274378863047984037892) (lf 1117010363385823239) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 9150611983537613340730) (lf 5973286983) (lf 5973286983)) (node (lf 123710025212065) (lf 7305631307199385174030) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 81604190059559036492267526) (lf 3244369) (lf 999900278654746680) (lf 81604190059559036492267526)) (node (lf 33538393350157) (lf 1116991671687872540) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784527) (lf 9298276032309361573990) (lf 52232238784527) (lf 52232238784527)) (node (lf 893003) (lf 6789122476433113088020) (lf 893003) (lf 893003))) (node (node (lf 3825410071) (lf 3309953) (lf 3825410071) (lf 3825410071)) (node (lf 101716973740197) (lf 8265105202209998159902) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 6051198665889813790732) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 720658407912374294) (lf 811091) (lf 811091))) (node (node (lf 18144022454295) (lf 837765197262700590) (lf 18144022454295) (lf 18144022454295)) (node (lf 33538661785629) (lf 1008901980485697582) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 8191183108030599725068) (lf 51133398229021) (lf 51133398229021)) (node (lf 1121531563521933496) (lf 972862187813453850) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253511) (lf 3391789) (lf 1044925280483262500) (lf 1253511)) (node (lf 10847144904496058220550) (lf 1117015860944044037) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143177) (lf 9150593979034708475980) (lf 15638143177) (lf 15638143177)) (node (lf 1876195) (lf 999877188910448654) (lf 1876195) (lf 1876195))) (node (node (lf 3288473613) (lf 3375457) (lf 7969885255928744820796) (lf 3288473613)) (node (lf 1062952877763625100) (lf 138546787237916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432137) (lf 990869989991612430) (lf 14027432137) (lf 14027432137)) (node (lf 1859787) (lf 747678906165018644) (lf 1859787) (lf 1859787))) (node (node (lf 14563942553) (lf 125353386082332) (lf 14563942553) (lf 14563942553)) (node (lf 12416508055) (lf 9150368781461153497132) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061472918) (lf 8117243009348296425484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 8191201127926667378710) (lf 1859795) (lf 1859795))) (node (node (lf 34636696838159) (lf 98965106835508) (lf 34636696838159) (lf 34636696838159)) (node (lf 1432179320012783646) (lf 9298276001523035996206) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1135030266232520908) (lf 7969930265536739541004) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054703804) (lf 6936714450018637217824) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1812045835) (lf 3211577) (lf 8191291208715307974694) (lf 1812045835)) (node (lf 7046766629) (lf 1135043453861691399) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 1135030259721961550) (lf 51132458688581) (lf 51132458688581)) (node (lf 8707908163813707907236) (lf 999877188910563342) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10134659219) (lf 3391851) (lf 990906273405468734) (lf 10134659219)) (node (lf 1071952929991475342) (lf 1135043453861691420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134467) (lf 1130524463084568602) (lf 14430134467) (lf 14430134467)) (node (lf 1941677) (lf 846758097967349780) (lf 1941677) (lf 1941677))) (node (node (lf 120409073868947) (lf 981871589111578654) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 9150503889449974857772) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509721) (lf 6789122472035066576908) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072821) (lf 6936696432321592819738) (lf 2072821) (lf 2072821))) (node (node (lf 122606218043535) (lf 1026922978548154426) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 9150566944242804670516) (lf 1613893) (lf 1613893)) (node (lf 52232641437727) (lf 7231790287708884205582) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260675) (lf 8117396142730743578656) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p34978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c37d86fd0df2303c5f68c070b7a48c41d581650b2948d63538726a4671f2c1d552318ede1bc4468880b124648543ec522f8e9e0e9a916c2a3079248ae3e5922986460e9a913c77f0fbd489640488d8a4471f2c9114805900a2c72911c5b50fb9488649388d2a43f11dc90d521d812e05fc90dc47500514866239846f005145e68bc88d2a42f00940c25215878a2afa909d20b126d484619183aea41f198c3328028a41b13f430585b2a40f24ac8adc90b1159176e2ed915aa4071e4c5fc51ff850a09fc82450238f96219e3bf83cb0fbd20160b48abe8d170aa418044c38f4204d41b642bd8d9a1b5c36c86dd0e1a0af414582870986303c901868b204620145f3886716d61c745d7829504ce0c8c60591ff074e19745ff83b1157e17043ec8923101623f436591f588d62fc28a1c5e10bee17f45ff8bf902fa450a402c68b057a0f644025023857a1a2c2618c0f0dba1b3437a8b6b20461c741e48baf07b22f9a345c6cd0dae0af414582870986303c36e868b0dea1bb43798b6b180e2fb416d867f09461cba345c2bd23ea130c607828b0e1a1b7436682590fe6300c38e871b0e5e2ebc5f88c0b09c22fb4231868b053a0a545f38b6b10cf0f24811468b8cba1b2c47f880310ce23cc49a82f50d1613143f752038ece1dbc33e8c06a3fb0db43b1856089870af436e86cd240e0af426191f58f22099c60544c3a3fa130a402c265175d130e15e8287051647d460386f10cb61c3412c826504ce2ebc605829524062f9c1ec91e90fde24d449b8803100a23fc47a86cb0d16130c5f852038646480a8fecbf10bee47f45ff520b923a23d2903cb6b07a6408a15ec2bd0e3a2eba901c6dd0db20f2c1d3513fa27e1b2a8f8c4270d15231647b890b11890af69018bff057a0b062fb8bf0857b2fc49018bff08d647c411782270e1a096438d8c0b0cba1e449038b6b052a0af41608be7240b1c3436e86d907960ebc6078abf02ca170437a859510d31b2c46b82f19216240a160c3b1240a2afa15ec2950e1a48245f383d90fde24d449c8803100e23fc43486cb05e20b0415e904ea4131b7436c83a6a40f1c6c605870d0dba1b3416c8791157e0ec490283c917cd481614e83d902de45b68b687eea407480c38d8c0aa4071e4434191f1004e27b490185e117e217f43018bf9163a1e8427e81352402156c2298430a40719748f8822f0e1a1b3412c871d175e2fc48ff87ef126e24e4402880711ea21a445c86890d161a7c211842717f2480458e80bd05ea1b2426484cf0e5d47d636b86cd23e9480627e87a10c1604d42b051ff8dba1b641ee83d9163a2f9c0be83aea3fb2fc436d86d90bc217b42fe8c0317f2173c27e85aaa3f71dfc2e987dca3f31dfc60751f18e3a47c28fbc5d90efe1f728fac77d0cf947ce2c8848f11a224cc45551f193da1c6c13751ef87620f8a8f6c8d11266248a8f5c90b10d147a614e83d905ea1fbc434890b1271479e06880cf003a01b409b51e586f201648f1c8831023242440851e1864e1d94085836ca3bf0fd4218435980720a1c1138252869f0d3c3a78358a3bb13f42d64105820a040c3b251db863a0e9a8ecc7a1026d475e18d836ca3ab00dc18d8327024544be3cf912ea3a7191439551d18a7e151c3b251cf806e056403c51cd8cc21a5c37451cb844e09428e4c78706a5471e02583f9085d471632084eaa387012414f82a104dd40a680884412035408e14382d8a03b4074814843b204540762208447203947068968435089e114425751bf8f960a8c37451bd82c2117c8dd4fdb84ea09ec7ed51bb80920a2403c51b98202048a8dbc28106ed46d62d386e8a36704040ac8122a3630a7c38591af88e21ba28d2d1a5061146b6025845500f146ae0c18189021e1f243b251a982020d2409151a7816202cc38582d8816300d405851a590da2136490884ca3470f8484744dd89ba01e2445c88b124e210a8d0d19f0b2a0e6c46887371016248c3ec519f911222444058809124623642c985950e6a1afc3ec519d87ae466e05e81e8a2d7119c0b7916b101622244689199873e465e3a18596a2d720ec455916b036d46563e387010efa1f7a8c9c393072a01e235ec6bd0fb2248c4058889121a0e6436387448d7b1af436087450732243c48e888ca32305f48b8518f8b96160c329518d87b645648c5d14f0fdd46268a586c90921461e0508de2a30b05dc0bd8028a30713f43e485b308ea10c28c0c933111145fe1328302a2fb1f248bdc4f70b5545e64018934a2ef134c8bac463091d44c689885b2a2e743446e1848721a945c63e582a307920eaa8a5c6f7229545be38483d305b945b68a7839ca28f196c3b986f1228d45ae31b848ea2d31f1c384877f07a61f7a8b3c1350ab5459618e8356a2c7197c33d51618f421d928afc4f722bb1f2423885b08fcb1f1c38384710fca1d342d8515b8e0e1f8a8a2c169228945661ed816722af0ee414c839ca2ab0e341a9515382e20e828a8c65f083e1a028a7c935229b249c445514b81420b2a8a4c3130731451e11d866ea28b119c2ca514389fa16ca8a0c6cb126a44fe49388fea27b05c41ce4931926624c289dc77f0fc944e6404893aa26f16c43b183aca26b02840db51338b6244c62818505005144be330871f04da1a72896c3f9086d44ae2e985aaa25317a42318427098d449e14e829916bd) (ReplayFast.packedGroup 6 0x1e243c98bf9064618143b28c030fe647e289dcb1d02ca2afc0c082e1058227b45f880d1017a07a40d58e6a900f493c2af8bff157e05941d58b1d05d61c5c1608843126a201c90187ee924b493c2af8bff157e060415e859f13d624948a2922f181e44ec3b78c070e061c145f680b716d602841e28dc8a28b493c2af8bff02fe060415e859f0b4e0bac3e59145233649728dfcf110346405a8cdc9eb13da483c55f91bf16d60f1486c51458646482289dc6eb0fb20f1447fc6ff16d5201e15e82c10c0a300c5f882132335157e1d58b1d0e2e0b043e5855f2472303c403880311a623fc8a292232275201e91c8c0f0abe493c0b282eb0e2e0b043e589350fde1cec2c988d7100e240c9119226a473157c927816505d61c5c16087cb1016234c46b8803100e24d448187ef0e720c8c1d38bf105260a8c2358b6b0dea1b2a405c2c123ea16522afd2391016303c2de855e901748e4383880aa47316d43e5923924bb1f8c607525588b201e2922c8d311fe4912911c6eb0e0e1c243808bed16d6301c23382950cb61b2a8a2c5dd17da451455f52158fe6172c601517b8e361ba289bc47109ee17442d851338f9623f41d6913706520cac90f5081a4ba0af416086070c122fc45ff8bf908d613bc2c84d1d9022016247ec7cb0dce0ab4157913291032454440480b97da16fc55f43ab85d61c5c16083ab2456493c40586e702ca05f447e8bff17f213bc3c9859310cf45e43f743ab8e2e0af41e583c9181e2afc5b5829510ce0eaa175c2bd07ba2c74175880b0796303c55f88678b8e1704601860717fd202e2da922b249e1b540be880b24762ffa175c3dd163a1c5c3e582eb05261b541518b6b0756219c60748fd8646492492a924690171f2c1e587e287570af416087f30dea485460186070c122fc45ff8bf908d613bc47e85911016235c49188070fb2240c91142eb86460f7458e8717057a0b043e5922b075e0f2c1e4816502fa07ec6078b6b17fe1bd414a8bf108d602d42ca837311ae1e7c4038c0b1206197436542bd85820eac17582bd0e3a2ebc9458d1d21020b948584d1d87560b04945910885d70bac154917b25010bae1d59275181e45ec5ff925d05822ebc38b928b1a3a44241ee8b1d0436195426784e117da2fc423386f3016a420417582ef0d961324946c8ff124e22d2945d275181e45ec944d23917fd4a1e466888591ba221229ec4ef0a794a162ba8652875745ec1d59283975e0aa438e928185fa495605a8bf0a40b1a5435d43aba4aa0f245b5917b17fe0b0414a832307561c6c5f88c0b08d6197490243aba4ba0eac5f6927f89c249f637e872aa4ef04bc03c43ab8e2e49541e48b6b052a49d460786f5157e16d48bd8bff0582119c0509241099e1cac36a83aaa4ab2afc160925d24ea303c93b8b6b078a436c92a8b1d24f7086c1f45277854648aa93ad25d24db176493652718e3a1caa936c3cb245d499e48186caa45f1f2c3f187e10daa48ba8bdd271157e05f458e817f0302497416087cb13da27ac9368c0f24ea0e941e4927722f64424933847124f616aa933cb6b157e27ac5f680b724cd49ee4f689eb0a0600a41ee8baf04d249e638e82fca4ef172c92e527593d627b492e927124da303c0be8b1d0582495486d87d50b964422936c7cb0b9e0f2c93692730dce0e9a939c5cf0fc21d342d55271a4ba1f2c938847724e549c63e589ed13d649bc93883aea4e7172c2d752718f961b9c1569130a4df1f2c3b183290656486c2d9526d8f961d8c194921d0b5549ae3e585ad0ec60eba8bdc5c917da11c48bd526990062492933c0a11bd5499619184c2a4c70aa43745261883e12ba92fc74f0ec6149a468c93311a1497692692590f961dfc928525b80e201d41105259981e495e3f98c02a4ab48a41ee8baea4531f2c1549228a3c701648f1837aa4a70f2c3e583a70e9e494637d87dea49f1f2c19183a8a49b300c1e587f3181d492e27c84fb0051450e3e583ae85830b043739142a4931f2c0be920c85831f2c16083af24922fc2923c7a1026a0dca2afc6fd17d915662af87550ab10b061949143248e0b045ff51438f962fc43019143163949262fb860317fe05f458e524788ea11dc37387cb13da27ac90e802906560eba921c28b050e19f2811c6fb2045488e39986ca87571bd437e86f917da301c2de876f11fa202c49187d907620eaa456c6610cca09ba05acbff115a0a4c36a82af0e2a11ac2fb922d0f960af49119227181e1cac5b585f713d61fcc60184e909c22fb405a85bd24862afa47ec8d111fa49162c8873f0d95490e1e280a11b9218f46e55223a45a2dac1e58c0f157e1bd43f985c11806488c26784e117da0284920c48f23e622ac39f923d901623f43655223857a1caa456cbff08d617dc9168b6b24560ec49118c070de248f437d86fd181e2fb43f9876f0b7a300c3ec892312562afc40588070142234445685910b2a123c2778169099e2fe458e8575043648fe3048656a47b2ffc235922d16d6488c60386f124560ec415e83cb181e2afc39587f30ede17042678c030fb213844958bed100e0284456848ea46f1f64918c6cb124624cc47e522397fe1c5423585f70f96096437c923118160c8c32e8791075e059491b869f0d1223cc40188d30f061654911923b981e48e62e08abea46f1be415e8726a4631be415e92348757)) (q (ReplayFast.packedGroup 6 0x4a861c2836aa48b00d401c87270dba0b6a91cc77911e9489e38d869aa4131c743934c71870a1efa47ac3850f361efa33dc65f0cf522d601a803905be0ec41e789ef05b60a4c1518a0907b21fbc1898935229a0e623acc8f5123a22da33dc7770d6219ea371cc71006a00e401d92090d561a7c3ac92390f921b9437186d90f96489c26782db2566138425b85b5116a4ab4376803700721d743a492a9254122d632d8a55141229dc4da8a67145e0a643c8870f0de217942359245124e22d4479893509921a243f780bb05de096417f89d2a56700dc01d875b0e924a9c03284eaa56315e42ab52a18ede196c95583c104761f64950866ca55f242c47552ad8fe6269a955c7f313cd4aa61c28354a54f160c29452a58e1e1a1a951c6150ca9203e48a880f00b1136626c9211a4220162950c8e9123a24a294fc5870f8120be48f882ea53b162c03c529b870a1f02413c921104d4a6607c8128a52f17942f985f718dd4a5663b85fd19114a4e2f585ed18d931c690486b924721b64395838518e14a461868379251f2204437528b8f924a2665385f3192d4a0e274807898e31d443a487c1250631c403c815f07d54a0e3ae87512503011c0248372a4eb1dcc92ec91d121e1d1243bc92710ed208648f8820a40749749018c90a4bb17cc2fe8c7a918b1e5429d88c50d0d493645e8819924220628d5c3bb076e26623acc6d923561d6291cc7510db21d2435b872508b61ef23acc3850eb147e607983e894b703cc03c47598eb247e43a487510f7e1ae435b86d90e5648e452d820d07d948e65388a73247201e291dc3b715f148e607983eca3f31d641ca87510e921f040af83ec8eb31d443a483850f82161c91c838523f21d6436c872b14b71d243a887bf0d6e1ae43e08a5b18e303cc1f54a5b8f92293c3f98a5b0afa19343208c711a1148e6106922f870a0faa913c6d90e55488e10683ea949f293c526807898e317cc2fb8c7094b7296452d80789023016440888caa437139403c5211a422203a90ac4db11932324908c915117d482636c8726a3f70114182484f922a213a8fcc6d923571ac43934d1581da01e246cc25906dd1d663e58c410f9232ac1d8875d0ea22be40b787590b6a34548d58c9b0be6236468083db16aa0e141b681f507d546ae68a87c919561f2c6208af902de1d7467d83db16aa0e142614d158f921f2c68a81869a3f15e42ad48d98f2617cc277859311b2238c448893b073a062636287ee830f062400e81869a2b347c68a87c9195634642fb8c829a2b347c3ac86d903e2341468a863d0e5534563e48cb50c6a34542bc860c9a3f1f2c620875d0ea21b9436c83db07b22d545ec8385060207e41b647598f9232ac3e58c4115f205bc37286d90eb232d42f285bb1a3e33fc68b83db07b22d545ec81fd06011d663e48cab0f96310457c816f14e21b9436c91f918ca16fc67f91fb19a61d6404791ab1a2d480e2fb8c74a3570f648fa8bd88eb31f243ae87590ea21f2c3a491ab0316040467481a11a0e07c468f87ed1a2d47ee044872b09d202ca8fcc6d909c21caa8fbc29907760e728fac71d060147c61ce91770b3114b613d823c8a4b14943a6852ca3371b7c2d886e90a0a140c15282a1005146661958329243145de449889911b545663e491faa2771f1c8fb48c3923a230a178c2f1016a2f9a895c4f7225542060b785bf23310bc617886fb181d23fe44c889285e30bc447f48b3921623da178c2b3072e0bc41ed88b316390bc6840893312460a641dd86eb0da61b4437e86f917da301c32d876f0fb216d42de8bff09ee16c45f881650e2a118c1ce86cb05e2223a840c88921022c748ac8abea1030acc1cb88b38f9a1fcc601821b10170f541f44805a302248a401c4ef0bc61642160c1710bce165215ec933116502d640282c111a6200c4799275181e02d45d782a9057a1fcc60186050e3a2fc45fc82fd0e2a1e4c12c826d1816202632e91f0900b02d494142c185821b3493a8c0f016a2ebc15487f318061bfc37e830117da201440485c9157d202615e81fd163a023c0b28bed16d627b44f5880b17fe167c0bf8605157e02dc06580a11ba601b407581371b16201e0e48d5e900b02d45d783af85524512160c0b5175e0aa43e5880705821d841d742c1900e2024160913b17fe47d42ca9081100944ee05a8baf05521f2c4f689eb2275202605a8baf05521f2c4f689eb0b6a20245ff86df22771c741d783010dd20ca4195809324351b7e36f875f0b6124962138686901349d491d4807a4ea303c4049289016a2ebc15482bd0f9627b44f588069013059405a8baf05520af43e589ed13d6202c5ff88078b4e06040bf920f0e3a1ba22afc2a924a50eae2e286f7014245da175c55306e502d638b82c107562c742af8803126a0c8c17587ef100e2ffc3c48843157e2fc40b480b5017a0dcc09281ea8abf2afc469855f07562c744048bff02d20f2c60785c1101520261d58b1d17e202f44928c0f100e24ec404884505d60b844f689eb242a44ec106919b03020fac06891b31cfa06946fe519b93da27ac47e91458f96484289dc2c10f9627b44f581e902ca23f490849258796157a403c55f05d61c5c15e82c10fde1e4c5fc86052499157e1d582eb0e2e0af416087cb13da27ac927855f17fe06040bf85a5241e201c401892522762114404893b0fde) (q (ReplayFast.packedGroup 6 0x1662336c65b0cd919be32d866ea5d3012c97452e7808a4b9a913c661244d4b2e37e92ca8dc71f1c37152fd853e47d2928c7c724a1476602391d8a487197c92151df8096477a2edc7c70bb548363e4920ca3bb1f248ee51db8f96476a8e5c287239546ce01b91b2a37300dc8dc426f809209ba219c04b086510de02584368863012c218442f809610ba21ac04b086944b6025912c84a300e412845af8f9216ba2d6c7c90b5916ce3e485b28b571f242d545b18f9216c2895c7c922551f962ea87e48fc31f1c3f040b7806a02da059c035016508ce332823287fb198c1fe4123806e048a066c0450199034602280d08d3b198434e4137808e04da067c045019d032602280c88197011406540b9806a02e233ec65f0cf91a6e330869a8d33198434c424f8072093a12bc03904ad094e01c825284ab00e412a4421807610821d3c7cb074d0ea63e583a8875b1f2c1d6467f8cbe19fa340c65f0d011f8e3e387e28fbf1f1c3ef47dd8f8e1f72975c04525d544de3e49136911300e4444467b8df219ea95dc6ff25751b7e3e486de915b012445652fb87764bea946d28d0d954bee0b8919f22794be64428378a5ef160c32c47f98ff2002a97ac0e7087a1362979c0c901224bc604986e8a5df167c0c352ed8dc20abc15687650a0313fc2808028a2731c3c34448bb8e2a13243f7913911754bae07692e6a5d30fe421852e78126032a972c04500920bfa963c66104da4b1a971d2e30bfa180c5a152e39676180463a52e18eee4b7e35887bca5bb0c8c92352db8096156296cc71325ab1e443f752cf8cca1b8412982daa59b118c26984c8a53f1de494f51678c12459a94ed29d0bda17ac63a529d98fe17f464b52458f32156c3a687c0a3571e643bc917b8af21f02785c7170e1e2f723e2c4f50a511f0e3e187470f8916262c4865894d7374c78881a1202d16262c4929c945306340d08d74931305540a987c092e71de427b8764921f4a04011810704de0dca481c903034a06a46a949039e4206846f543878f361ae41c387be9113018400c825290c3360c76181af202d14de6fe8f0d097a3c2a158ce331c0e065469c405b9f0e3d0c0e98e4280234aa402d800d00ca004415892bb11ed0ac638e82a906020c8c3cd8385228a0db41f581ed0195004695486e310c24b3c01d867b001a00448d58537137227a44ec865b0dda1dbc14e83d90e2e4aac48782b112e624ac491890b1266240c44486cb07321184188898913bb1e6c950498980b6004403488ad22f609ba4b9c03b0cf627a43b786ed2599243e01a803905b61b744a6872b09c227744ed85c908c648da29bc6e310c24b3c8d58537056623de1c2889387aa0f9229bc771259e00ec33d8035007201a44b989cb13fe26a4189924505b60f6438b92c50d3e470c7bc8a6b111e2234449865d0f22242c48e889911ee243c49e86870e8a1fbc29b8a390f360e144c4813506e125ce01a803900d225cc4cb82db0f360e1496286dd23860fac395836b0e9e1f0432687f3139125ce9678a2907b20e141ee83eb12e6086c96a4a298dda196c3b892cf006a00e401d8a290e2e491416d869f05261b9c96d8f791112223c3f989331216239449189030cd61f64365847f0b6a12dc96c8a12a5b74b3c96a92d9870a262496bc21b07d54b563f989faa59b4b343ec51ab806a00e41d882df235627641e0899ca5a705148f252cd8b6a4a9e01b803b259928a63b8803b0cf600dc4cb899d13523de437688891266248c9694989870a1dc4967803b0cf600d401c806905b64b1414986dd0dc21b9c8e1872b1312272c4a489bd0dda1fcc18983991392222427089331382248c2e487d8931300ec33d8717254e27fc53589891ef21e444498899127a28a495bc6030fdd4a9e007800d03061e6c033805b254e0dbc09b92b70ef21d9295bc74d0a861f02953c6ed006e00ec3a78763254e1dc496a8923126622243f992b6a5ab00d401d87d90fe616d44ac84b70b6217042e48a10a59f016c0348011259d4b4e3ec92ad0b6a4b32968c2a305b54b3e3cd8323254209bc91cc6ab2471218e4858862a59b160c29252cb806a00ec27084b899e3065467851499ef63af40ca8d7c9ef30a748a44d7b9ef235ec0ca8ebaa593125c23c52c78d561e5c91352c58d564b0e38d8726a5831de43df52bf89de17cc2c948b9921622e295ec037006a00ec784cf09201e06846e652b7a56e0c4c4fd52b793f62724878c29d073123ae45a8d81032a3dfa45ac18d034235b2430d2390d5629dc34f803b0cf629c445a871d257626d487892b70e1e1e44378865b0ee619b447288e911d624cc48e890b111223c4430887b0d12096417e82930552282418983b3257943c611d92b6916b48bc95b83850f36274c034805b24721aac008826f21e229dc34f803b0cf629c432d877306d60dc43a7831106461f04504829d116a26d437883b30cda239447488eb12662474485888910c221ec95ec39f05960cec0ca8968916b1c4c0338065006a00e445a50f1a4721aac53b8713007619ec538806700ca00d401c879b070a0dac1b8874f06361f044f7823b136a22d616d86dd0e56193453382210f2222d409a85eb148943be19c88eb121621ea7b0d0f121de14d47b052bb806a00e495cc29f05b54ade4f792a98ef64aa295ac6dd0e554ace8f5888ea55300dc01c831b2551) (ReplayFast.packedGroup 6 0x1e6c1b553f98b7a1704568525580764952871d0e721c6189c8034ed78f0e492c29440d781b2035c7fa40e581ca036c71c48dd805e00cc0188ed684c309d413046a5901a237435253f78a02156a9fac75727e71d8c2ad488b87ae0a748ce888b07394fc63e5832322c14fbe1519232a7db02840dd53eb8f36246a9f4c0ef01714f9e07580ce9063209c41853e5811206129f1c08f03094f8607480b8a7bf0f749eec7170fdd4f6e0e98e3ca7b302f471e53d786460db29eac81d10554f4e1549142a7a3119c248483b91a220ea9e7c79b27014f361368372a49b493405353cb820e04da9e4c29d22794f1e1918764a78b1e1c3b253c38e121f7e1e987dea78308ec3b9866ca77f1b241d053bda29a454a9ddc37d063647229dcc73d0fdd4ede1db8f78a7170df49c5529b8f364a6a9dac37d07cd4ece1e49360a7631e043ef53af8efe1f7a9d6c3850eea1f029d5c78107a21f7a9d4c32504dd4e9e1eb829d22a54e961c291aaa7471b043ec53a186360dfc1a8539f853e0c029cec7850ec94e6e14f86e8a73305c41cf539784760ce294dc77925354e56235871909994e4e1d18764a72345e42ca5371877a05bc9b8538f8afa4e1a9c6c79d0ec94df63b886f526f94e2e1e383e6a7130e341f353878f324e0299fc771267d4e1621184cca70713d42ae51ed8de647b29c0c77b071a1f029bfc24d0cf94df61e087d8a3531c648d4537b855e48ca9bcc2a926990bce05e871905e54dde1c683e4a2ab1dec8aa53758dce0b729b9c46b017a1c642645371a33e0e6a9b7c06f00e60882118c23100514db629385250f0610829b5c4f50a4d4da62098522a51f4a3c187536782ce0e6a1a9c31d06a50b5616a86e8a6cb09349b1c7050d014d8615183a6a6bf0c743b2535d85320e7a9adc09101a14d66151934ca6af0ab4157924aa6ab022c0584247848e0b62950c47125414d4e2df8594a6a324b49a7c83f036d4d361e391da917f44ac36991589133226445f51358b6e05a489a534b88e21c0c20f8fd30c8212ba9a4c4f70a454d1e1fa842ea60b174427b8fd3260a107c22f858d02b614aa9a2c3ff268713d42914341820a0d040915341820e476299fc3c30fb14cf6204889700b14cee380877d0fb94ce63b5866a922f229c48b441b8e06106c8b153378ba61f8299ad2250e894cce04780c8a6631de42c287c0a65f118c91b532d843e464a474c8e911a94cae2bc87bca637160c98d53298bb2149a993c53b11862352992c15902454c8e8f68594a6430f6c8c586c4a63f0c4c1cd531d811e0342982c70326094c6e3bc87bca63304140915125901a21cc18650cf8f521e9486750c9a24a432298bc5d70cb147b68f687d89fa713dc2e8841f0a453ea67d487a71fa54c560958801905e2002989c5d7083e13d42ba87830a4549863819260a623023c065530f8da61f72986c7d923da4afa985c795127224dc45988c3122214ec34f85630f85200e2db846710054c262e8917ca26b084c89a53078e061e0c982c41f22c5175638385d50fb924862698920a6070a741de87d9100a0e72980c77f0fc14bee07680cea5eb22e446b52f3a442164a892c7a722494b4638385dd0fb94b3e27785bd254b119c2c852a18b9a16aa94cc5cb0b5548de14e83bd246d4a2e14091e4a4e711ac2c85267901a21cc18751e98c0a479e27e85aaa38b1bb43ec51c1853a0e828d4c29511f5469e89f88f2a2d716fc8b5519b80864bd28c1c7c92335459e14c92faa273011497951318cbe4b3a487c327121d231632e88c4a103119c84051298f9244c2514c035234d24963ca892492e71f24939493f8e2e47a2499c04b2381249e025918292431c44894491f8cba44e248ec7a122cd246e3e48972922b069451448b5834622d2489c03f2531244632e92a485bf1bfc16f490d8dfe4b42485c323254124263e3928a8a5b00c42964907808e479a478c45b2389239e0ac91a88cd7196c33546878cba1a1a11fc031047d09060188240847b00c411e440d80661032204c0330811102e019840a814f00b405340a3805a028a052c02d014902a601680a8825700fc0954129807e04a2096c03f0259049e01f8126823700bc08d40bf807a02fa060c03d01810976020825c84bf010412f425b8082096a08ec02f0239103e019840e848700c412142618082098208cc02f023110a602184288d131974344485f924e217a41ec9271079238e49388e6915324cc45448a7926623c23ffc9090ffd227e484889e90b3242442c48519212214240ec909103921c64848870904b242441248a59212229a3fec9150ff9227648a889c90af245442b4833922a20ca414c9151051226648a88a490cb226443248479132211a420c899108122be47188ae908b238c422483f91c620fa47dc90b24cd23a648e891a90f3247443c48a1923a23a244bc8971141233e44b88ce9183225c46048dd91ba23ea439c8dd10e5216e46e885a90a72374429490591ba24fa3fdc9210ff5226e490889a8ff3247c3fc474592261d12480c9110e8922a648687448d97241c3654815920a1b2a409c9010d9511b6454846c80b3205402c480d90260162400c80d00b1002e400800a8fff1ffc00547fd8ffa002a3fdc7fb001545b61ec871702de0a748b652ff927a1fba362c5fb07b605c41cd8743073a1b2439e86c50fde234e49a892711a6)))) (q (q (ReplayFast.packedGroup 6 0x674245901b20220294147804b103601e444e823f0d220d343b28403868a048a1a6c28f004604141a683ef8cee094a08ac0a9022a3f8211fd4190cce10341f78430822b502401c88e723720d2c1f140a9892a405421c8d031a0a1a8c08a8ec30c32403c21d9011015208fc289850b0a32405c0d9900106861d94121c6910a9610d211fc495202a50248dc85131f02067480b40a98c32403c35182bb04860454761840705163fa41128495202a014c02b8513202e122c054881b102e213c296823f065a100ca04804f009a048c8dc80f70ff201fc7c04619822a3b0c24a85172029101e01b8495202a50248d690110876145c80741158136125480a81130c32218408a850f201d045630c809b0226218435182430576125480a9409087210ec22190112026191c08a8e3d09d6101c40fd4032359101e00680cd25764ab42ee89b4822b090c351861910a23fa411282bb00a6013c026805700fa0b9c40f852d047e045420184070ffa206c0534851a81210e4024828b00f2004c95e843b202220b634a84308c331a8c12182bb281220b430c8851202210ec8079255008e011479f8e3d01f201f49ea461980aa014c00180070c31214612186a32812012c15d882d24aa403c21c8079001e004c24a901500aa014c02b88511056046408e800101f203ec19a80a31e7e3e047fd881b0a9a213c09b843306be08fc0fc86831fd2101c429d41d1c7921460298057103a21440548407047d20b602a805705160a447f48ffb044a0cd408e882d04791a8e12182bb0136125480a805500a6015c21c901b2052111c80783f50a2e143c76188610d46206c05180a90002000c23d8119084220ac3338851047d1a8e04d8495202a111c807850f0a2e2184761803b2812015402b84391052215c08c811d0002001c19a88531ff61a8c8dd825f1fd1090e15d8243203640a422584472026403c0768e3d00fa125480a84390a2e4f5476180f91e7e15349a34243857608d404d8495202a014c21c9411201e10ec2219011202603b471e807d04864694a11884f103e206c17380a31fd2218434a8511283e5062a11d00f0886404c21d9011046a125480a8057087208fc1128fe90d2a5064a10c783283f1c8c34051a5a822403c221901301da38f421d90110576125480a84390cce101ca0c86830d2a3fa4112941c903f014c02b91a4848750448078443202603b471e807d00de0aec029881f109e206c12180a2903f01bca08900f0886404c0768e3d103e001c21d90110576125480a8057087208fc333840728321a0c34a941d1fd1506603786bb0af210d240fc07d0876404415d805300ae5064051881b103e205c42788732842507c11f542188764044029804f009a015c20187f9283f088c1128fe90d2a09bc170830aa83301f4121c43b2022125480a940900a6015c21c8d031a0a144c2858519202e06cc245819d2002029c7c0881b2372213c196834304861d9433387af0d221aeaa08c2bb2822000403e8e3d01da404c04d8495202a015402985170a1e3b0c430901702321224415881d0151504615d809b092a405402a80531a06341428b85090a1e14549ea8ec310c203e40518f3f103620a408e83351ff60d8e1b1835d0ec950361b2876490a7026c24a901500a6015c28b850f27aa218400380a3047e214c40f53d58136125480a805500a6145c2878ec310c2186605193d502311256a068449202650440788d8301da38f403e8ff300de186479f8445201e00ec21f901107ea012c226901b00aa014c21c8d031a0a11ec24a84a1085e10c4297879d0d061a3434a86e91fd25064a0e80a70446001c112881b1fc220cc33c825104a604a4152878703a613d40148765021a3e02a0cc2b305763f8433c822904a1504630c8f3f088a403c21f901107ea012c2249013089a406ca04805500ae10e46818d0524aa0a2c1478fe91fc23fcc112941108f6128c24a84a11b060aeca0c8e3d085e10c429786830d1a097c374885b012220dc06581bd02595066029805705ce01f4a0c825aa8230fd4a084619888a403c22490130c32405c24f940d889a406c222900f087e40441fa84392821186621f9011088a403c21c91df0b6a10e421f9011088a403c1fa940d0ac6194c30c541d80a6015c173807d04ba506605388559032215230cc43f202210e4222900f07ea503480c86192831506ea019254a83310fc808844d20361a3421c84492026111480783f5281a1a547f48683203200ec025940900a6015c217941901da03c471e83031b063fcc03e82e7177e180c2fb8b11017e2f2c1038133104605ec014885704460972a0cc6af24a950362a9842ea81350240a983eaa81310e4a059015088a403c21f901107ea1124809806d089a406ca0d9419093e1a346828d03092a128437484a300be01cc02a805300ae3cfc7f983eb239e3b0c43080f9023250344158e3d10e20244a04830c84830cd4120541ba8164054222900f087210fc8ef9010a8331a9c210541790c2128ca0ac08901655046a088420a82702540c254118d4e10c2120c05500ae090408e882d90a620b2a07c22504bd5036761805500a611ec2518d8310c201f408c93d50149502e0b083eaa8130b840665407887210f42219011268e403aa02c7bb07d5500e14883eaa803021c07480caa7ff1d843a9836ea7fb022c07880b2a7f7) (ReplayFast.packedGroup 6 0x15e49c345898b122aa4555d425155a469455a87f1274a2aca1e6c6fb079a4ec2541c4f5278916262c494268e5f1e6c1b645898e5e2a0c2f086071556162493d4aa583e20fa22c4d1a5156a213c1d88aaf0b122a92557d2cf0b7a47b22c4d1a5156a25244a586fd09c2175c3f8932d156601c403b821b0b112a461e592508e5f25244a59427234a2ad454887f10e1e2acc55886ab0e5d2a4654881bd0a5e1852551c2ad22892a46a1391a5156a213c4a4894b0f962a9c3f88ab30dd650a4557872f0d3e1aac35c8ab1124a23cc471866d06461e6c485941b276622b43b28a910ef608ec551472fa8561cb639786cd0e5950a64a4894b0d6250a4a15c4e90c82139c8c987c2a8531ac437c872e8dd7469455a86eb0dda1bcc5578aa50d621384397400b912e002a492c65d1249509e55694258fea1fcc5598ab528470f2ca0fc77524a150760a88136a8371d8c2cd85a511fa450aa0cc8a7124549be2d9847724dd505e27e8556a8231e6c9e3540988c6131a924d24902fa1b9c8a154078bba1f8aa01c17d07514fee2e987e2a7ab1aac47a53c78f964f1a996c7cd1292252c3f887f315662ab42eb84e10b06196410e821f265a1a8c3e153ad88e248328a8c78322a109363c2824d26ff0f3c1a853098c0a4772970c26f06d520b6416866ca543181495052c9a34a2ad295ec31b10db1e841b64819903221b28d2c6fb227540a6353871b0e49240647d8900a01f1e6c9d64ffba55e235a48cc28f04ad213e3b38919155a213c557876f0ee62ad455185d91edb0f443f04d0388b21082427c84f156a1c0448c913b155925f645c84c6909f246455687691566160c3b88aa30d62213a48cc9190fea2aca48cc97d155e1dcc55187f3156a1bec48c497d8fe62ad43b387010fba19ec287879b25c124663f993ab156923c614c839891cf0a64548489d883e19ea42ac79f0ec9214e238847508412146126870505b1213e1c687c2906313d42c6482d91c62462414c79b06fe475a40fc17d226d207620f852a902f1c149bf46a38d72004403c46918f6a1ebc3b2461b821604243b24619829e048c3c391d923aa1d92296c71f05f91426011812301d6008c00f81ef03064de4064411b81f2046a25cc6cd0db612ca258c4b90da612c224ec4ad093a1ba2250c67109421082253c68d0861125639187210dd110d63dd845f0d7610cc340407f88b21bf403f44338f76103637c86ba880f191c39544018f0a1a021fdc45510590fe6021803f1ed90c2e406887306150dc6039858c86d301b42c6425d824e001c12d424388aa10d2120c471261108fe3a387550a4d08c636686db0969088e385939a823b057c2c6411586364fea054c79f0e3e09b434d40a58932129c37440a384fa00c401f813f1a39015e1b8875706d1014e28485150ec900267f98495202a015c808843b201e143c02b9011087a404c0048d830876403c25180f1092a405447880a300ae404421e90130012360c21d900f094603c40298495202a502421c85171d86029421086670cf23f84054811524aa0a2c1488fe91ff608941204115a032011c0228f3f041238f429c81e112f902a67619017282e06647c040a580ae404421d900f087a404c0048d83094603c401080b28147015c808843d202600246c1843b201e03c402994090146011ca0d40a380ae404421d900f092a405428487a10ac1015e02580091b06014c01a8495202a10e46818d0500ae404c221900f07ea143c2848515202e501c8ef85750a9615142a6868d0d2a1d9480c861b014603a4a008087019a081417e810d0461028e7f48f3f203238f4181820905ce0784588407f8ce2108202bc0091b06014ca04803501e2207a029c495202a10e480d90290896111c809900f01e2128c9a3857509d501360f08f3e803704343b2400980fe02a47f0809b092a405421c8009203640a4223900f0a1e218400d8287268e477c2a59226803740a480d8447201e112c809804b1d8600e4a04843900f203b471e9347092a405402a852f0a8a153480c8f3f01f2078408c8831122500260548fe10072125480a940908720a3c00487b50f06145428887870d76403c80b888904ae094c1ac86830886122c03c82b304463fa480980ed10a500260548fe1051e01fc761809b092a4054a04805500a6015c21c8d031a0a0024808843d0876404c807850f0a1219e4430801b0eca08ac1298251065a0acc08e882b10e20c3a00dc7af0d761e742c684e109d2108400d92548013125480a84390486125480a84391a063414004804d009f0c6c3b2404d87f61504217400981523f841478495202a340c6828009201e142433c87650456094a004c0a91fc20a3ca048039235a01fc761809b1a063414221901301da38f403e804d1f02013c129824f0ce60acc0048861035a400416787210dd2025c2d183f925910026333807d0886404c24a90152812015402984390146206c414889d0232002407c840d1e7e122c2a690170c8e16343548434809f01f403f80a91fc2026c24a901500a6015c21c8d031a0a009c111822704563fa43b282e70a0e150480b88610866122c34180a510aa0972026c05500a6013c02680fb032a0464415881d014602941598401049e088c3ff407f81523f8401c8495202a502402984391a06341408a8f8100fe145c289850b0a32403c80b84470876)) (q (ReplayFast.packedGroup 6 0x47ce23391f2a87b0534a8b5371827a51b242ac8ad10a9308ea1e8c228c3303fc30c4435852210d29a5c5d726954c862e09370a60b1e0c98250cf8bf64c82864d0cf219144c63679130913f011c44f537f86fa4dfa166c0df05994e7632f939c8d1f0a2c34754bb88ea538aa44c499291110ce22f8432a7f316e49fc549187920fa2a45c28f297551de147950a8943117425043ef851e0fba239c15f2921026623980989daf047c76b433f851a0cfaa18c459286140a6326948a894f1154253411586fe0452492c71112493f4e37c90288a13055c28440d781b6035a072c0e701c9247e3c18fd292271e4448f49118276244a485c791122121ae3cd890a90430364186882110d5516e0439476a80f03a4a2d53658f0a4d92383c707280d1b8e36886e2aa3b113c8ef51cb8072472aa7ec32129f94dce2fc937288371acc20d551b8bee1652126c31b06fa09322b7c6b10eee23d22b5c79f0d390bae897826d05d501562b580550add546607880b8a8431174a109484a9771164a5d54378a62187ca8c94370ad9546629884bb0851545e3d58378aa2b1ddc33e551385560be49785511a26e175c308550f81da54360fe9310aa1719e412955098dfe1ca2a83c6cd0dba0b62425c871109554163cc8560aa0703b40665501812e025437454ff8f065332a4ac0f1292953f618f8028a9f7009c12854f981da13aa52dc6fd0dd1227e0a88a5a8813227c204535f8f964d7a9bfc31b26fd53de3a687550f810da629285230f0e46e2181c07106d10bee18186dd05f553d614f943905b9535e3cd94d6a9e716bc2d884fd0c2553c618e83c722a95356a6a84aea9d30544a7481370a0a16aaa77c3bb158553b619194d6a9cf539c0f454eb81d64c42a74c15128de51cc2d854e7908a24eaa72c37d23ad538e01080250a06060c2d854e1876a0e6aa6fc0bd07ba39eaa6ec0ef29b7022405854d99baa06bc78954d7870a0db204cc0ad054a0262a6ac70b016212c2a69c71b0d3153462d881f10b55479e30591e6a99f34744658570a99b1be433e401b821e006a8a8c70322a1532e112825aa993029405954c787e210ec20454c588a601e23dcc7b30f720412a61c1f50441517e078945ea98303b406554bf88be52f276bc01d002e003c0118ed6a97b057c9264855804609bc19388548d1f1a3c38e826ea97719e435d54b9803a02c244fc89f0ad952de228842ea96b1e0c1295435849e50d412954b381de02caa58c0eb019552be07780b0a73b0c6c9ce54ad894613aaa55cb510fe22d3aa54c29100f1529e27b85b0a94b04fc142812706f2528e4428836a94307b49e5549f8d621be4393549d8c3604daa4dc453085d52662428408a92f021c07480b2a92b128c059549389ee16b2a48c45b0c9a1632a47c00f002e01e2a46c00d002a01e2a3fc1fb28fd20c603680711061522e22d80f309d552263229448a90f048c3bc8104a67b010c1f8933c867f0cfc129548585221aeaa41c34723655206045808d0dd151fe2a494788ae715cc943d28706f550c633c8420a4770a1ca184119805e0462562cac524762aeaa3ec6ff0e5551ee2ec9300a8f305549e54a85950a17dc544547781d202c2a3ac4f50ac1493601a80ef00f1135e22180db090e01f492684d6914710ec1f884290812226c451547383f64f2a166c2bb014d09de13b8376858b0b1436082cca8e3115434a92e890b718fc1104685901a22141bb425f80821104342880d10b6097aa37c551021604daa36c27d06ed51ae27a85790ef214a2a19c0e3286551a627594678dfa12da9a3c44f268d519601984451a3922d645a8d3b0322351a9ffc7810efa094a3efc7090e961f7a415c04700924ffa11ec13b01f2049a003c0070479046668e882b0231518e07480870191518668e87ab11060dea44cc3f11131517e25280b2a8bb005402e80b2a8b7021c066545991f6223c1cf54578c961f7244cc531113151560a794549043208405f545581fe048a43ad18110e9514e00e80b2825304f4094545181c6499a4a7c5e309de164a4a6c94d129e01e2a27c4570841225e3a9876106d9103e02c8897081d513649a914d073550ce4079432a8970d6417e544981e213aaa23c5fd166d51160bd8177241d510e3018c6ea52b0a341294465a52e4a52202c6ef080a119424854418e961f72a1fc8db11fe0e6a40bc785102d50f62f985e51849308e61185eb1859481622a9204902320442b648998892187c25d842911321352a1dc80d110a46daa1cc6cd0daa0c02a1bc8a5119550d63829162a40b0a2c9024a6f8f5619a4537489f913e232aa19c849042950368ec940ca863089c12752d18efe4b42835c2ef20d550be191879f06d950b619482ad074d50960ab81229f1b1a0414791629da73e346c881951da550660ad91b8a4df372c82a82bb21292ac637e84e501de12d2555ce451e8a077c80c4aa9808e0114105494b82fa25244a54aa788e217342d7494b82fa213c8a149498ec649ba427c6e7055a0abc89446eb89de16622c4d425155a46942c4932d156916265558aa90b12160c37591a5156a213c4a4894b285613a4273919328522a9c3e1821d0d3e1aac32983ed156216d41d88711124a50643ec542b8cae087410f94290d6e1cb2a14d19300f21ae43e154278db61b4c39553c588e216aa9d8c28d04ad4cb63f88ab2a3db) (q (ReplayFast.packedGroup 6 0x1384b1c517581421bdc8ba56598ab61e74a8e5657818a13aab2ac4f50aea594e2ac855b0e8e1e74a8e8528aca3181ca49554f82de16fcaa7564f8df64562b26c6fb2411592e38a85f70fdd4c3e2d685af0e9a4c3ab24c7150bfa1fbab23d47d0e4e1abc94156378e2e58dab22c29f05fd590e1da8b1eac831b4c36d8726ac7f4d3c448563d876a2ec2b1dc79d0e3e1a6ab1cc6fd24e158de38a8bc2ac6b0a7cab486ff0e3a49c490482d925ca0a3c941563389c21cb2b18c6ad0f3a1c6c34cc42b0d3158be2708654ac5b3b0c0d58efeac571b941805629817a180c73f5627817a4e52b12d55d12714e36330938cac4746047bc562182de2d12b0fc6a70d31587637f8726ac370b74a3e872708ba5122402c399100a1f62affc71b2bfd58663f88a68ac2f1b6c17f5615854251dab09c1fd27c558461c5838900f21394395560f82ba0882b06c0bd1cd5582e0238045040148c62319230a71b13f49c656098d3e4822b03c023030558163f88c3aac07453493493a307315806a00950f096957fe37c9234abfb11742754851853e2142afdc2992abb118caae494982fa182c4a49248aaf71df4340957b2a7157e63788814abef0224a5955f586260ceaaf9c37507d557c6280855ca89b1c540b383db0c0651343f7487586260a6411d839f10ea0ceaaf7c3b507722da2af6c4fd27e157aea808182aa171bc418983b311e208eca8549018cba1c3c48047e18f021f82af4d1cb00ad579e18d837d06d50c161558304abcb133c39655e3924a32e2af0c71908c648f2acbc46b2b2d577e36e82dc8ffb133c264446d8ffa11b28b1c6f922c55776134836aabb710541fe552baa4e54ac2d555d98dfe0b72ac1c65d2b05575ea748056abab1a849e055d38be62cfaae8c29d073d50ee140943aab9f0a7c29653c987ae4f22ae6c7a109fa04d4305855aaafb0c94abe5531853e54c2ae5c0b72a6a02342d855c98df61f72918c65d0e2248c2ae3d14d2b4a44fa07fc14f01fd57167f98f4d038e395aae1c601191157060be93d28a071b7c28185b0a44f1e7c9135447850e09baa21d4430c02511aa21d443167d2efe38b8bbeab7f1f2438e91b0ab7b45e493955bbab76180c2fd8c76977f1c545df55bb968a17dc59b52638e3a498a90dc4df2435029e03e80d5014d547e38e951e89ff156c2ac84ff086117563c085d4911705bc8f8478582ce222a282c3a50dd1140e28185050f0a1ba2adcce7d1ece071c80b5571aa0255c2adbc1ad1ac54e6e38487df273556d601d80390d0144e60759138ab67089c16d55b189c21bf42e695af88e212d27cfc18d1f3d56b635380a8ab571d4c191914502f24a040ba920ea5db1e8497655a98142374a829cdc90576414aad3c44d299d0c8618f8320ab4b1b1c3a08398aa83226c45e43298552450c91983290656550436d847708ea0bf40248028ab4706546c555a182fe169490793c6ab3f05f4919559d8f2e1a62acdc46311f556660e98e92a65f1bcc38c932eab2f1c6447d55958dce0b6a12dc25b10b220d2ac9c07704dd56463798467091d563e113826eab1b1c0c8b153a1987a205c5f248018cba2002119c32504651e1615582a700511dee3bd93a088371e1420d558b818a03d2ac4c6f10cd51e363c68686a4ef081c10280c524ed561e32e871111f5561627e8764ab071c4491e5581826a0812abfc027082a54e2abec327005155ee91d8325248d55e62cb86c9073955de364839eaaeb02240c555738f3e09b41b755718036062a400c79524b904a64008128aadf0a4c47d556d91aa236c92e88ff0d8e0e82ab5c17123e155a601c803505bd559e0b3817115d955960108025030546be37e91aeaac71e74913556181421bdc164555f9e0a37240d09008aabb1bdc47d555b835a06bc80444bb8976466a1fbc3f708f155667218f4303c240daaabce951d9a07846f9555588d61662aa9ceeb1f4206546d7449b893612ac37455519f563ffc0c78dbcaa9f119c2cb5217a90202ca535c6cd0db612ba460c021242d016602c88c109a921865358861034a06a46a4554d9df23eac0ca8dbcaa97012c2168028aa930a24137554790d2165aaa2c0f129b514b6136852ca79b1e7c9e65543808e0114104526ba4d61b9c2d74231a8b64c440768230aa831d8c1d185b0aa7f0084065553d86524c8c8a1553b84d20bea921d24304dd213e4278949228554e63408f8d049d33e615d905c9997332ca9a8cf8a103119c36588fb11fe235c8405537a44a1652a9ac089016d091e1508246aa67054c09b40ff81fe04daa98c71d0dfe1c9c16c869f046a54b2119c2a704d208caa97c69f0e5954b6376876f0cd9487e23885ae86431d8c190921f0b6554ae23b8028aa5309ac11955278a0611d42d544dd89c61372a92c6ff05460b62a91c467090a1652a90c6ef0cb608ec14a83bf247a21748a5551f853e1bfc37454e78e2e180c05e94e70fdd4a8627e92a0a647007c011818492e7119c2de93228fc71f8c3698972a32f1c5c14e83d911f6223c46b91970741538e1d994e2aa2f02841df8d90a507139c941536786260ed49b348f186260ecc478550b8ee6223c44692af10f219b43d38338a9c70c4c14c8399111a21e43b9823b067251b61ba83e48ae705342b946a38d6e1a8a920c467248110262228408a67b10ec99e425f84f2097a976c7cb25d9) (ReplayFast.packedGroup 6 0x366aa8dc3232a355706b6187d8aa37157c65d922d17361bd4579951b194a05f4ae09143226e2f4c1498c5f0e2e31f4b6284632a42248cac18cb32adf57fc65b551b95e6157c65d85c1245a2e6c9be892311a224ac37a8c7d0e2a11ac2fb87070b22059439f956f2289500e63e870788d6546a2afca6514c20f2ca16855f17a61c5c1ee8b4f24a6493c191940302f21b540ba8029079a300c383922d194a317c2338b9b15e60cb4a908cb30efa105ca9c56c58b921bcc99f56c38b822bcab60c5b50b2a119c2ee8c5eab0b1f24ac256bf853223c41cc8c0307620eec3c3925119755af638e94390e4e0bec34f825904da1a2465b56bb87a64c028c5c7430e760f648c591c0a56f0f6c95b56b9840a023c10456b78f0e00e401b8354ad6b0c6c43356b38c4e43f2b58c6a112495abe3a18592ad5b17e4b55c17108d64cbc44788d7274f5aac9d3528d8cb61bbc94692ccad571d0c2cc56a982e211ac8ce8843244245342cc874323815a9e1de87d8ad33196cb4c56a58dfa1384b51c4710b9a12bab50c6e7095d3a3e72186431d1d53ae0f794ea924f57349008453124d5a7e1ec8b14ad3b0b2c06f82c6ad3711c48c2920cad331bc48d45697853a44b2b23c71b0dfe55a4b23569588c659bab31c70b095d55b68a093dea9532ca49bc8b14a7730f5c1ce53a3987241d61de8af29ce7424c73982e720e94d3e2fd85f716714cbe14e9596a61b1bfc1e79662a5ef55b42cc51a18b820ef48d052998d761cb28f9c6ff2a0e1caa89ac16f15fd44b638a846311f6223c49c93b90731446e1e783e4988b0f1ca014c438b924cba2fac5f5259d30f68a6926927460e7261bc71d235d30be1be83ea98270f1c1d44b75acbe1bfc13287270e56117435d4b258dfa498a563c1d1269d219e1be84c2907704fc34247bd8be6219c95f45e78b061de43e0441d8f7a30dc61e841d2c9e30ba20ec7bd186e5a546218c1308ce1ef461b85b7083a2c942f387790fe631149e19251158e2dd41d88169226a20ec2ca4c438f7a30dc9688c3d8fe63112613c01d026d1ef68d287bd18892f960b485c12619237e22e94a88f7b1fc462185e38b064a6a29ec5bf2235107629e8c37083a237c89d453d883a237c29e9159185d14f646f841d0f7a309c27785e3187a14f42b3863118861dd49688c13158e2f9488dc6f7014247ca61ec5b5183b1dfc3ee48df8df6107229ed695083a14f49688c128a7b1ef4613880311a2237c46a88c311ae22e423385e30b1e185c61e870d183a18343c984d3099214f431c80bb024a08341044c3d883a1dd4501911b293e30f288dc7bd184e178c277841d0dde47cc56380a117cb4f0c5ba4a03899e1caa20ecc45083a1fcc61b4a018b825922429c4f7253114261c2879b0f8104be097838306d9107620e8c1317ca1fc4621821b09c24bda20ed69917ca10743de8c271402280c3bc85832d2e30bc27b86070b5616b4a9385230a4e3074563912d10a646142fe85c92236115c89191210ca214d425e850903da3872b4bc41d187a1dbc3de8c270be62abc9d0c3b124f52f9620e8c3d0ede1ef461385cb0bae30bc6098ac70be62abc3f883b10786310c5f2821b271110763de8c270cce10742da85cb0bae30bc6098ac70be6119c37992cf0fe2235c9128c4322b624b499f867b0d620ffc9d0849101422dd220eca0114061fc4621821b0b0619ec3588659083a1f0c27491928f7b5a5c62287bd0ef25a663f88c428f7b1ef4b4bd697234a30da3decc450fe21ef43cc8c428f7b5a5c61b8c450c12280450187f11886086c2be87bd0f82195c35c839525055a5e3fa93a518854b7e3c187990af24b7ab4ac7f5188524762ba84f51239347e27a8d1ead27007c011818a90671bec37e8c1684bb20cc42b825c84bf1bec3ba87dc844b089412f569188ce1bdc050848f08864f42b28c17d2ca15a3e0ab91b8ad1b35fc0d78ebead17090432f930523a2247ab44c01d00da048a99ac80309de4cd2b43c3bf21dd50de21f94368c7b18f47e956858dfa4f4c3b0919924c51b26364848eac9313bc2f89272a7a316fc9e855d58be22abaabfc46711f5556e37895d4a4c71f2c931553d8342556aa1ec7032afd0ab6156953ca35f1f248d7534b850a50f2982d3050f064d2a428c3cf10a156ae3c99648a71b1f249c6539b8f8e4e6aa94c6e12b554f061929528a7571bc49e0433f8df64eaa115c22b067d43be37893c1047643bab41c6fd0e4d5a063539306acff2f245ee84271785240e48190371d9a06bc6c6566387da1cac1c496629edb116c27548e7853a239a363c8d511b6497447f86c7073d1e063c08f6cab6b1c04ada467f8d4e19fab3ec06d09d54a36231928cacf70fd421053bfa29a48849df56798dfe4822b3bc21700f159d638a955c9033206418451b18f92198438f91b0ace71a9c642540989a65022569c6f30dda2b4ab33c7870a46149c20c9666a9c305bca7056718a4e14ac2c08420a77f4efc2cc559b8de6566ab37c65b0dde59aa9a5d34b048159b636d84b6acd71c5c14e88faab7b592c2fb95bcacd30a443964433852210cab33c12100f15996aff8afcacc70e2c94142d98dfe0b7ca8382d8a7fb1dfc92853378efe4cda16cc2d927fa51f23f1c5cf0fc559863008c90acbf0a7c93c565dabfe32e2b2dc8ff127a224491284ef0be61fbc3618598ac73))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4cad68cb681031e1c23d8af3049a2e6c37a9151083e4c1c11a869f0d4e32dc04087d90b6a170465287c909ee5a2c1a2852a81031e4432e86f5046630e45318a5f1256248c43188b311f624c48c082cb0d0e1fbc1cc808107e6130418c83170fca11b22d7c92b0a074abc9d54499912224b41198c390b5e140c65284991966242c65d935d173621446018313076e1dc466e86c12b8133764488233187233741cf535d9122140c65284991966242c65d823318722bcc9a8c3bb0dea0a64448892d0b8205bc3ec916f8e6e0e7a485c23318720cfc8ca8c0307620f4c1898af3173605bc9ae44998b5e23b448586d30dce49c4904845d093232ec9a88b9b2d7645bc24b9448893316bc48586d324121a7c93886e70a06329449688ed0dda1dbca96823527362e6ca9882db076212649fc87d8a737242c2308233187223e438a8c7ca6a3593419f869f2756300a8d8c5bd0fb1242e2818ca50b5e1c744968233187231f4235871511f22e6c9cd8cbb15e61bb43b785c12d4d23e632d82992bf1140e2d7871d125a23b41198c3914ca29843e491b117364d4462f86fd08e249c490484df09ca1a7c47c8cb30de24eac601833f19760eec3b787d92b1216d41ff850329b651a247cc5af26a2317c37e92090d3e11c463e87150e3a24ec47c823318722994530865f2bfe46bc65b82a7124a325427e879112164adc2118b4f2bb65a6a9a8cc7d0e2a08cc61c91b117360a6437b846324462054659865d2add46c62d7871d28fa59e422e869f053e1bfc47c892d14ca298463e93512b7e46c433186650cbe32dc35d8925051e0a2c64a82db05fe5a6ca00535198be512416e916f079e32ec60196c515e516be5e9893b112208cc61c871707b216bc65287e5243a47023f2c23318720c4439e83130fde300c2f985fb06fa32542618b4e8b5f08cc61c83d90e2e0a7449d8891125a1f945cd88f12d7e300c39b87410e7a0cfc3f78cbb0bc21bd41dd91f7102a1f640b284610b6a16ba3f2c23318721f941898c0325b30df488d525381e608823f2c6ff046630e41ec8717053a24ec44891c121e205941d887e5196e4b642f084f70b661b9c36d84712c351f96aff87e5196541d6ad58c7c8fcb0ec41198c3918fa488c62f87e520ea32ea911c65b0dde118c40a521d846630e466ec16f15e5252620b87830bab1be4a9c4269851e0942119c17f249e08cc0bf83ae846709a44918931046509a61e38c03079632ec579817f245a2e6cb62937d18be170489b8ca484672f4c1e58cbb245a2e6c14a86f5078e300c5798269046632942e0933f125631f4b2587392b2d08ce5328a6102fe45145e987170466325415783cb197648b45cd82950dea0f1c6018af304d2252447e8b4f01a231f42da80bd267e3374495955d226e317a119c17f04d2299453087930fde17842f9884f194908c63a7925082ff08cc20a86c3194a17548d98c0304622bcc134922d173605fc8a885d1196608ec82d81a51da905fe11984150d8632942ea91b3180608c41068af314c229940bf8181241e05f45a78269245a2e6c62f9535014221846c9859f0476375465986010f0657b464a45d5a44608c220ac3230f0e0df41e38350846708c4106938b0462083419186c3194a2bcc5308a6502fe0604907817d169e09a49168b9b0f9608cc8d9838104ae13dc3c193f12d16325462f95350c020284430859f1ba908ce916923b180608c410683230d863294579817d169e05fc1348b9b06d6015c3c487a10f3e51548ec8c95196e01cc03686010e1e093ca6d87ef0452218449a92530b6a49a49be8cba84630c8c3618ca502fe05f491682310baa0f1c1f0823324760dac02b815123b108ce20a85d5074a1b0c652817d169e0594134823327822f4c65b879129ce31f220ac5d5078e300c11883e10d8632940be922d29ba4d44238925b26de0c8c5308a6502fe06049078b4f04d22e6c014824f082a32cc11d921d18fa4c745e980bd1c8d1056a1e84150e061d1c259889f06d917569168b9b0d86329457993510baa05f413492292c194d465798165245a2e6c62f80a127b20ec41e583c71976300c2e49350a7b348b45cd86c3194a2bcc62f80a12a6a09a49158dc30daa0f149fd8cba84632bcc134922d17365b1c3618ca515e609a49168b9b046240042eac3c5077e32ec2ea8c0284631b0c65285d1245a0e943618ca508e22984532817f0302483c0be8b4f04d21bf48d79263046231f49ec8bd2ad8f317ca9a80a11b054d469a896c4ac1b2f4c5a78c7d263a5832a8dc5c918bd48762378b248d871b0c2fb8c7c8d871b0c5794be5882e14aa361c1650d86408c65d46c384d248b45cd86f5078a170436189230fb24df439a87311806164c9bc922517a624ec9ee46c391a224c42ca85930d861cec3f748098e222022134c26918062b1e1e3855f86fa0f92134d22d1736157c65d86f507821dc4a8d8b4f07ba2f4c15483af15e61c74180852d04d24c440478ca50c22230403880eb01da06145f284310e5a0fac9388107192a10cc2ac4269aa362d3c1ee8bd3245a157c65d82a90e3a0ebc5328a61030205fc90782fd04d248749318ac70b3e5b1a563caf302ca2e6c1e0832d235e1be4b6382fd18be54d465983590b6a5b14050823b125a2b1c6ce56c795e60cb45cd91af0df20bf462f953519660d642e480a10476) (ReplayFast.packedGroup 6 0x25cc50b4cdd8d8648a46ff83cb19ba29f26ffc38524c932ee361922924ca0c8c9248cbb0796295265dc7f1070a2942361ccbb0d861fc466ec7f5123a299a361ccbb24ca0e146528323249229f452887f3123a1b0a65dd26525ba0a244568cb2996f0f041e2894c996713d43bf93f0994b4994191813527a60ea41f08065001a03341004c5faafa4582622c9210eb2249235bc6b70d7201e24fec187030613dc00f952a93eb31144fa91a513f927d630b8c5f00ba005403189f70bda1fcc3fa8a0b140e1dd49e1899f12a602c496889f509d6134c8c34c9589fa4f1263ec6fb0e55317e62f8c45941631143f989fc98bf31144fe8c5f0fea281a62fcc450af2593c3064c458b06281c3f891a5141515ae02580490e3615aa61cc6ab2b391ff637f92fd0e5602ec3fe4c139c02477c6ff4c03863a31125e9c5cb29252e6e3d083250ec92d3e30f901295e70f74a734a65816602e437f948094c7012ca624a5f8bca17bc5a34927863a304a485c3b9014258fc8ab48af85024a4243ac31329c10bae191826d075e4f34175836b10bf054ca39466f926e21e449c8863255e1bc414c831307661dcc11d93ab058e0ce4b4e833b0cde111c14192d28d830f1c9dd924f24560404a0946bf88ce4d4a34dd351244a17040b784670d7d126614c83b92a9e1bdc39f9080891b1bd41e287d888db11acb2492f50999106e91087068743070473f43458fe60202187c5f309de596c9df83a1126a0622179c4ef2aa908e66e886211ba908ce45788f88103020465d86fb04724564652408195e608cc61c83bd061e2f4c14e83d9068a2e6c37a82f30d7a0fcc2368c030e6e1dbc1cc8cb3111e020462f967518f90bce1a28b9b046630e41878bd307b20bcc5798239194a172420d8c5f192a44dc63e81652b56453c8fb446d868a2e6c37a830f17a61c5c1198c3907b20a7457983bd0472329435e87d9260648dc402892302ca118439e89310fde1784200c4f70b650fce189877110090d161198c39061e2f4c1ec829d05e62bcc1de8239194a31f41a283f32bfe32cc3b792d918060c4c9db880511fe106c49e95ab19290d161878bd318fa32dc3c8823318720a741ec87170cba08e465292d918064edc44788ff2b3624f462f87ef0bc20902187c71d0f9a2bcc1198c39061e1e7cae7826d0d3656b4af38b9b0d3e32cc60183d50ede0c4ca369686861f1c741798af3046630e41de8cb7061e32cc5ba86ed0ede2e6c14c83450dfa317c2e48c7d24621f621a2c71d241249c422e86bb290a0a2c8bf805703e60faa187c71d05e608e465286f9241249c4359830f0dce11c4b2b8300861f1be493884cf0cbe1e44387871d05e62bcc1198c39077a08e465287c9093222bca8f86e917360a4c18796bd11e64534934885f08da4c1462f80a10b925b148a5848d180608d41ff8400861f1be490486b50d6649c417987cd0466299453080c509d601e4040821710150bce11c8ca50f920d145cd82f317a61bfc38e92712b9e4bf45ba92eb0cbe547a179c23318722d3c5798167077a124c47f893d111e47ac957829d068a1b0424c88450e2e31f4ad580bd256e180c179919d192a0bd43c8821104b209d465b830f2ac657fc437869f1966215ca07952c868b0d145e9823318722bcc5a781670d8247dc47f893d125e08e465284f70dea21d464a87a1121616d42e48c5f18fa11c412091370dfa1c5495b96010f220bec1368cb690eb08cc61c8af302ce1b048fb88ff127a41d21a2c23318722bcc5a781670d8247dc47f893d0e2e0d1464a87d18f2618043f743458e2e08cc61c8af302ce1b048fb88ff127a24bc44791eb0472329427b86f505320ef424c88450f42242c2e487d118be31f405e92b70c06467417a8791034a096465b95ff2ac632cc1a288751805242e579823318720ef411c8ca50f921f6499f876f18064e7465948098f2a2022433c0bb09992146231966f12711b0611983db187108e61198c390d8232ec42883d317360a641d88af302de0f446018313073e223c431877f093222bc41f922514c6297c37d92d10fba317c2da96c12ac202848a596910bf606e40db8239022e50ca428c6c127fa32ea3f2c5f90b291f3e14e82f3256644f2360d6c30932489490e94028d7f1bd41dd82990b2e165439a87430fda201235ec73f0e661ce43a086bc89270a749dc448d89261afc24644c18cc2197c35d446d846630e41dd86f50532106c90687d902ca45ba20dc60b09fa16d42d584712a362bca1f9c6ed2bfe32ca1a2c69f18fa020465986ed0cb61bf45328a61068a1c6c35686af2c221cac272807907e656ac64a8c7d0f0e08cc61c831b10ce04c49c68b4f2ae63294add96ab17a50fce0408cb318fa1bb432d8233187224e449a88fb229a11ac1ce8ca502ca44da1a2c76f0dda196c1198c39196e0d141ce816507e624e449a88b311f649a4492846108d61f6464a8ca50b6a13f42d843f3996e1e441198c390fde56ac95b964b0bc232545a7892719490d163c8888f11fe22cc47d893d0d0e13043f74081846630e41a283f308da106c04087310e661cdc3e78399111e23fc98388b311f624f434f86a70fde32dc34384c118f9106e20d86fd046630e45328a6107b20f6c5e98b4f241249c41be83eb0d6a1394b3b446d84664e8a1f9c23318720a7414c8bd310a22e6a1a2c7170e1e)) (q (ReplayFast.packedGroup 6 0x284c52589592576494419f89a70796279c05089fb031608ec0b78d64a0c73ddc3be8a590fea29b2830d2d11eef3ddc3f887f514cd3dde04087f314f93dbe01c803b0f063dae37c86809ea700e401d848b0912418c32090609e9700d401c803b1b3636546ce84850c82365a665c4f7006e00ec3bf8cca9e93196c93a4ced857e4112665c5d30a5529867648d89032a3e124b9c6f312e528ce0ed81d31e89289672281d71c1528863b1852a943f1d1c3aa852a93ff1d8c29449ab9f024f6c79f4593a87e164a4bfcecb2b463e1a4bdcd471d82063c755497782923bda361c9ff0efa282227fc6f5241d0fe6a1c927085130a244bc8079006e17841fc813509fe59544bd44ff8bc225e403c801305120fe409a84ff0d8600dc90084310cc24f344bf898d0622573c4d5920d02ca59542f0824122560f5451985ed0e2a284c4fd89a712b2299c23186f7196e0a640508ccb28b10fe64bc807907f225dc5108a61143e17ac5124a618bda17f451b4a21806e00ec51085cb09ee14ac953877f146728ac3f88a2e944300dc01d85fd0b9613dc29592a70efe28f43f88a4492f725ec52585ed1441288e51785f714a926ae373852c9307284c2f28a1092ff02a413687bb00ad25ee2f285f7144913fe3d081350ab613fc3b193cc92ef28cc2fe8a2087f317cc2fb8a1e851325e403c828912fe25dc2f685fd13060fe44bd498d8f421e1c18d958492ff25e403c897f0c0617bc512497f851225e403c86010c06287c1fcc5cb13250a264bc807912fe17ec144897900f225fc4c683f8932700dc01d85750a4926364c98037007651ac3f8898c851325e403c897f07f226ac2f28289130526ae4bc80790bf625fa1fcc5fb07f10a264bc8079006e0a223bec77d2b6925fe4bf86031441268618d837d2d6d260602480450dce585a4bcc049008a0bea394c7290bf6180c511472992f217dc4c043f992fe17cc4bd42f785ee1bf417b83f90df21ca44d58f6f00823d2c67682f70df2472c7a48a611ac2121c4d082bb1ea526ae0208f4b19da0bdc37c91cb1e9229846b083f908a21c8cb3d8f531eee3dac15d8669135533b637f82f694c300f470f94970dfa0bda425c84b04291ca67b58697889e59ea17bc03d1c3e01047a583f919de33b4a0780ed0d2e0bdc17c86e928e21ca234bc03d1c3e503c076806f00e201047a583f914c209bc34b86950e51503e0208f4b07f233bc01e8e1f281e47360668021003e024404991cd2b2610c2a07c03d1c3e01047a583f919de33b417b82f90dd251c4393540382ea0cac9e9444b88964492193c50b0a321d92088c32702214fee1e78122a7f30e9c0c348c982ae0882204c5350811216e0ab885a84b7096c09341198882347207dc0fb023115b6148925489ab112426a88c90ad9212e4258308a7b314d440851cf8522473a9e2c63101014f060f980fea77f1fd457153b980fa20829d1c5ed2b754e763269352a5270eec3ec4c49a526313c2e08c48a52716fc2e48c7a88cb4a4c232539b82a252829c6c64103e24d76079935382be088299fc0ef04414ca63f88b46a6070ba441052dd88b61632959c41d1852109c60f52918fea1fc457a5265a7f249942dd85bf18c116e62dc85bb15fd49969fc8af50b6e2b5a42cc85911052b3e57685c3159d49262e285c718b948c63679440a3f703ac110516181ce0c32260c6d70d9e13048b08726898340b4367920924e20a2c260502d8ea61b5c37087610d9e1d2c1c2927106da0c041f5898901da1a8ca2b902ca3bf477c02486d70dc247ec8efc76123bd483e14c8804a3bf4f4c8bfc17502f2483a44bd3250bae514a415d17f23be20ac3a5917f0d9e1f743a986d70ec2225c39592310982403c4c4840707d60dac079902d22c148c68bf87530ec20a2c1b5521d90ca0b2a90dd48d0161339e6738ce58342063c67251f785221302415c82b22fe477e14886d70d9e0e14260872a99e30a2c1374ce799e2339a415c3eb0d4720ac3a9876106da0dac0a886d70cbe1b3c330872b0e4e1174079828b0d461aea8cec6d70d9e1caa3f2c46b0fc9461e1e783eca2ff1b5c3678726a05b40b4110516f86260edc19c5161851622b28abc517095d40b636b86e1112e07cc18047fd8e3a1ff268ac65f1a291a663568698898311742604dff8ba244dc23886fd095e12dc27294da994b329431b863522393296818863120590a2627a85750efe4ca2135c6d50dba1c9a0bfc91d0f4204d496e83232502499414486c31bfe04bca948d1502fe13d42ad856114c6481410c872d19ba08220bfd15703fa07c46ff86c32a5232cc0ba8323249234543d0812f2d6a48b483a92dd24ca0a2494081350f9609ac345921b02fd1a2e38e868a82ff05fc3fa87f3194a31ac2338cb082ff05fc5df87f118c22bd46538b9d180a2f5465a84672a4132963fa87f317be31ac5d38c0f15fe32f4b1b952084d713d43d0872d240a15742bb91bd290a329407a826b243254d28abc32320ea499409a93d30752450c1f0913d8daa1b7410080cd01da1caa83ac2af02f24512652c26b0a021e84652954b0052014c1fe4d1589ea1e0c9f84cdd88b6345220dc41b126932ee7f18ff70576362a652c7a104d6552caf84a61804e09ac21846c3a4ca0e1466e8cbb0d8648a41d88ca502ca4de491687f10fe627ac5158a61135e1dc42fb96390dea) (q (ReplayFast.packedGroup 6 0x15c9d4836c8e4b1e2c3c88cac8d9343e473e84bd21fd1b0e2fe8603167919fe3bc852686770ba4173907a8597397472882e51cf90b1e3cc8779265503ee1d98299062608ec3b986f1125624a449192af10c621e48c09147058e5a74165916f06760e7c2238281032a051407d466f804200940c5449981b2037c69b43f38e160a9405682da856f1c74035c2a905f901a638482df05ba08a412940678df21ac4a8a403ba1fe374c24390f280732b542e08c5a806f1ab439240359c720bbc7f2402b839a077c79d4013834206346b440118ee64e5a006c01307e63dbc53880351eee004437f89b5005628244fc89ef001a274c0338a1b0e2e25a403595208057004c1f9803514ce00ec01b8f7728d629142f5879300221bfc4da87f51ede29c400689d30e2e250401583d90fde19bc4d089ee806b0fcc009800d13a600dc01a8039007601a4522946b1326126453e85cb136a1e2c4b48a5514460b7c48683b122da2822034c01307e628bc0338a1b1ede29c43778069001a274c01a80390bfa0adc4da82df121a258c1d8969714110ade00983f300ce286c0358f6f14e200344e9871713420adc4f7449987e6004c0338a1b00d63dbc538800d13a61c5c83186c9056f54844b4406b88c628ba034c65b0cba29c433f8a7680cf004c37e801114963dda032c3d9053a222a009c065002626a44cb894500ce26bc3fa91a5134d019e1f98997056e1bbc32d8717283e0ec41e5899d053a420466589a4802726a414a877d07e61dfc66580650dee004c4ae8a4d234a49440508a5907620f2c8b586c280cb4b44665877f13521c5c50889550df60cfc8d292510fba276c4c183b1079616d44f983d9062605bc8c5859280271bc432d8ccb0efe26a414a871700ce0194034806b0026255c19f925108ce25341d883cb11f6254444789b880271bc432d8ccb0efe26a414a8717002626f423388fb11ae126419f8a9113b126f619f89e280274b4466582950e2e08eca9083bf2296119c42e8013230226e61ec8f7893531df400680370076272c19f865b13721dcc8d289c90fea2734a0f83cb137a0c4c51b8ccb28d64b444e389c5266a27024cccee51b5206847f9499787a655a24b1c3f307b248b450446cb866e0cd46da44838f0e4592240c77527850fce50283f31ede1e1c3f887cd25523ddc53689a920c63d2c3b78d65147a418452843f38fe61fc4502800d006e00ec4f48f6f07e612044dc8997139a27241e0877928d63d2c50b43f38fe21bcc3e686ff002227ac1f985c912c512063f987f100ce019401b803b00d201ac240899913d6279c3bc946b1e96278465b906113c512063f987f1090226bc2f189a689031c5c3f987f100ce019401b803b00d201ac14a83c108fe29b452c877928d63d2c51c9061149d11fe1e086f30cb608ec241914708fe4df44958863090223ea23fc47f09164874365448387821bcc47288ef114248f443289290596120c9be448189020b2a4f4c76f0ee227a251bc00d006e00ec3c58793139a51ac4e24a17938a41844e34a138e3630e2502c7cd140a1fc450b8f7693d33dbc4f44a058f9a1fcc00886fd0bc6284a1f9c00d139a00d401c82df121a0b6c1d88a0505260f641f9467f8df219fa4fdc3d9276d27e601b80390f0e0f1c8b2467f807200ec33f49a9806a00e44d783cf05bd22a609a80568d131e1c1c687be856f26d43be89a885130aa42964013806a00e450889f90796545a006c00d00760a2400987f3056e1a242c1867b14b11a2694d800c856f00342f1828900261fcc0068779007600dca3592a9255628dc3c9871d25764b1c00888f5255a297436a869f0e1e0ada144c00d05124b44032806b0e3a1bec275872a80270034009800d258e29dc38780110daa4aec4da871d007600dca358a450f264aa44f7877911ea1a7c15bc2fd2756096447288a70d110a262ec92a6802700ec33d8a70801b00d401c89fb056e3d4c159800d0f0e1e0c90086c914e208ec0098a0907660a241ea8d90851302844b440139ea6003490086c90f060adc538823b0e8e004c4fd806700ca00d401c806900d625a405082891b3a0bac53b86bb0d42367a006d12b001a418c7a58f53056e004c3c589fb2402295452284670be613bc4d089ef0eda3dbc538865b2756239446888a90b320c4c0b283af141148063f88012a2571a7c00690631e963d4c15b801313f61fc452a8a450be613bc39684cf0a7a25a2831c037007613d42ba85289ea70adc00992bb0fe226d27a5c037007613dc2e5852a945713dc2e586070b551a6e27b85cb0b610ade8d2800c802700348d289fb001a29f495d8f6f135e35940098a3d13261a6c2e58a50802729b43b7906114a213dc51587150bfa172c536876f0cb61bcc23d8037002600e401d85252ce21e1c4f5823b1e963d4c3ec904312560adcacd50618be62aba6b2c3c512c51a6e4fd8a7d0b7a3dbc536876f257626bc0068037006a00e401d84f50aea14a43a7878712c627ac34d80a1091a08ec502892b12463654154915b11a2364c8a195910fda0594a9149fb801a27ec50bca4b142d27ee00689fb1497175c96549fb8fe2469450d4959807e4c52364c7870efe27ba007d14b01421b22006d06320c23ddc3bf8ccb001a020450b8a5112c61bbc92893c307620f2c4d78a0501420a648b5400d806a003c00680390fea) (ReplayFast.packedGroup 6 0x462e8c587f5173146663f88ba0a3171fc49368ba09727501c1004b83822a472c8c14a9b863e09421cdcb831732174c54d839b17252e0e2e585d915362e4c5c18ba094cf087c10e8a670d6e19343964a67843e087453386b709ce1cb28c4c4e909ce25441f5439b8bca0e6a5c1d1890bee2e0a1cec29d07b20e728c4c3bd0b8205bc8cf86c516122df63f987f117323dbc5cf439b82de4b445be84670b7e1654912839b03122e641d8947aa30b20ac3b2518386360dfc1aa517f865605d41d45163851e0a441aa51358d3e09644894a138846284a893c6a722c531c62f585f3194d23b62bc85750101208e0f980ce88975204a644351805a037c68e425d914a515212dc0e709b502fe18d835080070a0c225400184ea097441180bf0002000c12d487583ea03fa433c7a7294920563ab87c913d24c1c3d7891e8f7f0f649ee479d88ce16fc2c8439b8fe60e6a3bbc7970d521ddc3df4699852a20522dcc45129f116de2a2860c87370e6c43385e51276164c2db95ab247246122dbc39b0f36219c2f2893b0b2631c4642439b8bca1fd443387f30b6e311c30b88ed19420e6c44885b90d322d6cb5a8c0f10ea2bfa34cc58f037a184488445b98fea219c2dc45b78c2e219c2f2893b0fea1fcc2c98cbf11da44c4650879d0d322a041cd858f02fe184488485b70c5618b43178c6b220a440480c815f09ca01e254ec7f5226923b649d87f52316219e37d839b183906260b7818889033754161905c873723b42f285b50736219a0c4c93b112206221cdc4811276164c448941f067e0ec41e58abd083a2a740c4c39b0e86062255ec6fb258923b643385e512761fd42c9889111da1bec19f877f24a24f0c1d883cb157a460c8c491272bfe45fc9615127a24e05bc1ce518997b610747bc8c0aa30749441e583b127860cfc37d85b50b260b84904869f230657fc8c4841d153a464e3a1839aa30749441e5833f27862af41d8919323061d0c0b7839aa3270cfc92893c307620f2c8c18abd02de06228c4c6fb17b61dfc2ee92712786319c57d84cf0a7a2e8a433c5e512761fd42c9918910ce1fcc65f518bab5644d63f98c8690cf179449d87f5231222443f995ff197a16d4643846b2c961c5439d873d24e6235c45c913517be09b489782fb0846219a89ac46b2d322e9c9168c47226a47028c4d239231131c6355877918e146262f2893b0b264624ad587f3190946263f985e51276164c8c2d3a5193d2af654f8abf11e22b2254ec41d02de2af44788a9ca30730fc5f393ab16ed45fe5f38b770d3e4eac61f45938e1e4b520c4c593073a1cf40c4516f829a1a128b2c2872b1d44ce3e3871b0df61ba2898c2670d5e489a216c77f0a510c1609a912f04da1c7c9e6842d1872031c182482d8ed620b43d6512b8432085c03c446f8dee218c8ad80a12311047e20b811f00510ff623783fca25329141fe50f3a82229649154e5d8ee23972877c0890305418e90387d8918b1c3c21385fd1189409e3b890609eef1a7caf24f6f843648ba7a9c3bd09253d2e1c283e49cbb00c401783b72be939460ea813f13e6528c8db4cdda4ca278c653400d801a33726cfc00d23bd365e006917e8d6f003435b4a63801a298a62fc00d18bd213e006884e93fb00344fe4d65801a5a12665c00d261932de0069666929700344a54c39801a55f25cdc00d23092c86006952a952300349764329801a0ca2541c00d2b4129f6006927689bb003426e4321801a0c8253bc00d2505227e006889e94e30034a7e4a6d801a50aa533c00d28512976006944494b70034a0d4a59801a4d5a52ac00d27ed1406006850094a700348984a51801a466247ec00d11f9293e0069182949b00348994a4b801a4862522c00d249528f60069128947300348dd4a37801a46f2517c00d235900a6006802880f3003403c4a238f961f240c34a1b82824f6250bc5c90b7e2e5a3e0c7570f81284615f82b91b2d26e609f89b89413025c23c4a058ede47124fcc17107b6433c3ea87bc93e704fc0934619a73613d430c49ef82de4682412c15f104911b62f8846c861f1e4c18747cf87ae1f3a4f5c3d72d511ef63c987bc93d31e0cb4549e78dea4a4a4f1c5bb249127860a894c28ccb19945cd49db8e2e462a4ecc715256d264e0e8899293a709cca6546998e361a624e6c5cb2ca10d4e3c3835293971e1c9af49c98f0e4dfa1a8c78706a10d5e3c38356934313d44d042f7807e0bda1f7c78707dd271e13282fa938b0f24a9247018e0255ea480c791120127063b990ee937b0f74b1449b980664cf230cc1ed0c31124e0b38492936b475419349af838238724d4c4f50af219fa4d3c1cd03be3d024d2c7470e9a15724d0c04b008e15e43cc855c933b1b3436a82fc932f012c02384fd2a09264e0228047130707340e48e1e92d3012c022902f1c8a12f4813480390064bd449043558f0e0d522e1cb231642170c594415382a651bc1b14963887a11246ed495d801a55f492348a5863622924abc6fd2589255635792c292a300348c94945a5d6033c06584eb01221c7452d48df801a237a452c7a11505209692d858c885300e457f8cb10b7e31aa01cc0390b9216f457540c194a6259c2e08a80800b209445280c1000a10a24a0c145066a0dda486d49528be1492445c4f50f324ac23eec7a10aae157409a86108eb31a1c3ac84c68efb)))) (q (q (ReplayFast.packedGroup 6 0x3812753cdaf03423baa1a7c34f2391355652592d522512a6ea16917f26550d3e54d834e959f49945678ae899bb0bbc83749e393c633742e485c118b1339e0cb8f86846f00fc11b497ba4de3cca475c9151d66063c6a848b5916a23ac4bd95b71d4533960098ea6998f35ac0d08ea886e301dc1b84cc5831a063c6aa4cc199ce331c6728cc1031a3312a20c1a9032635b2a1fc3270686508aa1ec1a71ae950d66c5819b1f0d50ce55c8af5076e2b0aa18cf43202e07547c3433b86760b2aa07c2e505d238da8f1c1a1034a3772340cff7281e3af232fc14923c5100e00f8252820b1e0c32f85170d02056c0828403064d50ae00a8182a853535405953758da64dd27c5c6cd2bbd363ea148d8f1f1634f40d98ecaa85350a40d381a303563542a14d55f034a06a46a34f8b836254f46c54d8f9b0254f476042d59d9e363c0ca8f8a859f0b3c16a4d87832a361aa11c15b2631507e0d281a91aa9506e0d081a51a6d503e0d78d7ca7ef06bc6c74be58f062f929eec36d1872104c51053db865600a29ecc6d32b294f363b9866b2c4623929d4cfbd2202076c73c5129a25200a2986d4b52869393e0218041007a393a456c35b0eca1b844564e178392071c73c42378086385a005c237001534fe0178031005a34fa456c3011159396e74a8ec303be37ca4d5d30d135528863a78a209c83396c72052f58daa5a8276ec28104ea3b72861c1d51efd38660e78e08934f38644d38f6281af038c06b49ab93564bd471081df1e49429685280d6a15706fc0e481cb1f85429607393a8a143023ca605047a08e429421d90aaa08f111c22090a08cd309f41429046881f00c43348447081d412e861827f20954dfe01f937e9e9b3d347ce81df1e4d3d360ec81d31e99447e314911ea6ff00f4705444d850a11324bbd2ab12ed4c3697a930d039a072470440e581ca3902122c24506a93d063cd86889cb73d040f0902e81cb269c80940d781ae039472d537ba6fe4dec6f74e9988be1632354c45907ea1a5c35484309bf33a6475f81c71bf14bc615592f105fd4ea606c8e40889f012c22780789c2f00f470b4a1b807e286a9d1c1cf038e3a829cbc1c71ac14dfe0e381cd1d3904660218118889b1134a30537b839237f26fac2e505d237d2728c0fd1ca14dc6a1c92088a9b114c2a681550b194d9e1c483e4a6bf0ec41f253578db21b4439550898f961f1c3f987f50dc6311a7c2cd8903363e12426c041007a38da19bc337211209ec826433784fa0a04821433386660cdc824400784fa4dc443e887f105e21340038126a67b04ec11e9335a9460dda995d37b00512a461918a90a64f2a340508b0a916b23ac0d388b4a62f0c4c1d995f313814c56233956aa61f38ec7bf81d31e7925ee0cb819b1a7923ae475897aa61b3cb47c081c71c554bd697a81d90386075470552f5935607040df8e1480030b9c0004a33944a28cc0df81c51c3d289697a8a3314494bd67108f2503c23e2272cc13d02763af2698ce491cb20aec69852ed8bca2b8296ac41300514b2e27793272c914b1e3c386610f3e013a95dc15d01e6237a382c29f0cbe1c1437452b789ea15dc294400d808a0032958c229049d4ab61f89498a557051c0a5814d1d7d19e633c94fb28614aa607581f72a7e10ba8e7c04b08aa473a12ec25d01fd4a9e078845729594a5e08395328c37186ca0e529383321662519c1c114654a369b3914f0fa14a0e82d90bd066a3c422e7c5cf261d49de0b7839f22ee4afa6b7cead1f0206846b75275aa6a03d2937c12500b606fc0e38e308313119c0c4524b9f5a3ad419a8f90a38b064c0c68f20a12f48f48e25057a0ae373c15d9096a38b47145c8524995c617cc574523d8bca17ac5c452278ba6456436994a6a43b53dc2945219832a063c761520f84320faa0b1c21702c534ce06f80e301b2361c0fb8d32a10342045459621164542068408ac302d230b2840c16702e22ba259ecb3d2101481e9038deb1aa606646bb5207a40e3f540d78eb4a40f06540ce8f20a403011c0248056a3bf01241458078831305bc1da953703114146277853c96fb185c5be4a1194224142240cf1321b637540d68480a38b17cc5c551bd83de0fa28ddd1bb0bca17ac5fa51bb97fa17cc5fb5081a102570c5a250818bf6574a676d26f19da0ae41618db099db33b46ce44819e26436c82e84812101462e05e88ba950b2a142fd860315b1447e31b8635223d420619b8a92a0f319a412f4d1f8f32347a5b7cb0316de05a454a5051a0a20aec6e249ad877226b2807c29925192cf62f785eb0bca2cf26cac033006200b46ca4fe982de1c1a5d0d4430bde17b42f58b32973f191c7b64465a52e11925ccd0790c6a3fa25bed3a30bca17bc59a4b73a91a523c0c54b09828a053478e4abd9e6a071c71949ad85321bdc84046a58cd2111c35247758df62af43ba87c7201e1e6c1c288f5070e26b43be8047131246ec35b83eb01e631f436b91e10af204da4d6c45f070a49c491780f3113e057c02b80490d6d0e6e270931684bf2e7c5be825f23162dcc4d68b0907b60e6c5becb9f17421fcc5cc49ad96fa2e845cf89ad23752e662f18b98a3771dd447a91a1a45e466610b82190d6d42ce82790b3066a3bfa5cfcb9f23322e7c3fa91a51731462e4d6918b173e46845d087f3173246b61c28a6707d546868c59423173d) (ReplayFast.packedGroup 6 0x54649aa80a49e8b3e240ea8f448ebb1d443ae836ca96b1fcc3fa8ca08a471d5429154ad87b24702a52cacb15820ecc55054a3876a3082a50c4f70cfd52660789414a8e71e6c3be404f8f0e013a226c14d089945569c0875722a951be1c1838100f12d8e1e28b62956f0eec1e08ab6a8db51b459483dd176d51b61ed969ea8d32ad4b1e8bb6a2470aec7ef4ca5a2463292a30c4f706d1187630e86a4a8af0a9c61b43918fe202021c7c391071d511627284df00f140de03a967c8d4b40dc3108629206109fe13f86a485430a8401451238c5a18bc315902a8c3b1874a225037a24618d481b545388d6234e469964aa88b18ac3179032a8871fd454654419e2642fc19a905ca87f39140ef8f44a2432f7c1ec8c469b2f1b843b08d97228541be7e18f13032a37521f9c3f31aa9125e48194db238903360768497164a033218fc4e501e9091618f82449fdb3bb40d08db09ac7354c2898d629c8741bc7214da59b4a3b840d08fec9e233c447e081951ba540ee9c991209f2b02bc27284b89aa7354c7668d8d032a3e2276fcedf1a51368e141827b04ea40ea694cda305ca0ba46944da39b4634ba76fcdf5032a388e76f82e505d2388a76fce2b05ce3e526facdf51dbe0b9c6fe4d53a87e3ad40c78d52a87f06840c68d76a87b1c6c94c4b65866a0aec5b254358fea1fcc57f5299a7ca4a624a2c0ed12893a0e741844708763a22a18cf752b323f52a15c1d903be3ccaa0fd3d905b60a948945121853e59e438e9120a817502ca18541ba83607240e38e7ca8373d9c0e68e1ca817502c0e481bf1f81502e79981c31ecd362ea058ff701be362aa05c0e301ba36ba9fbcebb05ca3b0a9f2c45f08b61cb29edc13504ca015a9dcc38107d512e637e84b8a2cf0f6c8b353b1830626aa9cfc4632a414e4e38e932f818a4e7a25cc4b90e554bfe50286ed265e24aa1c7c38f00f13c5617493b8900b453c3df44ff89fe3c544024f4d8fe6256a78ac6ed04bd265e00f96068a07182c4cb40fb925603ec28148f18e2a1bdc14c88f1225a23fc39c92fe9c33556478a8f75038e3a4a708c1db1c792af67a68e109467099c02b4a259466289455e81cb1c31336e66c8d0919e6076c66d4cd999c634040e78cd899c707040e28ce2a6f748342ef5249a8b6536c10551499222001441a4d05a292342467981dd1a0938e69248e38a67b041c9f2533389fa4572995cc3906d94bb60d2937aa49317bc2fd8ae8864f0c9c804c74f201134f60c98d3c92ef050c4bb4a3382ca28ca699c0e71a65478e2fc96268d8717dc361494184fa25024f5c5f913d527a63e489e8823704ec08d4be589f22f92334c2810cd144ce0ab933e8cf30a3c33c4b758cc244ca3acc71d16e91c4638887588007039c0014a8383022a0a8bfcf671f82075c8844e119cae38440ea8e24a29345240e281d119f5452668c81c31a0138e654485e5151500aeae2802b1c22072471c505fa3fe09ec82f4f158396073c70e4b7d96fa56ea69dd4811a753a1e021803d1d0d377678a8fc9032a3772103c2010a92081a890d1df05f93a563e593929ab335640d78e94a22b1f2c1d18d970ec9349e69381af1be53cde6ac82bb1e6d2b6e6c182bb1fc112de38593d9096d2b6656d85ed0bca2b6256dcadb0bee2ba26d1c2e71b453a0e74184411d014446a758bd29a7734ec05850098eba1d84a1f4ecb80ae477c47a481d8f062072245c48b224237ac24391149d830a0499e4915a3c624526f1cc590be6314a6ecd4011ac5122e2458dd9090a378a245c489091644426b1cd631d82064c0d48d769d833e240ce8d8c99cf49242f592ec833f3b04673819f1d960644759419fa2fe067c7514ce79d8245240d18ce69d834024760917f1e0940268a49009031a3ee28e2d32b238a3e240cc8ecca38b47140d28eb4a6573f54790818d206d358e6f58fd5031e40da6a5d17126aa450a48acd4b03523c5219dc33b122a34f46b181af1d4534f60ce81991a7929c653883d515464f6a969c02f25a54b561de83b9161948ce8ea836c869f0d3c12b4d379c0a34dc0ca8e309adb06646b651c9803e08b45145039a2e24d549194f839f0647240e281cb1e653e0e7c38f4303ae40da763c0ed26653abe0b38169186527f6a1589fc9b0f10042ef44c5898a40da6b8cc3b076a3012366c6d700a614443664ce599ca40e49fb8ece898b40942628e42998f331c0c7818d1a8935366a68eaf1ae23e0a6a6cd871ae2063c6a64d879b0e3b1a937c349276134ae07080e701b634aa75bceb7202545260d8917f03323dfa69dc70b05a21ba2009c0132291245648a833b032606a469d52658a1e12ca6b6c1af036235b2852c1950332065c6e446cd8d9a59b206bc0d721493c6619a933c96572cac2e48b2b0b7e2d2266ecded286a4022567c9e3159d26be4f1833a92ff502c2c6497b81660b5ca4048eb8ee22aba19dc8eb12fd016e4bd926f135e016a165c33b0596337484d4de19e3237840ca8fcaa3933f540df8f74a2ff06940d581931d553c8e7a181df1c853ade6e781a11e193a9ea9388c0800304fc0004ded9bda51046e4818f1f7106ce0cf81b31ac537b60c881ab28792cae59885c1165535e697385b299cb507c79181a11bd91a063408ea7035206946a14cc5998a35e475b401399ca004c0c78d429af306846bc4d71831a06846b8506fa836)) (q (ReplayFast.packedGroup 6 0xb944044a4b8672300c19c817d0f6a46445388aa3075e2efc5f18a4b180a318463f8bd50dee028423182952a4232d437c87832a720ffc24888ab2b0659725f1cb9d14971fc43ac808085e7325c65382f318fd26066cf9403164a50b44c08a4a9553107c5544b91abee0fa25aecd9f055230da538c17d0b6a529c373847708ea450c195925f0246017c538959e95531e0ca9c4a69aa920dca4a5c69f2bc51c460be8aa912950e46213871086730e4419c8a6918462d725c5c591032616625aecc25185a13bc3bf86fb2b924f0c19f92510b6a17745b88be30762304493286f7014214f423388d7099e456c431927109222ecc1ff8717052a54848a58c35046a3daa471c77f2b910e4619c833f072202044718338861f0c4c1874a69ac9e0ce2471c77f2b92593c2ee95c90b6a4f0caf786fb0f162e440b788e324e224242678a6917ee46ec5f5905116d129a6189876d14d2314c5c58c9308ce1bdc14c865d0e1e5162534c4ef0d8e4afa471d5ef14d246ec4714a69862629a45ae8bc5053249da5c8d3c32bde1bec6448c5917fa2e4437b829918762f2c4848ca30e1e1d1463b4c3b8f1629a62328804921349c4897826d0b720bea479c3130eda1b1a471d16d175921de0b782f287231dd419cc39106711d661c287c30d4748048d0439198764b646b843398f6a0ce4b02929b01010ce63da953f01021e2c484871d0722325c94e8cb90cba1c3c19c878706fa4b641f58b9d0d460a643ac9289194e26b463086fd2d0649c463f869f099e109c23587108eb329a427b8ebf18c21bdc63f87458cba54f423191a686730e44a9f890901024a7465c865d192e1e2c60283130eda0ce49448ca702de13bc3a28e99244a2234abb85988673301465c8a69192e02043ac8b9d07aa0fa41f28219042e0dd419c88f32a7a31fa19cc76d14d2238c43b955b067232d411a87832a5253323acc71d2cf24e4c3ac947d260a40dca94529dab5a02a4897826d2a12573c8988cb50d3e0bec6028b9d262e031410b8a2e921354fc040878b0f6a0e445ea8db52a960df44848cb9253a55563d287a721752426638890922da329aaa5cbd50f16552aaa7c1f107d50e46a9f8390a53b325c94e8c7f0b26484e9098924aa97301494e8804aa7f1ed494d553d9012249412c869f133a48223a5c7530e9554263cf826d2bcd4da638d879f0d5a542422894d2a58f1c74a4f4ebf8ba244dca2b93691735331e08981b898e31f246634909992e24246388cc789ee4b1a24eccc71d7d029605c80b1014a127424d86fd011a12ba812c915204936d63f88db4a9ab1af46214537834a14da92ec7f10fd6539c64b8c61173a329c37b80a1052a13bc2338cd12a8d125e3068465092d1ed692e87b512ff4f944bf54cba2e2249c9cb54adab0e223aa0ac71d28f93de614c847e900b0f644028f78a4cb309460894d5185948661d883e8a29f4994ad54d6f8f7e453ca5647b38f660faa6a4cd6f2432360c0c68d489d7f3afc6bf81951ef949968a7839c973f1cb413582db29962e7a92ec3850f6a0faa694cdf5034234a274cc65d0f2249723dac15f0f6a11cc74c872c9d970904a0a80b3011a10023dac3850f6925ee55886fd24c91ed60af87b501e611cc22d877912f64e6c765497b8f6a11cc22d877912f603cc0af8aa9070e01e2000c0d9000141c617482ef20e154de6d881af21611ed63da8f7eaa6743b43d390b68f6b08640af953327361cb43da845f1d9554ce10c897b02be2aa4a98c6b70e59457e3c5916c9de33ebc77f81951b8536d61ec8bd49a7736d477881951f4925ee0f8897b1a7618348af90289a7725ec30685d1205125ee0fb83f91efe07d4a9844ad895a25ec05c44ad895a34eaa98c72d0d561ae4a395525a84e529aa25d33123be4b029fdc01d27f51ebe3d7872ca42f1f2436986db08e2485a7bfd3e502393d167bf81d71e791ede7a287b720313c96a828f8103c63c92a15d201265508a611483eea23f296c2d85033851a015a3afc02f005a351a3a5c74b0ec21d7c8c24d91851a093a365cd470d963642817d02f1cfa3d9c0e98fc0a05f50ac71881d51c3940ae817902a9c3f54947b481d51c3d1c16382829f289540be88f902ea057447c819862520550d3e147834eaa571fd43f98ba6aa531ad43598078aa4b07647b44d258106076498140d59a4a036406a8d689a4b389406f8d24a8cf490c1ac4e1b807e00f470d4f458f6e3d127b4ce7f1f86074c7b453478a4a115c9b6517f9faa3dd40ea917e9ee744147b981d51fa1471e9a391c728cd548e3cd804eaa3711648ef551781be03646975515a1b20afc6e954fda9820084a5b5077a12a39d41739076a233111c21d9118874353f40e183a0a9fb3f0c0e68e328f6f53f48558f3503a23cb23d8c7b70f621d92817c6310c4240baa82c1d703ba3cfaa7ec1c3037e3da2a64c1c1037e384aa62d3a31c0d50ce5a885c116894e5ea629433299136366c693971a7153ee73f8f69038e4062a77c71b29161cb2486c089121953b608089fca9ab13bc3ce5433a98a0f0c1e28b68a837535461dcc3b078a0ef45b84c3b973a0ee461d4f23a8363c8cadc4d71a86635c4a1983bd07862f8aa73c7f117a953866c0819d1efd535657a94ef1531532e0378252a9932ae41e08a98a98b2e7457a83bf1809530e3cd94ec87cf46cc1f340a581e2) (q (ReplayFast.packedGroup 6 0x47c31e89e505690fde3c186f907ee3daa3a2c23b13821e946cc42b58436295ca4889cd24063244b1c83af20ea2e5c1548c7b0e2a317405b80a10dee1c7434582fd0a5a07f491d8caf1b62367415a874485d71e7c1754a57939a32444798a57180129c610d949094af31ec62e8463179e1c5452b832320ea48b405b8b97077e548414a80a10dee32ac5c48b8b195e1974ac1881310ba482c538956097171e7c8988fd3025e29da5c4c7152b563334b1244b589c21bf425a43f787ee498a31ec63d13cf0e7408f89e584364e2a31ec39d023e086c4e689e70c7a1fc4a4889e5171258e47b78bcc971327347b78b89191d27964e6821b13ca2eac5c58bfe971327347b7842918b62f345ca86f308c65b14050892b255e456c459848f2a7a133c656872d1fa61a7c9d58ca8946b0aa438e92d70d164b941ca80c5231254c231ec63d11e73dbc270821b0bae0e6c93f93b9284e4984a1e463d8e2a273410d87f1292218f45fa8b89146a314464786f5052a462423196c508fe24ac64595871fa6323231ec5fd0fe21c544e69075016e178c5ff842918b62e549be86f308c6028414a892b2a42561c8d48ca911e6335431e8cd09717462496b868b072a0314a9849e7823e0e744e687f11ede31e2480c3c50fe22e1247ccbfb077e2e3a479ccad0fe232ba2cbc467135a0ee42cb439d823e46941ce487786262e5412f84ef10ee1dcc363489582de119c2df91970b2f1ccc2cb483386360d523dec3b507722db21cec11f0f7a0e7201cc7f100711ef696b927b0e3a2f841be838300c6107681d83d4873b047c5df839d112a30cc901821b185e1072236c4ef0f2616fc23695bc883b086c61584ef0f262edc61088d311e6107421387bd11ae22e445988088f7b30ac6108bb72c6e086c469841d08da305c419842708d613bcb248599171616d40b28199033a24cc76287bd1b0911b621384ef0b7e11b43ce48f397d21c6c479927f182d23ce235879d11e657fc62048f391aa235c3cf91310e36282c7a4969906222de40978bca91a711ac27787932b5656f449a92210b322e2c0b28199033a3b0c3de8d82912b0e7408f8bbf023e480c479816f1ede225463a8bc9194211ac1ec89db0f16234a44acf6f240658dc3c984ef13ce11ac48088d711aa489445988c3127656ac3df912117ae23e45d89469112923e63cf913113ae0c6c96c812f16c229dc47c8fd317b12f5eb3f8bdd0a761e9434349e797864e848b648f3823e32443c988f306fa4b5a1cec11f177e2fac1ce89e717c617043c984ef0be61fc460f8bb52c9256f446b9225117222cc496821b2432281461f8bd7182a13847e9841d2566202640482ef27292f5e2e09649244a24b446b846b0de65754b62873317ce46a496c8b7693cf1fc461845978e7e1ce43a086c70b2d20061e793b488c31c6c93f439d877a11842e0816f13ce17dc7f487f1233e2354912839d125a4d445e38a0516be13bc5eb824d2bfe2ebc5ed8771062620024f3cb93077a1e4c2f987f122da2f02230cbbf17ee11843f88c8e88c3118439bc7f1179911862fe87930e2a0ef414e83d915521efc4028939126a453487895a50e6e566c1de914d2b4a49a438a821b13ce16d40cc81930fa61fc4761913f18b6118437e84e122ae0e6a4f3c7f1140a279c5ff8ca9049a2e525fbc7f118f12fae7b7811e97c71fc46144bbf8c0e172c10d95430ca619542c084e9177d2f8610d93b906fa0e0c1ea8bcb94ee51f25dfd46f25ad2e4e3f88c72972351bc1f54aa987b2453a52cc95500f126061de85c929a9252e87090df0a663d62236c8d708da22cc1778808920317c443b48f3a40630043fd8bce912b13bc0b785f111e621da434cc0f17be1fee1da88048f7b51545c947b58cb64bfa38fc71f265d125e1e183bd17c10ea68c99578867313bc3c785f1084e49cc96588d711661e9449242f38ff6225208fc2f320460bcc19f811f15862ae418982f30df62b8c3c9877501021db43bf964f275e4b449e18ce715d20ec45688a9909de201437b846705322ab4480890915e10bce08f92912a7e020212ac6ff054645c41e48b9105b908c68bc8592823f0ce4811823106721ed4916811f2996249c55182f30dfa11941b4953f01021fc4a738c97180a329c5ce8aa90e2e0a543b68255196a196c11d86f10c1a31fc7c890670f7a0ea40cc87a910f60cf21d4c46b10d259221b4c2a90e3a4b946b242f38672047c49387b5245a08c423283af0eb202043f894e7192e30146538b9d18c21c5c14a84ef0dee119c3ce853d2a42235c2678cb52afe3f4c32e8cb8823f0ce4916823102ca0ea41e3937926ee02043f894e7192e329c08f928905e5047e1e3942d0f6a177c9a683c726ce05e41be8415276a4eec9008251042e047c52c836887530ce40bc922d04620ea437e894b1b3e1a2c4c09271018a07bc06684971773520c1f5494b87520ce40b287b5245a08c43ac80810fe2539c64b9289194e0bce5ce8c7f05e6235c3dec8b308d65a6465a9151083e4c1c33b912712950ea63da8339245a4e5c0ba816504622b3c2ef953507521ef4345961303de0fac99289028f7b2ee438b8be30eb202043f8925d0f7a325a5dccbcb175a2f545dc8a4b8ee225ca3decdd30f7a028462c43a98fda378cad4909684630ce40be8a4b079608c41d44a4b867205f489b8a4a94e3) (ReplayFast.packedGroup 6 0x303421386fd13e211c427b91370ba253440b2817702f629744998d5528ae2ec41ec8aa9202206ac87c43698e2a17ac3c988f312ae3034213881f057b23544a78c00819b031c3b9800b11e61b8c2b78c0900162fcc0668be917de17ac3c987792472102c42887be819b2fbc38a85eb11e609545b683ab11560af4490940914263032063c00b070e52d41c3800b0ee617ac3fa8a81190e1c54063885d0e3a033437e968324e21174272946f05930fac1f28217083903366238a8118d6033434f8c45197e57fc35786ad197a44ac98b83eb2a561c7ca3740cda41259e49b886f9174e02ec8078cbc818f002c3fa85eb0f260b24063881f11a5031e00587f5190e1e4c2f586170592132437e8a811b2e18ac5ef868b24e22d741b480c703de0334306897f0d4918ae3fa85eb0f26270423589af2596235c2138cbf245a5a045d396991979132638a87f50bd61e4c3158631245a27045d3846b135e253c46b8427117232fc2649681017632f4345969917bd0b266438715001609546358ba7077e0eac37b80a1115622c449882bd10ca1fbc96680bb0d162f7c14a82e90591270640f8cb091ef0e0c1f547738fe6002a248c7730921102e4e0840b11ed27064e08bdc881740b420549c1988a1a7c47a440b8e3a4bf4b2f951f293e27021c3c7790f360e141c39331081526be2dd964892fb109c4a7c46b2c924b2c46b863112f924061dc829901421bdc8b548f98fea2daa434cc1510d230c2248c5bb092123ce3f987f5181d23562e385bb1801234e2e385bb196122de1de8b62892313bc189816f092121a62778a030a7921763f987f51942311c3c985eb10d11ef6a4b89ae8f3b422c82283351dd91d16a3483c3077a2ea2032c9db00c9102e1c2840a8d8f18f43de8be88c7b0efc1da83c316f114c6a9793aa89a314c429c8f5a89231b1c4a7440ba40244ac1f54405a9b244221fbcefb1b7e06bc86543dfaa6e3bb2197c0b72d1202e20c9c32f07be06a40c98d6887bf3e840c78dae865f3dec7fb819d1af90bceaa882f30352064c6b542f385e63df218ac3151df23ffc0d08dbc862b5a340d281a91a890bce0ce8d7e85db002c171d26d07390ad67e1819d1ba90a6e0b29170825f1da43b88bf880170e7400593790c7a0ad42c79203073a002c6cf87cb023e04bc63a846b05c62e3c47c8bfb0e3a0aa46cf858f2c721a2c96b89cd0536315c17e945b018e0dd465080a124760bb43a182f307ee326a179c23b0e8a18ec6ce42edac72315c3ce853d11ae133c95792710e5a1be434f93ab19350b8e38a96392cbe59e497e951f0ffa096434f949727b222dc1ac920b2bfe244c64f412f825e16d414dd403043629c434592d728b64c9448181fd067504be277871d0552086c538868b25ae0bf405d80c5025e11ac38a964911ae22e426484cf0e5a28dc32b81fd075d04beb1c8bf3170e313c3ce853d11ae133c95792710e5a1be434f93ab1905002e1ce811f13ca18f415a858f073a047c9019637025e31d45e4800b0b7e0a6a005c46b17f6290c5238a7111f22e3c14a832305c61cfc27884f311e6315c37b80a12a425574af0924111ae217445584d10e0e452c248840b02da002a171c29508d6292493988d72d32326c5c58c9f0cba557414dc8f318ad097e14a846b04be1cec39f91412c95097e23592732b7a235c39c91a8825f18f415a858f24060e7408f812f0b7e0a6c10d858f04be234c479858f04be11ac538821b0b7e13bc83a80b705c6235c2cc81651a7a4514a2a913c85c711ac53888b91166202450e425f91e63122097c11f073a0ad431e8a710f2613bcb1b858f24060e5c0de89012c9256f446b88d5244a456c45988c3025e2ec45b08f6f17be2f5c12f829b91e62eea12fc9d513a2028429e84cf1fa62f649118f49080a0f7c14b829b062a0bca097cf6f11e64e84235964911ae1e4c27795bd117222cc4048a1d255e489446a9075016e097c4db812e84bf592446b88b910c61e4c27795bd052a0284b3a956119a2335417282e90c764b5c6649395199e0d7c29a8cc2825f0c8c2358b6d174e2e943b68b8b0f3e097c09786ef24463d2414982ed05c6450c9ca84c92372108ca69869f0cda4ce419784871a8528765c08a1d18d20c8cb4c8b8b18c92406277963717e62f0c5c38a350b22235c48082950dee548429e957f1906133c32e96730e5928d6233890191e6313a31ec39d0c7a4de448049c1a92e0d649ec4901856a18f45bd839d2806170408f890108d61c542fb89c1146a1fc44e68bf9171a290437a937d2c721a2c4958c550176031c8ad88b90142292c26484cd27a20594267842307fe2a8ca139128946b0f0c1e28b66939b086c51a49c18b821fc450088d7244a22cc49693a1140a3dbcb1c953d139a302caff8c069203047c15a863d16f627042f987f11ede24045f88771155e58e46264b8982ca0eba5bdc39d14e2047a31ec39d023e279431e4a578e66551a31ec2b5073a047c10d863d138252444798a570fe2178c5fc4a578bee1c542e087f114ae24ac49188d124e61cfc7b78c55171a2f1c14a959a94af5b149be8b7a93833dbc5c9463d91e618f2404c427101118f62e087f1043618f42358a0111ae489449694911ede27345b58baf0dea270424649cdad8a4df45bf49c18e6646a231ec7f1043652442f18c4d17e2240481342b5873a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c497484b70042198c28287cb07460f2488a94af0d9930ae0638be10f4251d2611cbe100ee031c5f98bf789ea594a5f9d68f07d52f86aa7807682c7058c2bb8b728af715ec2ad4ba9a4fe13845bdc71b146d2db62bc9244946f30945f944b784820ff6337843084174e5ca9583bf11e501de03b88e30416031c1f5807707ca086c10c82170fb613d41fe84b70986477ca8d92b689871cb47b684eb08ae10b225bc21718550ff645480c684174b4403bc3eb042e031c1fe83e500ee07dc10584b7292e130c61a462b89d61cb2261cc2b0dfe45c41168a37098618ac3a795ff248512de1f28c350dfa011410c821722e228dca0384b7045a130c3a78be0946f482451b927084170fac03b81f300ad026682d909b0576374a03bc0c7013201dc1054099818e0fac10b8c2b07fa086c10c8bf7037a2db44f1809896db308c02483e507fa031c1f58219042e2db41ac8c35096f1bf416d84b72a3609aa51bc45d059102665bd8a1c80ef0fac0fa80c7184613041f283fd043608645fb8217037a2d9c61a82d30132278c0598c2b066e007c0468ba9146e1c6c678826f0e5a01dc2754099818e0f9404c8c3582fe0f5204cc0c707d6085c6118c2b03ea01241fe80990f424f72615c1230206130a612c6d52569308e0638c23041704d41054c2387d607d402b4c1f85b218f4a95905321250ff6063817f07f93036b0c808098131fd43f98bde937336b47a890a9210e428c04f89b89803300404e82bb26063832600cd231a4a355a5fdcdd121320aec82c43fd87d6086c063821917ee177c37e83fd026a1e84499875d00ae082ca3a93e505924732455c3b511e50ff61f5821b018e08645fb85df09ea07dc0fa88ab07ca151c2db850f07aa0ff404c942a97ef4eb49068bf5a84e57f4b2048ab818e0fac10d8219042e182c0fa84c30e9e22aa5f9c72d0dfe12e4a4582da97d7063c6f24be997d2066c0d68ea897d335140cb8d6a845b08b4ad94be38d2a33c25f0d467050e58c48954bdda37e43625edc4f50a552f5e2a394229797370c0d78efe97933c840d68dea97570a0478a4ba999d2343c6758f191a152e8e519936a972706a40d28d2082c715ec0b14b8f9a5238da225c0f108952e2ea2a8d1e96f73c44aa98d3705023494981807d1ae92db6a94930696cf4bf49aa91f49097038c4254a558cc21c6c52a44d5890e13525b1c91d0bbd2d76876905521ba33b483c48d385ca234a3bec7a10ef929c6a2f84a5011a4dea537c14d028a3c0a38fc0d901ce39ba30fc1450e3d05de871861f02ed297609a82008a0b1f2c2824a558f4205fcab842739fb63f941398fdc948f068474e4a4385d2449238fc13f1d35125e24b94a30e3d22de45b8d7a946f0b4416b86e8946b15640258a548c57130c3b187a1026a18ac2b04a338e8e1d342ad43879b920e1c7dc4a1daa9a28740ce81991a8928766b581af1d51284e84d8e7d217a3d9c000907a836733746f681b329c12846224843d222d280e01780311d71279609a82088267550c09a87a10265207e3d595a68087010c01e881f1d0a39247408a6f1d1124464f293f705ca244479f49e59e72244475d49af81f225624bbc9771a9e063c7584977834206346b948b7916e35040c78ea4916f06840c68d668d8f25dc95589ae82675ae4099463d8d8e18f445b48d5a00e23547db49cd80e2252421849c194224242499c7a1126526be7fe814502923b224bec9111ab6068479d428384f20a0c83649578506569a099d69314aa04cc0c5494f807e00f47094933826a4fcc26149219f6e371c0ca8f028083010401e8e4c889f0e041c1844f0fb922ae27a87a10fba48cc4558528915b1e841c08c5f12ba1b5c4564917897a452246ac18f1b8d0cce6c091231fe10cc61998ed506623bca469c2e91c9922c67da8f01032a3712365c6cb05763b4a455d51d1466113a43bc227239121a6147824e90bb21544ae48519c7640041778fe6903f010c01e8e6490071124408478f889215c230fc6230c3e40123b9d42d2d251c7e24b8bf28d4b51aca8e888a8c571a5c510453d8d3e249460544c989ee149a248d0e70a6a3d7a20ed06b1ca9102e7dd8f07032a372a1d5c51f05c50e1e0ca8f0485c7055c98c42bd9dc6369c0ca8f9a846708ec6ce417b832a3c6a063c0c702f6469408f417b82f6031c3ba877f2c9e408c96893c30fea323c6148c5512022e320bdc0c702f60af42f4877504660e1c2058bff09de1dd43bf92d127862fb41718b6a870f1fd40bd4233818e408c063817b057a102c37d87750bd21dfc9d792d127860ec420e871b070e1fd438a8793092208cc4348b768467134c2f4823309de05bc29e88768467118c5ca8ca904660eaa248cc5b182a1244631441d8efe57242da86fb27864b443ba85e90fea1e4c20e84d30c56200c26487fb186118ae6569051174513264018c452c122f3220ec7930e2a17a462d897d18cd102eb2780c6870f1c6c37d923486d336240d78ec885c7134c29e42bd818e1dd40bd82bd02f60b8c06387f50efe16ec3ba9023183e0c4c1da927705324f0c5c242e3818e05ec3fa87752c9e31e215ec7f517e106ae78d9031034237920bdc11f05c6031a0bbd0e50c66402a066c78f124a245c3d640c78016031c06687f317f50336063800b0ee62fcc3c985eb0e2a03341b48be911e6255c6068427057a) (ReplayFast.packedGroup 6 0x82603b8610821304dc011810925c1052e382923a818f2fa469d40c3882e317a03dd4330b76171c5a440778186086403b815d00f6052c0634179953605e4014420791a610720a5c1350f420e04062c4f528ea298c2ad40c38186238c06240e98fbe1c24a8394808187030c063807700f603140b080e907d20f2c3ed838113ca003409a96b9040a550c3e384f5117e15dc5b9866f0316562c42e4133a5a218aa074c3e907a6516c4f240c5818a031c2bc80c2818b030c0638575018e04d406380770186058403d8133018a13d43d0817f0702158410283e9001a46cc1ea872d28fa50f45f284a6818b04cc061807b00ee031c289814b237a03a40bf838107aa294c0b08381001a46f41d881650a1e01142bb946f018a1e84a3a84230a2213d47ca947d0e5a1bfc5b186d90e1a50f4346869f2b0a199492183110cc6081c47696052ba2223c459878d0fe232e2103c3fd040e0b9410486290c6e41fa104cfeb0c4a3fba103c2070c523fb2103cff50c4a3fe2074c0c7018604cc03b804501d2243a0a5c07b0409046608c814302963c7a08cd035028e3b3a08bd46b0d52222a061c0c700f60464061808f022d07ee78981a1203104ce03d8208823301ecac080c6822f04d43d0817f2b9a045a061c0c700f6030a08bd6931469034e06b884d1d86404c80a8273028e200a061c17f14ba57340994095889248543c7407b80f605fc063407b80f6030c0f8831f0eea202a03dc0c704c215dc03b81610186182c1c08b7301a601748d9831f2d2636440f882071a7e07ec0fe86090b6e08dc29f85630cde14bc0de83e901ea0ec41ea84cf0f8e1dfc37d8a55115a572403d80950b6a143c8fa94212a9204646d181171a520c34410886f1d06203c09e81431bdd045e6d18077018646cc69f81fb03fa08dc0f88165063e031c30485e10a5e06f480e822504f20fd409d81171e6e2da21facdf5104237ca13cc63911c220f40da813b022e3cdc47c4225a24a347441a8910823334fc82383f5023239640a18e96823334fc11281a112fa36cc6d58da1106a09e408c42259dde3b4476d82251dcd0fd675e82731e7604ec4d7426180ee10ac18f83d5018e182c30480c32d261bec3e391b309ea0fd43bf82610fba29544e6442b954a030a130c4f5085a4b4434b87dc840f54d41f492d107a9030e06382070af2030a103c0c702fe01dc10383e127fa10ac061820704c2031c304807704320f840fb8161063e18f477882bd27ca28e417d88d30cc50986063807704324c9400b890e840f01dc061816108560c7c063844f116a0cec66083d50a1e1f6c3e382071a92474400993b90e020d6c00688b71a9a09d4172916110de215c13086832531113e215831f018e12dc28983d503650fd627a844f0859030e063860900ee12a4063817f01850e5660494e70101030e21584c119820cec45a831f018e01dc1ea87c70fb6582c1ca87a10c12182c27a85290fba1d9422783f5018630e2260c0c702fe01dc992801d002e009406384f511561dfc3e38c5f09822572455c31f101510ae455842b01de01dc18f94af002a4f94a37490f8aee51ba455c0770856031c30484a98c160e0416484f50fb910ae18f945b072b2974063431f863e10ac0fe81f100ee46cc06386090c160e4c1ca8775134212a218fd169115601dc1c18381018e05fc21581fd03e246cc304860b25fa0c7c2ef89e31c86218434082e91812137e0408db52c090c7e18f8b732c62137c51b48ab818e01dc21581fd0c1605fcaba8877802e0e043d092fd121e1c6cb18947d01e251ba215c077070a10aa034d19500d11ef643b826e8857031c03b87bd02ba18241f0821908560e040fb860b09ea245c16f94f51452031c27a817f0c12182c03b946f1472012c44487dd232a198c4fa8edf11560af248bc0c709ea01dc3de815d0c120f8410c842b0702182c48b8a298aee0b243ee4917818e13d43048077043207dc0ae817f0f4204d4305852f037a51bc51c804b28ba4a0417d87dd25a2198c4fa88ab122e29c49538a20922f012c1ec83e121aa434c8d18eff1cd63d5c073843d122d22ae4558d7088570e04304860b264a13d48ea8023003a523c9238577089e1f748e7842b261a470c51482de8f7b031c03b838507020e0c5cf87bd07a60fa23dec1350402582c304860b0f7a1c2ca22927128fa501c5bd4b9f818e01dc1c191d5248e4c94011802509ea04d410083810c12182c5cf83fb0fba0034347947c973f031c03b9325003a04d410086ff0e5a4824a8144a9858e26a4a3585df093e12a407a92548f7b177c3de4a619b7e3eb40ca8efa92ef1cb4253872a92af1e8499549558f5215c2388c7a512ad152e15193548a8317b42f28c78898725dc53044b78f8e1464289923117ad0b562ba865682c7331416a407780ee058c0f683ea87fb3adc31b862520310b260258219042e28bc89584510e59058e16480c717c24b5c1f5821900ee5a3c1f283cb2c9e4b445fb816309ea130c14588a88593308c6158453018e15042a5804b17c201dc1f583e5225612dcafb83fd0f921c441ea82c90dfe25545cf952708612e7e37f85410a22143c7c680570cca2f8c5cf43fd80ee308c61580c707ca114c1fe8c348d9b0264941952b16d1198e6048bd50fe223b21fec3eb07ca012c89586ff079225541fe44b78096114c89586fd12aa)) (q (ReplayFast.packedGroup 6 0x1d2a114c077065e08a21a6c285081d08a603b834d04520eac043441d87860f1458043e780ae50bc13743ab87ca05749298c2524550e96a17877c869b08a41f38d8e845301dc114832f8b3e1842114c22929d601dc30880870d1608a41f083cb0792169403b936f24b65a3c04383a30f960cbc38d8613069a08fc29285272a3a1e0c2ae86bb113e1cb21a6d38d23a21e0c94c432f8b4e01dcb47808707460e9428283ab047e0cbc1b04283850617142e38b30865f1be48d7968f00ee4dbc12b841d072a10b419783dd069910b61ee86cc883b01dc9b7925b113e0db21d5c07726de496c043947f271a50bc2064361a9561fd420e432f8c5a0cbc040434d9b9e06bc786432f8e2e1be43f88c61173a301465a847d2a410b3e88591030f5642f2114c22923660faa141cb2d0b922d42114c07704521842130c20910c207340ef8d591e4508a62cf80870452098433242298b3e021c27b807704c208a41f5872d05061324292823f0f06116434b94850e361a741af844e85070fac396829112fe151468a931d225e4a62114c861010e0f2c11442618b3e21841e5950f04531a2c340839505d208267218b931a4d04661a683ab21863cf2088c16f164d034e05587a9217102ae3d387a52169021e03b822902220984088822900ee089404391b3041244dc992801d016603c4038832f05a602ac28f851d26c6030ea3e872d0e365212055c111045201dc11280872366082489b9325003a02cc0789524810f021c1b082cf0411022e58a87f11625021e10487c9045204441b08077094e021c2cd86ff07060e041f492710e5a51f416983d3233a518c38d86130116034c038805d015652143c180c30f89034e3d0852f0e5a28bc2ae804706be15b446e83950506137c06981191f3a063477241199c4606346fa408b8a1e144421a408787060e04078945f003e00540458087291a237c8fa843908b6114422b93692a92393c15983e905a60f4c46e839502320a0e141859d006a18d4216459d9c4637d417282e9031a38da141cb990506426431a8ff28507388c6fa82e7031a38f208cc08109be04643d29099202a0a0c787814328a1046684f901b0232368ca2844a78dbe129ca7944a99e56071c714444f8aba184a1b0c3e900ee044487782090b3e169c114844f29b655141ea8071184a1cb499d8360889f184ca008876875707240e18f2a869b40047ab81bf1f5d082e89b852908ae13aa088c20b045208243e480770222496cb0783e101e603aca138c250e5a46741fc95d9089e0d34a5383ab0f42184a227d19506c32dd4a42434d8c7a3bc415e870905d20e52088c20b04120444167d22710150446105822904121f2403b8111264a13dc0128017003a0b3c28f838114a6317c30942cf8f921b7c2d8964127b2184c3d0834c82231bfc105822904121f2419d8cc1002622d42ce859b2a3e0f4c1ca8d4905ca22dc024835f06b60d8411681110eca552438d95ff059e5874902851b283d082e114820900ee46cc2d3859f132e113c1f080772c1e03ac0798ab1260230941fc95d91b22082c25484df0cc6307a254cbcb21b1113e104859f04520fa43e485a7095246cc340886100ee265cb5d844f072a0b94174838107064c747218b8f0092552438d947d288a0f741ec85c28fb71e943d490c08cef0344b4480ce8c3f2fac818440d8e5a1034395453f90aa5032215c4f726d908a603b83eb041214fc114842b07c912b61e183bd162d10ae21580ef0f922784a00936f284e46745b394f3095a1c6c3be86128857496ca4494f3094a5122114c2092c9e08a2186c7a9029a22ba03ed3031a4a01f46b942298a7e01dc1f5842b0cee031c114863d061a22c430f80eb26a624843c6c7a92789187e31e82bd1162039c06382810ebe1c2430f803d14de24842248a431de1187e31e87090e020e1c15e88b101ce031c140875f00ee496c08e85490a1e187c4a78ef1148634942218fb08e1337ec69681951c511c066b68d47033a3aaa186c53f07d6082403b9253226e40da114c6771f1651f403b83eb0cee3e2c37f93750a7e10ac104925300be057c527859b05be57647c586ff2c3a0c3411485288cef14fc03b83eb24b64dbc21582090f920f5452987010b3a166c2278709059e1c6c309878d0e5a1aeca4586770a5215243be478d80ee496c9b7889f0ef91c2603b86ff05b6309492991370dfe0b6c81b8c248e03184ca799333284e1a0e81b92528a7f08241f5853f00ee10ac877810d01de4d4cafb94dd24b64dbc4f4890d0ac251f2332c6fd2b5d198ea95862d138114fe1f2853f09520822315c72b0ac31cb438d86ba8a7f082403b83eb085614fc2cf86ff24b64dbca3e8c250e5a1c6c16d948b0c261aec33b8bda8a7f0fac9c6807724b64dbc44f82090b3e559421586130a7e1c6c21889a526d514fe03b925300be496c9b7889f0f92294c37f95652a02255a260d025122a3b140d78d84896f116429244a9ac9e0f52253d42701e2485a227c6ff0e3a597c0a592b8885b3e7c774442b97e601dc30983eb02ae048c00e802511920174929820909ee1f24a13919d294e147c62f441d8fe62d6a197d137065d0ff608090ee84e709cc593419191aa3e140d381911ae50fd63d38fa91bd2063c81a431fa64e2cba186c2df2c2a0b7213cd36f07d909ce0b78b4684c30fa4112c0ef2c1d) (q (ReplayFast.packedGroup 6 0x1bcc10784630e6a1c946568bcd27be197449c966b245a30c212ac255101d083e63c874b02d2292c9b28bf08373178439888230f1606e462e8c4f170205a43f28715231a235c9128c17255e24ec9ef8bbb0d8234541758bef18ca556c63441b98bc220f438a846303722e5c37b918d1866083c5e79271133a4de4154872d07d61be4902835f228a26948d987c4841f0a549ef89392d32561c6558fd3195d06e623187150bc205a43f290cf11ae236c91292af22b6218c459884112764f7c1079271133a1cb41f586f904b2481434f8913058a02840dc811310761f12162cb7905d62e92107cb61176e27544e880a10dee1b0468a848f036e2ec45ec820f04760b1241ecc7b170e05a423380a10b2a236c912884111fe24ec0dc86c527be044c6108bc30f8a1c7415482fd0f061cb41f5920510770d7c4d24823905632c45d38c6b190e29fc53d816908d61f9405086f711ae236c957915b10c6210447f848f036e1b141078c470f96229468a8c0f107632f2162c2c527551cc62f087f1105613d43988c5b189a2dfc0b4919f0fca1b149128c15125a12343b393f08e631cc4938872d0df21a7c3a5871510462e54654865b140a24ac95795fb275630c49bc8bfe904705a45258c2f05e11d2e63c8c8102d21dbc4b947318de61d2c38a846310460f7439a8b95052a20f424687310e6655b241ec92b124646a4498873927bd1cd60b489730e6a1cc4ade4823979a2d7c0b488230fc91d2e3798b8518f22f040b484670e2e0a543a58972907708ec9d59699058b000c162482392e6028446d87671082331c3e2481b877a2c0a407c3db07ba2ed23efc82b292e141628289aa8fb731b43008b348ecb20ac99186f90f0654e4a8087648f830c6c1b740d38fb6555488340ab8156034c87447ab8dc61d843cc931b0bce1de427a834128d51d9676b81848ec3195c2e58614875305bc1d44753a47e002a3a5c73514ad06d676b83c7036a249a1a0c82b02b20d043d847278c2e002a384d4c52aad1b862fd860115c11b7e2fd9660845b08b413746d7a1aa12fc73546cf9e8a07140e58f2a8b371edc2cd8f2521563cb2366cac907b22aca34ec78b0f262b92342c60318e519d60e88f24874319d41d081dd03a2079471043a18cea0e847c481d91c8919d633a86851c223e02342c1c5039e38aa33ac3a1203107ee0fd8dd48cd31d3c3e04663a53e512a330c1651c3d18e688f926a800f04f4003462d94ce4622306c0eb1045166e0e29504800f072400344db887e286a252c79313f111f6013894886f71de490e434d87b64a32183c44324220b3624284da84ff0ce457e42378c2e18241ce420b820e43ba078c0f1094a29920f8d3e50b1902fe8eb80bf00ae1e7ca2341b5830e504c8ed409d981a1fcc3fa8a8080fb0ee41e28b2880a30df405f40438086198436b805100fa07d40a8925b26de494c206407d80a2010c3a9801307c2475a028c0430dae1b3c39383eb23ee1caa021c59d00861d4436c86d100261cac07989e129c9010e2ce801307c2010c3d0804f0aa2475a021c59d008607dc309404383e216741f0801307a211f41d8861304160d2c2cd860d226e144c2da81130432085c0fa820d27d2147400987871ed6047c0de832d0bc252d4a9580430e5a0fe41ca80510c62415c02b920500fa429c29a8f4e80fb0c1c04e4051872a004c1968bfb00ae48148ef843900a20c1c843827d208101466ca80511b5a02844dc40519c3606f46998c01107601f2021cd95099e57f42759371087211441ca8237036a15a42b38043059a0144334830704fe412a166c2371b2a0274166809f1b5614d46ad42cd8d0a421413fd08d04fe40f204ecc0105d214d46984043813a010ca8b809f1b5102768ff905f0cd24232021cd950086203c441881b06f636dc8419049013a028416641b5846e18e4470883d037606d49f6809f069a18b43348307210d18b64dc862d00f90d367b08f6520b242ec883813f0699166e10c859b0c1918d62388bf48b3744dc5fa94a6841718342ce81f10c2618d410c821707c2166c7bf81f500261e1c294820b0e5a11648ef80568c6b1674009860d1efe1e1c264462d9ca230022e2cfd3081907c62ce81f10c25170e2aa8551139516c603886ba8087010c68e85652232443c220911280ff1be437e807f289e1cb22d2c0130f0e14aa2cecc2f002514160a983ea89bf0d1c1f5417b9bca05ec7e7447d879e004a1e5c4430d0908a63e491b48027004c11483ca889f0efc58f401388fa004c11480772a21004e0098229010e0f24227447d80ee08a423e8077002608a426f808728ba293430844df810e0f24114801300ee11f422744a78eae402223ec6112666184a227c0b7085b0abc8a242298026021c03b922d2a6a536caa286fd00e201bc02e94270e561cb430986110e361aec3d0859f150619d4257401380261d8411480870dc2450a1d6cc2507590f9e22492668027004c11483cba49e021a03ec07d1ccd004e03b80870452004c92d936f07c22a8c1d7914507ce227c6124013810e0f2c216807707d6184411486130026147caf6401380260ebc6a4807706c20e5417288b7228a0d7c9ad89aa886b30948a1442d8452021c03b833b28aa0d844d583eb264a0cac207d14307eb0aa49ad43ab8f520fd2197ca6906d9025e04b85a7030908a611480870f96) (ReplayFast.packedGroup 6 0x2cca445d4150aba4bac97e4877876623c2276c4ed009d21be049841a90bb4b5c93884e909ce51ba3cad3df052a4502268c5d9036904460b481108923252c268849087231e541c8441789fa139c3d094170ab610c4098841690af0f748c5484d85024a3c1bc46858c021a121a9c35319c634223edc6c30fb5210607f8a248b131a2c2c4483d87120faa41dc5fb105717dc59d482382d205bc594481b9fa21ea47d64229905608a22e1c82b0b8503c641580f0889720ac225453f905614fa405c82b22710b8e41582e28fcb20ac4da40a5905602923efc82b2a451ee64159456809f20ac02747b1905657aa193c82b064d1eae4158e948ee720aca4e4765905655c23a9c82b25e1186e415861a84bb20ac12e474b905643ca0a9c82b02a51cc641588a4893720ac24d461990561862374c82b16491b86415894486c720ac1b146a99056263234cc82b27d51a464158c5e8cf320ac6594657905656122e2c82b24c5165e41595ec8abb20aca8f450d9056544a282c82b290d006e415801a898720ac3dc449d90564f1a111c82b044512564158494892720ac34840539056014a247c82b1235120e41591e0883720ac3744417a26229da107c58f164e2ce459783bd1fd217dc2358715041e235c20e88b90ffa2c2a208c7f1164d0d4e66c8cf2836b06d40b142c58fe22cba0dac4e909ce2e420c4c389071629da08bc117058d058e2eb816282f31fc457541758fe22a320b1c16302ea178c0bc86570b9616d42f0860909262bb457f8acb15be2a3c3c5841a82f3178c0ba81b502c6195c2e585b50bc21a743988ad715da2b9c56584ef254a489449d87bf156a1aa42088417184a1cb41f5852d290905d60da816302ea05e432b85b50b9617843b2818884ff20ac9f8418983122b5c5768ae708ce13bc95288d7244a4abc1ff8761124e2a8456086f7228e2be420b8fd30d522bf42c48f0b0cba1a620c4c761124e1fc45758ad515ca2afc16288ea82f320ac0da851b0a1a50420bac657036a146c286851d0b96058c2da85e102f218244158165031205d49e3879f07d20ec42478aed15ce2b7c13f8afe82eb0f1c0ba418990561f2c1f483a325ae1ec43964179905612720bac17526b2120c1a981790ee60a340c4444f80da032a0b1c1630cad10760b78596850b0a142278b0c850b01dc20e4189882e09420b1c28502c61b8426183ab0bc216d42e5941507d220041d8820f16922cc458f8b2928da0622261c1b507561b8c33c41638a0a06d4370882b0aba0eac30b85cb0a3a18540b180b701720084038806f0842171436c83e9114a0f520b1c8b51a9a130c1ea844902c51b8641583ab093b06d42e5849c8cf3172c286851b0fc9157628e86e110151416415859f07564bbc0da849d8a3614349f886148757185c304800a850b195c0da87ab037a4bbc2e5851d0a1a146c2ae8753050a1bfca3e86d90dba1c6c396948b05b6525c41581bd0a090a169ab882b037a22941ea87df1169058e19684c306fa0c6c1aa849d0cf20eac2b9828502c515760de86e30aba1d2a3f2c55d0c291eae0da87530ecb20ac286851b27e11d86a3e94ef13891d4e2e5874b837a1852354c07f24e11576415879923560b1c0a986a90ab91cd60839341282e04da370c38d0f864e041c691550eae0f3c33c835485d70f1440d41b58b9606d432b41b98dc22a1c2f98a88836b06d42da929b037218241758ad715da2bfc5478adf0f16106c39a8aca8837559c20d89d88e6b2a3c57685e10f9648b455086f704be2ad438e83af05521a2c3b296130e5a0bf40808107240a26943e242eb8bc20bac249c49328fa505438d87f115aa2bac5468add15922acc57d86f30cba5ab2175c5e1245a0f0417583398fe22b52175c7f115d62a3456e8a9f1a2a2bdc3b7825f15660ebc9bc8165058a25ca12fc71507ba097a0dcc1b5253606e456b8aed08ce16d457685e115ce13bc2c8922512761a741758acb0f7e2ad4a0a83eb07d20df41ea42eb8b6a2bb42f08ae709de164446b8aff245a2b7c550833915fa3f4c57c969905d62ad20dcc5b5036a4a6c0dc87318bc209563f8869d15d62b9412a8add09de235cade88b30d9a54f457d8725984a14b2249c7f115d62a345649167153d0f0637a86f3152d06e62da81b525361784916938b0782124c56981b889271be43c1938b2a722a8c0b2848f8fe22b545758a4b157d0f063f882c5953e0f0455f41b98372248c46887f104ab2b5457592cf15c908c655b8a95076e2a4a0dcca050fb21dc455d41b58c2e1d4c0da4179a85a05e20dac7610f5616d432b8605037248642f081b50dfe49c4916820f16922d6c58a915f1651083e3f88b2f168e2c4c59386f3112906d61078b3b161a2cc45a48715036a2c54938872d0df21a7c5aa865b135a2ca4a5483af163e05949d58ffb0e0d06d623186f70e2a2d2444a8b29036a345458f952116a9083e3f88b0b165e2d1c59c86f50e2a083c93886f916a6196c3b789ad12e62e24593420f8e2a118c5a38b13112a2c9c0da8d15163a54845a941b98cae181490c85e103721bfca3e92710e1a1c6c10782310f1609541628bcf27be24d48a68493245a30ca162c1690fca433c912893b27be48b45db425598f6313c5e1816908ce4e449ef42319962321c65f82550461083e3f88255041e316c6268c67046305a411887e4841f)))) (q (q (ReplayFast.packedGroup 6 0x56ac49a914d09fe196c32e95a5180e302c1dd871b0d4e58745b544ff88c62c7405a8be707b656ac49c88b90e2a180cafd966b16d61ff45d744678f9a4964233855b1639119e2338bed2c722ebc38b8577016a2f9c0b885fb13b6165439e84fe8b2b17ec0b887ef219e24d43ea92f288cf2fc42bb86f308ce02d45f385f713de2afa2bbc0b517ce0bc44f683db07b22c7442e8bae8ab701dc55f44ffa6422afa12ac63f04a913b62ac8a3309ea59649a1447f83ba075c7ab40e581ca385c4d3446f87b617bc7e1441d98622d1c8c68b94877f24045854305a44e1842141c0eb119108060f58753019504c6412881a818b408c3bf93c315320314571811f2c9e2ba427792d115a238e44848ac302620cfc55c413185320f6c1d99314818b256c3e3877501021e2c3bf84f527862a648118ac303821d5c3988ab9076604c41b1838107060efc1418805001e2ab41008305117e156ca3a80c50aee10c410c866f14f904c609883bf8bc20a9645f8ad88263408c56187750efe4f0c54c87c70e622ae41d981c10eae13d4040878b050620140078aad040204d49ed81310ab651d49078a6285071f1c811877f03820c449e18a9915860a649688ad1037a593c5748467050642048a98891244a16542da95c885070f6c33c8ac2838313d43d09184837f3d7c0df900a834f376415241a3944a09740e040fb9f123eec0d181a71d6a35dc12e80fa84f3388c55e40fba802289203dc043266d006e2df841c801f003c00d80fb0dfe4b1403d86110af24e1c5c586a480f71bfc9628b4d0dc603ec5a28a8b0eea01ec59f8b3d166e13bc3c896492b7a235c45c88b31116202458840fba45a2c8c54580fb167e1e4c3e486ff258a2d343b28b1107b21e6c1c28b37174256ac21387fb261613b458d40fb81f608ae1c6911a81f72c6c07d87c9138a210496f822b235503ee3ba8b5115160f0c37f8b23258a2d343b28791162227ec40288ff0bc224bcb6282411659006e007916906c1003e007836101f6408c591400f8eea09e400792c71695003e545801b09fe09e438e8b0716a21bd41e280fb1646281449592af22b6218c9bc8b1b275608ec34f96830e5a2cb4267800e84f32d44545801b09fe1de45888717160e2a2c1e2801b01f62c8c4c3827912560a0c5a583bf16360f1c3a543bf852a1bd423f8b2d048224345a24283951619ec033889d07fe08d42378b2c84f32a2c1e28a0526fa2d2c58d86b10cf60e34a7885170f85006e00d856f1695006e5458b07077e1dd407d8b230f96006c49592af04f22c6c18e88410c2509e69d5869f058e184a07dcb0715160ee44878b51122209e43f48b4b00361b8c4c280fb274a2c6c30784f70fbd006e5a88a8b140a16d4141807b0ef244dc37186130f3215e44d491ab00364e1c99244ff8506090403d427992221e6c13c87e909fe1dee3bd918327021b8c19347e98ade244227fc9112396045213cc911121e0e5c1ea84ff070a15bc13c825689ff2c6c1cb890f07aa24445838b5115160ee414c8067169608ec82a87e9165a1dc418987ed09fe56ec5d085b519291fa63f48f7892230d84487d2d10df645645838b2d15162d142df841d0e2a2cda486c65b052a565c59b43bf877e0f1458d833f16a1242608f8a8a91f31d1c291480d8892053440642438d1a090a382c2df1f164dd438248f788ba477a478c4f5268d23b608081ef011e44440c2410d844217340c28187021a4d82475c291145d15ee22192ac826304c43d0857a91c31c7440e48dd843e087403c48db89d251f246ac3e12455234e2fd81e682c7058c32c46718ce2090468141c58c7a071245bc1710bf211ac9d348ad89a2194a455c9890ee518ee31f863b0369223e34d8043080121163c38a9126991f3e02392da822f1e8c47693cf28aa045a3b2c7c91115140eb5a807689e7140c4c342018c1213cc3d18201067e004a100d6b50f1613cc2f086090c161dfc3e3839725a24f0c55c8a990f4204d41d986fb100a1edc38e920924e21d94afe845d29f2086410044f3ad6a182403b929084eb09d427991a518ad13ce13a8a0f0fe246b462a439f8d1649c497585c485eb0ef48cf829926a20e7c91296ae84eb314c13a87f318ad09d662987750fea31520f5d35b10de0342071c5f908d61c6405e93c9053a0f5c0b887cf13d6223c44891f101c647ac45c884509e60bd48f1937303d609d421e813d12b121063cc877909ea4612136d13124e214b4136890905560beca2294c1042e23da40eca770e551ede3db8aad0fe61fd44208ab4820b247c082881c90831dd455947dba9da13223dbd2c90bc64cb22eac7f5188d02fe1be80be879b0ba4140882087574ddc03b423780ee08dc1e683aa8a1f4e242ce42a5837a21048e242a18e921d6c2934231854a0a8201ad40f0069071611894a4838307047668df303b63a8a0e0c1c51c0e070475a41c5839e07146f8400581b612f4002450789a215d4107449d984a0bfa12ac63b09a1083e2ea84d10c8e22942da85cb0bae144428785070b021cb424e86c304aa1fc41078b468bab1344323863b114a16d42e585d70a22143c28385810e5a1edc24ed22d2716127415683eb0baa1e7ca4247b7830e1edca4b83a08f6f061c3618d6304a919d63a7836a8b371edc33a859a8d871b0c3ed48a58b0613421b7d16506dd1b0e36185f30bf6) (ReplayFast.packedGroup 6 0xe3a27fc00b28dd0fce00583f289e7002c31644eb8016299a26ec00b2331135e005856c88df002ca5e43ab8016237a1d4c00b0d6d0dce00586908643002c42742f58016591a13cc00b199509660058cb68457002c5cd418b80162c820c2c00b1505060e00584dc8187002c19040c1801629da05fc00b249902c600594be813b002c53640878016296a03cc00b24a901a6005850080c7002c5284061801623f202fc00b148901760058a3c8053002c014404b801601e2023c00b12a1011602291050c664402022c6232d65006646891810751005e0b782f4802b3cd471981df1ed1002e00b85e3010e01a405880170016005431f8643008a0064025804707ba1fc4520805d220643e429a8f6680bb006400b805d0016030c02f80150c7e191405883dd0fe21c5c0228a410fa224d48a68f53140e1f3403080630b92030450c96a5013a1992058c979017e006200ac08712f200640588015017f1fc44e740b1810e01a200ac01504b20dca04ec76124350116043806912f2006400a87f1139e011412c8a2c808b002c043897900321fc42ad80170f9a012c02286050c7e191406086c91459021e00b821b0015005e005801707c2480200bc0190f9a0274061805f00ba002c1d58220801702c40618015002e021c005818500ee017402f806100c62dcc1e3850f2a8502c604380c30016005400b818500321f3430b818a8017060c00585b522fa030c00c8183001617242e38471142a463c05f400b830602c429e80b10c2e08ac00c87cd0186002c2bb8183231d02c611580190fe202c404084f3009108ae0c1808700ba01140238e1904f211bc765805d008a011c031822b1b1a14742e884eb09fe017403184eb018601140238a27141a084c0508e452042135c720446f8bde180c51342798b46214a115c0c3008a011c6c6870903422aaa0c1c0870b3e08ac0c185e3018608dc00c8577008a011c7914183803209e40c183738fe228b20c1c22b0c0a09e400c81830fe229020c1c0c3045608dc13c80190aee030c00b8087002a08ac11b818300ba167c2d38279017e12d4031805f00c2486c9ac87930186005c0438015045608dc0c1805d0b3e169c0228279017e12d42a587c92d4a126c38d83ff0dd2059402f806302460dcc4e78a75017a2bcc21381a518250dce3f88018817f030c00c85c9017d09e62f1822b8032030c2ce82790b8e08ac4d0861284f3021c2cf8045008e02c41158f23001d08ae305811e831708dc29e800a81e3072c71e40bf8fe22862058c7f30031021e0618045008e021c03b820301e208dc2ce408788de48bc034c5770031012608f800e803301a48118069245a030c02280690d160064023804900ee0f1c05f4049810e2a043c5804500d21a2c4eb8717136e012400c804700c226541ee856b06460dcc9008a790e8e1e841be8a4913e2093c3e88939255e22ccaad8a73299a1a7c0c58686810f01a4024886a80d325e4034877513ae02c44db80f1010d02c603487751416030c0588167045502c64bc80690eea030c058822b932a08ac03b40b193ae005c00a81bd030609e2034c9790186005c00a80691416275c2ca80b084f30124022804704f116560348595136e25e40618019008e01dc1e780be8b2b25e403489d7010e0df490040b1808a060c4ca816707ae28c405e8e2a810f030c00a82b314160ee400b83d500ee060c4ca816707ae3eba034c9790186017c02e8017002a011419f812300ee060c03480b10ad616542e78975137e27dc30180bd0562469404345cf818601dc1dc85cf139e26ec4b783130f1651344e145cf818601dc2e78971016a1c5c3c5918d0c06277a2e7c0c3077201dc18985cf132229d43c8944d1459173e06183b900ee174c2e787f5001d174e061807700be01740228047234a08842ce8a248b9f1e2c40285e10b9e1ca22cac0c300ee25b44cf89b313360ed4189878b289a268a034c33f002a006403093c32d760f4c9ff91f328be01a22bbc7f11321156e4e783dd132114ee1d888048317062c51840f18f3603c227fc045008e53ec4c98968893b17c4277853a81e3012402380f086ff1c7424e418b884e29e2078c37f0f81030e27f896b002e00542bb80f10eea030c4b385950306062c303855a8b2b011402389ab2c16250a078c0c30aee005c00a8045008e550c9d8894281870174031805f00c215dc27f896b0eea48041be894d12a61f1c024804507c20bec8ca87b712be22241ec94e3128e5aec034950701e2030a2bbc4ff204625aa2adc7f512b514f62ba87ce89ff3d343f885e312cd11be02280471355119e11f936b0a4a155c3c1869685e32d4c3f88b54822f045c68f425981a226f205ac259181e0bc460e8259181e174c12c8c0f05e202d489d8080816b156c05a818717ce2c7455f81670c2e004c2ad8b1d016a11bc5f342598ab62fc492b846717fe13fc9508bed08c61bcc38a8b1d0c0602d45f383db05e209649048baf053a4b0c605865d2282164a12cd25708ce2ffc27f92a117da1bcc3028bf10f920bc44f6869f04b2302cb18871b0d5e207446e857f0a0e194a12cc4630e2a2c7430180b517ce0f6c32e8593127222ccafd966b12262dac5d782590aba1c74a0a92eb2c8913fe5f88b1d016a2f9c1ed925717f256ac49c88b309fe2fb4270927f0e5a1c6c29e44ff8de62c7405a8be707b6)) (q (ReplayFast.packedGroup 6 0x145c7e28629001e15d432a94fd001a3f24138843b0a7204a2093cf831faa3e1c7e786230ca6003a07ec451238e16e207cd28700a9034603980d11ba6063c80b815701f201dc420812281f303440398d171ba6063c80b87d11ece066c86c8347217a04fc1a5905b04fa0cb407e80f9037a0dca07cc0731a2e374c0c790170fa23d9c0cd90d9068e42f409f834b20b609f419680fd02560d441e78377013221f45b7882f02ce049a068c0f900e60b2403b878f05e6362c0c993250046515426f80fd007e070c06885190a421e0c30f929502821834093827b106a519480f818f1bad034607c807303660b2403b878f05e64c94081801d03860e143f59143055203423f5c077047a223c3ccd2eb284d1e3e07c95f28c1b3f8c0c78d9a89bf357c0c78f428387502c0e18d0704b912de3cc917a859301cc07c84df036503e607c81f703e601dc19687ed0591107622f91de86e74cd44f942c99bd63dd40cd90eb07c242c472890ca81f301cc0ab80f902560d4416491d529ae0dcc0ea8f551abe0f840cd8f5c86e709cc3d1823d0fe21dfc09c42c986a204ac07582c911910d4607588c925ce1a6a164c7ed06ea055c8ea872f0d0e08f40ea816902ce45fc61886430f523dc211ec2730fe208f4ae48822847b57245a4413990462d22095c0eb02ae249c091801d06564f4c064411ba3aa21b207cc0eb00e623249e0945504ba4c242f18575124e334c1be8d1b0336343c3d487ed0fce1fac6888111079e1072039c33b00e603ac08d955307c22874788823d01f207cc0a882210c2e0a0409c817b0f5205341bc8883110e21c446782c91bc2191409542c9a2c21e3c170852f120d04e619d807301d6046caa983e1143a3c4411e80f903e6054409c8220847b0a0419d80fd027e39440ea89f3065a20dc03b888506f21ea40bd93530273190c095c7ed240d046e1c390a50336354207cce9f032a357a039c0731d6635d40d68387067603ac1f09553143a3c4408d80f91fae117c25b40f9867635d475981ad070e554c1f08a1d01f23ccc0a280df0f4e22bc170860c8237051414080df0096046c7c7894105764a3a08dc287051e3e5c7eb82e50f4e22ba07cceb3067635d40d6838707c228740a2955305023c4403980eb007e03e408d83351f1e04ac90381e310ce08f47eb8835051e0d4421c804a82573acc19d8d75035a0e1c1f08a1d028a554c06f812b005a33fc40486431bc220740bd411b9d660cec6ba81ad070e0f8450e81452aa60a041bb887f104e046a095c0731d6635d40d68387067603ac11083e1037a01dc0f99553143a0cb47608f3280e73acc6ba833b027205440ae8f33143a00fc07c8845025620d403983732aa501ce427833b02be05ec039807519fe112421f8fcb1bba0b24370484f843a0cea422c33b02be05ec0a88f3300ea14bc29985351faa4aa46ee4841803a52c240ec281101a1ea497c480983ee19143fed25b0dc1001621e80048fd3002c08f885a8fbf192c929427784ee21644e94673a9fe513a1c7c67304d109162c3838f048a012a3e8c1f304b91f3e24a94cc88cf13d423347c187f6009c5f147978c924d4a3b2cf131d6a075475047579e263a740f08dfc8e97436c7ab81e11cd506c6b1681a503624002227c44f02451cce399874b0396073c6ae94011c291d2ea7d94011ba91cce80c8f3f1b060784a008e3c8d330d2c1f246019d3a06546ae452b9ed2105620a81db03ae385220ace2b03c23cb21b9c28106a10256073809486234de41e38373082a4eec8b2863a818b031418880811212003c2bc875886231fc439940c5818a4a44040831115c64e9404043118ef2180406287330c1e2b0c1ed86e3070a1e6c2b7929b27aa23d494f8aef15e21a7c3f286ed0ede1c3c2c984a5127224d457492af09ee1a6433587df06220ffc6b8852b0b6a580a3a0c7970d564b0239cc5750ba51cce0628af48a9f153c3cd92dc8bf317e457387f115ca1fcc57184eb0b0613cc0b147298b06058a2fcc77515ca46949df43d787ae11ac2fc81712d5a1cfc39987390e824bda389c64b09a1158627085e30ac249fa2d7c5af26f91ba6b178655120652648e246b780ae4d041b545e58bca17ec00746398c722cf2358c1690d7d01ee03d88be8d4b1a9435387f517651a9e35391a5176d1a9e3f886a5976a178c5da8775176e1fcc5d94697841207944814691832e402a343c74f0e8e0db233dc287206519e667880568cdf587422e947c8cbb1e84027463b86fa579c02b87a101fd18e603b8ce6899702f43898601084e24947bb84ca8ad713fc1f5453d806e1c6c29e806f0ad500de38d84e7006d18b6279872c8b8f30942ad826a86e70f1c2e3837d277603fca17406980d20dca307d4c30f361f2c91781510c1e086494d85790ef21dca307c86b070a1e6c3314341a4e21cb489a899c82eb0d040ba8a8e868346940078775288505d60ba87f3001d09563cc8255058d05d62f1817484ab13d43bc91ab068226a2005c00b04a9174e00588ac82c7002c0b145cf801623722e3c00b1089168e00588e08b2b002c31d45078016141a2bbc00b10b909b6005826c8463002c11841898016062220bc00b082d15b600588a48ad7002c40e44d180161342107c00b041d06d600581b48ab7002c95d454b801644aa29ec00b14b1143e00595288a03002c31c438f8016) (q (ReplayFast.packedGroup 6 0x288450f80770f0e2f6c0af821903e21a248b1819a887714943c0877f234a01dc5ed877510491066275825909d2139c02344139a5e35740e38d8284b3134432c4255826a4af403b42458f4247f2117c2a327664d348b891b924bd08ae1078654820b1fc454f4053887644dc23884f7085e37fc08280c525a2014c115866509ca08bca68817d07d20f5441e8258845f10bc06287c925a209043098255286908ae25194dd1949014e120842f25a203146ff851700a650d44d4861280a737fc89b851704824b4420c8413085e11c427b87c929a205f40fe822b0f72110c2728245045e014c3d9814e848b1edc0628445048a50d2222c1c507aa21443178e72888744dc21784f708e253448f3866529b61cb4a028302820b10ec6ff8419085e041489b95b129b601bc2b0410589ee1f2440a8703020910ee21d92d115d910ee3f987f1018a178c57542c1858245dc9cc442f8bae03142ee810928690fc6275856c85f30fc456082f9085e1fd4062442f87e2469456044098bc6070a1f8c1c30bc60f2e3f880b4870f1fd48d280c483871fcc06240938df22cec7e98b5924e22c540ba872b0e1a509c1ce8163070e1e0c04985751662070c5a1439d843a087c287872c870f46945a44377a69e2d1a1a6cca50cb2003a17cc775016908b6322801282b701c403780f30c55042694d82f902b608b430783850f360e7437f8387258a1a943db807706ee15e41a6858b021251ca1a6c077001e2eb45e88bc50e1e0d321cec2f90c1e0f2a17cc15b0f0e4f5417c415b8dc615bc30783850f361dd41ce83e507aa4f3c0ad8b82845b183c3ba822d1e960e1c1b783d4845b0e14116874107e108b630b86ff258a0be41c2822d07d50fc630782f907970e143ba889285f30c6c17c916513b908b637f838506ee1edc03b822c873b1b8cb3c922f09ba222a1c3c38505c21bfc9628377245e13ac116875927ca152a116d47302a21e6c0848221096e03bc116812686ef0e143cd86b925810dce839909105ce39ba1b7cf4123da0b84355836f071a1a8a1b7c38d0f0e1b8c3cd831b05f222ac1b74351a0fa42741738e7e86870cc4880862121f90cc6318862522090be63cd877a859b110c16642f38bc62ea20d8c1b117b90b7e0a68954835b13940d642c994461ec2142c00d1a6d09ce03b8284802f170400b425b80ee12b20adc15b0fc908f63238712842b0b7c5ae41ff829a207a0e1c5f108d906b6077897a833716142c3804a832752e4992418386c201dc0a7d4350189052e3f985d482930f6c1ee86a4827b2c9c3ba8b28814b4d5405240dd81ba436a09cc74d0eb61d8c3aa84f50c360db2096c63d27d20442094c3312165049e3a3867482231c041c340fd8e961d5c0d68dd51a5e07846ae40f784e604440b38c3080fb01f458640dda1ae435477f90d321a2051c1f8943681a303447af8fbb03aa436a068c47f1f5e078c79540a38e9e27fa049c5d7083e49843818f8d030501ce0068cff0f8e1f2c3e4803f19c201cc3e587c9012501ce3e587c90e92345c0ec85e30479003600680732801024e3f9908080e70034a2d8073079e01da039c00d00e60834a0093b500ed01ce006949700e63e1ca0081f700ee3f5490f96b504361192039c00d28b64fbca4b8073280201dc19696b506fa53941ce875507c6185c8ae81f708ca432c88490b11ca23dd2039c00d280201dc0f993b4807f3abc09c400d81a200347c38073000601dc0d983471f5605241a58f8f04fa0d0c6ba80dd065a06f467f83771106220442482150c2e00fc7ea81ff00863ccc04980a30aca3f3c285851709263f142238fd6807f185c7c38cff0bc2188c31382051f9e3f2c0a7854f064d0036093800300ee01cc0ab80eb001a249c0fb80d11faa33fc3e880f71e6600fc1968d75005a04fc09485390a663f247e780fd14c6145c7e582711f8a03841e541299e6606f40494127800601dc039800d124e034467f87d11e6606f4297809301ef35d47d583e1071a0d247d08fb905be1f8415f952b2835024e196813f025a20dc44291b71f41003610d8002800f15d4276400381a201cc0038003001a0246048927927cd0036a588006800703ac0ab88c919fe09747998d75005a3e8406f800d00063f3c03ac41d0e59000e0168cff04ba3ccc075815711923e8406f800d1f96185c01f81410006477ca8d84551f8a3f2424383f10811000e7e58fa11fae000c17093e6801b185c01f86450c9a23dc7ea8fcf1fae05042998710800f034403981b3001a0d1c7d5834b1f1e0cb47c38cff04ba3ccc6ba8fa10576001c7e0400d81a235d47c380dd00e600b40068021003a024c048932502463eac03a815b1f9e03dc0938cff04ba3ccc09e803f0cee04a47e586331006136c297842f1f9104a601f8cff0dc2185c26d8fc9296e10c4297963b0d1a204420d844509423f12093c07301a2003400e93251f5603dc091815b1f9e01d40498d751f0e33fc12e8f33027a064c33b82e105f2502c0a58f8f0576212c30b86330dc23f2a006c073001a113a07bc2811f4100360688f8700e633fc12e94c11f9600347e786330cb2502c007400d81a20034a608fcb004a35d47c381b319fe01cc19385470a2e3f14221848729363f24a63889b117a18dc12d8fa0801b01cc07b80d11aea3e1c06e8cff04ba3ccc09e803f005a3f547c1812702b6) (ReplayFast.packedGroup 6 0x8e4a958bfb0c4233e484e409980ee0f3c0f681f504363c44884813529260d2c08f809924790a5e23282538c6a16ca0e2d5e91065064e4f3807682db15d430a416ba5d603b42e280ce82bb0e2c1c4804a827b476c1f291f907160eac13540dd81e62322056d0711ca60b9472f403b843e0f840ae837d070213fc056803b0b8e03049f2872d2456135c517813d01ba0b741f091a321b6435c86a90d321a245cc073889881bb02e40c985db038a037209ec03b07020574060821f0e5a28bc26b84ff27ca193c1f085c724560e74056837d043605d4b1a91f3053e1edc9f39295003e008c4cb94b30a5611ec2e68137150a14bc4de90fb114643d2056c38106fa086c0ba821f07c2057401d85c7018248ac09e96350e3a47d493c8c7d26220d7c0e280d08077057410d81030e5a0a4410f8a2f09ae171c321803b001602b40b5813d24f20d7c4d2934282d7086c30a40ad82ba086c081872d043e135ca138643001602b209ec17507ba1eda056d4610d3500ee005816b02ba086c0818643043e02b401d813d0e5a43f4689829109ae28bc87b852511f209749c18f630a6a2b9a0b5c3e1260104f60ba872d09ae0eb456b8489090a3734a008b671cee1edc05e8ade815b02b401dc00b2136057410d8103043e0f842e3872d073a0a4426b83ad027a545401d95d9152d04f6a1383ad01724b6412940ad87c2002c0ae821b020602b410f86170faa468c073872d0522135c51790d121a615ecaa082cc815b43543ea90fe802f0ea439640038006238c09e85d9000701dc05a813d16b61dc42c783770006005c39e87e7245a4c84593401796b60f0c3b885c11672000c00b89232d8a28145978b5309c258e4179839d284e2c4c05780ad0a0e2014a148761164d005e4688fe90e0e0a6c5934003967211ac38a8b5b0b82185c4c5898f1616005c24686f5164e24ac49188d10e0e28042c8816502d605b45a0873f09e215d48d488fb01160a5c34596390ff25004001831f118e002c02a8de6827b02d403b800f0bca004c1b0858f0f9a408c0c380f7027a0ed47dd83d325a2068a201c4f504fd0e9e2e587c90aea18149849527000e119c30c84170ca1018e0ae806286e759a42b0435b8c8a1cb2112c0d905020892198c3310f521e946e043319b761e9c6f4432f80ee0be2192c449299e17fc26c43038fda034a180c2ab0ea61434180428d864a577212bd0c5035e3bd2112c2e90615056e20a81e303ca0774704410d8f424fcc1b640fd848210aa074ce3103c23cca044c14d028a3c6a031c07707c202c407494dd01de57dc99f8089021a03f403184d72c65018e38596a32cc64bd40c38063074d03f6058807701d24cfc27095f681d302c4b47807701d2494c3ef84e10ab60304279822d1d4e0a34339812c81d3042439680e901625a3c009821f0016135c09640e980ee1cb414894270b8e03a48fa829f01625a3c51183e1070a48ac0c3815b038a089422f804b0b9e20c41818183072a45f428887a106c6195c07e835b040d089603b829f0b8e0f8491583850162061c0ad81c52aca03a439691f5044a25dc47583fb0dfa01fc10f839520ee081c1b986d722e60cc4625422580ee02c40c3815b07c21cd42ac84910449056e1f091950df61f8c0ad960e844b01dc058818701d2509c2e391f510a652d40c18395137a31ba081c64524a503a6a7580b0817f388c7ce40b180ee040c11283e101621cb4b1980c127d20a3416c40b180ee040c11284eb0b8e03bc1f090390522156c058850f09ae23ac05f94270d5a094c31f80e9280247d412b84970e8a26f412d9643165103a603b8103044a03bc1f085db01d2100c059425381de50a41d6801f27d2094c16c425780ee225c2ca80dd280247d43de82070d4e022c0b38fbb03ca38a2074c3e10f8e040c2ed93e901d202ca081c38100ee040c060925282070f842238257070a0fe49fe8103072a004c0c180d128aa0d7c76f82bc820701dc1f08381088e4ff4396942704ae0fe430b821f0b9e135c47593e50d5a113c992945502061a6c0119549065e1e8447c87e90d8603442489077161d113e0888ef10b2a1fb4205444787c2493c14f82dda7fa071214fc3e11f1658742ad947c84af0f84927807701d6088412b82dd053e51ec0e242dd80ee4f9a12bc3e1070203ac025807704420e1406093e50e5a30941ce88eb2bb2095c16e863f27ce52c438e9279003a31f41af812301a215642488ed305e22c1411d8b1885bb0f8403b811110824c9214fc29f05ba1b4438244459dd63b841738e0488870a3c058443b90a62caa1fbd557274637bc0e5870887bf03cc9ce43bf8dfa12ca1d6ca6b24f9068e597813d077e2d1a0c6c1bd06a603ec0d1818d0d21093e005859c808b011480a8b4f2031029e06f82e91032029a0cdcfc1175638c2096c19b025a093c3088a1f144213dc24785a4849f14940af819b025a494c92d936f08de12c421d942722fa2df4567920709160f7c6f58bc91e4243ac0c3932307c20f1c1e483f7049e2d94834412d8a4a057c50f8a210c9a04b4396821f083a0f841b5412d888614942c0864d0aea190c0cd843b1442509c612917d27f219341d6815f043e012c321864d0d86481c096947d24fe4fa2096ca6b025a541c147872c888714942c08a2102be193410f804b22c61cb20cdc43b00ee1e1c5ed87270a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x12425a84288113191404490ad223a43fc74590c509320ba41864089866e3a1c69f820d1a5628440a390c720ca42bc74791031bca022415d8224828f185c4018089028e3be215fc0490022182415f860516922cec23587150b2a0b1c6178b1e858f01241f5838307020b1c060871b1fa61c9493f947d16aa2c54598952116190b1e0248383070203041a6809325310b0e29288f100422304a4a833a85830fac27484e709fd0afe2be929a8023012430485e316b61e2c322872d0d3e0e745aa821d0c0a2d2459d86430b2a17840088b0d28fa08bc36c964b12720afc3988b1e8023012430485e30c8a1cb410e821f0c0a2cec32185950bc20b04024839d05e21bc41598b5b0ed61cb45a4846b0e2a2c7c48c8011047604cc3d48b1520ca58e459542c18f0e4d0ca8d87a12bcd0046024872d0d3e0e74178821d08d60cb403182bf10f6235c49c964b07ca0ec41178b0d1232004411d8743067a4a4c826422f80925054117946c857f012495793ab161a505404587fb245a2ca215cc2c1057e36a415c8d92857f0b0c15f903e8583413c84782bb1b850ad67e88f1d032a379a0a1c143028e405214dc58f0482010c029404d809a38f20aac15505350a361189354817f0a3405f42a7854e106a152c28125a501268d28048853f1cac203871285371e6c3b94297837a1b0a143c2870c0620ec63d428790562d22136c0bd15b9099e156867884ab095456e4263918a2bea013c72d08aa1a5414583fb081a009c34742558fe2045608a8ade813b160c04e425195d64b3c57f424582e20c3a113c3bd0f09084e98e800c83ef4c7471e41f58c121ce20e5c72d05160dfa0d1c0eb29d635e20c1c1cb148d05fe22e80f3009504d63ed8bd2826302b41a840158cc2005208fcdc1219a06bc77e411b83ae076c70e40fb81fe4eea052c5430cb901ee21785de80a3018c1f24049a04601443fa80490eea1dfc028878b00f61becb2793c325a230b45b88c11022a028403b8013001e061c84085e50d7e35dc9129519127649c49ef86a480f701443c5811500ee003cb278187210201ec5fe83b50626513463b407b80ee003c1ed8775002617947e1404980f61f1c398837d07a2045402887750236047c0248b3d2102061c052813101f501ee08a877500f504ce32d829510262284298411b8fea014208ac38700a10296b278187060901a607995fc80a34b443ba8069234a01440404069a34a1dd403d90230eea4694040877f27861f34034833f002601dc0c380f714be068c1098f8927d23f0c6bb80a107b62dda034c775234a02043bf93c318b630545bf83b905320cfc2dd80b500ee0c4c59782c108d63132028d64f0eea0cfc05a86fb0f8e185c81192d10efe2b74564829f15aa4f0c2698463153e21dc366826d0e3a49c4b268afb06021a7c22e95fd072201bc07685f90d7611f4a9d8068809f013c26e82c6809f086c0de804f2d6a060a027d3fd07c2013c2bc84dd0f85013e027854b00a207dc1f0801f042e086401896310ef9013e028860b0436013c06283e1003e085c05294350efe13d4454811b04ce1f74a8e87c4814b014410d860b0b6e151c1f0801f042e0864b5a817f11521a1c3ae867b04c6120c20e872d20524b441f983d480a3086c1f0801f042e086402889331152091420e8453026501461f0801f16da086c0a7804f87c20952018c2fb009e4dc200fc13503e600c417d81f5003e045405687b700ee0c6c052821b13ba089c02841ed86ae0f841aa4115843607d40f6811504320a5a08ac21b023e00c43a687630eaa27741b595e707c201dc9289434814b086c08a8251014a047a128c1150436047c0f9803105f6007c0f68077124e0a1c128428d9c463e4c1778e24850f17ac1ec85ed183109462f585ed177904560f9803105f6007c0fa80ad0f6e01dc1be8699006207cc17d81f5003e02b43db8077022a086c9dd822787a20e52018c29b07c2007c0f981f5043606f409a811f006201dc1979455044e1edc12885f90bd60a1c174879c850f39a470383351c9509461f0923b06b245941e987770305089e018829b06ca07cc0f6821704324f4c97e83d52c9a013e47b83f88063013c10c821b05360f8409a803107a207b4493811f003e052c1ec8c088133089c14391652bfe0942027c29b07c20d9c0f99439051a0264027871d0602017a04cc6d92c55007e04c807706fa007c1f2429f8a820202052c5eb0bf102660fa801f04360f9404c8385018a22fca1a4099803e02643db81f303ea086c052829b86be0f9204cc3e503e60d7c17d401f83e607d410d83e1003e01dca2a8099053e0bec14d87b6853f01dc19783d324760a94a20429b8132086c00f807703e607d445f80a5814a0a6c1738ad91cfd0a6e56c909c814b2b6483e40998436007c0de81090305007e00f8219043607d40f684f704a5007e10d8135023e0f441f081f303da07d40de801f19ce39fc7e1909d217e020c140943506de208200fc3e10432007c018c79b0cc6045200fc21b026a0f3c0f6832d07c207cc0fa8219037a0a7c68c8e7f1f86427485f803d01b2020c140882105c20b9c83e8099295e0294010801f0e3610dc678826f22ca43ec886837120ba1104882803122dd02660f681f504360ad414d8098853f086c09a8464853701dc08f829b08ca41ba14dc3d1079e1e1c289834b0a12) (ReplayFast.packedGroup 6 0x1f2177d2e72a1a1a6a13bc2ef04ed094622f81610095016e0de825d00b5058e3f88162837f1b3c0df8fba80930124128407b809201ea143c049050d0d9e024872886cb0124971414f8092053a045c04901150d86024843a86b70124a1a4273809209ca049c0490125052e024814a80fb012403e435980922a721abc0491b0d0bc602482f086a3012496a434d80921b7a1a4c04907290cfe0248360867b01244794337809252d219ac0492a550cbe024946c86570124b02431f80922caa18ac049159d0c3e02489e2861b01242144305809252a2180c0492c6d0b7e024966485bb0124ab342cd80922b12163c04919690b0e0248bce857f01245a142bb80922cea152c049162909fe0248afe84fb012465e427980922e9a12bc04918d509260248ca0845f01245ad42258092311a0f3c04915d9072e0248aa0836b012457341af80922b2a0d5c04915f906a60248ad682ff0124658417b80922d220b1c0491809049e0248b28824b01245ac411f80923182080c04918fd03e60248bd481ef01241ea40db80922c7a06ac0491661029e0248b0c812f01245ce409580922d52044c04915f1018602485de805301845518501228611d423b832b0051001602480050bbd01ce1e793bb00e61b741e78349230e44ccaec4073879e09249dd880102ae51f40bf961c80cb0404b4783c713f901560af841c807f1fc45854011809200fc3f880f6800b01242ba81b480070124302860900aa01cc2f18003000a16543f88011179a17041098f23205e19140c38c250f420c8c46a836c802301543f886050c1201cc2f18003000a14bc30b83dd00ca17042e480890022191432193e7017a537c73c8e571c2a050404a406580921814304805500e6178c00180050b2a084c1658f23205e19140c38c250e5a0a2c46a83a4800701242f0808b26521fc459c846b00062b1c07b8b27077a0192044c5e300aa18142ba839b007101e697d93e70cb101ce024807280ab012402a8073800a1e84a7280730c8a018ca0a93d7112501ce02483eb07060e0403980c102c5015602486050c120154002859528da0c8c36087a106da0e0c1c08063018215d432c40558092178c00285950c1218142f0805500222d246588bcf0f1601e4a1380890dfa49fc257871b2a3a1e842ba9382811301242f0860500aa00443048b49179e178c658878b00f21cb434f87150fde24e445c92af017a00142ca8c5d08c6133421185750092178c6588163134a0e74655876b0dde4d1433540798092133c270885708c6317202ac2bf0092178c00285950bc215d402a8c8717861e2c9ef893524421ac403c8c4e80ab01242ba963702d2178c00285e108d6015439d87890f1616645ef88d7017a4e0c45c938480ab012423585752c6e05a400285950bc21fbc02a893524421ac45dd807989c21bf493f9427095e1c6ca8e87a1270501ce38e85450c8244bc39584330e590166a8794eb0cb101560248af310ae08342678162800b01242ca86090c0a14bc2a4800504ba51543e58a2300e601542e0803f1446185c67e832d06fa33dc67a87a9029a0a0407c405580920014a2a85490c124f3c12e8595144601cc36c86d10f9618142f0801100aa2d246588c330e2a1e2c8e9927f04f2463450b8c5c80ab49fc01c4005809215242ca86090c0a001400880550176016432c81511352149410f80790e5a546c1bf8737017a4ca203cc04901762d2405e872d179e072c03c40598a92012432285950c1218141cd82c280ab01242a485950c12181402c864500aa4cf4850820880b301242a485950cb201242a485950aa2149c292878700c6087c0a8835b2a36049a02ac05506750046024860518f61fc42f18c78800b012400285490b2a18243028059009215242ca852507fe154429387870ece1e0c4d48609000a50042a980891d0e181499e852f0c2e19140a880ef00c6025c0b4801105e21cb4376869f2a3619ac1bf88a1011624a422281970fb1025e7e78e311d663f2c7d58fa1029a036c01782811005022602486050c12001499e85490aa204942ca85e10b820224106864502a200440b4852724be1e1c03180a703ce211c49e80970b2631242308c84814f01240778d4b07ca08bc1ea409788d6234c4218847244224f42cc873b2c95022602486050c1200142a4859500b3058c02ac52509460b0a002c0490aa615242aa85510c0a1654304852f0c2e0014260833b1b1e061c99187ab00b20c5436380890b8201541b481a50352353a044c52f03561ea421f8571119a22149a5837919ca09f414083ef2085016600285490092058c2ca86090c0a1494161845709c613fa002c0490a92165400280630f0e4daa002c04900b219142a985490b2a14bc50e800502d2287430b80890b82015475881af1ae501563d48055119a24143fb4089801a3784743817b2aa63acc06a8a110f520a92002c04900b219142a985490b2a14bc30b80110b8237841428ddd02f6001450888cb05bd0166024860902a219142a985490aa21654302852f030e041ca7585c3012e09fc031821f0c1e48b4093923b0112185c2df8147044a01643d287a9023e546c292405980b236ec0d78ef680b334ac69f80a712c634d46a78dad1bb600f425e814505020162053c1af1dd23c3c76c8e0305020aec0534225844a1ea478b81af1bbd089612b8db8828f)) (q (ReplayFast.packedGroup 6 0x334a9a92a1057d06be49281a683571bbc32d8463158e049c11787c90d521c543c582bf06ca06a4152888b2a12029c092953d0532469a0d4d66b12721efa0d3c2bb0fe61fc400785e31671069698794c90951064e42986c2830b185c03b86a9032505ce396838f0e55046e01b85f88197309c06540e983ca076c7e04049a862046c07440378f260124297812f02120d6c06280370fe22b7438a85fd02e605d41ed84a513b22bac49c89350f9222e4459914d11161edc9db84cb017a0be457d893f079e0c6c1be80fb0f3e236201bc10900920d6c0628793025e09fc08a85fd02e605d44ec8939116600dc17c83cf049a0df404491872d62087417a81aa806f0424024835b018a045409787930bfa05cc0ba89d9127222cc45c83db0dfe0cb412281e70f92222c3db84cb100a06ac16f82cd226200dc2b09695035105ce37f857725b205743db853b05f105761f2803b07d101ce03989c8827f13cc1b340498092014e062810906b5012608487930092133c27082550e2a014c3f883c115aa057449c813e82bb118c0978a9f05325574ac3865b15f657fc57b40538bfa1c543c9812f039606a414c813f0dee118c49c88b92aba561c263865b0356108c044871b0f3e587a024c793025e014c12a87150092072c0d482990dee118c09f89392aba561c32d81ab1fa6022209fc12f13b205d496b927b06fa03da024c5fd0e2a1e4c3f883c1153e2b5414c813f11ae24e43df89d90f6e05d493886d31456012209fc4632aba561c32d808595f63f4c57b4053ac721edc47383d90e2e014c3f8896512c22a7c56e83bb0dea56ac5548939126a22e4459914d2b8e0e64235808508d20c6418b8aeb0ffe1f24ad896a51072309424d81730e36132c57d4053ac721edc1ec879303960454ad58939126e24d44619221229a014c23588b72d3205d4044821b1fa609640d58563084e1272097c13f0f3604bc062813f02ba05b62c1841882bb04fc09785e7018904fe56487f1035d04be3f981ae82473f847a381c71c8d02462818192808f2b94023833705da0202023c0470d0a2d02023c15d0102092402383c3078a02d409f8b8c808f05740408b41049204bc106820f02da30a40d38c8f0f9231cc1ed81a50d7a024438e963904ea1bcc896829305322e3409f855d0dfe50540c285a70896011a048cb4107b6048c04841a5849208340ae80811682083c63994bb1852084451f8a3b0b921f4c0d282750dfa138493f96392c661994b529137083e25dc38d8bc702461a7ca0083fd07fe11644cb820b19320dcc7008c9d1bf237dc67893cd1dba109432f41a7968205b46148167049217048cf86c482db0924097820d02ba02045a0820f158e06140b68614830b194c0d394190dd105b66398b41041a05740408249041e05b413a84e124fe58e4b1986652d4a09641218bc72802145c1ee85370d9105b6106824908f617249168b8d010e00a41f580a12b96217c4038dd2825f05740408b41049205b438e963904ea17240c28c8f0f9204bc00581e918524de4345806b0052222c9f094eb247632ec5c641e982ba0204097800b168205b4639963904ea061464782490b921bcc38e816707b61af4485912d171a0a4c37f822923a63e1a097cb4102da31cc0ae80812c7209d40c28c8f0f9209242e486f30e3a07a4614816707b61af4485812f225a2e3405d82930aba1bfc337967905fe51c414f828b0b9e13120f4c68b06424284a75822a825f09242e4815d01022d040b383db121607a45c68843027e04bc61e4185849217240b48973233e04bc3629379185105b60ae8081168209245e3816d18e6048c1ee818503ee083c0d34185a7ce26f20b6c15d0102002c5a08bc707ba31cc09186150f0a30a40148165263a169c0fb8af31cd653a43c483e10d0e06120aec7f3049104fe400821b1682087410683cf18e61a1409f9635178d04fe5a08ae50492089c1888c2882472d045e380bd18e502ce1fa931d228502461098e7c81071b54296405bac5e05b41cd4047801a016c19d4033812252c2000c00100e2055c019821f0b1900ce02386e300660c9c3dd83e4808f00cc000868901e6055c9ab85048067000407987ae800300cc2c180330c92145c32680470962000410d850b0c86509c2d581b909160ce40d440478066145c324864d0e5a0eb422193e901660b62019c04701064d5c01940838002053a019c03302ae0f941c684c30245011e019847308b6011c1f240339192007c25381570066535c2394033802e07c2000c00100664d4c1f2806300cb16040ae4033800201dc1f293e502b90006000821b0002007c25383470e5e055c0f84001868e142c0ab935307be03fc3cb86170c8601942d68083000204ac28b85810b06012c13880110d863eb47e68fa31e6a3f1c17b813f01ce00cc183400181fe4d4c321850b0f2e01942d686c301061e5c9a9864300ca0f7c2538347063e3eb47e68fa31e6a38cc0738fc3027e0ba40ef8001115e3e643d380551fb10c7e28585ad0cc20c7c28b85830962352c00840838f2e4d4c3218065068e0034817837121963a4c8588fd5010644221b8c79726a6190c032800d205e0f7c1a387ed14260154396408381060f321a3c34700c502ce9f480ef02ae4fec059436f8d0e015ca8d852886d3018c01d40f183c203c2175c1bd03f60974a7d407d85d6) (q (ReplayFast.packedGroup 6 0x3ad47d68f991f22492c719814504ed01d62ba821f0c9a00fc0af832300ea015c9cd843480cb0f9401fc03f043e01941b4403f82be00fc079845b00960e4c03e803f08b6013c08e407da6ba00fe39687bb029e0df4031401ba5420e9a00cc10b28390036006862d001a006437c9209034e022c38c801b007e2b1c06d807d0792024a03ec26b245500fe00d8ac707961dc40ba83c3019a48b401f401b801a006437c92090e5a4bec273964100fa006c04581a70c2e0f6405380a9012a191432585cf06d205d41b082712136440c167910b221239f485e898f131617f406c81fe81531cb427386f90f0e062433e8175047a092c2e785d307da000c30a834b0991029e00680190df2482439692fb09d2590400d808b0c9a191c32080950f0e205c0c4867d02ea02e41f6834b01320d846d2868105ce082204ac0192bfe003437c9209011601f414e801b034e025416283cb0fe227ec23186f3295a2d5a04ac00d0e5a13a4273807d0036006437c9209011608bc06d81e90f1613fc8f7880480370034b194019801a58cc00c800d0c5a01f4178872d02ea48b400d813d04e6025200dc3b10035025600c800d0c5a01f439682f1003604f4055401b801a1cb41e48175078e006c06d81330602024a00dc76f003600fa03ec411024d0066006872d09e6003400c967900fa069c17882c50116196c3b78c4302e901f6084822f012a0a943c581a880330064057809502ea0e5c084800d014e02a406d80d5054a1bc403e889502f606ac0d340d5801a04cc39640a9821208bc1cb81c72a161a8419780a902490336006801b0e5902be00680af0c5a00fa057c00d0c5a0bc43b783bb001a1cb400d81748033035408482c4801b0034066801901ee02aa006c0af001a0bc435a86b30b9e30ba006c00d185d006e37a84cf09c20b140d385c920c645d2006c01b0ede196c06680af0822087410f817502061384390864b11ee0b140d3800d18861b9c97582ff0115040e0ba820d00361dbc06680af0822006401f83bb0dea1a7ca13800d0b6a002c3ec892b125a4abc41f952d0cd608d41ff81030226066c0db81650022030c0f6419b8136028425c82c482074fb40dd82c501360efa006c21f043a006c33380cd015e00641be800d030e265ca758269106618ec638803119e100361be8175007e529c106841107764ca400893510b823e8441f8fab001a066c0db40cd80360064057803f019a509c612869f062245141e58175020653741ce82f10b5e16d42e484b50589040e00d80af019a30948a283230032141c32c83eb08be0a44128816b058a040c38e8289081905aea13926106e5040e23d9535016603d2066c0af0036138427384e90e460b141cf808b0ad61c8c0b584e909ce0874325817523be17241654019803202be27583eb0f76106200cc0af00320f2405540af8032069c00d80af043a087c0ba850f04b6018c06693e7020649fc270841101160bc40d787b526525a942e6951b059506be36d85b50b8229ac994951b23d2575a081c019015e033410f821d0a1e05d40d3801b0822022c1e582c505e21c643b886f30b92118c32d9236819b087c10e850f020502be057871d11b619bc2b540af82ea00640d3801b0822022c28383cb0ee20fac05782c50b92260462182131a1a0ba466f40af85220bcc27080af04a2196200cc3cf07d22b1c37f83cf048e069c00d821d043e0934b1a853d019e33c406686ff079e091c10e96350a7a33c410f80cf049a05d4563801b0d3e49fc270841105e2022c36d9507077a1bb43b782352916081c33696a32cc6239499485b5003103360ba841105e2022c16283bd0ede081c4c0401b80364b6400d8109045e1e2c06d81af024e07c406686b50d66022c2e781f703d21fec0ba41f785e61384057817504b2143c3fd857f06c907c60d781270212036c00d822f0f160bc4081808b035205d43fd836525420a1a081c71d2b9e236c33781030d7506a606a86ef034e118c32d81a903d30d941d38286835f48b400dc1090d3e029c0d782a50e3a58e406680d505e2006c06d93ab11ca229c0e38127073e01ac3919205068244bc09241c7a75623bc432823b05320ecc8a58174803706bc152963901aa1c740538787060a54241be8175026604941f58c250e1e087410f81c724f2006c0f4951b02f6002c9a441af814e0424117878b0d3e0b8438b82950126036c5638127065e05d41a881f10f7e45b449c893502f622cc8a686a92b4a0afc0fb871b035e04920fbd27f01aa59d40d341f186ca1aa414341e9a84e49fc06a801b10a605ea0e3c72d24e2087c02a899c8267042419f84e709d215ac084833f09d2139c2e781038e3a09944e3899d24f21b9410040cd82120cfc37c92712412139c27486b50b9e15aa049c109045e029c04982f10de208ec19f878b019a0fac1ba83810706030439682590d3e158c41640cd865a042419f80a701260bc405580f7064605d415281a7019a13849cf80d4819b029c3788109067e10d409994dd08d6118c0bd95b101a902ae1f2836907d1024e084822f065a0cfc0ba827301260fa41b4821d043e0e7428783df0155024e084833f045e1db419680f7064602cc04983e1043a087c1ce81030a1e0f7c18190c88127042419f81a72bfe049411783eb06ea0e041c180c10e5a309404982590d3e143c8a2856301ea) (ReplayFast.packedGroup 6 0x3e747df83431d5a4ea414080d90f5205340178324809300840038193006e018c0c780db001a01247d68fbb1c6603dc01e82b3007e3f0c7d18fd103be0ba414080d91e6a0c24a2a815110e63ad43ef802f101a3f32024c021000e16d40c9803700c6063c06d800d02ce012473a90b7007a074c7af945502a2102c78387df01de00bc0a290950e3e43943cb82210502439c39683f1073a1ea4224869f187e02d411285af24cd01260108007032600dc03180db001a03dc159803f0cc251540a887df009207641588e691d2203bc3d48031002e203a024ce7f217e42748828f13275200f4584828101b200bc1f34021832600dc06d804900be00843e480928043017c0038193031e00dc06d94010042003c205405f800e036c02f86d10db21f2414f8b7c80bf012400380db01d61e5c0c9803700c6063c00694010042003c3af8921018e0af431087a9029a0a0404080b50c963094396839d116257640738325069e1b2c4d84049800e036c0758797032600dc031818f001a1b8c3e183a902a20344010c0eb01b603dc44580ce800f064c06d800701d601240a8802104410126003819301b60124010c0010c9e138427393e72962008400e942500bd012600380eb032600dc06d93530506524c5d194010c72481a003c193031e00dc06d800d000e0f7c02a8001007e47749b7925b26a611bc088942728aa06b418a8048800f064c06d808d01d2193c003812d09c2139c233936d004a5072096c00701d206ac0d38193006e018c06d800d00922e8c32784e10259001e0c980e90c9e06ac0d3803700c6036c006945500921384003812d861a1b0c008881a81d302340d581a7032600dc06d800d01d25154464804901e60c3ca138ab081d3496c9b7800d0a4e04b43c180e9113e4a9c0d740e9a4b64dbc3158b7d0dfa1bfc9f49206811b06ac0d38193006e036c006874d0eb61d54171808d26de496c9b5812d0c360124187841f035e4a9c255862a811b1d543ad874d05c606ac0d38193006e018c0c780db001a193c074936b025a13e427d861b011a06be0ad9206811b03cca4a84a3051a0234186944f27d21f3c24a86c305a654ca074c00d002238c40748fd48357064ca4941a9806e018c8d58054834f00dc03183e5007e00dc03186690e5e00dc03194f728aa19fa0c9c03701b6064c00186450337509c34d86148327036c01b801300c646ac309418f806e063c90c41918c22000c30a418f80c64d7a071c0db001a038c0bad4010741038e06d800d01c6045ea2a859a81c72f4c01b80db001a354c08b80e30c06040208bc0db0bde0032028c051006d038e06d80e316fa178412081170129038e06d8ba0806f04240bd818f02f2070c09782f9031e0edc0848313006e036c006817102ea1edc1ee91c1111a21e472e87f101c62b720bac0db001a04bc1ed80db001a04bc0b882f9031e0edc3b88109263e23fc49781750fe258e456a418f81b605ec0c38109025e0be4189800d05ba079c13f83db0bf61e2c6b787b719f61fd4062815d111603da0c4c01b023505ee08d801b00a5036e03b80b18162046c08481f5029d003600680da82ef4ac491d927882eb1bcc8d8415f8ed21dc405a405f8a4a0a8438e936d08421be402f82ab10dd017e27b805f08f20a9a0acd4b12545055e2fd85f3161d055601a81c9039a0b94707413d8e6e0b0a099c5f728a504ae301885681fb549c07e40f183c603c2093c60705dd04961e3813c823b0a4412840e181c21352089c5f704bd043e60183108207041c087875d00ae1a1c42a40ed808e2bac5578ad4816f040c3f680db07b60f74084834901021fc4195868b056e4de4916839f075e48a4047923b02c6025c37e86f9029e02dc053811f01da0b1a081c0db07ba0f6c3f687f30fea422408483490296222c9149379073e1a2c15b8279029e02d437e86f927c248ec053825704fa03b6050823281b7042419f40b1809e046a007c00f04ba0d1c14180d5025603b408182830c9603ac3cb81130162078c7978f291e62036c79340b18506192c07587970161044e141864b01d61e5c7e88fcd1f46036c7d6410389d60042076c00d050502c67de8f9d1f7e036c7d3400f8162097400780d10019003e058825d28020a0c2898103037e0644007817701da4bac28e835707c6056428f83ab2b1a49bc10a862320063f7c806833320f1040ea0093751f160d5c111870b03d502c690c83b1050623b41f2815706fa02c206dc4490506185c14087a929620074a12832d0ae503568888282819b3424680818f19ad032607581f3085a032203ac1f900e902be414878723da05549e740a9837a26ac9778f22814f010c0a740958fe20d12045d105217e1e348804075820e4f8a01fc055009e000401f815f0af2494c110936f01d601d41fc814f0086015c396877d004e1a4ca3a407582be0154027800124a6088407583f926de15e44188549029e0d2403a813101161f2c3e48a2301270044680408b82be097429f85150a2204b203ac00100aa013c2bc833f0bde180c04087f10201015602a811b01161f2c049877900e9024e02a811b0116007ca61408b80023dfa02ac0011efe015403b801f105101d60aa94c280ab000408488248003086c03a86430c921934a13917d030e15d4000811b0e5a16042e7828f043e01542c1803f0066064c008807d9f86)))) (q (q (ReplayFast.packedGroup 6 0x1f2c00387510da20134030800d0126346468081d502ce33bc1ee81510d4a579c13285a2812701ec3e580070f9201840068093052e4e3c0084093801a024c3e487cb0c0617ec60d409399f60f6c006407b8f922a143e5812f001a0f6c68c404d801a341400683a100f60974026407b812601ec030823d2509024e03d82d500c101ee03d80cd000d01ee03d94010676046c18e840e80f7500403085cb00c208f4115800d069a354c563811a80c302a400683a101260184054807b01460974a008b7d1aa5018606780a300f60294054825d0126031430e811b018a001c3c3806109ea0342052c0cf000e02a403d80a304ba024c00680a502362cf405e40d18a52127c81540cf815200341d080cda28a0ebc9ad40bd82ea354a054c0a9249e02a403d936f24b6227c1f0802f08061d3c21a40a980f6054405180070f0e02a43aa84f50ee502a6003878700f6028c1b18731005d028e04987cb0eb6001c9ab80a3001a336c00687cb012650045be80cd1a02031409787f305b901ee049809b000e013403d875b26ae028e3c3925307be04842948527093e018203dc07b009a003400a83e501d6583a03dc04d0136024c006803f002a02ec07582832802028c03d80a90dfa018418a8284815349c4067407b823601ec5d140a3801a01343fe801481371f2c0069145075e1b5436e804d10160052049c401284e4bac238800d206e494c1d04055a73600041f2805f295e4a6c02a800702360d5453082b520de481c3d4823d101e1c740b94055a736450c36e86d5000210d414f927f268d00be1f580551742024c084802e81270fac01ec15123f500be9cd815101fe0034049809b012e051401780a3007a076484e910501b20a043d491e50102159402340a39d221e349298e8c8137026c9cd8fa31f5a0a0407f8eb5028a38cc01e802f01b2054402a8fd124a63f34224881b23c9026e9cd8d0102a204dc085835f06c60bec098878700c61eda04bcf131d6a076470340939cd242fc0ec8fac804300840788e15039e3cfa00ac15b0029019e03394fa811b46cc5f9408b81f202f4080405f879e017a033c983287d017e1e4800680a30cd404a8096809b166c102800c809313dc2e582411d4e4d1c3274037a3be1ab467840098872477a003c00701b6061c02685cb0012036c92d8007030e0134024803f2d1e00dc0319565132e174402887c306f61084a3b806680a3001c06d804901ee0144511888a80a300dc004806301b64dbc0038187009200fc026859f0b42496c2e8805102065a3c00681492aca061c045872d17421e842ab87c108620dac34680a30ce20b22028c00901b61a0a026c009009200fc003968f01b6061c01b80510012012401f80072d1e00dc03180db132e061c02f864f009a55940c3808d08e216a49a3408d830e16ac3b1875506d9017e0038009043e087402480f7006e018c06d81871446169c32280032736015c2ae872d132e477c9b48cf080a3496ca50804301f901369cd810709fa062a024c051001300241f4402b839e37f40d08d2e804f1a5c430400981ee1bfc00480db000e55944cb81871446009c083823105b600ac1f54041847a1cb2015d297252a1e8427e835d0f064612013c0f70012036c0038187144600dc00683eb2366222c98e82610b3e0fdc01381a1082600846c64027804e0084a1f4027809a07ea004c0db000e500410583fd013600dc006800925da02a439980211305002606d800728020034105802b01ee0b4c1fe82b32aca265c01b8a031cb6009c06c804126fe00240918f3f04f604ec9334041801a4bf40a44027801a0ff472d82d314064dfc1f5802b05ae0acc71e8e0b1c6a0084a1f813b04f64bf41c08383070a004c29e80c112ee552406b80e51c7e055421e830a804303c40e881e51c15001e0038021004e036c0ba800c804300dc06d80210f920642010c0270bc2008407b82d105ae010401b80db0092112c36d805e8093036c02080370006066a020c5e100820082013c007006e023419d8049004e001c06d83a10019009e01b8007011a036c01385e101c62df419d8507050d01262f0800b0091023606d800728aa003404680270bc2166a046c0db000e51544d5800c8093001c01380db001a26ac01b80070042010c02480db0ef2054c1f54049804e001c01b80db001a1f240c88352804f001c01b80db004e1f240c880cc804f001c01b80db001a009c08b8d52804f008407b80db0082009c024405f8d360642024c0370006001c06d83670c2a509c4474041806e04240214027a5f64bac2ae40218042001c01b80db001a009c45a9401031a002c7a58012804f036c0068007031e515408c4021800e063c01b80db001a06cc0cf945528020692003c18f00be0124003803700c6036c0068021007a076c0f08fa51f363cac14080d928aa054475587df005e05147da84bf0c4a466c26c8fb308923edc32481a90a9900860c7805f00920084003803700c6036c0068e611caa38a414081d71c2651540a88dfb0fbe00bc0a281950e3e39bc696872d0c4a03bc1d484bb0f2e39b473880270f520104192405f809200840038193006e018c06d800d01ee00fc0ad945502a21f7c02f8093018e03440468e2703ba398a068ce5703ba3892063ce7b03ba38ba049ce2d03ba39e2046c0e7029a0acc3d4884c80bf00f40ed81e51f4e) (ReplayFast.packedGroup 6 0x1e2c08a8053004200e40b2803b041a53ac5798588807300cc029806700520122019c00f0066042413f40338f46053c00781e7022a11ac3c587a3008e003401c81cb009e592c49c89351172488401980550f6e4dccb4c84cf011215d41ce825880ab003c0f381150f161e8c027964b12724abc2358047001a17ec02a4033801e079c08a846b008e00342fd81b50c2a00cc37540558092011c007803903964de4345839f05f202ec37c88bb0112133c298404f8092011c00683dd0f6e1a2c1cf871d05520bf41d782892622428439686f904ca16c2024c047001a003c01c81cb021204bc0bd827f05320b740f3878b022a0f6cb258133126a1d0c9de40478162014c02380550e59011e0078053177e079c08a846b1ede09fc10d8ac705f21db448e81b50be64b5c1ba869d0d3e011c2748c2504b245142b181650f5a23a4375404780a6086c96b811d04b2139c0244039a45a017c2af8006801f003c0e1403382ca0042007c04f007200cc08d804709d6000402c86f50fe22bac30a800e808f00e408d815d078e0be43b883b1008e1edcb1c83eb02da1fc40278039006606e40764047809e141c01c80330372003438b83dd07d605b434e87ef0fe224d40238aeb244217d402d8ad48067070c2f180210bc201e401c87f115ba00ccb19869f00f6011a019cadd00421784033803902362b54231807d0f6e1a2c019803b065101f638a80390d3a1bd4027800d27be0a543ca812b1272561c32d84cf010901ee01c869d009e0034b1c927f0f6e1c6c9ef921315f501e60e180790bc6041203cc039245a046a027c04f0385016601c811b245a0412027cbbf0072046c7b7821b158e057496b815f07621fc40238aeb09de41849dc838315aa030437e963304b214f456e869f0ac6098a01cc109012a013c0978109000e01ec2c78575123a2a14006818702e20f6c008800b00721edc03c89db00b216f403e829d02e211ac1eb87d723e101f6566927f0db21cc202cce310fe209b201cc12f07b605c4084858f2c7200e47e0404f8fe603142f1922d0fe22a7c37a8575009e01ec56e807d001e020c3db868b00b20eba041c07b08d61c543f980c50bc648b43f88a9f0dea013c00685fb0b1e044c186927f26261c6c57b8afb0cb61e443ca400fa45a2a7c56e807d001a17ec2c7800f0ca6193c75394eb29ba1384504868b028e044c3db407d801a17ec2da84d10016044c10f800f0f6e4c44345404f8812013c0fa809480f71fcc062801b0bc605e2037c21f27360dba033c00b004101961f580618cb24f94396811d02d649d201dc00b00ba1964396845f0aea046c91683eb023a05aca9a80f5011e07f401d815880bb1914160405589ce13a4024404b801a2ee4130885f07d5012627f92d68077008430387990016049c34d806f00da13a402c931d07d6168c3968083086500ce01080eb024d00969dd837d00be0712010c0210436000400885cb004a012432781252d1d009600387870b9604d2010c01b177e008400890a1006500860128021002e0032010c0250042080a019c5cb0ca900965df801128f2174a010c18502fa062200ec1870021006635786ad0095005e0108066802b00fc0324011801a004400a801100c2013400e800d001e07740eb9401002e0c840c480d50c01005e0268061002200040078017000e0fd436193f52285005e026800f003a00349f39379150a05a40b3860318350046007807b001a005c00880190e620a5a00cc04d03461aa400c4011802e249c030807b04ba0134275821f003a003400781dd03b637f401d8011032a065c5538d2f1cd6017c05c401780c201342758001003a003400781dd03b6001c1b48321014a45140638e630daa1b743d4829f24fe0c3473e400f809a003c0a8807b04ba0074030802500aa001c02e940101d6481c11e8017002200cc35480fa80bb01540128061009a003c0a8807b04ba00740068097032e066402e81d920de436c88480ef047a00cc00b801080bb009400e800d00f6003c12e80970332065c02a80611d2639d411e8033013a004202ac02500f6003c12e801d009a00340529145012e0abc1518195295e34e40ec8dd4804b0184007801d009a003401d80a5004900ee003812f023605c435481e70fe213ac5754025801e01340a8914505521edc0988c2504d603cc47b400f804a158c030800f009a00ec04d810d0235003e006801d00f60054a008055009a06740ca917f001e1d9202acd6103aa3752012c04d00c200340008f7300f609740128061009a000400e800d056a500474881d922090096030804d00020074006910503b23a4405283db025d00760268061001a000410e821f00ba007400a94010136001c196837d021a015c36180099f463cd47e882f71aee3eb40a0802d01be1134a1d80091fb1007600e800722e22a8c030804d06d2028c03d825d00ba087c10e9145064610d413588f710d20dac03e87a10d850076051807b04ba0174030804d043e0874006837d27760c6c419805f015e00c404c836b017e1d548ec87a1027a0094011801d02ae0152051c04d014a028c00340a5875e0322051c07b0e620134030821f043a032a02ecbd300c100ce02f804d07c20c8400386a9001a00cc00a941d00460074a13805c80670c8403080070186013406a8355073a472c01940938bf6180c63c407b80f6)) (q (ReplayFast.packedGroup 5 0x46cc0fd89990306014456d8177263900060078019298606f4188922d00020da41c183812366030400d8017049e018200dc00f000a5004430800b00ce141c14381fa80030fac91681bd06220064191836d0f421d5400794c3000a5374b47821d0002087c00d836f0e59006e116864b00421b0c2024019837a0c44191922d020e183c00c94dd2d1e05449cd91d9001e018c35b802b007e00cc00d8003055a01d410f80050d1600dc39680d30c96024c2024033807e0c44007806302a200f492980130e5a1a2c09c87c10aad00ae91681bd06220c8c00c8151020e183c9cd800f00c61adc91d968f29ba001491582b90252504c00d801316d217bc2404019837a0064916802b29b64cf4036801b279500ae3e5825d001e001443084d10aea51e200cc019037a00cc763860f062248b400287cb2a8a003c12e801305d600ac71e85ef01021fc404540338c1e06f418880050f96003c009803300ea4cf45be82ea806706f400c931d07d2183c0de8311001e004c01a922d000a00cc94b83ea80671f2c0de825d001e14bc2cb803305d63adc0158d831c7a3b0c25f851b0a223c24022814301c2405201ac60f037a48b400287cb001e09740d88861267a00ce14d953480331c74035835f07d5001600c83e90032001401d8039001e0034019860f008600d498e8016806b003c002860f008600e4006801900760fac1af8041069200d40e880ac808300cc01c803b263900ce01c800f000a0f1c00c804d004f183c00940198032001405b40198072003c1f2804900ed00160238033004200ec008802700be0f1c046801907d6174c020872d2c665514763800480830584008800d00420a4408e80c1263a005c99e80f48033087402380330022012c9e58027078e0da4000808d07460064010803b06da099c020823e8097009c1e38369000208740238033002202341d1802111820ab400c803b0096041c8ec836b19e21cb4b19823d11e1012e01383c7008e00cc008808d2ca901262e3934c808f086c1f48039878e00e200cc019004f2b1c0554019803200cc01d83c7001e0f8403b80112906017c010871b24fe54d498e8005801a003c00b8027000a4a5a00cc03300420f941e3800f00ee004446083eb011a0874000821f003214f4396807f047a1492019c00f046e011c01d80330321011e09f84eb043600ec019800f0436064201dc109075e0adc132871d00761a2c1449311214201c4206403ba6f200e603b800e8067043c191922d001e004c0058087015600a404680b30302017401994af00c900ce007801300ba1cb4005860500960004031821d00dd003e0198049008e0034007810904fe) (q (ReplayFast.packedGroup 4 0xfc94d80048013017c03b80f7000300040064003801200fc001929b0085000e11b800d0002001c004803f00061914005821f043a0f8402f872d073a004c43a941d1066008c13440138f0e015c8eb951b0a4500260048237002300340008c2f000d00269178042800b001c00292d900a1001600980050296001c1be832d05660044b5a8c2f002a0cdc00f82170432539402b92490eaa005c018835903de17a4129800902de1fd43f9817e802f0044003837d185e007c02b82b30026086492480052d6a0cdc00a814b069202641ec8bfb047218842b285670ad200b404f82f7213a4a2c85f40118026001c1be8011030e265c1f580110d52157c1be8787007e496c9b7939b23ae015c3aa879f04de1c7420680dd1066009437c9209291614a2009c00706fa004a002c00706fa0014009c0a707c900160488081000e00440c3824100e6014400280a1012a047a002c011000e1e1c18d8a23038201cc0c382412a6a31c44cb837d07d60054017805724b64dbc198868f00d21032000c1bd06220004008800f004e000400781bd0022000c00580290c29000600c94c3037a0c44191922d000a003c0008013002e5a3c031836d00ae1e8491d801b1742510200dc0b5067a058a00bc3eb037a0064a61800f06220004009801728020014399922d0702) (ReplayFast.packedGroup 1 0x3c00180770002001a001c55f000600146178076800b0044001c00300120f1c002802104360072002c009078e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34978 : (runProg 6 (evenMask 217) (s34978,get4 s34978 0) p34978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h63 h64 h78 h88 h91 h95 h96 h103 h106 h120
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34978 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R Z7444 u95 95),(R u1 Z12 1)⟩,⟨(R Z752 u95 95),Z4402,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1713,Z5395,Z1713,Z1713⟩,⟨(R u63 Z2420 63),Z6894,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u1 Z182 1),Z3583,Z7627,(R u1 Z182 1)⟩,⟨(R u4 Z987 4),Z4724,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R Z5740 u103 103),Z1931,Z1931⟩,⟨Z2611,Z7009,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z418 65),Z3805,(R Z7784 u95 95),(R u65 Z418 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4905,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u121 Z2125 121),Z6284,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2784 117),Z7131,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z645,Z4092,Z645,Z645⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5136,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2279 106),Z6783,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2979 121),(R Z7298 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,Z7465,(R u65 Z30 65)⟩,⟨(R Z806 u78 78),(R Z4522 u103 103),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1761,(R Z5540 u103 103),Z1761,Z1761⟩,⟨(R u64 Z2460 64),Z6917,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z248,Z3641,(R Z7660 u88 88),Z248⟩,⟨(R u117 Z1056 117),(R Z4766 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,Z5814,Z1962,Z1962⟩,⟨Z2668,Z7050,Z2668,Z2668⟩⟩,⟨⟨(R u106 Z482 106),Z3868,Z7837,(R u106 Z482 106)⟩,⟨(R u121 Z1271 121),Z4967,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2182 106),Z6713,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u120 Z2891 120),Z7167,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z663,Z4143,Z663,Z663⟩,⟨(R Z1473 u61 61),Z5181,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2328,(R Z6806 u88 88),Z2328,Z2328⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7339 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3458,(R Z7507 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨Z888,Z4612,Z888,Z888⟩,⟨(R u4 Z1828 4),Z5575,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2485,Z6940,Z2485,Z2485⟩⟩,⟨⟨Z303,Z3696,(R Z7703 u95 95),Z303⟩,⟨Z1091,(R Z4797 u78 78),Z1091,Z1091⟩,⟨Z1988,Z5958,Z1988,Z1988⟩,⟨(R u53 Z2725 53),Z7072,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3967,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1317,Z5026,Z1317,Z1317⟩,⟨Z2217,Z6735,Z2217,Z2217⟩,⟨(R u57 Z2927 57),Z7196,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z707,Z4206,Z707,Z707⟩,⟨Z1518,(R Z5265 u103 103),Z1518,Z1518⟩,⟨Z2358,Z6837,Z2358,Z2358⟩,⟨(R Z3101 u128 128),(R Z7366 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3530,Z7540,(R u68 Z162 68)⟩,⟨(R Z942 u27 27),Z4662,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6982,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3759,Z7751,(R u4 Z347 4)⟩,⟨Z1129,(R Z4868 u78 78),Z1129,Z1129⟩,⟨(R u120 Z2070 120),Z6088,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u117 Z2748 117),Z7103,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4037 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1376 91),Z5071,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2241,Z6761,Z2241,Z2241⟩,⟨(R u121 Z2943 121),(R Z7257 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z723,Z4278,Z723,Z723⟩,⟨(R u96 Z1644 96),(R Z5329 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,⟨(R Z3207 u128 128),(R Z7402 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,Z7449,(R u1 Z16 1)⟩,⟨(R Z756 u95 95),Z4414,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1734 u42 42),Z5406,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2434,Z6901,Z2434,Z2434⟩⟩,⟨⟨(R u65 Z206 65),Z3589,(R Z7639 u88 88),(R u65 Z206 65)⟩,⟨(R u68 Z1004 68),(R Z4743 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,Z5789,Z1939,Z1939⟩,⟨Z2635,Z7020,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R Z7791 u95 95),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),Z4915,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2164 106),Z6340,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2788 117),(R Z7137 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z649 u78 78),Z4098,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1431 96),Z5157,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2285,Z6788,Z2285,Z2285⟩,⟨Z2999,Z7304,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,Z7472,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4530 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5556,Z1787,Z1787⟩,⟨(R u64 Z2464 64),Z6922,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z254,Z3665,(R Z7668 u88 88),Z254⟩,⟨(R u117 Z1064 117),(R Z4775 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,Z5825,Z1968,Z1968⟩,⟨Z2694,Z7057,Z2694,Z2694⟩⟩,⟨⟨Z515,Z3876,Z515,Z515⟩,⟨(R u121 Z1279 121),Z4977,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2186 106),Z6718,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z7177,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨Z667,Z4166,Z667,Z667⟩,⟨(R Z1496 u95 95),Z5194,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2339,(R (R Z6820 u88 88) u95 95),Z2339,Z2339⟩,⟨(R u64 Z3071 64),Z7348,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,(R Z7513 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨(R u4 Z1836 4),(R Z5655 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2493,Z6952,Z2493,Z2493⟩⟩,⟨⟨Z328,Z3727,Z7724,Z328⟩,⟨Z1100,(R Z4823 u78 78),Z1100,Z1100⟩,⟨Z2001,Z5977,Z2001,Z2001⟩,⟨(R u53 Z2735 53),Z7077,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3982 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,Z5034,Z1328,Z1328⟩,⟨Z2222,(R Z6739 u95 95),Z2222,Z2222⟩,⟨(R u121 Z2931 121),Z7212,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z711,Z4226,Z711,Z711⟩,⟨(R u96 Z1528 96),Z5283,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2368,Z6844,Z2368,Z2368⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7379,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3540,Z7561,(R u68 Z166 68)⟩,⟨(R u91 Z954 91),Z4668,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1883 53),Z5700,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2576,Z6989,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z361 68),Z3778,Z7761,(R u68 Z361 68)⟩,⟨Z1137,(R Z4876 u78 78),Z1137,Z1137⟩,⟨(R u120 Z2076 120),Z6156,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u117 Z2752 117),(R Z7113 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z603,(R Z4042 u78 78),Z603,Z603⟩,⟨(R (R u91 Z1388 91) u95 95),Z5081,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2249,(R Z6767 u88 88),Z2249,Z2249⟩,⟨(R u57 Z2947 57),(R Z7262 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z729,Z4290,Z729,Z729⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z5338,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2406,Z6876,Z2406,Z2406⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z7414 u95 95),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R Z7454 u95 95),(R u65 Z22 65)⟩,⟨Z760,Z4482,Z760,Z760⟩,⟨(R u106 Z1740 106),Z5525,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6905 u88 88),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z213 65),Z3595,(R Z7646 u88 88),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),(R Z4751 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z5794,Z1949,Z1949⟩,⟨Z2647,Z7028,Z2647,Z2647⟩⟩,⟨⟨Z436,Z3839,Z7805,Z436⟩,⟨Z1235,Z4930,Z1235,Z1235⟩,⟨(R u106 Z2174 106),Z6556,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u53 Z2818 53),(R Z7141 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z655,Z4112,Z655,Z655⟩,⟨Z1436,Z5165,Z1436,Z1436⟩,⟨(R Z2316 u61 61),Z6796,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7317,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3424,Z7479,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z854 65),(R Z4548 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u103 103),Z5563,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u64 Z2471 64),Z6928,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3679,(R Z7682 u88 88),(R Z275 u78 78)⟩,⟨Z1070,(R Z4779 u78 78),Z1070,Z1070⟩,⟨Z1972,Z5835,Z1972,Z1972⟩,⟨(R u120 Z2703 120),Z7063,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u91 Z529 91),Z3880,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1299,Z5000,Z1299,Z1299⟩,⟨Z2194,Z6724,Z2194,Z2194⟩,⟨(R u57 Z2914 57),Z7183,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z671,Z4179,Z671,Z671⟩,⟨Z1500,Z5206,Z1500,Z1500⟩,⟨Z2346,(R Z6826 u88 88),Z2346,Z2346⟩,⟨Z3087,Z7354,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3493,Z7525,(R u4 Z153 4)⟩,⟨Z913,Z4638,Z913,Z913⟩,⟨(R u68 Z1851 68),Z5672,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2502,Z6967,Z2502,Z2502⟩⟩,⟨⟨(R Z333 u103 103),Z3733,(R Z7733 u95 95),(R Z333 u103 103)⟩,⟨Z1110,(R Z4842 u78 78),Z1110,Z1110⟩,⟨Z2031,Z6013,Z2031,Z2031⟩,⟨(R u117 Z2739 117),(R Z7083 u88 88),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3994 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1336,Z5040,Z1336,Z1336⟩,⟨Z2228,Z6744,Z2228,Z2228⟩,⟨(R u121 Z2935 121),(R Z7233 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z715,Z4245,Z715,Z715⟩,⟨(R u96 Z1539 96),Z5293,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2379 106),(R Z6851 u95 95),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3170 64),Z7389,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3548,(R Z7575 u88 88),(R u68 Z170 68)⟩,⟨Z970,Z4686,Z970,Z970⟩,⟨(R u117 Z1905 117),(R Z5719 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2598,Z6996,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z373 68),Z3784,(R Z7771 u95 95),(R u68 Z373 68)⟩,⟨Z1151,(R Z4884 u78 78),Z1151,Z1151⟩,⟨(R u57 Z2100 57),Z6234,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2760 53),Z7118,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z615,Z4060,Z615,Z615⟩,⟨(R (R u91 Z1392 91) u95 95),Z5108,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2267,Z6773,Z2267,Z2267⟩,⟨(R u57 Z2953 57),Z7283,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z735,Z4308,Z735,Z735⟩,⟨(R u1 Z1663 1),(R Z5370 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z6885,Z2412,Z2412⟩,⟨(R u64 (R u63 Z3265 63) 64),(R Z7424 u88 88),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R Z7458 u95 95),(R u65 Z26 65)⟩,⟨(R u96 Z792 96),Z4504,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u106 Z1749 106),(R Z5533 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2455,Z6911,Z2455,Z2455⟩⟩,⟨⟨Z225,Z3620,(R (R Z7655 u88 88) u95 95),Z225⟩,⟨(R u53 Z1032 53),(R Z4761 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z5804,Z1954,Z1954⟩,⟨Z2660,Z7042,Z2660,Z2660⟩⟩,⟨⟨(R Z462 u42 42),Z3859,Z7825,(R Z462 u42 42)⟩,⟨(R u57 Z1254 57),Z4943,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2178 106),(R Z6592 u95 95),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u53 Z2822 53),Z7159,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z659,Z4126,Z659,Z659⟩,⟨(R Z1469 u61 61),Z5172,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2321 u61 61),Z6801,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z3028 121),Z7329,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3446,Z7484,(R u68 (R u65 Z64 65) 68)⟩,⟨Z875,Z4598,Z875,Z875⟩,⟨Z1818,Z5569,Z1818,Z1818⟩,⟨Z2476,(R Z6934 u88 88),Z2476,Z2476⟩⟩,⟨⟨(R Z280 u78 78),Z3684,Z7695,(R Z280 u78 78)⟩,⟨Z1087,(R Z4792 u78 78),Z1087,Z1087⟩,⟨Z1976,Z5845,Z1976,Z1976⟩,⟨(R u120 Z2710 120),Z7068,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z546,Z3884,Z546,Z546⟩,⟨Z1310,(R Z5009 u103 103),Z1310,Z1310⟩,⟨Z2207,Z6728,Z2207,Z2207⟩,⟨(R u57 Z2920 57),Z7189,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z677,Z4190,Z677,Z677⟩,⟨Z1508,Z5251,Z1508,Z1508⟩,⟨Z2351,Z6833,Z2351,Z2351⟩,⟨Z3094,Z7358,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3503,(R Z7534 u95 95),(R u4 Z158 4)⟩,⟨Z917,Z4650,Z917,Z917⟩,⟨(R u68 Z1860 68),Z5680,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2506 u128 128),(R Z6975 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3739,(R Z7737 u95 95),(R u4 Z340 4)⟩,⟨(R Z1124 u88 88),(R (R Z4851 u78 78) u103 103),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2055 u56 56),Z6040,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2743 117),Z7090,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4022 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1340,Z5049,Z1340,Z1340⟩,⟨Z2237,Z6749,Z2237,Z2237⟩,⟨(R u121 Z2939 121),Z7250,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z719,Z4258,Z719,Z719⟩,⟨(R u63 Z1568 63),Z5301,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u106 Z2386 106),Z6860,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3183 u61 61),Z7395,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3566,(R Z7600 u95 95),(R u68 Z174 68)⟩,⟨(R u4 Z980 4),Z4704,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1919 u103 103),(R Z5729 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2602,(R Z7003 u95 95),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z389 1),Z3791,(R Z7778 u95 95),(R u1 Z389 1)⟩,⟨Z1174,(R Z4892 u78 78),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6253,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7124,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z639,(R Z4080 u103 103),Z639,Z639⟩,⟨(R (R Z1419 u27 27) u32 32),Z5113,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2271 106),Z6777,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7294,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z742,Z4390,Z742,Z742⟩,⟨(R u65 Z1698 65),Z5387,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2416,Z6890,Z2416,Z2416⟩,⟨Z3317,(R Z7431 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3331,Z7445,(R u1 Z13 1)⟩,⟨Z753,Z4404,Z753,Z753⟩,⟨Z1715,Z5400,Z1715,Z1715⟩,⟨(R u63 Z2421 63),Z6896,(R u63 Z2421 63),(R u63 Z2421 63)⟩⟩,⟨⟨(R u1 Z186 1),Z3585,(R (R Z7634 u88 88) u95 95),(R u1 Z186 1)⟩,⟨(R u4 Z989 4),(R Z4734 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,(R Z5741 u103 103),Z1933,Z1933⟩,⟨Z2613,Z7014,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z421 65),Z3806,(R Z7787 u95 95),(R u65 Z421 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4907,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u121 Z2126 121),(R Z6314 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2785 117),Z7132,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z646 u78 78),Z4094,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5142 u103 103),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2280 106),(R Z6784 u95 95),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7301,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z7466,(R u65 Z31 65)⟩,⟨Z811,(R Z4524 u103 103),Z811,Z811⟩,⟨Z1765,Z5551,Z1765,Z1765⟩,⟨Z2461,Z6919,Z2461,Z2461⟩⟩,⟨⟨Z249,Z3644,(R Z7662 u88 88),Z249⟩,⟨(R u117 Z1058 117),(R Z4768 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z5818,Z1963,Z1963⟩,⟨Z2669,Z7053,Z2669,Z2669⟩⟩,⟨⟨(R Z487 u78 78),Z3873,Z7843,(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4972,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2183 106),Z6714,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u120 Z2897 120),Z7168,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z664,(R Z4148 u103 103),Z664,Z664⟩,⟨Z1479,Z5184,Z1479,Z1479⟩,⟨Z2330,(R Z6809 u95 95),Z2330,Z2330⟩,⟨Z3052,(R Z7340 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3462,(R Z7508 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨Z890,Z4613,Z890,Z890⟩,⟨(R u4 Z1831 4),Z5578,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2487,Z6942,Z2487,Z2487⟩⟩,⟨⟨Z309,Z3719,Z7710,Z309⟩,⟨Z1093,(R Z4819 u78 78),Z1093,Z1093⟩,⟨Z1990,Z5961,Z1990,Z1990⟩,⟨(R u53 Z2728 53),(R Z7073 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3976 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1320,Z5027,Z1320,Z1320⟩,⟨Z2219,(R Z6736 u88 88),Z2219,Z2219⟩,⟨(R u57 Z2928 57),Z7198,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z708,(R Z4212 u103 103),Z708,Z708⟩,⟨Z1519,(R Z5266 u103 103),Z1519,Z1519⟩,⟨Z2362,(R Z6839 u95 95),Z2362,Z2362⟩,⟨(R Z3103 u128 128),(R Z7367 u95 95),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3531,Z7543,(R u68 Z163 68)⟩,⟨(R u91 Z945 91),Z4663,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1874 53),Z5695,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6983 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3763,Z7754,(R u4 Z351 4)⟩,⟨Z1131,(R Z4869 u78 78),Z1131,Z1131⟩,⟨Z2071,Z6092,Z2071,Z2071⟩,⟨(R u117 Z2749 117),(R Z7108 u88 88),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z595,(R Z4038 u78 78),Z595,Z595⟩,⟨(R u91 Z1377 91),Z5074,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2242,Z6764,Z2242,Z2242⟩,⟨(R u121 Z2944 121),(R Z7259 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z724,Z4282,Z724,Z724⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5333,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2402,Z6871,Z2402,Z2402⟩,⟨(R Z3208 u128 128),Z7407,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,Z7450,(R u1 Z18 1)⟩,⟨(R Z757 u95 95),Z4416,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R Z1736 u42 42),Z5409,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2440,Z6902,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z207 65),Z3591,(R Z7640 u88 88),(R u65 Z207 65)⟩,⟨(R u68 Z1006 68),(R Z4744 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z5790,Z1942,Z1942⟩,⟨Z2639,Z7023,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R Z7792 u95 95),(R u65 Z428 65)⟩,⟨(R Z1205 u56 56),Z4918,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2166 106),Z6388,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2789 117),(R Z7138 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4109,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1432 96),Z5158,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2287,Z6789,Z2287,Z2287⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7305,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7474,Z35⟩,⟨(R u65 Z845 65),(R Z4542 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u64 Z2466 64),(R Z6923 u95 95),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z257,Z3671,(R Z7671 u88 88),Z257⟩,⟨(R u117 Z1065 117),(R Z4776 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,Z5826,Z1969,Z1969⟩,⟨(R u120 Z2697 120),Z7058,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z517 u27 27),Z3877,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),Z4994,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2187 106),(R Z6719 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z7178,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨Z668,Z4167,Z668,Z668⟩,⟨(R Z1497 u95 95),Z5200,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2342,(R Z6822 u88 88),Z2342,Z2342⟩,⟨Z3072,Z7349,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,Z7514,(R u68 (R u65 Z118 65) 68)⟩,⟨Z905,Z4622,Z905,Z905⟩,⟨(R u4 Z1837 4),(R Z5656 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2495,Z6956,Z2495,Z2495⟩⟩,⟨⟨(R Z329 u103 103),Z3729,Z7727,(R Z329 u103 103)⟩,⟨Z1101,(R Z4824 u78 78),Z1101,Z1101⟩,⟨Z2002,Z5989,Z2002,Z2002⟩,⟨(R (R u53 Z2736 53) u61 61),Z7078,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3984 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1331,Z5036,Z1331,Z1331⟩,⟨Z2223,Z6741,Z2223,Z2223⟩,⟨(R u121 Z2932 121),Z7224,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z712,Z4230,Z712,Z712⟩,⟨(R u96 Z1530 96),Z5285,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2375 106),Z6845,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7384,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3545,(R Z7568 u88 88),(R u68 Z167 68)⟩,⟨(R u91 Z958 91),Z4674,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1885 53),Z5705,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2581,(R Z6992 u95 95),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z365 68),Z3780,Z7763,(R u68 Z365 68)⟩,⟨Z1140,(R Z4880 u78 78),Z1140,Z1140⟩,⟨(R Z2078 u103 103),Z6220,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2753,(R Z7114 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z606,(R Z4044 u78 78),Z606,Z606⟩,⟨(R (R u91 Z1389 91) u95 95),Z5085,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2263 u42 42),Z6768,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z2948 57),Z7269,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z731,Z4302,Z731,Z731⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5356,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u63 Z2407 63),Z6878,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7417,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R Z7455 u95 95),(R u65 Z23 65)⟩,⟨Z762,Z4486,Z762,Z762⟩,⟨(R u106 Z1743 106),Z5527,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6907,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R Z7648 u88 88),(R u65 Z214 65)⟩,⟨Z1023,(R Z4752 u78 78),Z1023,Z1023⟩,⟨Z1950,Z5797,Z1950,Z1950⟩,⟨Z2648,Z7031,Z2648,Z2648⟩⟩,⟨⟨Z440,Z3840,Z7810,Z440⟩,⟨(R u57 Z1242 57),Z4934,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2175 106),(R Z6580 u95 95),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u53 Z2819 53),(R Z7142 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z656,Z4114,Z656,Z656⟩,⟨(R u96 Z1438 96),Z5166,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2318 u61 61),(R Z6797 u95 95),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7320 u88 88),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3425,Z7480,(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,Z4590,Z859,Z859⟩,⟨Z1815,Z5564,Z1815,Z1815⟩,⟨Z2472,Z6929,Z2472,Z2472⟩⟩,⟨⟨(R Z276 u78 78),Z3680,(R Z7688 u95 95),(R Z276 u78 78)⟩,⟨Z1076,(R Z4781 u78 78),Z1076,Z1076⟩,⟨Z1973,Z5840,Z1973,Z1973⟩,⟨(R u120 Z2704 120),Z7064,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z532,Z3881,Z532,Z532⟩,⟨Z1300,(R Z5003 u103 103),Z1300,Z1300⟩,⟨Z2196,Z6725,Z2196,Z2196⟩,⟨(R u57 Z2916 57),Z7184,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z672,Z4180,Z672,Z672⟩,⟨Z1505,Z5228,Z1505,Z1505⟩,⟨Z2347,(R Z6827 u88 88),Z2347,Z2347⟩,⟨Z3088,Z7355,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3495,Z7527,(R u4 Z154 4)⟩,⟨Z914,Z4640,Z914,Z914⟩,⟨(R u68 Z1853 68),Z5673,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2503 u128 128),Z6968,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z334,Z3735,(R Z7734 u95 95),Z334⟩,⟨Z1119,(R Z4843 u78 78),Z1119,Z1119⟩,⟨Z2032,Z6016,Z2032,Z2032⟩,⟨(R u117 Z2740 117),Z7085,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3996 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1337,Z5044,Z1337,Z1337⟩,⟨Z2233,Z6745,Z2233,Z2233⟩,⟨(R u121 Z2936 121),(R Z7235 u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z716,Z4246,Z716,Z716⟩,⟨(R u96 Z1541 96),Z5295,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2380 106),(R Z6852 u95 95),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3172 64),Z7390,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3550,Z7591,(R u68 Z171 68)⟩,⟨(R u4 Z973 4),Z4688,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R Z5722 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2599,Z6997,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z378 68),Z3786,(R Z7772 u95 95),(R u68 Z378 68)⟩,⟨Z1153,(R Z4886 u78 78),Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z6236,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2761 53),(R Z7119 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z621,Z4066,Z621,Z621⟩,⟨(R (R u91 Z1393 91) u95 95),Z5109,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2268 u42 42),Z6774,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2955 57),Z7284,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z736,Z4374,Z736,Z736⟩,⟨(R u1 Z1672 1),(R Z5371 u103 103),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),Z6886,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R Z7425 u88 88) u95 95),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7459 u95 95),(R u65 Z27 65)⟩,⟨(R u96 Z794 96),Z4506,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1750,(R Z5534 u103 103),Z1750,Z1750⟩,⟨Z2456,Z6912,Z2456,Z2456⟩⟩,⟨⟨Z228,Z3633,(R (R Z7656 u88 88) u95 95),Z228⟩,⟨(R u53 Z1033 53),(R Z4762 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨Z2661,Z7043,Z2661,Z2661⟩⟩,⟨⟨(R Z464 u42 42),Z3860,Z7827,(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4945,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2179 106),Z6676,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7163,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z660,Z4128,Z660,Z660⟩,⟨(R Z1470 u61 61),Z5175,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2322,Z6802,Z2322,Z2322⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7333 u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3451,Z7499,(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,Z4609,Z882,Z882⟩,⟨(R u4 Z1822 4),Z5570,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2481,Z6936,Z2481,Z2481⟩⟩,⟨⟨Z281,Z3686,(R Z7700 u95 95),Z281⟩,⟨Z1088,(R Z4793 u78 78),Z1088,Z1088⟩,⟨Z1982,Z5850,Z1982,Z1982⟩,⟨Z2716,Z7069,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z548 4),Z3885,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1313,(R Z5010 u103 103),Z1313,Z1313⟩,⟨Z2210,Z6732,Z2210,Z2210⟩,⟨(R u57 Z2921 57),(R Z7190 u88 88),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z678,Z4192,Z678,Z678⟩,⟨Z1509,Z5256,Z1509,Z1509⟩,⟨Z2352,Z6834,Z2352,Z2352⟩,⟨Z3098,Z7359,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3505,(R Z7535 u95 95),(R u68 Z159 68)⟩,⟨(R Z938 u27 27),Z4652,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1862 68),Z5684,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6976 u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3741,(R Z7738 u95 95),(R u4 Z341 4)⟩,⟨(R Z1125 u88 88),(R (R Z4852 u78 78) u103 103),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2056 u56 56),Z6044,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2744 117),(R Z7095 u88 88),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4024 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1369 91),Z5054,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2238,(R Z6752 u88 88),Z2238,Z2238⟩,⟨(R u121 Z2940 121),Z7252,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z720,Z4266,Z720,Z720⟩,⟨(R u63 Z1569 63),Z5304,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2388,Z6864,Z2388,Z2388⟩,⟨Z3203,Z7398,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z175,Z3568,(R Z7601 u95 95),Z175⟩,⟨(R u4 Z982 4),Z4721,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,(R Z5730 u103 103),Z1924,Z1924⟩,⟨Z2607,(R Z7004 u95 95),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z392 1),Z3799,(R Z7779 u95 95),(R u1 Z392 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4895 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6260 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7125,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z640,Z4086,Z640,Z640⟩,⟨(R Z1420 u32 32),Z5129,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2272 106),Z6780,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2976 121),(R Z7295 u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,Z4394,Z744,Z744⟩,⟨(R u65 Z1700 65),Z5388,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2417 63),Z6891,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3319,(R Z7435 u95 95),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3333,Z7447,(R u1 Z14 1)⟩,⟨(R Z754 u95 95),Z4410,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1718,Z5401,Z1718,Z1718⟩,⟨Z2428,Z6897,Z2428,Z2428⟩⟩,⟨⟨(R u1 Z193 1),Z3586,(R Z7635 u88 88),(R u1 Z193 1)⟩,⟨(R u4 Z990 4),(R (R Z4740 u78 78) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,(R Z5745 u103 103),Z1935,Z1935⟩,⟨Z2623,Z7017,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z422 65),Z3808,(R Z7788 u95 95),(R u65 Z422 65)⟩,⟨(R Z1181 u95 95),Z4912,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2128 121),(R Z6316 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2786 117),Z7133,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z647 u78 78),Z4095,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5145 u103 103),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2282 106),Z6786,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2981 121),Z7302,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,Z7470,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z4526 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z5552,Z1771,Z1771⟩,⟨(R u64 Z2462 64),(R Z6920 u88 88),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z250,Z3645,(R Z7665 u88 88),Z250⟩,⟨(R u117 Z1059 117),(R Z4772 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z5820,Z1965,Z1965⟩,⟨(R Z2692 u56 56),Z7055,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z493,Z3874,Z7846,Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4974,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2184 106),Z6715,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u120 Z2906 120) u128 128),Z7173,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z665,Z4158,Z665,Z665⟩,⟨Z1481,Z5185,Z1481,Z1481⟩,⟨Z2334,Z6814,Z2334,Z2334⟩,⟨(R u64 Z3069 64),Z7343,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3465,(R Z7509 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z892,Z4614,Z892,Z892⟩,⟨(R u4 Z1833 4),Z5579,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2489,Z6943,Z2489,Z2489⟩⟩,⟨⟨Z315,Z3721,Z7719,Z315⟩,⟨Z1097,(R Z4820 u78 78),Z1097,Z1097⟩,⟨Z1995,Z5966,Z1995,Z1995⟩,⟨(R u53 Z2729 53),Z7075,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3978 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1322,Z5029,Z1322,Z1322⟩,⟨Z2220,Z6737,Z2220,Z2220⟩,⟨(R (R u57 Z2929 57) u61 61),Z7199,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z709,Z4218,Z709,Z709⟩,⟨Z1520,Z5278,Z1520,Z1520⟩,⟨Z2363,Z6842,Z2363,Z2363⟩,⟨(R Z3104 u128 128),Z7373,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3534,Z7557,(R u68 Z164 68)⟩,⟨(R u91 Z948 91),Z4664,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1877 53),Z5696,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6985,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3775,Z7756,(R u4 Z352 4)⟩,⟨Z1134,(R Z4873 u78 78),Z1134,Z1134⟩,⟨(R u120 Z2072 120),Z6106,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2750 117),(R (R Z7109 u88 88) u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z599,(R Z4039 u78 78),Z599,Z599⟩,⟨(R u91 Z1381 91),Z5076,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2247,Z6765,Z2247,Z2247⟩,⟨(R u121 Z2945 121),(R Z7260 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z725,Z4284,Z725,Z725⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z5335,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u63 Z2404 63),Z6874,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3209,(R Z7411 u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z7451,(R u65 Z20 65)⟩,⟨Z758,(R Z4472 u103 103),Z758,Z758⟩,⟨(R Z1737 u42 42),Z5410,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6903,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z208 65),Z3593,(R Z7641 u88 88),(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),(R Z4748 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1946,Z5791,Z1946,Z1946⟩,⟨Z2645,Z7024,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z430 65),Z3833,(R Z7794 u95 95),(R u65 Z430 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4919,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2167 106),(R Z6477 u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2806,(R Z7139 u95 95),Z2806,Z2806⟩⟩,⟨⟨Z653,Z4110,Z653,Z653⟩,⟨(R u96 Z1433 96),Z5162,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2293,Z6790,Z2293,Z2293⟩,⟨(R u57 Z3001 57),Z7310,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3418,Z7475,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R Z4544 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5559,Z1805,Z1805⟩,⟨(R u64 Z2468 64),Z6926,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z264,Z3675,(R Z7674 u88 88),Z264⟩,⟨(R u117 Z1067 117),(R Z4777 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z5829,Z1970,Z1970⟩,⟨(R u120 Z2698 120),(R Z7059 u95 95),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z518 u27 27),Z3878,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1288,Z4995,Z1288,Z1288⟩,⟨(R u106 Z2188 106),Z6721,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z7179 u95 95),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨Z669,Z4168,Z669,Z669⟩,⟨Z1498,Z5201,Z1498,Z1498⟩,⟨Z2344,(R Z6824 u88 88),Z2344,Z2344⟩,⟨Z3076,Z7350,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3489,Z7518,(R u4 Z147 4)⟩,⟨Z908,Z4626,Z908,Z908⟩,⟨(R u4 Z1838 4),(R Z5660 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2498,Z6961,Z2498,Z2498⟩⟩,⟨⟨(R Z330 u103 103),Z3730,Z7728,(R Z330 u103 103)⟩,⟨Z1102,(R (R Z4838 u78 78) u103 103),Z1102,Z1102⟩,⟨Z2003,(R Z5993 u95 95),Z2003,Z2003⟩,⟨(R u117 Z2737 117),Z7079,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3986 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1334,Z5037,Z1334,Z1334⟩,⟨Z2224,Z6742,Z2224,Z2224⟩,⟨(R u121 Z2933 121),(R (R Z7229 u88 88) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z713,Z4242,Z713,Z713⟩,⟨Z1533,Z5289,Z1533,Z1533⟩,⟨Z2376,(R Z6848 u95 95),Z2376,Z2376⟩,⟨Z3158,Z7385,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3546,(R Z7573 u88 88),(R u68 Z168 68)⟩,⟨(R u91 Z961 91),Z4682,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1893,(R Z5717 u103 103),Z1893,Z1893⟩,⟨Z2582,Z6994,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z367 68),Z3782,Z7766,(R u68 Z367 68)⟩,⟨Z1143,(R Z4881 u78 78),Z1143,Z1143⟩,⟨Z2083,Z6222,Z2083,Z2083⟩,⟨(R u53 Z2758 53),(R Z7115 u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z608,Z4052,Z608,Z608⟩,⟨(R (R u91 Z1390 91) u95 95),Z5086,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2264 u42 42),Z6769,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2950 57),Z7275,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z732,Z4304,Z732,Z732⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5360,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u63 Z2409 63),Z6879,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7419,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R Z7456 u95 95),(R u65 Z24 65)⟩,⟨(R Z783 u32 32),Z4488,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1744,Z5529,Z1744,Z1744⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6908 u95 95),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z218 65),Z3608,(R Z7649 u88 88),(R u65 Z218 65)⟩,⟨(R u53 Z1027 53),(R Z4754 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,Z5799,Z1951,Z1951⟩,⟨Z2649,Z7038,Z2649,Z2649⟩⟩,⟨⟨Z446,Z3854,Z7812,Z446⟩,⟨(R u57 Z1245 57),Z4935,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2176 106),(R Z6584 u95 95),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7154,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z657,Z4116,Z657,Z657⟩,⟨(R u96 Z1439 96),Z5169,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2319 u61 61),Z6798,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z3013 57),(R Z7323 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3427,Z7481,(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,Z4592,Z864,Z864⟩,⟨(R Z1816 u103 103),Z5566,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u64 Z2473 64),Z6932,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z277,Z3682,Z7692,Z277⟩,⟨Z1077,(R Z4782 u78 78),Z1077,Z1077⟩,⟨Z1974,Z5841,Z1974,Z1974⟩,⟨(R u120 Z2705 120),Z7065,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u91 Z538 91),Z3882,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1302,(R Z5004 u103 103),Z1302,Z1302⟩,⟨Z2198,Z6726,Z2198,Z2198⟩,⟨(R u57 Z2917 57),Z7185,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z675,Z4182,Z675,Z675⟩,⟨Z1506,Z5232,Z1506,Z1506⟩,⟨Z2348,Z6829,Z2348,Z2348⟩,⟨Z3092,Z7356,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3500,Z7528,(R u4 Z156 4)⟩,⟨Z915,Z4642,Z915,Z915⟩,⟨(R u68 Z1854 68),Z5677,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2504 u128 128),(R Z6972 u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3737,(R Z7735 u95 95),(R u4 Z335 4)⟩,⟨Z1120,(R Z4846 u78 78),Z1120,Z1120⟩,⟨Z2052,Z6017,Z2052,Z2052⟩,⟨(R u117 Z2741 117),(R Z7086 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4002 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1338,Z5045,Z1338,Z1338⟩,⟨Z2234,Z6746,Z2234,Z2234⟩,⟨(R u121 Z2937 121),Z7244,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z717,Z4247,Z717,Z717⟩,⟨(R Z1551 u78 78),Z5296,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2382,(R Z6853 u95 95),Z2382,Z2382⟩,⟨(R u64 Z3174 64),Z7392,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3563,Z7593,(R u68 Z172 68)⟩,⟨(R u4 Z976 4),Z4700,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),(R Z5723 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2600,Z6998,Z2600,Z2600⟩⟩,⟨⟨(R Z384 u88 88),Z3787,(R Z7773 u95 95),(R Z384 u88 88)⟩,⟨Z1155,(R Z4887 u78 78),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6248 u88 88),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2762 53),Z7122,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z637,Z4068,Z637,Z637⟩,⟨Z1394,Z5110,Z1394,Z1394⟩,⟨(R u106 Z2269 106),Z6775,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2973 121),Z7287,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z738,Z4376,Z738,Z738⟩,⟨(R u65 Z1689 65),Z5382,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2414,Z6888,Z2414,Z2414⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z7428 u88 88),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3376,Z7461,(R u65 Z28 65)⟩,⟨(R u96 Z803 96),Z4508,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u106 Z1752 106),(R Z5537 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u64 Z2457 64),Z6913,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z236,Z3635,(R (R Z7657 u88 88) u95 95),Z236⟩,⟨(R u53 Z1038 53),(R Z4763 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,Z5808,Z1959,Z1959⟩,⟨Z2665,(R Z7044 u95 95),Z2665,Z2665⟩⟩,⟨⟨(R Z466 u42 42),Z3861,Z7833,(R Z466 u42 42)⟩,⟨(R u121 Z1268 121),Z4949,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2180 106),Z6689,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7164,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z661,Z4134,Z661,Z661⟩,⟨(R Z1471 u61 61),Z5176,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2323,Z6803,Z2323,Z2323⟩,⟨(R u121 Z3039 121),(R (R Z7334 u88 88) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3452,(R Z7501 u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨Z885,Z4610,Z885,Z885⟩,⟨(R u4 Z1825 4),Z5572,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2482,(R Z6937 u95 95),Z2482,Z2482⟩⟩,⟨⟨Z301,Z3690,(R Z7701 u95 95),Z301⟩,⟨Z1089,(R Z4794 u78 78),Z1089,Z1089⟩,⟨Z1984,Z5860,Z1984,Z1984⟩,⟨(R u53 Z2722 53),(R Z7070 u88 88),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3886,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1314,Z5021,Z1314,Z1314⟩,⟨Z2212,Z6733,Z2212,Z2212⟩,⟨(R u57 Z2922 57),Z7192,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z705,Z4198,Z705,Z705⟩,⟨Z1510,(R Z5259 u103 103),Z1510,Z1510⟩,⟨Z2356,Z6835,Z2356,Z2356⟩,⟨(R Z3099 u128 128),(R Z7364 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3527,(R Z7536 u95 95),(R u68 Z160 68)⟩,⟨Z940,Z4654,Z940,Z940⟩,⟨(R u68 Z1863 68),Z5685,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6978 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3756,Z7745,(R u4 Z345 4)⟩,⟨(R Z1126 u88 88),(R (R Z4856 u78 78) u103 103),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2067,(R Z6065 u95 95),Z2067,Z2067⟩,⟨(R u117 Z2745 117),Z7096,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4026 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1370 91),Z5066,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,(R Z6755 u95 95),Z2239,Z2239⟩,⟨(R u121 Z2941 121),Z7253,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z721,(R Z4270 u103 103),Z721,Z721⟩,⟨(R u63 Z1573 63),Z5305,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u106 Z2391 106),Z6865,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3205 u128 128),(R Z7399 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3581,(R Z7602 u95 95),(R u1 Z176 1)⟩,⟨(R u4 Z984 4),Z4722,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1926,(R Z5735 u103 103),Z1926,Z1926⟩,⟨Z2608,(R Z7005 u95 95),Z2608,Z2608⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R Z7782 u95 95),(R u1 Z398 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4896 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u121 Z2121 121),Z6276,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7126,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z641,Z4088,Z641,Z641⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5132,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2274,(R Z6781 u88 88),Z2274,Z2274⟩,⟨(R u121 Z2977 121),Z7296,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z746,Z4396,Z746,Z746⟩,⟨Z1706,Z5390,Z1706,Z1706⟩,⟨(R u63 Z2418 63),(R Z6892 u95 95),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3321,Z7439,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3335,Z7448,(R u1 Z15 1)⟩,⟨(R Z755 u95 95),Z4412,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1724,Z5405,Z1724,Z1724⟩,⟨Z2431,Z6898,Z2431,Z2431⟩⟩,⟨⟨(R u65 Z202 65),Z3587,(R Z7638 u88 88),(R u65 Z202 65)⟩,⟨(R u68 Z999 68),(R Z4742 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z5750 u103 103),Z1937,Z1937⟩,⟨Z2634,Z7018,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z424 65),Z3809,(R Z7789 u95 95),(R u65 Z424 65)⟩,⟨Z1183,Z4914,Z1183,Z1183⟩,⟨(R u106 Z2163 106),Z6336,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2787 117),Z7134,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z648 u78 78),Z4096,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u91 Z1429 91),(R Z5146 u103 103),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2284 106),Z6787,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7303,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,Z7471,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4528 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5554,Z1782,Z1782⟩,⟨Z2463,Z6921,Z2463,Z2463⟩⟩,⟨⟨Z251,Z3647,(R Z7667 u88 88),Z251⟩,⟨(R u117 Z1062 117),(R (R Z4773 u78 78) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z5821,Z1966,Z1966⟩,⟨(R u120 Z2693 120),(R Z7056 u88 88),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z514 u27 27),Z3875,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4976,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2185 106),Z6716,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z7176 u88 88),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z666,Z4162,Z666,Z666⟩,⟨(R Z1495 u95 95),Z5190,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2336,(R Z6819 u88 88),Z2336,Z2336⟩,⟨(R u64 Z3070 64),(R Z7344 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3467,(R Z7510 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z895,Z4615,Z895,Z895⟩,⟨(R u4 Z1834 4),Z5584,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2491,(R Z6950 u95 95),Z2491,Z2491⟩⟩,⟨⟨Z321,Z3725,Z7723,Z321⟩,⟨Z1098,(R Z4821 u78 78),Z1098,Z1098⟩,⟨Z1998,Z5970,Z1998,Z1998⟩,⟨(R u53 Z2732 53),Z7076,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3980 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1326,Z5033,Z1326,Z1326⟩,⟨Z2221,Z6738,Z2221,Z2221⟩,⟨(R u121 Z2930 121),(R Z7206 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z710,Z4222,Z710,Z710⟩,⟨(R u96 Z1527 96),Z5282,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2364,Z6843,Z2364,Z2364⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7374,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3538,Z7558,(R u68 Z165 68)⟩,⟨(R u91 Z952 91),Z4666,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1879 53),Z5699,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2560,Z6987,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z353 4),Z3776,Z7760,(R u4 Z353 4)⟩,⟨Z1135,(R Z4874 u78 78),Z1135,Z1135⟩,⟨(R u120 Z2073 120),Z6110,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u117 Z2751 117),(R Z7111 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z602,(R Z4040 u78 78),Z602,Z602⟩,⟨(R u91 Z1387 91),Z5079,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z6766,Z2248,Z2248⟩,⟨Z2946,(R Z7261 u95 95),Z2946,Z2946⟩⟩,⟨⟨Z728,Z4286,Z728,Z728⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5337,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2405,Z6875,Z2405,Z2405⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7413,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R Z7453 u95 95),(R u65 Z21 65)⟩,⟨Z759,Z4480,Z759,Z759⟩,⟨(R Z1738 u42 42),Z5415,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2450 u127 127),Z6904,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u65 Z212 65),Z3594,(R (R Z7643 u88 88) u95 95),(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),(R Z4749 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,Z5793,Z1948,Z1948⟩,⟨Z2646,Z7027,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z431 65),Z3837,Z7798,(R u65 Z431 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z4928,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2173 106),Z6520,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z7140 u95 95),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z654,Z4111,Z654,Z654⟩,⟨Z1435,Z5163,Z1435,Z1435⟩,⟨Z2295,Z6791,Z2295,Z2295⟩,⟨(R u57 Z3002 57),Z7316,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3422,Z7476,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z851 65),(R Z4546 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u103 103),Z5561,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u64 Z2470 64),Z6927,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z270,Z3677,(R Z7678 u88 88),Z270⟩,⟨(R u117 Z1069 117),(R Z4778 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z5830,Z1971,Z1971⟩,⟨(R u120 Z2699 120),Z7062,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u91 Z525 91),Z3879,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1296,Z4999,Z1296,Z1296⟩,⟨Z2189,(R Z6722 u95 95),Z2189,Z2189⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z7182,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨Z670,Z4178,Z670,Z670⟩,⟨(R Z1499 u95 95),Z5205,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2345,(R Z6825 u88 88),Z2345,Z2345⟩,⟨Z3086,(R Z7353 u95 95),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3491,(R Z7522 u95 95),(R u4 Z151 4)⟩,⟨Z911,Z4628,Z911,Z911⟩,⟨(R u68 Z1848 68),(R Z5661 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2501 u128 128),Z6964,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z332 u103 103),Z3732,Z7730,(R Z332 u103 103)⟩,⟨Z1107,(R Z4841 u78 78),Z1107,Z1107⟩,⟨Z2030,Z6009,Z2030,Z2030⟩,⟨(R u117 Z2738 117),Z7080,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3988 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1335,Z5039,Z1335,Z1335⟩,⟨Z2225,Z6743,Z2225,Z2225⟩,⟨(R u121 Z2934 121),(R Z7232 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z714,Z4244,Z714,Z714⟩,⟨(R u96 Z1537 96),Z5290,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2377,(R Z6850 u95 95),Z2377,Z2377⟩,⟨(R u64 Z3169 64),Z7388,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3547,(R Z7574 u88 88),(R u68 Z169 68)⟩,⟨Z966,Z4683,Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z5718 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2585,Z6995,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z371 68),Z3783,(R Z7769 u95 95),(R u68 Z371 68)⟩,⟨Z1146,(R Z4883 u78 78),Z1146,Z1146⟩,⟨(R u57 Z2095 57),Z6224,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2759 53),(R Z7116 u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,⟨(R u91 Z1391 91),Z5107,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2265 u42 42),(R Z6770 u95 95),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z2951 57),Z7280,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z733,Z4306,Z733,Z733⟩,⟨Z1659,Z5361,Z1659,Z1659⟩,⟨(R u63 Z2411 63),Z6884,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7420,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R Z7457 u95 95),(R u65 Z25 65)⟩,⟨(R u96 Z790 96),Z4502,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u106 Z1746 106),Z5530,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2454,Z6910,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z219 65),Z3613,(R (R Z7654 u88 88) u95 95),(R u65 Z219 65)⟩,⟨(R u53 Z1030 53),(R Z4756 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1952,Z5800,Z1952,Z1952⟩,⟨Z2658,(R Z7041 u88 88),Z2658,Z2658⟩⟩,⟨⟨Z452,Z3858,Z7823,Z452⟩,⟨(R u57 Z1253 57),Z4938,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2177 106),(R Z6588 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7158,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z658,Z4122,Z658,Z658⟩,⟨Z1447,Z5170,Z1447,Z1447⟩,⟨(R Z2320 u61 61),Z6800,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z3027 121),Z7328,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3428,Z7483,(R u68 (R u65 Z63 65) 68)⟩,⟨Z869,Z4594,Z869,Z869⟩,⟨(R Z1817 u103 103),Z5567,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u64 Z2474 64),Z6933,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3683,Z7694,(R Z279 u78 78)⟩,⟨Z1079,(R Z4785 u78 78),Z1079,Z1079⟩,⟨Z1975,Z5844,Z1975,Z1975⟩,⟨(R u120 Z2709 120),Z7066,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z541,Z3883,Z541,Z541⟩,⟨Z1305,(R Z5005 u103 103),Z1305,Z1305⟩,⟨Z2200,Z6727,Z2200,Z2200⟩,⟨(R u57 Z2918 57),Z7188,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z676,Z4184,Z676,Z676⟩,⟨Z1507,Z5233,Z1507,Z1507⟩,⟨Z2350,(R Z6830 u95 95),Z2350,Z2350⟩,⟨Z3093,Z7357,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3501,(R Z7533 u95 95),(R u4 Z157 4)⟩,⟨Z916,Z4644,Z916,Z916⟩,⟨(R u68 Z1857 68),Z5678,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2505 u128 128),(R (R Z6973 u88 88) u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3738,(R Z7736 u95 95),(R u4 Z339 4)⟩,⟨Z1122,(R Z4847 u78 78),Z1122,Z1122⟩,⟨(R Z2053 u56 56),Z6020,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2742 117),Z7087,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4018 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1339,Z5048,Z1339,Z1339⟩,⟨Z2236,Z6748,Z2236,Z2236⟩,⟨(R u121 Z2938 121),(R Z7248 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z718,Z4248,Z718,Z718⟩,⟨Z1567,Z5300,Z1567,Z1567⟩,⟨(R u106 Z2385 106),Z6859,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3178,Z7393,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3564,Z7594,(R u68 Z173 68)⟩,⟨(R u4 Z978 4),Z4702,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),(R Z5725 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2601,(R Z7001 u95 95),Z2601,Z2601⟩⟩,⟨⟨Z387,Z3789,(R Z7776 u95 95),Z387⟩,⟨Z1167,(R Z4891 u78 78),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6252,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2763 53),Z7123,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z638,(R Z4078 u103 103),Z638,Z638⟩,⟨(R (R Z1415 u27 27) u32 32),Z5112,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2270 106),Z6776,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2974 121),Z7290,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z740,(R Z4380 u103 103),Z740,Z740⟩,⟨(R u65 Z1692 65),Z5383,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2415 63),(R Z6889 u88 88),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z7430 u88 88),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,Z7464,(R u65 Z29 65)⟩,⟨(R u96 Z804 96),(R Z4518 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u106 Z1755 106),(R Z5539 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2459,Z6914,Z2459,Z2459⟩⟩,⟨⟨Z242,Z3637,(R (R Z7658 u88 88) u95 95),Z242⟩,⟨(R u117 Z1053 117),(R Z4765 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,Z5809,Z1961,Z1961⟩,⟨Z2666,Z7049,Z2666,Z2666⟩⟩,⟨⟨(R u106 Z476 106),Z3866,Z7834,(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),Z4950,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2181 106),Z6692,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u117 Z2845 117),Z7165,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z662,Z4136,Z662,Z662⟩,⟨(R Z1472 u61 61),Z5180,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2325,Z6804,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7338 u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3456,(R (R Z7503 u88 88) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨Z887,Z4611,Z887,Z887⟩,⟨(R u4 Z1827 4),Z5574,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2484,Z6939,Z2484,Z2484⟩⟩,⟨⟨Z302,Z3691,(R Z7702 u95 95),Z302⟩,⟨Z1090,(R Z4796 u78 78),Z1090,Z1090⟩,⟨Z1986,Z5866,Z1986,Z1986⟩,⟨(R u53 Z2724 53),Z7071,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3891,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨Z2216,Z6734,Z2216,Z2216⟩,⟨(R u57 Z2926 57),(R Z7193 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z706,Z4200,Z706,Z706⟩,⟨Z1517,(R Z5261 u103 103),Z1517,Z1517⟩,⟨Z2357,Z6836,Z2357,Z2357⟩,⟨(R Z3100 u128 128),(R Z7365 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3528,(R Z7537 u95 95),(R u68 Z161 68)⟩,⟨(R Z941 u27 27),Z4661,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1864 68),Z5690,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6979 u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3758,Z7749,(R u4 Z346 4)⟩,⟨(R Z1128 u88 88),(R (R Z4857 u78 78) u103 103),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u120 Z2068 120),Z6085,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2747 117),(R Z7098 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4028 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1375 91),Z5070,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2240,Z6760,Z2240,Z2240⟩,⟨(R u121 Z2942 121),Z7254,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z722,(R Z4272 u103 103),Z722,Z722⟩,⟨(R (R Z1574 u27 27) u32 32),Z5310,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2398 u78 78),Z6869,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3206 u128 128),Z7401,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3582,Z7620,(R u1 Z180 1)⟩,⟨(R u4 Z986 4),Z4723,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,(R Z5736 u103 103),Z1929,Z1929⟩,⟨Z2609,(R Z7006 u95 95),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z415 65),Z3803,(R Z7783 u95 95),(R u65 Z415 65)⟩,⟨(R Z1178 u88 88),(R Z4901 u78 78),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R u121 Z2123 121),Z6280,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7128 u95 95),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z644,Z4090,Z644,Z644⟩,⟨(R u91 Z1424 91),Z5135,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2275,Z6782,Z2275,Z2275⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7297,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z749,Z4398,Z749,Z749⟩,⟨Z1712,Z5394,Z1712,Z1712⟩,⟨Z2419,Z6893,Z2419,Z2419⟩,⟨Z3323,Z7440,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34978 ok34978)
