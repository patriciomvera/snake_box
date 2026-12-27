import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s41197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 7010483408616565243930) (lf 90117)) (node (lf 105563922038928) (lf 15435874309) (lf 105563922038928) (lf 105563922038928)) (node (lf 14161584323) (lf 16107995236) (lf 14161584323) (lf 14161584323)) (node (lf 104576584825607806998102042) (lf 8191183108030599725068) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1384601) (lf 3408183) (lf 7231979448788838760480) (lf 1384601)) (node (lf 8560118009301034123428) (lf 864790096044785708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 1022408384944848918) (lf 14564335817) (lf 14564335817)) (node (lf 843875) (lf 738668408241160206) (lf 843875) (lf 843875))) (node (node (lf 14026940557) (lf 3391845) (lf 972868784883204134) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 981890283963367476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 1022435873809694758) (lf 131405666967695) (lf 131405666967695)) (node (lf 109412288176133264657432618) (lf 693635710502256660) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877013) (lf 1026919680013271092) (lf 990896377800671292) (lf 14563877013)) (node (lf 93696104730989123407757334) (lf 963886881375436884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 1022435876628267088) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056439) (lf 720658407778156566) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 3178773) (lf 855768595756974106) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 11543085086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182403) (lf 1022418279878557708) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820749) (lf 5534689832924518449166) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624369291) (lf 3178821) (lf 8117504229121800667168) (lf 13624369291)) (node (lf 33538393350181) (lf 8043708252224643252268) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 1022408385213284378) (lf 14698504387) (lf 14698504387)) (node (lf 130307497435301) (lf 8191147080333092323342) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161207443) (lf 3457387) (lf 8560280133385698639910) (lf 14161207443)) (node (lf 106114751766673) (lf 1080990366486544436) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595533) (lf 1044959919931719728) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941613) (lf 8191093040436098662420) (lf 1941613) (lf 1941613))) (node (node (lf 120409073868939) (lf 954865384510095418) (lf 7969930293024530235454) (lf 120409073868939)) (node (lf 1531963) (lf 117661435084876) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 639588116927201292) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 7674593214670058078230) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1351813) (lf 3490079) (lf 8117504225823265783834) (lf 1351813)) (node (lf 56628540203047) (lf 131953878056990) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 1022408384407977998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 52232641437727) (lf 7305586271203111387150) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1171471) (lf 3359055) (lf 8117360116132747804708) (lf 1171471)) (node (lf 1062946280693907596) (lf 11677384750) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 87967574491168) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394310) (lf 999877188910546958) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14295670933) (lf 3473785) (lf 8560280138883256778800) (lf 14295670933)) (node (lf 12550824099) (lf 139651801792566) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 108858295500860) (lf 6107586627) (lf 6107586627)) (node (lf 16175194287) (lf 855765297222090772) (lf 16175194287) (lf 16175194287))) (node (node (lf 120956615032972) (lf 13690830853) (lf 8560289168072744091736) (lf 120956615032972)) (node (lf 173726931304500) (lf 126457662455886) (lf 173726931304500) (lf 173726931304500)) (node (lf 122609976631447) (lf 7010456379322219577356) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654554501334) (lf 855766396733718550) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 335897) (lf 3375405) (lf 7969786161343779700768) (lf 335897)) (node (lf 3288670245) (lf 14630469662) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 1022408384810631188) (lf 5436416071) (lf 5436416071)) (node (lf 778321) (lf 8117261024846317568014) (lf 778321) (lf 778321))) (node (node (lf 1140973581) (lf 3473751) (lf 8117423166527531106340) (lf 1140973581)) (node (lf 97318524510351) (lf 1144040760867078190) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 1022421580024102948) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789388457) (lf 8191345238716696985614) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1677910037) (lf 810742494416699399) (lf 8117450199120411656248) (lf 1677910037)) (node (lf 828761849185206420) (lf 1144027567532654650) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133264076821) (lf 972881979761164350) (lf 51133264076821) (lf 51133264076821)) (node (lf 8892402629997261095088) (lf 5903651740395191353366) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 52228882915343) (lf 131955757736022) (lf 52228882915343) (lf 52228882915343)) (node (lf 139650796044462) (lf 1144040763417215060) (lf 139650796044462) (lf 139650796044462)) (node (lf 729113) (lf 8191093036038052151308) (lf 729113) (lf 729113)) (node (lf 140203773386943) (lf 8117450180428713984022) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 8117288053041151606810) (lf 155659)) (node (lf 11208532131) (lf 139653412872294) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 139654084739174) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 121510733373595) (lf 972854491232043020) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1138699) (lf 3309881) (lf 8117423164328507850784) (lf 1138699)) (node (lf 3959808043) (lf 8412526040109193527340) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 124804636573718) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 6789149494732342476814) (lf 1892579) (lf 1892579))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 7305766428382346068006) (lf 7674638256168252850316)) (node (lf 11215841098488869093392) (lf 112162266251316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131406606491791) (lf 1044959919260631078) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941707) (lf 7305631310497920057364) (lf 1941707) (lf 1941707))) (node (node (lf 7969822190145161576596) (lf 12080685108) (lf 972885277557686332) (lf 7969822190145161576596)) (node (lf 3825655849) (lf 14631305306) (lf 3825655849) (lf 3825655849)) (node (lf 134704470204565) (lf 990910671921840216) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056419) (lf 7969714098252183502870) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597579) (lf 3293461) (lf 972862187813437466) (lf 1597579)) (node (lf 99517413531813) (lf 131953072652318) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 1022424876948422668) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 666610814203101198) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 8191327234213792120864) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 117659287601196) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 124804905009178) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003056068993060733092) (lf 7305739393590442262542) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1220629) (lf 3482023) (lf 8560118009296671146032) (lf 1220629)) (node (lf 132504104607889) (lf 17047126068) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178579089) (lf 1022424879901212728) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177957) (lf 8117315071340380995604) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832378011) (lf 12483354682) (lf 8560280146579838173246) (lf 14832378011)) (node (lf 94905178115550791936065562) (lf 1080989268585513036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215052822) (lf 8190993956846249820172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443416757) (lf 6789194535126662774806) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 188423) (lf 3277089) (lf 8560289133987883630618) (lf 188423)) (node (lf 127005338443943) (lf 17047224350) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393167559) (lf 124804099702798) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202699579599) (lf 8191029986742780477454) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 81604190059559036492267526) (lf 3490127) (lf 7010591500505180471332) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 1144016571610906670) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 1022425977802244128) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870067985174806694) (lf 8191210130727875624974) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 30238650327059) (lf 3416479) (lf 936849882932019256) (lf 30238650327059)) (node (lf 33538930286629) (lf 14630469686) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916739) (lf 118753900298300) (lf 14295916739) (lf 14295916739)) (node (lf 17114718415) (lf 999880487445430292) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636831121435) (lf 13825515598) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148511) (lf 8412679184486756958292) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076798002144061571270) (lf 6789122472035066576908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 972859988790181910) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1106053) (lf 3457327) (lf 828750296393383968) (lf 1106053)) (node (lf 7046832169) (lf 15301640222) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 124804502355988) (lf 5973286981) (lf 5973286981)) (node (lf 761945) (lf 6493974567954688507918) (lf 761945) (lf 761945))) (node (node (lf 2214731789) (lf 3391835) (lf 6789194543922755797030) (lf 2214731789)) (node (lf 131404458762415) (lf 927840484519755828) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 1022435873675477028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1049465172316979368) (lf 5903633724897170210836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214797333) (lf 11543830572) (lf 7969930289725995352120) (lf 2214797333)) (node (lf 1098977826827436180) (lf 1144031965579231290) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 1022425980218163268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958563) (lf 693636810013884438) (lf 958563) (lf 958563))) (node (node (lf 52231030431767) (lf 14362402902) (lf 52231030431767) (lf 52231030431767)) (node (lf 106115288670369) (lf 1144034166481567830) (lf 106115288670369) (lf 106115288670369)) (node (lf 977398781112287384) (lf 6789194529629104635916) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1148555359906676926) (lf 8560226081394077073430) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 6789149501329412243482) (lf 548899)) (node (lf 12013854883) (lf 1966215) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 1022395190134030348) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956933029675162) (lf 7969849200743446724620) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 9597722763) (lf 3473723) (lf 7969876233336327274528) (lf 9597722763)) (node (lf 11611234443) (lf 11543167020) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 972859989528608790) (lf 6107521035) (lf 6107521035)) (node (lf 59930430971973) (lf 7674593210272011567118) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1812127763) (lf 3506535) (lf 8560145025396877279270) (lf 1812127763)) (node (lf 106114751783085) (lf 8412670159695316156468) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125297806) (lf 1022421580829409328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958091) (lf 8560009907512451268628) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707979) (lf 126452763508790) (lf 990906273405468732) (lf 50031738707979)) (node (lf 106115288703145) (lf 1966272) (lf 106115288703145) (lf 106115288703145)) (node (lf 9002984002601856041108) (lf 1044959922616074328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859763) (lf 6789140491931134230550) (lf 1859763) (lf 1859763)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7674701303260138422298) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 105565196288030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 1022438071088152588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087631) (lf 5682272792713718054926) (lf 6376087631) (lf 6376087631))) (node (node (lf 9887797121270329483268) (lf 3227975) (lf 8560289137286418513952) (lf 9887797121270329483268)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1022425977399590938) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563847118798918) (lf 8191183109130111352846) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182981059645284720644) (lf 3473779) (lf 990888681219260464) (lf 10182981059645284720644)) (node (lf 8855301943827363070096) (lf 113262583201846) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1080978823360118928) (lf 990893079735795768) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 15906676909) (lf 8191147083631627206676) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805747853) (lf 116561118552148) (lf 8117540277710028996676) (lf 10805747853)) (node (lf 105015911211163) (lf 17047322700) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748119) (lf 5903633720499123699724) (lf 119311441748119) (lf 119311441748119)) (node (lf 974935) (lf 8560081966206000955414) (lf 974935) (lf 974935)))) (node (node (node (lf 1237127) (lf 3260709) (lf 8560027928508030550048) (lf 1237127)) (node (lf 1035920284480454790) (lf 139651801792542) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 1022435872199081998) (lf 127008023109831) (lf 127008023109831)) (node (lf 139652943757518) (lf 6493947546356924235790) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 113811198713999) (lf 3375445) (lf 8191183121224739258404) (lf 113811198713999)) (node (lf 91276186993368266130636814) (lf 112161863598126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 1022438072430329888) (lf 130306960629901) (lf 130306960629901)) (node (lf 7047274569) (lf 8191246159524894654478) (lf 7047274569) (lf 7047274569))) (node (node (lf 84023517546404981246148614) (lf 113258623778846) (lf 1044936275599523896) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 15435874358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 124809334456380) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 8560145015501272629268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52229017165847) (lf 14227767301) (lf 52229017165847) (lf 52229017165847)) (node (lf 140200686117051) (lf 8412697198885266473044) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076798002144061472918) (lf 7969714092754625363980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7047159865) (lf 7231979443291280621590) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1646727) (lf 3211569) (lf 8117396142730743578656) (lf 1646727)) (node (lf 12416524455) (lf 1966110) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1022431474555158548) (lf 7047159881) (lf 7047159881)) (node (lf 761889) (lf 7231844330904412749838) (lf 761889) (lf 761889))) (node (node (lf 5436088337) (lf 3539291) (lf 8560081975002093977638) (lf 5436088337)) (node (lf 105015105872015) (lf 12080037940) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 1022413883576811558) (lf 114912858300615) (lf 114912858300615)) (node (lf 893003) (lf 7010438369321756573716) (lf 893003) (lf 893003))) (node (node (lf 5972959257) (lf 11678031918) (lf 8191327247407931654200) (lf 5972959257)) (node (lf 31339772698647) (lf 1144039662160740410) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 1022439174357893188) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 7674539171474529533974) (lf 811059) (lf 811059))) (node (node (lf 86441664369572614550765582) (lf 14630838362) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115624206496) (lf 16107880534) (lf 106115624206496) (lf 106115624206496)) (node (lf 119311240331416) (lf 8117360102938608271372) (lf 119311240331416) (lf 119311240331416)) (node (lf 3227907) (lf 8191345243114743496726) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 792718200839471130) (lf 1335429)) (node (lf 29140078338083) (lf 2080775) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111478853827) (lf 1022405085738827788) (lf 117111478853827) (lf 117111478853827)) (node (lf 1810525) (lf 8191291194421656813580) (lf 1810525) (lf 1810525))) (node (node (lf 10403045515) (lf 3244349) (lf 7674737335355692335136) (lf 10403045515)) (node (lf 12550758563) (lf 1035933478955040812) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 1130525562327777302) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076771388835266596) (lf 792711603769704462) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013707411) (lf 3342697) (lf 8117504232420335550502) (lf 12013707411)) (node (lf 132504104607919) (lf 119858847760436) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465229) (lf 972874283179769904) (lf 5436465229) (lf 5436465229)) (node (lf 2056395) (lf 7231862348601457147924) (lf 2056395) (lf 2056395))) (node (node (lf 12550627467) (lf 442375) (lf 1044953867785797692) (lf 12550627467)) (node (lf 105565532881048) (lf 7896161338824648720460) (lf 105565532881048) (lf 105565532881048)) (node (lf 52232775721031) (lf 5903597691702104670220) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 6789149499130388987926) (lf 958565) (lf 958565)))) (node (node (node (lf 303109) (lf 3244315) (lf 8560145018799807512602) (lf 303109)) (node (lf 8412526040113757855876) (lf 12885344286) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 1022399588314824718) (lf 56630687948871) (lf 56630687948871)) (node (lf 6375989279) (lf 6789077437138304417806) (lf 6375989279) (lf 6375989279))) (node (node (lf 11611021453) (lf 3375437) (lf 6789194542823244169252) (lf 11611021453)) (node (lf 130303739076749) (lf 810743594062610478) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1022407286104293408) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805324288199) (lf 891790796243042318) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 117110136283283) (lf 3375481) (lf 8117450194722365145136) (lf 117110136283283)) (node (lf 3959873587) (lf 17047224374) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 104461859536956) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 7674674278363839266836) (lf 7449731119) (lf 7449731119))) (node (node (lf 87971266199692) (lf 1572999) (lf 8191327260602071187536) (lf 87971266199692)) (node (lf 1126002723126591642) (lf 1144031966921408590) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135804250415303) (lf 7674521151578461880332) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 7969822184643240591382) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 204805) (lf 3227943) (lf 8191102054232423186464) (lf 204805)) (node (lf 2751782949) (lf 1026938369496236062) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 1022399588717477908) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6376103969) (lf 7231817309306648477710) (lf 6376103969) (lf 6376103969))) (node (node (lf 7600842263877932630150) (lf 3490133) (lf 972867685371576356) (lf 7600842263877932630150)) (node (lf 91277957943850287122137102) (lf 117659421818926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 1022413883442593828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404901) (lf 8191291195521168441358) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 963853893275631750) (lf 1089566) (lf 8117423177522647384120) (lf 963853893275631750)) (node (lf 99517816152213) (lf 139650863153210) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 127558583386172) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 8117540251321749930004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 17044242358287) (lf 139652204896340) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019871287689390) (lf 125358553464916) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 5973401685) (lf 7010501415318493364236) (lf 5973401685) (lf 5973401685)) (node (lf 2089211) (lf 8191210135125922136086) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3391797) (lf 936836688792485920) (lf 1646725)) (node (lf 15637749925) (lf 864786797509853228) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 1044959918052671508) (lf 15638012103) (lf 15638012103)) (node (lf 663585) (lf 8191075022739054264334) (lf 663585) (lf 663585))) (node (node (lf 11879456911) (lf 3473761) (lf 8117396146029278461990) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 1144016572013559860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 1022421580158320678) (lf 131405666967751) (lf 131405666967751)) (node (lf 909355) (lf 8559964871516177481748) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 98964972421172) (lf 882809985133166652) (lf 12416393367)) (node (lf 65424633159703) (lf 17047175226) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 1022435875957178438) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056437) (lf 8559982887014198624278) (lf 2056437) (lf 2056437))) (node (node (lf 2214846481) (lf 15301910628) (lf 2214846481) (lf 2214846481)) (node (lf 5570601027) (lf 126458467762266) (lf 5570601027) (lf 5570601027)) (node (lf 104576584825608357357961290) (lf 7231952416195958210572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 6125039693076896153626) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 7231844337501482516506) (lf 90119)) (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 139654084722788) (lf 13624729795) (lf 13624729795)) (node (lf 122610379350227) (lf 855760899175579660) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1646745) (lf 3424567) (lf 7305766425083811184672) (lf 1646745)) (node (lf 1400875) (lf 7527082324569524437036) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 1022413882503069718) (lf 15638077641) (lf 15638077641)) (node (lf 811075) (lf 7010501416418004992014) (lf 811075) (lf 811075))) (node (node (lf 11879587985) (lf 3424613) (lf 990883183661121574) (lf 11879587985)) (node (lf 1450033) (lf 1026926280237154356) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 972868787232243750) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958125) (lf 6789122476433113088020) (lf 1958125) (lf 1958125))) (node (node (lf 12416458905) (lf 1026919680147488820) (lf 999903577189630012) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 14228652116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 1022438075651555408) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 3195157) (lf 882790193923850266) (lf 1597575)) (node (lf 99517413499043) (lf 139649519812638) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 76972458213388) (lf 117111747322053) (lf 117111747322053)) (node (lf 121510733455565) (lf 5682263785514463297550) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 8191291205416773091360) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 113261241024556) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 1022413882771505178) (lf 14698504331) (lf 14698504331)) (node (lf 9003074085041039229124) (lf 8560081961807954444302) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12013756563) (lf 3506539) (lf 828759092486406192) (lf 12013756563)) (node (lf 132504104607917) (lf 126455917625396) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 101161714024504) (lf 132505178595529) (lf 132505178595529)) (node (lf 7315693645) (lf 6789149498030877360148) (lf 7315693645) (lf 7315693645))) (node (node (lf 981886983751221386) (lf 12482723845) (lf 8117540274411494113342) (lf 981886983751221386)) (node (lf 34638710399003) (lf 8412697194487219961932) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 7674485122781442850828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 8117315072439892623382) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1613957) (lf 3522847) (lf 8117540254620284813338) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 12482723870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 1022413881966198798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 122610245099727) (lf 7674521152677973508110) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 25840603766799) (lf 3408207) (lf 8191147092427720228900) (lf 25840603766799)) (node (lf 1062944631225090188) (lf 8412553062806469427246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 124805307662368) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 7674701296663068655630) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230218758660702340) (lf 3539321) (lf 855785088431390776) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 1035944469373550646) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 124807857881148) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 936830091722719252) (lf 17114718439) (lf 17114718439))) (node (node (lf 120957017686156) (lf 13691297868) (lf 120957017686156) (lf 120957017686156)) (node (lf 173726931255340) (lf 16107814990) (lf 173726931255340) (lf 173726931255340)) (node (lf 135804653068487) (lf 7969687071156861091852) (lf 135804653068487) (lf 135804653068487)) (node (lf 974937) (lf 882787994900594710) (lf 974937) (lf 974937)))) (node (node (node (lf 598041) (lf 3457325) (lf 8117360113933724549152) (lf 598041)) (node (lf 3825541157) (lf 139652607197214) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1022413882368851988) (lf 5973286983) (lf 5973286983)) (node (lf 6376005665) (lf 8191048001141289992206) (lf 6376005665) (lf 6376005665))) (node (node (lf 2214731791) (lf 3490135) (lf 7969876235535350530084) (lf 2214731791)) (node (lf 105015240155303) (lf 16107552814) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 1022424878559035428) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110461640) (lf 8560280120191559106574) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2214797335) (lf 810742499986800684) (lf 7969885253729721565240) (lf 2214797335)) (node (lf 1098979476296319140) (lf 116560715481146) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972254741) (lf 1022435875420307518) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 6125012669280108625942) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52231030431771) (lf 14362001413) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115691389105) (lf 16107864148) (lf 106115691389105) (lf 106115691389105)) (node (lf 119311441764553) (lf 6789149493632830849036) (lf 119311441764553) (lf 119311441764553)) (node (lf 1148555360443678942) (lf 8117459187627968741398) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 8191075029336124031002) (lf 286731)) (node (lf 11476967587) (lf 1966085) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 17047535718) (lf 1613893) (lf 1613893)) (node (lf 122610245066907) (lf 990868890009960460) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1006739467) (lf 3359035) (lf 8191210140623480274976) (lf 1006739467)) (node (lf 11745468587) (lf 8486313016404165951532) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 1022424877619511318) (lf 5302231115) (lf 5302231115)) (node (lf 1859779) (lf 747675607495917582) (lf 1859779) (lf 1859779))) (node (node (lf 1204243) (lf 3408231) (lf 7674701309857208188966) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1144026467618357300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 1022418282294476848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941675) (lf 7674566191972782178324) (lf 1941675) (lf 1941675))) (node (node (lf 1269787) (lf 139650057412660) (lf 990899676335603772) (lf 1269787)) (node (lf 3825655833) (lf 15302393956) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 1022438076188426328) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056403) (lf 8117288050842128351254) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335443) (lf 3326229) (lf 990876586591354906) (lf 1335443)) (node (lf 125905692598437) (lf 11677319198) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 1022425976460066828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 121510666338508) (lf 7010429358823966933006) (lf 121510666338508) (lf 121510666338508))) (node (node (lf 9887797105876965343236) (lf 3342661) (lf 8560262115688654241824) (lf 9887797105876965343236)) (node (lf 90673421238059478307651620) (lf 119858310889516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1022421579353014298) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074083391570215076) (lf 7674674275065304383502) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10182836929063844724740) (lf 3359091) (lf 855780690384879664) (lf 10182836929063844724740)) (node (lf 7084346957107568115856) (lf 981886979388424246) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1080978823360118984) (lf 1022425979412856888) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175177933) (lf 6789194534027151147028) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094669) (lf 139650460065850) (lf 8117459212916736180292) (lf 10403094669)) (node (lf 94905178124557991190806554) (lf 125358016593996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038389123694614) (lf 6051198665889813790732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705476960436) (lf 792716001816215574) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 319495) (lf 3457315) (lf 6789140497428692369440) (lf 319495)) (node (lf 127005338427555) (lf 131955086163998) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 1022424877082640398) (lf 127008023060679) (lf 127008023060679)) (node (lf 122610177982670) (lf 8559964868217642598414) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 81605370651179753903570950) (lf 3539279) (lf 7674674287159932289060) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 981890283560714286) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1022431475360464928) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 7305793436785970806798) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 3383707) (lf 972878680487854136) (lf 47832447049751)) (node (lf 33538930286613) (lf 1035953265466703926) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 124809065988156) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 7231979442191768993812) (lf 17114718383) (lf 17114718383))) (node (node (lf 52229017165851) (lf 13825531982) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576082975) (lf 8486466160781729382484) (lf 34638576082975) (lf 34638576082975)) (node (lf 8191327264458147414166) (lf 7010483400919983849484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 860249) (lf 990874387568099350) (lf 860249) (lf 860249)))) (node (node (node (lf 1187975) (lf 3506479) (lf 7010591498306157215776) (lf 1187975)) (node (lf 7046897705) (lf 139653278367774) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 1022421578950361108) (lf 7047028805) (lf 7047028805)) (node (lf 6241853473) (lf 6789122473134578204686) (lf 6241853473) (lf 6241853473))) (node (node (lf 3288473613) (lf 3440987) (lf 792724797909237798) (lf 3288473613)) (node (lf 131403519221903) (lf 954862082686631988) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 1022438072698765348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110232232) (lf 6124994653782087483412) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3825410069) (lf 139649520541740) (lf 8117504242315940200504) (lf 3825410069)) (node (lf 1098979476296204436) (lf 1080983769819332666) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726246480931749908) (lf 1022431477776384068) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 7010456384819777716246) (lf 974947) (lf 974947))) (node (node (lf 52231030431759) (lf 139652339130454) (lf 52231030431759) (lf 52231030431759)) (node (lf 869299194036617376) (lf 8486529212276024311894) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 119311374647448) (lf 792710504258076684) (lf 119311374647448) (lf 119311374647448)) (node (lf 9408965512754617893054) (lf 8117540252421261557782) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 747682204565684250) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 17047617671) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1022398488668962828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956933029609626) (lf 7969876222341210996748) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 10403029131) (lf 3506491) (lf 8117450185926272122912) (lf 10403029131)) (node (lf 11745452195) (lf 7600896322462261133356) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1022435872735952918) (lf 13893214411) (lf 13893214411)) (node (lf 57731139018789) (lf 7969741115451901263886) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5570256915) (lf 3539303) (lf 8117450189224807006246) (lf 5570256915)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125265038) (lf 1022424879364341808) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958059) (lf 6493992585651732906004) (lf 1958059) (lf 1958059))) (node (node (lf 10404368998033136959498) (lf 126452897726518) (lf 1044949469739221052) (lf 10404368998033136959498)) (node (lf 106115288703129) (lf 17047617728) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002017000365523092) (lf 1022439175968505948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1728691) (lf 738672806287671318) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1089541) (lf 3277079) (lf 7969849208440028119066) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1035926877187244062) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167501956) (lf 1022439170599796748) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6376087583) (lf 5903633721598635327502) (lf 6376087583) (lf 6376087583))) (node (node (lf 11610988683) (lf 3260743) (lf 747687702123823140) (lf 11610988683)) (node (lf 95119232770189) (lf 1144040760732860460) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1022431474957811738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798886) (lf 8560117990604973473806) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10268876947) (lf 3506547) (lf 999895880608219184) (lf 10268876947)) (node (lf 1466419) (lf 116561118134326) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 1022438074040942648) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 15906480301) (lf 828743699323617300) (lf 15906480301) (lf 15906480301))) (node (node (lf 14832378005) (lf 1572869) (lf 8191345268403510935620) (lf 14832378005)) (node (lf 1126004372998078634) (lf 116562057658446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610110881991) (lf 6051207673089068548108) (lf 122610110881991) (lf 122610110881991)) (node (lf 974903) (lf 828744798835245078) (lf 974903) (lf 974903)))) (node (node (node (lf 1368199) (lf 3309861) (lf 6789149504627947126816) (lf 1368199)) (node (lf 1035923583082487942) (lf 14227767326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 1022438071222370318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376104025) (lf 6789095451536813932558) (lf 6376104025) (lf 6376104025))) (node (node (lf 113811198697611) (lf 3391829) (lf 8560118002699601379364) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 8486430111093989425198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 1022439171941974048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047258185) (lf 8560181040999756775438) (lf 7047258185) (lf 7047258185))) (node (node (lf 118207768879251) (lf 116557158711326) (lf 7305766438277950718008) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 1966134) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 122052435230780) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 7969930269934786052116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 34636831121423) (lf 14228168788) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200686117039) (lf 8486484175180238897236) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076798001593970114710) (lf 8117288045344570212364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872483031964266987576) (lf 7674701301061115166742) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1187973) (lf 3244337) (lf 8191183119025716002848) (lf 1187973)) (node (lf 15637749927) (lf 17047617566) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1022435872601735188) (lf 13490512069) (lf 13490512069)) (node (lf 729169) (lf 7674566188674247294990) (lf 729169) (lf 729169))) (node (node (lf 5436219409) (lf 3318163) (lf 828753594928267302) (lf 5436219409)) (node (lf 131403384938639) (lf 8043618184630142189620) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609573945547) (lf 1022418281623388198) (lf 122609573945547) (lf 122609573945547)) (node (lf 892971) (lf 7674521155976508391444) (lf 892971) (lf 892971))) (node (node (lf 5973155865) (lf 11678048302) (lf 8560262128882793775160) (lf 5973155865)) (node (lf 65424767508519) (lf 126456320278586) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307530389) (lf 1044959921273897028) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 7969687076654419230742) (lf 679987) (lf 679987))) (node (node (lf 86441664369572064459407374) (lf 1035953267547095140) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 869299194036617376) (lf 17047404630) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1794139) (lf 8191147079233580695564) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8560280124589605617686) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 828746997858500634) (lf 1597573)) (node (lf 55528894341157) (lf 2080903) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1022407284762116108) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241869909) (lf 8117540246923703418892) (lf 6241869909) (lf 6241869909))) (node (node (lf 11476787339) (lf 3309885) (lf 7969885240535582031904) (lf 11476787339)) (node (lf 12550758539) (lf 12886310956) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1044959918186889238) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132933) (lf 7674638246268285353998) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161191059) (lf 3359083) (lf 8117540261217354580006) (lf 14161191059)) (node (lf 132503030849681) (lf 1080989266974900276) (lf 132503030849681) (lf 132503030849681)) (node (lf 5436465225) (lf 1022435874480783408) (lf 5436465225) (lf 5436465225)) (node (lf 2056363) (lf 7674584206371291693076) (lf 2056363) (lf 2056363))) (node (node (lf 14698111115) (lf 1105974) (lf 7969876249829001691198) (lf 14698111115)) (node (lf 101716906541208) (lf 8412670172889455689804) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775720983) (lf 6051171644292049518604) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 747680005542428694) (lf 958549) (lf 958549)))) (node (node (node (lf 565253) (lf 3408159) (lf 7969876230037792391194) (lf 565253)) (node (lf 1368103) (lf 125351036895262) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1022401787338113038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 52232909938767) (lf 675618013457858574) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13758505101) (lf 3440973) (lf 792723698397610020) (lf 13758505101)) (node (lf 792728653582860428) (lf 864790096179003438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 1022408385615937568) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805324288167) (lf 936826793187835918) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12147957909) (lf 3408249) (lf 7969930285327948841008) (lf 12147957909)) (node (lf 12550840499) (lf 1035940071326974006) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 138001460478012) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 7969822183543728963604) (lf 16175194343) (lf 16175194343))) (node (node (lf 990879889287708812) (lf 17047224453) (lf 8191345275000580702288) (lf 990879889287708812)) (node (lf 9224227823600260169882) (lf 119860592590926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441649815) (lf 8117243009348296425484) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 8117396137233185439766) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204817) (lf 3260711) (lf 8560036935707285307424) (lf 204817)) (node (lf 3288670247) (lf 1035945568885194782) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1022401787740766228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376071249) (lf 7305604285601620901902) (lf 6376071249) (lf 6376071249))) (node (node (lf 927837190414786694) (lf 3359063) (lf 990882084149493796) (lf 927837190414786694)) (node (lf 91277957943849737030778894) (lf 119858445107246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1022418281489170468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 8560226076996030562318) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117657945956486) (lf 245767) (lf 8560145035292481929272) (lf 117657945956486)) (node (lf 101716973625493) (lf 1080976073237823546) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 1022424880303865918) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 8191327227616722354196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 34636696870935) (lf 981902375571374166) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650863194298) (lf 1144039663905570900) (lf 139650863194298) (lf 139650863194298)) (node (lf 729175) (lf 7231862344203410636812) (lf 729175) (lf 729175)) (node (lf 2056411) (lf 8560145016600784257046) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253521) (lf 3424565) (lf 972865486348320800) (lf 1253521)) (node (lf 12416589993) (lf 95669054717996) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 1022401787874983958) (lf 14027399365) (lf 14027399365)) (node (lf 12986931216839938277408) (lf 8560009904213916385294) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 14026940559) (lf 3490145) (lf 8560118003799113007142) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 918839889180065844) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1022424878693253158) (lf 114912858267791) (lf 114912858267791)) (node (lf 811083) (lf 5903651739295679725588) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 927840488345157684) (lf 891817184522125372) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 13691781196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007239381) (lf 1022438074980466758) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007267) (lf 6125039690877872898070) (lf 2007267) (lf 2007267))) (node (node (lf 1297054836638023696) (lf 139653278638180) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5570617411) (lf 16107913306) (lf 5570617411) (lf 5570617411)) (node (lf 104576584825608357357961242) (lf 7674674273965792755724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 6493974574551758274586) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 7674566195271317061658) (lf 155655)) (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 17047519332) (lf 14161600707) (lf 14161600707)) (node (lf 122610379350219) (lf 882782497342455820) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1646761) (lf 3473719) (lf 7674701306558673305632) (lf 1646761)) (node (lf 3154485291) (lf 7822230229749414133804) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1022418280549646358) (lf 15638143177) (lf 15638143177)) (node (lf 811043) (lf 7969732108252646506510) (lf 811043) (lf 811043))) (node (node (lf 14027071633) (lf 3457381) (lf 999890383050080294) (lf 14027071633)) (node (lf 26941189365801) (lf 12886376500) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609439694991) (lf 1022438072832983078) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941731) (lf 720657308266528788) (lf 1941731) (lf 1941731))) (node (node (lf 14563942553) (lf 1035926879268028468) (lf 1044939574134423612) (lf 14563942553)) (node (lf 1515577) (lf 14362869846) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 1022439175163199568) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023635) (lf 7231844335302459260950) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 3227925) (lf 891797393312808986) (lf 1204363)) (node (lf 125905692565667) (lf 810743593928343582) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 124803965485068) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853205) (lf 5903624714399380570126) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155085) (lf 3227973) (lf 8560226086891635212320) (lf 1155085)) (node (lf 33538393350157) (lf 7896161321232462676012) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 1022418280818081818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9003074085041039229092) (lf 828740400788733966) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14161240211) (lf 3539307) (lf 8117396151526836600880) (lf 14161240211)) (node (lf 132503030833297) (lf 1144040761269731380) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595473) (lf 124806918275128) (lf 132505178595473) (lf 132505178595473)) (node (lf 7315693613) (lf 747678906030800916) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805797013) (lf 12483338298) (lf 8191327250706466537534) (lf 10805797013)) (node (lf 94905178124558541550665770) (lf 8486484170782192386124) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151126) (lf 7969633027961332547596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547861) (lf 8191102048734865047574) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 3178785) (lf 8191327230915257237530) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 139650459451422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113812943986883) (lf 1022418280012775438) (lf 113812943986883) (lf 113812943986883)) (node (lf 140202699612375) (lf 7969669057857863204878) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 25840603750411) (lf 3440975) (lf 8560081973902582349860) (lf 25840603750411)) (node (lf 1062946280693858444) (lf 1080966176827719726) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 1022421579755667488) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 7969849201842958352398) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1237015) (lf 3187075) (lf 882806686598266936) (lf 1237015)) (node (lf 837768498751226002) (lf 14227767350) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430150867) (lf 114355853721660) (lf 14430150867) (lf 14430150867)) (node (lf 16040911055) (lf 972858889278554132) (lf 16040911055) (lf 16040911055))) (node (node (lf 18144022454295) (lf 13690830855) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564735) (lf 17047339086) (lf 1564735) (lf 1564735)) (node (lf 122609976533143) (lf 8117261023746805940236) (lf 122609976533143) (lf 122609976533143)) (node (lf 958569) (lf 891795194289553430) (lf 958569) (lf 958569)))) (node (node (node (lf 598057) (lf 3408175) (lf 8191147090228696973344) (lf 598057)) (node (lf 7046766629) (lf 1035953265466703902) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 1022418280415428628) (lf 7047028807) (lf 7047028807)) (node (lf 778273) (lf 6051252710184853962766) (lf 778273) (lf 778273))) (node (node (lf 3288473615) (lf 3539287) (lf 8117540260117842952228) (lf 3288473615)) (node (lf 97318524477583) (lf 139654084280366) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 1022425978070679588) (lf 52232238784527) (lf 52232238784527)) (node (lf 1080992019110461608) (lf 8560289127390813863950) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3825410071) (lf 963864887317676076) (lf 8117459206319666413624) (lf 3825410071)) (node (lf 1098979476296319124) (lf 1080981570796044346) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995510293) (lf 1022439173955239998) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367650955440) (lf 6493947550754970746902) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 34636696838159) (lf 14362386518) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691389089) (lf 17047388244) (lf 106115691389089) (lf 106115691389089)) (node (lf 119311441764505) (lf 8117315066942334484492) (lf 119311441764505) (lf 119311441764505)) (node (lf 1148555360443678910) (lf 7969930271034297679894) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 8560009910810986151962) (lf 548875)) (node (lf 12013838499) (lf 1966213) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 2081008) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245001371) (lf 999876089398919180) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1812045835) (lf 3391803) (lf 7305793446681575456800) (lf 1812045835)) (node (lf 11611234467) (lf 98967589650476) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 1859747) (lf 7010510423617259749390) (lf 1859747) (lf 1859747))) (node (node (lf 1543675923) (lf 3424615) (lf 7969849215037097885734) (lf 1543675923)) (node (lf 1369121227842846736) (lf 8486430114392524308532) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8191291231262545068174) (lf 96763667513392) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958115) (lf 7969714097152671875092) (lf 1958115) (lf 1958115))) (node (node (lf 32437673615371) (lf 116557158711350) (lf 1044942872669356092) (lf 32437673615371)) (node (lf 3825639449) (lf 15436611686) (lf 3825639449) (lf 3825639449)) (node (lf 8117540287063797563540) (lf 999917871176597592) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056371) (lf 8191075027137100775446) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597587) (lf 3162391) (lf 999883785980313626) (lf 1597587)) (node (lf 125906229469349) (lf 139649654046750) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 1022431474018287628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826911) (lf 8117234003248553295886) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 8191345248612301635616) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 125355869110316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 1130507970409906202) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892455) (lf 7969822180245194080270) (lf 1892455) (lf 1892455))) (node (node (lf 10182981044251920580612) (lf 3391859) (lf 936845484885508144) (lf 10182981044251920580612)) (node (lf 8855234388183685070992) (lf 1026922976333217846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 941365585509941392) (lf 1022431476971077688) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16175177901) (lf 792714902304587796) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832328853) (lf 139650460082234) (lf 7969930296323065118788) (lf 14832328853)) (node (lf 105015911276715) (lf 1080990368097157196) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110882003) (lf 666609714691473420) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 8117360108436166410262) (lf 2023543) (lf 2023543)))) (node (node (node (lf 581639) (lf 3178789) (lf 7010501426313609642016) (lf 581639)) (node (lf 783718705347707014) (lf 13690830878) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393151171) (lf 1022425976594284558) (lf 118211393151171) (lf 118211393151171)) (node (lf 139652943790294) (lf 5903651735997144842254) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 81605370723237347941498886) (lf 3178833) (lf 7969822192339821985828) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 12886327342) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 972865487086747680) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047274597) (lf 7969876223440722624526) (lf 7047274597) (lf 7047274597))) (node (node (lf 84022336846697872777953286) (lf 98965106622469) (lf 990893079265771576) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 15301640246) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 138003205521468) (lf 14698602707) (lf 14698602707)) (node (lf 16040714415) (lf 7969849205141493235732) (lf 16040714415) (lf 16040714415))) (node (node (lf 18144022421519) (lf 963886877416013908) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 117661971955796) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076798002144061571222) (lf 7231844329804901122060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 860217) (lf 999881586957058070) (lf 860217) (lf 860217)))) (node (node (node (lf 1253511) (lf 3522863) (lf 7674674284960909033504) (lf 1253511)) (node (lf 11342766245) (lf 131956831207454) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1022424877485293588) (lf 5973352521) (lf 5973352521)) (node (lf 761937) (lf 720654009731645454) (lf 761937) (lf 761937))) (node (node (lf 5435957261) (lf 3473755) (lf 8117360117232259432486) (lf 5435957261)) (node (lf 105015105904807) (lf 981883680853508148) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929432590) (lf 1022439172210409508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080992018976014504) (lf 6789077440436839301140) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5972893717) (lf 139649520558124) (lf 8191291218610912624696) (lf 5972893717)) (node (lf 34638441930791) (lf 119859250413626) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400518164) (lf 1022435875822960708) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 7231817313704694988822) (lf 974931) (lf 974931))) (node (node (lf 86441664369572614550798358) (lf 131956026171482) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115624272048) (lf 125358687682646) (lf 106115624272048) (lf 106115624272048)) (node (lf 977398781112287384) (lf 7010555458514021908492) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162371) (lf 8191327228716233981974) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8117315074638915878938) (lf 1138821)) (node (lf 8338730055520019054755) (lf 2080773) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1022399588180606988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224362949183415074970) (lf 8191237151226128269324) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11476770955) (lf 3522875) (lf 8191237162221244547104) (lf 11476770955)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1022438071759241238) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280644) (lf 8117315068041846112270) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10134659219) (lf 3178857) (lf 7969885243834116915238) (lf 10134659219)) (node (lf 106114751783081) (lf 1144030865664933940) (lf 106114751783081) (lf 106114751783081)) (node (lf 8781650092016033906830) (lf 1022425978875985968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859787) (lf 738671706776043540) (lf 1859787) (lf 1859787))) (node (node (lf 12550627475) (lf 442373) (lf 990910671452045372) (lf 12550627475)) (node (lf 864792845361676440) (lf 2080960) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9003002018649834291348) (lf 1044959922884509788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056518695862450) (lf 7010501420816051503126) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 106501) (lf 3326231) (lf 8117423161029972967450) (lf 106501)) (node (lf 8412526037914533249156) (lf 12080021534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1044959917515800588) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 6124994650483552600078) (lf 6376054863) (lf 6376054863))) (node (node (lf 13758472331) (lf 3293511) (lf 7010510435711887654948) (lf 13758472331)) (node (lf 97318390243469) (lf 16107536428) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1022438072027676698) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563297027211302) (lf 855761998687207438) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12147925139) (lf 3539315) (lf 8117423173124600873008) (lf 12147925139)) (node (lf 3691421747) (lf 119859653066806) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 1044959920468590648) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7449927759) (lf 7010591491709087449108) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832377997) (lf 1572997) (lf 8117504250012521594950) (lf 14832377997)) (node (lf 1126004372998078618) (lf 1144030867409764430) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804653084887) (lf 7010438364923710062604) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 7010591492808599076886) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1630343) (lf 3162407) (lf 7010510433512864399392) (lf 1630343)) (node (lf 1035923583015338118) (lf 139652204494878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 1022439170734014478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376104017) (lf 693632411967373326) (lf 6376104017) (lf 6376104017))) (node (node (lf 783705509597364358) (lf 3424597) (lf 855774093315112996) (lf 783705509597364358)) (node (lf 91277957880799342247591950) (lf 1080977171944161326) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8117504253868195217548) (lf 1044959918857977888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047258153) (lf 7969930266636251168782) (lf 7047258153) (lf 7047258153))) (node (node (lf 83573018345606) (lf 126452897726494) (lf 7674701319752812838968) (lf 83573018345606)) (node (lf 101716973740197) (lf 2080822) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 124809468690492) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 8117504222524730900500) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52229017165839) (lf 14227767303) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551866543) (lf 119860995244116) (lf 140200551866543) (lf 140200551866543)) (node (lf 1777753) (lf 8191075021639542636556) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 7969849206241004863510) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253509) (lf 3309873) (lf 8560118000500578123808) (lf 1253509)) (node (lf 11879653541) (lf 2080798) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 1022438071625023508) (lf 14027399367) (lf 14027399367)) (node (lf 5973352481) (lf 7969714093854136991758) (lf 5973352481) (lf 5973352481))) (node (node (lf 9731956877) (lf 3375457) (lf 7010591501604692099110) (lf 9731956877)) (node (lf 131404458745999) (lf 1080966177230372916) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 91266109374502) (lf 114912858300559) (lf 114912858300559)) (node (lf 909411) (lf 7969669061156398088212) (lf 909411) (lf 909411))) (node (node (lf 10268893333) (lf 139649654759470) (lf 8560280143281303289912) (lf 10268893333)) (node (lf 30239992635415) (lf 16107651130) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785941) (lf 1022431477910601798) (lf 121510330785941) (lf 121510330785941)) (node (lf 111830139851395718072385586) (lf 8117261029244364079126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 1035953267681312868) (lf 1318945) (lf 1318945)) (node (lf 106115221553312) (lf 8486529214475047567450) (lf 106115221553312) (lf 106115221553312)) (node (lf 52233044189211) (lf 828739301277106188) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 8560289131788860375062) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 7969822186842263846938) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 783720896249823262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 1022408384273760268) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241869901) (lf 8191345237617185357836) (lf 6241869901) (lf 6241869901))) (node (node (lf 13624270987) (lf 3350935) (lf 8560181050895361425440) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 7822338316140471222316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 1022405086678351898) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644005) (lf 7969786151448175050766) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403111059) (lf 3391851) (lf 8191327237512327004198) (lf 10403111059)) (node (lf 106114751766697) (lf 125356405981236) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436448841) (lf 1022438073504071728) (lf 5436448841) (lf 5436448841)) (node (lf 1663147) (lf 7969732111551181389844) (lf 1663147) (lf 1663147))) (node (node (lf 14698373275) (lf 17046741046) (lf 8117450202418946539582) (lf 14698373275)) (node (lf 105565532782744) (lf 8486457149184428113996) (lf 105565532782744) (lf 105565532782744)) (node (lf 48934106488855) (lf 6493893502061884063756) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 7010510428015306260502) (lf 958517) (lf 958517)))) (node (node (node (lf 1155205) (lf 3440927) (lf 8117450182627737239578) (lf 1155205)) (node (lf 30239724216359) (lf 442398) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 1022405085873045518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 52232909938719) (lf 7010438366023221690382) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 13758734477) (lf 3457357) (lf 7010555471708161441828) (lf 13758734477)) (node (lf 1062946280693907620) (lf 98967723868206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 1022413883174158368) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608413863) (lf 972855590743670798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14295441557) (lf 3424633) (lf 8191291214212866113584) (lf 14295441557)) (node (lf 12148170915) (lf 13690830902) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 107758783856700) (lf 6107619411) (lf 6107619411)) (node (lf 17114734831) (lf 8117396136133673811988) (lf 17114734831) (lf 17114734831))) (node (node (lf 120957017735316) (lf 17047224455) (lf 8191345279398627213400) (lf 120957017735316)) (node (lf 33539064504365) (lf 1144034165944696910) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804250415255) (lf 8191029985643268849676) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 8191183113528157863958) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335889) (lf 3309863) (lf 6789194540624220913696) (lf 335889)) (node (lf 3825541159) (lf 14362001438) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1022405086275698708) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 7674539167076483022862) (lf 778329) (lf 778329))) (node (node (lf 927837190347636870) (lf 3408215) (lf 999889283538452516) (lf 927837190347636870)) (node (lf 97318524510375) (lf 125356003328046) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 90166597746724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404841) (lf 8117540248023215046670) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117657878806662) (lf 1105950) (lf 7674728341350577111096) (lf 117657878806662)) (node (lf 134702591025317) (lf 112162668904506) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995625029) (lf 1022425979815510078) (lf 51132995625029) (lf 51132995625029)) (node (lf 1085498367919587536) (lf 8560262109091584475156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 52228882915351) (lf 1026938371845161046) (lf 52228882915351) (lf 52228882915351)) (node (lf 1144019871287689390) (lf 1080990368634028116) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 729173) (lf 7674584201973245181964) (lf 729173) (lf 729173)) (node (lf 2056379) (lf 7674728322658879438870) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3473717) (lf 990879885126238240) (lf 1384593)) (node (lf 15637815465) (lf 810742494550982700) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 1022405086409916438) (lf 14564270277) (lf 14564270277)) (node (lf 1859683) (lf 6493992582353198022670) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 3514795) (lf 855775192826740774) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 927847088434823220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606508239) (lf 1022425978204897318) (lf 131406606508239) (lf 131406606508239)) (node (lf 811051) (lf 6125012668180596998164) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 954862086109429812) (lf 936853181466918972) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 131955221332046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237781) (lf 1022439174492110918) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007251) (lf 6493974572352735019030) (lf 2007251) (lf 2007251))) (node (node (lf 12953329817) (lf 139653278654564) (lf 12953329817) (lf 12953329817)) (node (lf 13356277955) (lf 17047437402) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825608357357895706) (lf 7969822179145682452492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 6789122479731647971354) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548871) (lf 3326217) (lf 7969714100451206758426) (lf 548871)) (node (lf 87650737709102135901454371) (lf 139653412855910) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161633475) (lf 16108011622) (lf 14161633475) (lf 14161633475)) (node (lf 122610379350171) (lf 936825693676208140) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 7379454317793767374980) (lf 3522871) (lf 7969849211738563002400) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 8043591158634331406380) (lf 3959791659) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 82470016352278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876195) (lf 8191093037137563779086) (lf 1876195) (lf 1876195))) (node (node (lf 14027202705) (lf 3506533) (lf 1044926379994873894) (lf 14027202705)) (node (lf 26941189365777) (lf 8412634130898297126964) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609439662223) (lf 1022439172344627238) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056429) (lf 7010483405318030360596) (lf 2056429) (lf 2056429))) (node (node (lf 14564139161) (lf 1035926879402246196) (lf 936856480001851452) (lf 14564139161)) (node (lf 3825655861) (lf 1035947773948379226) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 1044959922079203408) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 7674566193072293806102) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 3277077) (lf 936833390257602586) (lf 1335435)) (node (lf 125906229436579) (lf 1026916379263352862) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 1022421578413490188) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853197) (lf 6789068429939049660430) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217707533) (lf 3260741) (lf 8117540257918819696672) (lf 42334217707533)) (node (lf 59927477755949) (lf 116559775957036) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679437) (lf 84669039607834) (lf 1679437) (lf 1679437)) (node (lf 8707908163813707907236) (lf 7010591488410552565774) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 8191183127821809025072) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 16107601972) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178579145) (lf 1022421581366280248) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315497005) (lf 7010510426915794632724) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805797005) (lf 12482723847) (lf 8560262132181328658494) (lf 10805797005)) (node (lf 94905178124558541550600218) (lf 119860458373196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511405016791359471638) (lf 8117206980551277395980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 8560036930209727168534) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 122887) (lf 3211553) (lf 8191345245313766752282) (lf 122887)) (node (lf 88859811120682653817520134) (lf 1572894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497987) (lf 78071969841166) (lf 118210990497987) (lf 118210990497987)) (node (lf 140202699612367) (lf 8117243010447808053262) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 43433863667727) (lf 3457359) (lf 828752495416639524) (lf 43433863667727)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 130306960662733) (lf 1022424878290599968) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076843046387410583718) (lf 8117423154432903200782) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 30238650343447) (lf 3219847) (lf 891813885987225656) (lf 30238650343447)) (node (lf 1482805) (lf 14362001462) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 124808529051708) (lf 14698586323) (lf 14698586323)) (node (lf 16040911023) (lf 990873288056471572) (lf 16040911023) (lf 16040911023))) (node (node (lf 18144022454287) (lf 13691314252) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576148527) (lf 8043744303011894837332) (lf 34638576148527) (lf 34638576148527)) (node (lf 135804653068439) (lf 6493974566855176880140) (lf 135804653068439) (lf 135804653068439)) (node (lf 958521) (lf 936831191234347030) (lf 958521) (lf 958521)))) (node (node (node (lf 79791760605869320014184452) (lf 3440943) (lf 8560081971703559094304) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 131956696973342) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 81370504724500) (lf 5436416069) (lf 5436416069)) (node (lf 6241853521) (lf 6125039686479826386958) (lf 6241853521) (lf 6241853521))) (node (node (lf 5435957263) (lf 3359067) (lf 8560280132286187012132) (lf 5435957263)) (node (lf 105015240155279) (lf 17047076910) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 1022431475628900388) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855486620552901755048) (lf 5682272796012252938260) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972893719) (lf 11543814188) (lf 8191246182614638837816) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 117660227125306) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 1044959920871243838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 6789095455934860443670) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 52228882882575) (lf 14362001415) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115691323553) (lf 119861129461846) (lf 106115691323553) (lf 106115691323553)) (node (lf 119311374647496) (lf 8560036924712169029644) (lf 119311374647496) (lf 119311374647496)) (node (lf 1148555360443547838) (lf 8117504223624242528278) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 6789140494130157486106) (lf 286739)) (node (lf 11476983971) (lf 1966087) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 16845135932) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224371956933029675210) (lf 1044912086343712780) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1812062219) (lf 3440955) (lf 7674728328156437577760) (lf 1812062219)) (node (lf 12550774955) (lf 1144013272941756460) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 1022431474689376278) (lf 6107553867) (lf 6107553867)) (node (lf 1876069) (lf 7305658328797149446158) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3457383) (lf 8117423167627042734118) (lf 1812111379)) (node (lf 1369121227708629008) (lf 113261777895476) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8781587041621250719886) (lf 124806381404208) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056431) (lf 8191075026037589147668) (lf 2056431) (lf 2056431))) (node (node (lf 50031738740763) (lf 125353251864630) (lf 972891874627551292) (lf 50031738740763)) (node (lf 11511025036863824265240) (lf 139653413339238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002018649834406036) (lf 1022439175700070488) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859795) (lf 8560009908611962896406) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 3211543) (lf 7231979445490303877146) (lf 1597603)) (node (lf 125906229502117) (lf 837768490630152222) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 1022435872064864268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087639) (lf 8191020979543525720078) (lf 6376087639) (lf 6376087639))) (node (node (lf 9887797121270128132100) (lf 3211591) (lf 8560280130087163756576) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 1144039661221216300) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 1022424877887946778) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273252903) (lf 8117396132835138928654) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182981059645083369476) (lf 3424627) (lf 972874282441343024) (lf 10182981059645083369476)) (node (lf 8855301943827497287824) (lf 12482723894) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8855378520966094717072) (lf 1022435875017654328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 15906676941) (lf 8117360107336654782484) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832328845) (lf 116561118535764) (lf 8191291225207982391364) (lf 14832328845)) (node (lf 105015911276699) (lf 16107798604) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748167) (lf 5682272791614206427148) (lf 119311441748167) (lf 119311441748167)) (node (lf 974951) (lf 8191147084731138834454) (lf 974951) (lf 974951)))) (node (node (node (lf 1171591) (lf 3195173) (lf 8191093047033168429088) (lf 1171591)) (node (lf 8486285992611741450374) (lf 13825064990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1022431474152505358) (lf 127008023044291) (lf 127008023044291)) (node (lf 139652943790286) (lf 6125012664882062114830) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 81605370723245044522893318) (lf 3244369) (lf 8117396144929766834212) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 139650863054894) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1022435873407041568) (lf 130305886822541) (lf 130305886822541)) (node (lf 57731273498665) (lf 8560172033800502018062) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 84023517438318590189256710) (lf 98965106622494) (lf 999900278654730296) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 139653278367798) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 120952923586620) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 8117423157731438084116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636831121431) (lf 963886877550231636) (lf 34636831121431) (lf 34636831121431)) (node (lf 106115691405487) (lf 1144031967324061780) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076770979996205891734) (lf 7674566187574735667212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 729145) (lf 1044917583901851670) (lf 729145) (lf 729145)))) (node (node (node (lf 1384583) (lf 3178801) (lf 7969822190140798730272) (lf 1384583)) (node (lf 11879653543) (lf 15435874334) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 1022425976996937748) (lf 7047094345) (lf 7047094345)) (node (lf 6241787937) (lf 7010483402019495477262) (lf 6241787937) (lf 6241787937))) (node (node (lf 3288604689) (lf 3490139) (lf 8191147093527231856678) (lf 3288604689)) (node (lf 105015105904783) (lf 1035926877187260468) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 1044959919126413348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893027) (lf 675621311992741908) (lf 893027) (lf 893027))) (node (node (lf 3825475609) (lf 810743599498428462) (lf 8117540271112959230008) (lf 3825475609)) (node (lf 34638441930775) (lf 125356808634426) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237843) (lf 1022438074846249028) (lf 121510599237843) (lf 121510599237843)) (node (lf 811091) (lf 7305604289999667413014) (lf 811091) (lf 811091))) (node (node (lf 86441664369572614550798350) (lf 14630821978) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115624272032) (lf 126458199326806) (lf 106115624272032) (lf 106115624272032)) (node (lf 119311374549144) (lf 7969786150348663422988) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 8560262110191096102934) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 6789194537325686030362) (lf 1204357)) (node (lf 1351717) (lf 2080901) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1022401787203895308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224371956382669815962) (lf 8117459182130410602508) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 13624254603) (lf 3195197) (lf 8560172043696106668064) (lf 13624254603)) (node (lf 11745452171) (lf 1144016571476688940) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 1022439171270885398) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280612) (lf 6789194530728616263694) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403094675) (lf 3211625) (lf 7969930279830390702118) (lf 10403094675)) (node (lf 106114751783057) (lf 117659824472116) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 1022431476434206768) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 7010501419716539875348) (lf 1859755) (lf 1859755))) (node (node (lf 14698111123) (lf 1089590) (lf 999917870841004092) (lf 14698111123)) (node (lf 105565532881064) (lf 113263388508236) (lf 105565532881064) (lf 105565532881064)) (node (lf 1761367) (lf 1044959923018727518) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8191093041535610290198) (lf 2007157) (lf 2007157)))) (node (node (node (lf 172037) (lf 3162395) (lf 8191210137324945391642) (lf 172037)) (node (lf 8412526040113556504708) (lf 139650056749086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1022398488803180558) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 6493929531958414721038) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 3342663) (lf 8560036937906308562980) (lf 112711552835723)) (node (lf 130304007577741) (lf 17047060524) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 1044959918455324698) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407277777095) (lf 882783596854083598) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295408787) (lf 3252619) (lf 7969876242132420296752) (lf 14295408787)) (node (lf 3959857203) (lf 1572918) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 104460248924220) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 7231952420594004721684) (lf 7449927727) (lf 7449927727))) (node (node (lf 14832279693) (lf 1572871) (lf 8117540284307098763344) (lf 14832279693)) (node (lf 1126004372998013082) (lf 117661569302606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610110881943) (lf 7231799293808627335180) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 7674674279463350894614) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 204807) (lf 3211559) (lf 7969741125347505913888) (lf 204807)) (node (lf 1384489) (lf 981902372551442462) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1044959917650018318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778333) (lf 7010456380421731205134) (lf 778333) (lf 778333))) (node (node (lf 927820697673220230) (lf 3473749) (lf 936838887815741476) (lf 927820697673220230)) (node (lf 91277957943850287122169870) (lf 116559910174766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 1022408385884373028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282128667113555558440) (lf 8117504219226196017166) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 963853893275631750) (lf 245765) (lf 7969849224932702535736) (lf 963853893275631750)) (node (lf 101716973740181) (lf 12886425658) (lf 101716973740181) (lf 101716973740181)) (node (lf 8043744303020015894674) (lf 127550328954940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 8560226080294565445652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52231030448159) (lf 14228185172) (lf 52231030448159) (lf 52231030448159)) (node (lf 105565935583406) (lf 1080989269122383956) (lf 105565935583406) (lf 105565935583406)) (node (lf 5973401685) (lf 6789140486433576091660) (lf 5973401685) (lf 5973401685)) (node (lf 1007675) (lf 8117423158830949711894) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384581) (lf 3375413) (lf 855771894291857440) (lf 1384581)) (node (lf 12416524453) (lf 6641611587432091074604) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1022439171136667668) (lf 14564270279) (lf 14564270279)) (node (lf 729121) (lf 8117288046444081840142) (lf 729121) (lf 729121))) (node (node (lf 10805715087) (lf 3440993) (lf 7674674288259443916838) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 102266661453876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945543) (lf 124805710315558) (lf 122609573945543) (lf 122609573945543)) (node (lf 909387) (lf 8191029990041315360788) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 139649654775854) (lf 8560289150480558047288) (lf 10805780631)) (node (lf 34638307581975) (lf 139654084378682) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 972886377807675462) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 8191048005539336503318) (lf 2023669) (lf 2023669))) (node (node (lf 2214846489) (lf 131956697260132) (lf 2214846489) (lf 2214846489)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (node (lf 51133398278171) (lf 7010591487311040937996) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 6051252716781923729434) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 8191183115727181119514) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1035922479140667422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 1022413881831981068) (lf 125907840311491) (lf 125907840311491)) (node (lf 51133398294605) (lf 8560280119092047478796) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 11476885643) (lf 3547567) (lf 7969930276531855818784) (lf 11476885643)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1022407285701640218) (lf 13893197963) (lf 13893197963)) (node (lf 128108474179749) (lf 8117360104038119899150) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013723795) (lf 3441003) (lf 8560262118987189125158) (lf 12013723795)) (node (lf 132503030833321) (lf 1144039661758087220) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396576851988690042896) (lf 1022439173015715888) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224444023323630321834) (lf 8117306064141126238228) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120409073868947) (lf 17046757430) (lf 8560181067388035842110) (lf 120409073868947)) (node (lf 864792845361676440) (lf 116561923440716) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 47834326425623) (lf 6789041407241773760524) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564565) (lf 7305658333195195957270) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1220741) (lf 3473695) (lf 7969930273233320935450) (lf 1220741)) (node (lf 30239724199971) (lf 17046093854) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821732469624815622) (lf 1022407284896333838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 52232909873183) (lf 7231799294908138962958) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 7969786163542802956324) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 105564793651246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 1022418281220735008) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407143297191) (lf 990869989521588238) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136316053) (lf 3449251) (lf 8117540266714912718896) (lf 117110136316053)) (node (lf 12148170899) (lf 13825065014) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 124807723647036) (lf 5839151123) (lf 5839151123)) (node (lf 16175194319) (lf 8560117993903508357140) (lf 16175194319) (lf 16175194319))) (node (node (lf 120957017735308) (lf 963882479503720524) (lf 8560280160873489334360) (lf 120957017735308)) (node (lf 1423171021246464044) (lf 125358150811726) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122609976631495) (lf 5903651734897633214476) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 8560117995003019984918) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598033) (lf 3326247) (lf 7674638256163890004000) (lf 598033)) (node (lf 7046766631) (lf 139652338728990) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1022407285298987028) (lf 4899528773) (lf 4899528773)) (node (lf 6376071201) (lf 7969687072256372719630) (lf 6376071201) (lf 6376071201))) (node (node (lf 1187857) (lf 3424599) (lf 7969849213937586257956) (lf 1187857)) (node (lf 105015240155307) (lf 126455514972206) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695823) (lf 124805576097828) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 8191327224318187470862) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1253401) (lf 810742499852582956) (lf 7969876246530466807864) (lf 1253401)) (node (lf 134702591025301) (lf 113262180548666) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 1022431477373730878) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587504) (lf 8560280123490093989908) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 34636696870927) (lf 1035945571099918422) (lf 34636696870927) (lf 34636696870927)) (node (lf 139650863194286) (lf 126458065109076) (lf 139650863194286) (lf 139650863194286)) (node (lf 729161) (lf 7969732107153134878732) (lf 729161) (lf 729161)) (node (lf 140204310257855) (lf 7969876227838769135638) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646737) (lf 3359031) (lf 999887084515196960) (lf 1646737)) (node (lf 15637881001) (lf 6862999537914772619308) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1022407285433204758) (lf 15638012101) (lf 15638012101)) (node (lf 827491) (lf 6789140487533087719438) (lf 827491) (lf 827491))) (node (node (lf 11879456909) (lf 3375461) (lf 936839987327369254) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 954868686199095348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945487) (lf 1022431475763118118) (lf 122609573945487) (lf 122609573945487)) (node (lf 614443) (lf 6789095454835348815892) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 963869285364187188) (lf 972881979022753852) (lf 12416393365)) (node (lf 93696104703966975552176150) (lf 13825998926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 1044959921408114758) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007219) (lf 6789122477532624715798) (lf 2007219) (lf 2007219))) (node (node (lf 12953329809) (lf 131956831477862) (lf 12953329809) (lf 12953329809)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 104576584816600607743361050) (lf 8117396131735627300876) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 720660606801412122) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p41197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a446353198d2645e298bc03f007a005c00a81c30372181c0d145af8b5e1e5298ac3450f294c4e3eb8289078e0e92988c351120b2414494887ca61f1c4c3b1530da10a19cc843530b90d222428f5d1eb0ee9495e39b87b70482495c16c530984b2342297cd2f900cd4c1e17082e707754c1603392f901614c0e39e87e4a6031cec36152ff8e820c643af490d921a24fc46252fd925224121eec7d90fba0b9c1ee4801926e200403348cf919e019a4fec06713fa087297dc179010d0b8e171824e905b251441652e3921e23b2904c18325c524b64a4892d0ee9208e4a388229017202c904830ea5f34b9c3ff52f7821a053a97ac62f0c622ee2979d2f30c3618745cf52f3974e18845ea52f182f6055291cd23910154bbe22b8514a5db0cdc19c8af0910724fc441492f927e24bc3ba4879929221e240ac94510294bae4878890a5d30f1c5aa524d8f6a168c92686b0a5cf251c40552e5830a4b8e0818086a5c3041404352df83ea0fd296ec0b905814b6e024882f029d27f642787fe919f200449b88ce93f727ec4fe8086a5b303ec04352d7830e021a96ac31907e54b4e1948327010d4b4618992cf8e820bf22cac3a7107e18022c6c58d0efa1652966c7db0e9212743f587850c1d4b2e95686150e3e15542a9829125930a3401852c7820a08040418532a4df0d0c1a0926091bf1f643a5926e912b1f5419c818f23c217ec41fc895113e23c20f8c83f09da19cc33c85a903e2237c49f883c907f2314463893f1252237c41f85a90cee07c2962c7d90f761d0c3f252ab8f724aaa961c10304014b0649f88dea52f4a5c3f248c991fa232295fc107010d4af644f8894a5770c4417c52b986220bf295bc885121f24a448752b58a7a18bc2fc52b38fae063c31985fca563497438f48c192962302927c681249d4abe07c80d6a55b1c543c78614a557052c1c152a988721ac2953c41d00614a9613d839ea547148428752a18926134a94fc47f010d472624b85470c4618528e3c7dd238e0ee48e483410686499241bc945106d212642488039006019a8e3c7dd0e3a0a6414d91c6a53b09e4375491d923a2524461488991e6222294dc53d0b494a66395875ca52f1e1c1d952958e821d8a490c9210e014a4e39e87e2a5231cb4947c49d24f14a363a082f8a4c71f743c983410686498c30b528b8fba0a541e783b6a5130a5438f52878efe1e4c2c752858fba0a541ea874b07661e1c3f552818e664a02941c28f250302f416048e79296239a93fc7dd053606841dc48fb8e7a1fa23fbc7f711f549f608e815c8bd7175c2d245e78bce020c2f5527b8a92152c01845d182960f341208f9c8b9717443c285caa4f31cfc38f5277893e126c01846b58d021ad293ac6890e8a11443df86c8a4e7124c92d52718f7a1f8a937c3d50fc949b6139826d0d49246e344868d049d1fee3fd891b0e0149ae38082d3123a252443248ef8fee23ba934c0bd0585499e4a488e8a4cb128c931c4a10061498624c84950061497e0508407024a00c292ec68b0d1a00c245ec9291179496e3999216a4b314ec30f85f890db1a1c39892168ff31fe443652578d6649564339253927e2432928c28905a50e661cc8700a49f10e435a524d921e24a4470524b8e0223b44948920a4930a2419c83aaa48f17e425988e7129622e2922c47d0be121a6494886882af037406d802500f6055a921c24d0e8e0942920c1150285200e4938802a47f0ff422a436b808209b4104823486c30d843bf836aa47b014c13782e3049948ee4119239928e211a91bc54d0c2148d607481faa467046c08c8794a4630cec1d9522f8f0e1e4c2e4522d8b5a16d43ca522b807e05fc04352078d7a11e490346bf8d121afc38f5229841208ca913c2790dd1489602a84030926114a911c4f30a59488690b871f0fb6068a90ec26f04da0af284bd21d212e119c852508da11a427422f9096a11b1194235908ca43f140c2018452a43b11bc235908ea433486490d845908ae13dc1fe84d2a43711cc23a84d2a433140c8e152178fba0a3c38f5215830e121490852138e8a124c38f520780a6481a908c05304e2021a907c3d70e960f6a906c60d0e3d482e145873323f7125c38f400184c2002c00082a1043a47ec1845209928e21c2903c251005e115a2e1c5c30b7e1e52902c47509ee14ca901c05508f2021a900c6890fb21eec3ca51ff834a0da28fec1b106d147ee438884f928e213a8fcc26d00a6082412851f785c647d6029826f04a522b64a288aca3e70eac0f9888d911a252441d51f18e960f4c3f241ef8796031c0f751ef851e0b0c0d783b8a3db120c04351eb925e24fc44751cf917e1c043fb8922911715343ed91cf0c2e128422a45319296222a295c52b00fe14c28f4c519091612ca8e2d1c50c2d479e8bc8e03095645f28e9c7dd23a5475633f87a10e4a47528f2c33b06d11a8e34386a2a3c71f6c24b8614a3c3063c1d551df883e00c2114c1fd0452021a8eec7db0a9a190c24e860ea3b71f6c2a68643093a185a8ecc68708521aaa8ebc9491119475610d8698a3a70a3c1db51d1831e0a242fd87730755473e24e854d0c2d0e664a4891c872f0e640408396a39b0ce41d451cb8faa063c1d351c98c2a1e4c1dc51c78c2a47162a985550061470e201845a8dcb18d4245843909d10cc603d808106611b8e37180850dc9) (q (ReplayFast.packedGroup 6 0x21d418653938d9a4bde39192f6a2ef1f3c3e59176a38347048b853918c3e4ca4490538fa4ce24829c6c5470c4610a42c5538b8fde205a9c4c151270f20b43f953858f4a1a8a9c1c099255d4e0604c80d6862f0c5c18a8086a6ff1874246892aa6fb188c9bdc5470c1d17e630e85f8a6f30f4c3a587e8a6ef0cdc1d553758d2a4dce2b388d9120d4dc639787a526df10a435146e58a321b929b6c0fb01b54dae46388eca6d31d2493851c18f9a47029b3c5b30bdd17e624685f8a6cb09d411c536384fa1b9a9b0c53b26bf123c2fc533f86420c7404353298ace23544755307823a0552982c48d0bf90c3e3ff8875061d4bde2088694a5df0a241d552cb84fa1baa95ac7490fc54aa646292c10b454a5e07c80daa4d30a1448c525981864922286c7110a19495e1fe8456a49b0e6448552498fda1fca490c48d124107c631c81f0a48f00d498252238fb64b2a2cac7d70b2948663ea9246a3df1f748f751f38fae47ca8e8c3cb23a14826027935ea3c31a1c99f51cd803a4bba8e2c681249922561e4889492971f6c8e249498d02495a4a3c7b5255125163ec9296927f015490c488b80aa222a49ec7d723c11b9639a86e4926f1f74983493580924bda499c72d26510b8e02982e2926309ec904492b8faa4ad2494c1790729055e0288156924f1ccc9344925878e4922490c7d524b124262409222874f1f5c1d346958cfe1a52095c03702551ac634086b0843f00e410f42218072088210ec0390439105601d8414882700ec20944178076105a056c035015902be01a80ae815300d405440ab806a02aa058c035016105460248150829f01240a7414d80920532064c0470191033602380cc8197011c06540cf808e033a122c04b0489091e02582468487012c1214131806e04c2097c037025d04b601b812c92031f5c8e6443d809a10f221fc04d087d10ee026843a888701342214441809a1102359c6810d65234e4a488d291fb2524480484b9296212a46dc94b121122ce4a588da90ff252c43f4013924e004a453c927114d216e493885a90a3249c428480f924e203a40dc927103522c649388b28fe324dc3f848a5926e229242cc93710b120c649b8830904b24dc412489f926e22c2443c89f110d210e44f884291c723f447148d991fa236245fc8fd117d210647e8840923324a449042079252081a481c93f127921ee49f887a91ab24fc46a48ab927e240a44ec89d115523ce44e8918916f227445b489b91e6226a43ac8f310e92176479885c90a723cc42947ef928e1fba451c9471145225e4a388968fdb25143f64855928a21523bac9350ee9248e4998774923f24c43ba484b92561dd2380c9250e01201e4918700900b247c38042079096081a033c80700cd1ffe40280668ffb1ffc03347f38ffa019a009c7f300251fd63fa80128fe31fc400947ef8fde004a474c94911d218021d2c7d707490eae3eb83aa87531f5c1d445fd8faa17f2300c7d50c0117e63ea85f88bf71f542fd45ff8faa17fa34bc67f0d2d1a6633f8698a693013c9a4533b8e5a4cea99ac68b26694bc602892f0a6071f6498152af809e4aba980c68926014cce2909332a6631cac99852838e664a0a968c28b25a123ee3ec88faa5271f6494952cd8c8e4b32938c7d924e1490e0299242a4db1a1c9365241807e490291fc055247d49f6028927ca46f1f6c91b52318fba48c290fc055243d48a61369228a40f09cc90351f18fb247c2126c0530499093e029824e84a3014c128425580a6095222bc05508ad116e02a845a88ab015422a445380aa114a22cc05508b1470e02a91c28fcf1f643f347e58fb21f923f4c7d90fd11f8e3ec87e28fd71f643f5425380a6094a119c0410465184e3ed86128c231f6c30843bb8fba0eea30bc7db0c2d183e3ed860e8c2b1f6c30a42158d1a0852204c68b0811036602780d881bb013c06e46c98d121b220acc05102b10576028815c82b701440ad40db809e036a06ac04f01a9035e02780d6817f00f405f4143807e050a0aac05102a91a9634386a48d531a1c35446c78d121b1a362c6890d891b0e34486c28d831a243604231808208c211cc041047108d60208234846f010411b442d808610b2215c043085510c60218430885f010c2174433808610ca1d9c7dd07650ed63ee83b4876f1f741db43b98fba0ee2353c6870d4d1aae34386aaa697013c9a551c98fb64722956c7db2559246e029891a923b247438047ed8fda004a9afc0d501364d7604e871ea6b7115c34584050f294d663ca812726a14d5e38b829b05321e549aac54f0aa200c29a9d35320f219cc83d53538cf219dc8c753518e2e1c54051925ca69f00b401284a4a69b070c0de8093017d4d2e07d84f52693027406b5347809e014c17d53458faa1f5c5b653438e4a086c15553418faa2ff299fc68d0e2e08d415f533d89161464275533b864a4cba977c029093e4bba99cc28f034e0b0299bc5450b214cd623b847d08114cce39f84930a213c267858e2509c63c22841d0831cde138c8424e719ce23e140ec9002a01340247c581d91ced4cc639f85210ec54cbe39f85250ec54cae34087370f6e4caa996c4b724454cae12086b2a6530c8c16253278d960c0c3af5325a18e3e4c1b890b2a64721f4431c92910c54c8639f875ea63f090487a531d86060b4a98dc73b0ebd4c6698c9184918f) (ReplayFast.packedGroup 6 0x22dc40f44dd8056500a26ac7030e22135a268c4dd0e12135225fc4d1097e1c7aab7c34105320ee2ab6c12b2ad70e3c4448828aa77117c1fb812d2a76104aab4c6af0489559e39886a4aacb000c055485f8d5e091422088b710bd558e42a8243058e0352ab0c03501da1fcaaafc0e9006a01240869507aa0e1ff2aaec4830a6a556e3aa874f0e3d1a6e23f872b0d35556637595578e521ba2aaac7a70d55554e45b88348a2704a41a685630b220d9c588450d8a1a144aaa8c7430fd50c2e3ff8875061554a6a94884c9027104c44e8812aa9f02042f7554d810a020c1ce554b820e14d2aa4c07b0bdd551e2648534a94b0204a525545829a003c1215543aa7604b2aa0c47908b14df624b937caa7f1ddc3c2858eaa7b18a42c754898e665222a9dc89d105554e60c285eeaa6f021403e8532aa6b11944005533820e14cc042832eaa631c2438e82bc87d70e441f544cb8972132c38f552f82da04342ce8150aa5b15c42bf8794aa4f058408681e7025a549c065552b921e247a34dc69b085954a642a8244a9bb03d4a6e5527904a2062a92c1230f29548e086812caa43083411a551f8b7617baa8ec69d0469546e136824caa33018c02f8065043a214c41488112a2f04ac00480a8aa2b16ec0ac551390a62042a88c09b01ad543e087812caa1b13dc2e28452aa1724d4a84c82f2a0f208c096550590a620a2a81c371040a091aa7ac08b29e95406398871f05661a92a7fd4a7015553f609594b3029d53ee03d852ca9f30cfc01854f781160332a7ac0cb29ea205a41cc1110326053c4188838a9eb4b9c05554f3812203d406b54f1851e4e8c19d834105820b0ca77c275046953b63d4814129d70d941b494e984ee08caa73c103299953960e6816329a2044440c8831029d4a7e021929ea9c71a7c21954e18fba537e5828a9b077a2d5aa6ec091017d3c567968f15054636b2a6dc53d0a722f52a6cc7b10bb618bc2d154d78f5249ec2c854d582220532a69c0e501c6417aa68c08f0195533e07880e71cd13c6601b803b00723c62a66c1830401532e0bf836887bb03e417383dd241153260bc839ca98f1e1c3c985cca98b0a2416b525788e6495aa61c2b106555306102821ca97f0ad411954bd98f20d3c67754bb85ce03e419554b9808600f426b54b782ee056aa5ac0f701b552ce411882ea963076473754af87aa0a5446f8787077552b61e894ab876a0edc3c387130fc952a63919480a94f203c41354a580f60cbaa10c3d52841528e08e8158a9430cd41be549f8512472aa4ec7a90f29526e3a287bf08a21b02a4cc21b0f421a5aa4bc53b0f3e17749c85495866a24baa49c6ff075552460d483ee8f5f1ebc497548f87960a2449e548d85160b02a45c28b05f95226145871ea90f063c1d4548584360d42a41c53b0bf552062088698a8ff08bc1b4547d86764d5c918540f8282503aa3dc48f0e7213baa3cc7430d9151de24692b2a8eb09049555473a4ee1c7aa38c0c709160b6c3fc8700a8df4d5c1dc546d8f7e1e52a35c72f28d31e9c351546787a2508e3f387e90f0e508aa32c091006150063a59400a8970f3ca2545eb829617aaa31c5d90acd51860ba8154a8bf08bc352545d8f7e1b0aa2dc7b728b3090499592b7a56e0deaa2bc6810f6e24baa2ac33b07692dde1e48b76a4d31ce493454538f5205042c8544fa89e4dfaa28c29b076d513e9ce85a4a89b0c0ca24544b852a48c2a24c0c70e720b5aa23c0bd0e66511614583110581510e64893c4a88307140e48fd4909321240fd543f86724aaaa1ec085010217c2a1dc0c70e724cf2a1cd3c50b4950de0a587b9286b14e42f5543382964a6aa18c71d058150be0a587b9253550b624780c70e7213aaa15c17b02b52b161e683c9158950a6249864aa84f09c412954258eee1dfc3f294238e260ecaa10c74b283f0a544a2541d848243f2958c1a1033e0ec4958541b830a17c4a0cc07f0401505e3d481410b1d50562c7858d28271e9421654118a8a163aa07c7a906c950360c1839ca81710742c5540980f614d2a03c33b06c950167f681cd1dbd500e0bb8154a8030f4c3f553b58a724ed29ffc8230ff94ff611793fb8e621aaa9fcc07b0be14fde24b93daa7eb0a1c19b83a8a7e7240c44753f18b26061423e85eea7df0a3c1d953ed892e189c30a53eb86761e52467c8cf0a3d4fa604d80dca7cf0a3c91853e585324f8e14d927aa7c3088c15e4401880210aa9efc7bb0e861f8a9eec3cf27354f6e39980bd09b14f6621a85a291a31044391879f0a72159c46b88d125fa22cc34a85a30d9610d436053d1833a0ee2936c6c10d8e1c0c3a3926d27a209329ebc5470b154f561068230a7a706748e353d184121a929e7c3fd08a54f363118547271a4dbc21484850bde06042c952a782820cf49538592a79710442b384b1117a235a9e4ce770cf23b5a9e3c697042e0d829e2c8e312454f0e3cc853d0bb24e429e0c7430f7611dc24286c0a77f15142c553bd835e04229ddc27304994ee620993b7913a019a9dac5d90b454ece3cc8694a763482428744258e5e109435153af91de248a9c8c41127214eb604c80d4a75704749d4c17902a94e9e0c385eea74b09fc37353a3851e0ee29d0c27f0dd54e7e17e82ff052609429ced2c111d54e6e14a83b2a733026406e536f8e5e4dba9cbc545085218a42c553958ffe))) (q (ReplayFast.packedGroup 6 0x1d2c96295d705f15c0e07684ab01555c0604680aaadff1ef432496a8adfb118421d56fb84fe021ab7cc6252def151c30a567381b60f4c328550982c25424b3956f5830a5b8ab79c08b01c2032aa93c0e12a4d5bc60bd85eeaddf061c1ce56ed88ee114ab75c27924055ba608a8158adcf151c30856e58e921fa2b71c4810bdd54d60269534adc308341a256df802a0074043435d86ba0d543ca5517a5ce545ab6ec4af01555b6e03d807f0bde15142f856d989025b5e082852cadab0ffc21656d3925a242c35a56d1890213dc2d98452ad9f0d5411a435f84fe1ba21abc14306ae0d7c3ca56cd83a258b2aaec101098a5b0c01483ff017e0accaae56cb82d2543ab64c095012e1c7ab63c5b72d695b16240817b0b6e17a2b61c69f08595b0627281d50195575613695d4ad7f138c06556bd80fa021405f802908555aee0ec94d0aa0f00dca8356b9806e05b42369506ad6f0fdc357843c815b022c25580acac271cb4b0956b582f6528ab59c5450ba55ac601e80fd010d5abe27a85010e3d5ab622f83f70876104cb55c8a3115d5aa63a487eaa6d319249b442e185c20bac38f56a7821e1594a9d56a58b3a053a25cc1010972025c05f5513815e544ca6056a3821e0d3409556a180f6020c299872b0a591a7634e836aad3f05ec2db8158ad3b2174123569b805e00ac217808302855a6603f807d085e00bc11a5697823a4bc2b4ac50708a550660c294192a715a4e12c820504415a460b0810d03ba542ab47c5330a5a1cac26d568d81360b8406c51ed820e47b2b45c47b0982161c215568998c21abc63756878b3a326a47ec8fd12155a166c8865f1b2d5a0e04c925ca9cb038ca72567b8e2e59eab40c3c9149135966b2865f1ac559feb298cdb1a4a0d3c632567d81c6313ab3dc2c32cba0b02b3ccc5d02da333ab3bc34b02d604aab3ac1612ce704340a65671890217c258dc687163559be093925caca3593c6b984671b0d4c26b28930919dd59b61a794c0acd705c40b48c72acd3209c096566781ea599604880d4acc7010401e82c2acc303a4b2fc08d01515976343868d29dd596e0c0857d0be1596607980e5189d595e1a78b10acab0dc45755653aca631a41a48c5eaca70d2c1a68cdea9970e5ca65839caca3099412f8cd6ac9f11bc2358d6a93fb08144fe564d89be57c2b23d6470ff9592e07480f11859592640087fd101a545e4119516ac8f208c098564591361ffab21c35b2c61590604880d8ac7f58fc690825b1a1158fe134825f19e1582623b9608ac7b58f46678cd30cb6332ab1ed63d1b02197c6c2563d8cea198c6c7563b830e11dc2f856398eb64e92b1bcc6f0b3a3162259c8bd096558d603e807b073d2e761658c56973731ac2b18d5a96072e743668b9a95f72bfc581841115f558ce23087fcac631a1c34695eeac5f1a4c663562d82c6053ab15c0ef061d58a602680491919589e33b8cd497971a1c3448bcb0d9a2f22b12c7830f1e1a2434585cf0b9a13dc22a56238aca2c42697d6230f961f3469756239a6a1f3c6c85621890a1ba2b0fd61f0cea19bc6c5561f9b0619ac6c0560bac0a582ab0ec6ff0bfd586e343868d04f208d29bac72308224dd2b0cd611198d585e27f94f2ac2b18bc29e85faac270c943b156118cf235aab07c6791b0d5836343868b0af210ba8f0c07300fa040408391e0ac17332c3398cceac131a2434585b308ad581e165830aac0b19dc33c8d80ac071304b00c47b085957fe18f827f0ebd57a601f95e8abfb33bc63c834d1a6957ee23d842eabf311ec08084c50a6957de3f78870abeb336c3498d28aa8f0404aa355f3830e021c13d8277057d57c6080852cabdf09dc11a555f82d2097caaf55ed997e32e41a68c5c992f35f46c7859d192d57ae189875eabd3045c049925cabcf120c3ad95e5820e14caaf1c19b032e00c2a2fc7a728bd5786381870b05f9577e39886a2abbb11e4374551582f65452aedc3fd085d576624e8510abaf09c4128524182ea4902aeac209046143ae16790eaa9b314f4a6c55d386820a641d955d18d924eec36055cf8d5609e435155cd8e660b0a0d0c1a128a1572e082810707e1383670690dd054644caae4c0ff020e135aae3c19d0c4e471aae2c0f72759570e3ac87530e3d498e3c99262ab831c7414c829b129556fe29e8600ab7b0f4447d55bb892e183aadcc6890f7e1d9aa4ec591099a163a3b3c54529391d963b387030ec9251e3408946ab6f0cd43dc884aab6b1ef43f355b38c8a1faaad8c17902b5498e30b84a324c556be2a685c8ab5b11443df85c8ab57182c8e355a9891613a2909c689242553e6146829129f147663d291d8ab4f24ec34b55a584ea0caaad1c0eb061202a49738870ab431efc360559f8db21cec3ae559d8e7a49c248fc919123d566e45f8906ab3309e411c559788fe10caacac47f0859564e21c91c4ab230a1c1d2558f8d964dc29f1c7932ade4f8c1dc558d892e1284216558b883a1022ac4c78706c5561e34f8590a6df18a4214936f0b1a164c24285450bdd24ee47e893aab0b0614ac1c1050401560619f813506c955fe16282c104460a44018557d8a8e1894a0b557b8852164aabcc19d0a9a4fb2a2fc73128bd51f63ee947caaef4cac1208913110e0e0aabacaa70c362aaaab9c1d929e955c61a6821c8243048408f8794a913124c3a69488903f) (q (ReplayFast.packedGroup 6 0x5edebdb8fbd03aa38e2c0ccffd20e607747bf4f0f9dd23c3c0f38e24b02f37546cc81e71b61605629d863f091e1802c09c1d51c6d604603e807b0739603e14a83b6ab83570493183b8a3bf1e9c8ef580d98021b34603580b8aca3d32c04c7850c2d601e5378a3d048228aac02c6810f6e5e9612097a4a22721fc49c43758a761e7c33f84110c3e0dd21bcc27b07390dd62468fe1222617fc1bc8375275d600e23e842eb003070c07f934cafff3afc83e81cd1f95477e39786a323be1a92bfec22700615fee35286a908e60ff4397842aaff306040a1444f80aa113c01857f784e2093abfac2f905ee1d349c053b18e261c5c38e93b0a2c745c47dc85a122c55fce8b78f3d0ac64582bf8d5d10e221022bf7d70f0d4611e437557ed880e155a917d22f25e2174a375d5cf0dd61a8abf5c0290aad5fa6ae0926307755b4e3dc868108725b4c491837711c616aa8efc22723bd5f9e35595cf04611ad648786b4afcb0c8cbf1c72d0ec55f8614483392fbf0904beec37b05a65f6e4348884ab131ddcac453e1851a4f82becd5b102b605d41b252b1892e1cac95852658f260cfc93286168c275f54af186110c261554bebc4a300615f562a984a10c1d5f4e24b80bd0e66136abe8d4cb06c55f3e01880552f715f3601784052f715f2e1118214af930cec9d1553186c254c415d81ab0c295f1e396828f05794ade12092b72f8b1b3499557c385161cb438f55cd88f2114aa77c7332b9a53bc1604a9d8e461c9454e5591866e0ef4ac854718e7251c2b69c6812da5561e13f9586a8df1f74a3752b18fba4ac2aaec4812ab910360b4840caa270964a89435782fe0d5aab6c16b2ad94dbe3d2936eaa031a1ca8045eb8f7217aa9abc7dd26ad4d6e02a935aa433123490c51d18fae4742bc6c4712f1955ce0709572aaef1edcabb55ab8c0656aa9e6c47b0a594e463d293cca3831e7c9c85177a2ee4702bdcc7432f715f060bc839aaf0705acbc1577d88f65df2970c05125c15a8e0b596a2ad7f039cb5f56c181ce5b02b5bc46b2d6d5a960b396a4815b039c056566d84b259b2affc72d2bfd5efe0b4812ca9eb0384a7a556984be55a2ab8c2632ae155662429558a87718e4a1d42078d0a081abd3c17b2f4d162613c8588af7b13fc9b6578f84f25e3abb8c4832ee11a8623d86a0aa3b09e4a8e401f8272007ab67c2772d9d5ba60ba96e8af7709fcb9156c388fe5b0aa60c2592981478638291e0acf71c14b3d49478e6a251aacfc7292b3d543623a950ca9ef0384a7b54bf84ea52faa69c0e729a5533e07994cea71b1e949c6493582c224d2171c26f05c524963eb8924af3f03d4bcf568d81f25a32aedc4732bb5590607a9640ac1b11f4b0655518f7655429fec7a727f94f3e23993cea47f11cc91f5229808248a2bdcc7bb2ba15ede0e681d11d615dbe19f976eaf6b4984937819507714b2605e8687092e488c26d871f032e066c20f92c8a91b0c4ca46542d8c7e50b2bd9c6df08495ec624b86270c255ebeb8786c0af5b0f444a252d784f64b5abd5c42d005202fabd4c27504615db6241875b2ed95e9e2de8158af4b24b4440837aaf471e9435457a1890217b2b94c47509ee11622c4c47f2e5115de2bb85890f295e7e04894f30e9a0352bcec08500fe0ad4a5f8027017d5e6e3df86c6af3301240b38800a8d308c4a348232af2f097c3499795840a087a06cc0f901b25a349ae42f3852e0bcc9ae579381f613fc9c057918e9a143aa71c47f29c55e3e34f8234af1b09acbc5c17310015e263968760800f00ec4528801000e104abc3c0f927595e1640580b0af070d340985781908e07eabbfc7030e260af2bbec04302021314043802308595dee2c081bcae870404ba151ed84fa47b2bbcc0a1013e1c7abbbc4c10af25c3abbac7a52e895dce083827d0eb60cb2bb8c75b25955dbe19e8030aedb09f437646a189861a84216576b805e08cabb4c1070a59546e104951aad170ff4b45576789fe5d9607d852caec71cfc24997618e561c7a0cfc19f00614b860bb92e0aebf1ef498153eb8fba4faabaed3a3242e5d6e0cc819524b95d66395849326665d5e170975581f24822258c48b0961552623a845485ff01fcaa442f785fe1c4c17b57538c2618542a68650aea3089410a574f8d161a1c217574d81ee4e02ba5c54d0c8a183a967c319259d5d26395827d0eb64a7c26957478e761b028e2c4390d9a4712a84c10d2a11548e0b09522ae8b1ca43524bc98d262f22ba1c4c5017d217e06b80d509be0b1c42f5525824a5492b9fc08b2e7d37ae0708deaa3b31cbc8ec5741810201f4100573f81c202aab9ec1370be15bf6159871e89c31384b7e573b8b2e17bab9cc477010d5afe04796beae6f141ca795735916e019aa8fc0fb2a3d5cce27f80fb01ad5cc62ac85f0aa3f13ec06b42c5830a17c215dc2bb0e160b12a6bc17b2a3d1036045805f25ce208c055840d0259007e012801f002e00aca6b572f8b2e179ab96c1512e57554c21f56b1830a5ac2ac3d723046a5474ac357298d3e1ba2b93c1872e4b12142f85723830e0e6ab90c43f2d56105ab8fc47509ee114ab8ec47f085d5c6e23c8456ae33061cb8bc4850bdd58eeb1d85d2ae2b08c4aef8234ae27061c24285ecae2304ac91d81faae1f0ff4239842aae1b0614922570b898a14b2b84c47d0bd15c1e41b8192ae0b) (ReplayFast.packedGroup 6 0x2d424c84d8b18f031ca3d54a1870e5282a19d8c731354e3ea19863d271e2372c9dc28f0655555639487a72aa964e63c287e2b26f50dc0a598beb26b1a24a3659338e761efc36c86c0b263231c28b84ecb1eb0ce41d5589f8476627a47ed7c511fa4e4ac5bc73b31ea1b643df923d260150ce3d985d90c7a50cab0ec7bf316d08a639e82288bff0ce43ea818f31f617fcb0e592f86464a043898228b013191c24e9809314964b608f815cb2571cb43af57d38e560c8c11497d30ebd61ce39d98f4b0a763ecc2942298e5a0c8c3af97e5090602f4294991d126608a41fa5531b0e654c2c70d8e1259161c60ae927d30e15f4e1918627017a4a04be9893332530a34bc7592790f60d42bc8c4970c4e52e4bc883e0a9731cac021803d312652e2bc8c72b0e821f6cc4b819b032e1cac24b87410fb649748fd82ef0526184caf186510a42134c1fe9790a5731d2c95c524b8d021cdc9255925833a52b2c91c27b24555776389870b2662148419383290eba57749d8592186464a0ac8fd91d07da0fbc0fe92d2b23b0e4c1c892d3010e14a43b1591b889a1022c8cc6d90e761ca4ae89919260161a639486d930d16466a8d982eb22f17c42e759158f7a47c2a36c54d28d9644e1f883ed03060e6caffc2772efe57fac88c241111e220c1bd5869b0d21b12c80c54d0c8664048ed56d38e6a5b4ac87c52125316436090815c8d6b1ad4470590b8f66090499587cd06f54bae49292eb2655642617b8273273d641ea79979309b163d639498f4b20b120c2965903a3f20be2c2ac64530a95876b0e83aab04f122cc1353938f364e4ac80c7bf08a256b4b4b85d2b1ff09cc12958fd87920ce43eb853b031e63ec30091eb8dfe1bec8f5893c9ac30ce42ec85390f661e6c1e485eb1ac24f12c7dc3c90672063cc0f58f98e4a201ac7bc32326614a5618c9294b093063c3eb948f303e223cc248600b1eb1b643af589d8fb6189c6c5989d1db963ce36586b2b0bb123cc2e58f186460fc2c77c31905ed63b68ee81a923b563ae38982c0ab77189cadd58e98e521a8ac73c44f31cb107c20457d7afaa5f5c30758e38336128c30b58cb8e5a0b02a45c311058253cca4552d186461cb4968828b31951fee34087fab1c31c4c94058df8d9a5262b1dd63b0b9963763cd85390bb21ec46a4892eb1b7189cbe958d98796031c76258d7837a070c04981a2b1ab03dc06b58d38ef61a1c9148362a93f0f2ca4f58d1833a4e8ac67c73105161d0418987630ebe0b0436f95f0b19b0674be458cba9e60b022b6c7230ad9632638e84a10946598c01858c78e2262f2c62c6452b39630e3de8794b183629c907989ab17f0df444388e4aaab61ecaaa58bd8a9a191430b58bbae961c44c4d58b9808200fc1b455b38c8e5aa2a40c7bd2b6515b61c284110f3622ac46a948125ee085c3e88361025215b23a2c7452ba162de22895d0b16b1e1c3f5526b8d021cdc120926ab1671b64a4d58b185221c7abd7c6d92f5e1a8ac28d2ad30a21852905c7db0e82482ac57d5db276162b62949210b1571d0494457c38e825f0abacd759266162a60ce9454b14f1ef432287e6b14b191c95a58a392061f4ac50cd4b313a3af2c4fc6cb260162769f491fab137191493858998c4e60dc32398392665625e24b862727da4ab4c28c5530aaa614438f54b980f2010c01e80732d1e52e2c1bc72b0a4260dac4ac83f290542267638fd7039a4222c49c5213123124c26b588f86260a2c940588d8a42124c9ed575d86760a3cbae892704465ed2c45c47b086562269c3814eb10f113cae85885b082136ac41c185040162061ea939ab0eb186cc3a587f8e861b02c3ec47d0865473e8e784b0a5b71fbc0b092dab0f7010c02086aaaffb1a1cc3d5555affa5552c3dd3eb0676153ca3795550332089c9aa5879817e06e2c3bc0f7241161d63189360b0e70aec0db8360a38314ec8e058718aaa4fb2c37c6810e6a123c48c586da9ba06e23d7c6810f5d61ae3a083deb0d35c3c35158678e2a1e52932c33d24c96196bb78794b0c71a4c20a586186760ee25cdcb9b1ac5617e0ec8ee0b0bb1ce448c585b80a60154364485b8486216c41958598c7e4d82c2bc209049d61563de95ae8ad700dc01d856ab0a7063cc0a5315805a00bc98a5851852e0a4c01857b38f4e5ecac27c7250d2961362b388d91245612e340873512311fee39a87faa8c700bc20f97e69bf714e4a31442f885e13426fccdfb095237e22ffc88f0bfe612637d892ea4ab0b4c92a86b2af970cf4be558478e861eec3615845822e050ac0fc7d711d623c449792bd0dfa0eaabf9c731044a0af279bd81f1e6e5fcac21d0b11cf6079c7c757cb851a5f2ac20c7090e3a0b0abf5d7eb034560fe020803d057560f60d18117038560e605d80b501a95556aaa98390d4960ee9fe945f307311fc215583789261362c1ac02d034560cea9281a2a8ff1e9ca3f5831a2d612ac6ff51fb8e5647eaa4ac7b3292960beb8786a6af4b1efc98050638d025e927d6d0631d3e07347d6582d810201ec195582b81fe02fac14c36106ca09d43d38232b04f1c9c48c582584f60caac11cf8903ce39d283fce6d1f02079c83f582187fe1292c0fd7f30ac215948af581d9cee3e2c0f390acb037606c7e681d51c75606e0e881cd1d815edebdb981a9e6f3cdc2af8f3ab03741cc7bf81e71cd5)))) (q (q (ReplayFast.packedGroup 6 0x65ba377c79b0ab21ecc19c87d70cae19a430d99891712291c2f38b8530e2169ea1b85390296510a2b3c6cb314508a63cd85590f660ce43eb82290b2e14e42ec85670bce28d42ff995d30a62c622b3c2290bb214e42cb879b0ab21ecc19c87d70bce1fdc9e4989d0e7a1caccc6862d0b4e1bd424b862730e2191ca5c8d891fd624bc491814b11ee2364471895d149e159c2d1840b0872134c53785170a4e1bbc33d991d2bce4b7a37ac62d0e56165c2ac85e70bb214e43cd87b306721f5c32589f132c229844f78521266264bca1a83c91ac24a541818aab11c223741f38adb050e21a48eb892d07561bd446b8ccc8b4f663431693c9313a1cac39e87d90bb214e43cd87b306721f5c2ff998f12ba25642909331252a1d741948a2b0d9654ac53792c52b3e1b6c90983e707c629a496993b10cfe04ec0c484351246051447185a6b31b627439e87d90bb2165c94987770f0e1e143c197d92b765d64cc6996114c218dc7f6598d8c5e663ac4ec5d90a721e6c3d983390fae29c431b85eb331a614e46e86271b1224b29e4c5d90a72165c3cd85590f660ce43eb8b910d7e248c471995d148d1fde29c85970f361ecc606979114ea17fc5fe422984522c5c3cd87b316524da4587998b0c8a2c64c298a3484531e6c2ac87b30bba08a42f38bf1170a2fcc39e82d717ce189c52e83c923460f4c56c9899176e031cc4e42d78a7617fc52e42298bba1e6c2ac87b333121fdc3de936923e2662c3168645331a1cf4395975f078a663c4f889ef17762b6c530822905121ce40638aab27924f1c26085270a52647416b83f50ebe07f40d98087332309e41b042d78a2e1ce4181875b05ae51ac6bb886717ee2fe492997c4a78f27bc4f883c50eba1d8c365830307c6252416b8bf910ce567c36d88ab17ee4b4c392813b278d4f2639593c903fe07f41f380db0ebe5c9476e53c98e564f24293936d323a3abc1fa87cd0eb63b8a9e4d93d01ba4f22cc7c5dd0f361ecc19c87d70a7663f4527987511d623543d7892f0ace29bc33f840b331e29a2cc6ca7131fa2feacc5d3690f361eccace8bc314e218e4c7e998d17f51fdecc485dd0f360ce41d08c0d142e286c395992f156e0a1ccc5862d33222ff42a684970c4e478c53a818b0336065c1e483ab111e224c44189030fee477c1c2994103ea069c33d851709b1477e3958a1b142e1ecc3e9837b0d9608ec8ef92ff2f4a301457392b7181551b63d983390fae24bca2b867f181651b460259918c5a1e6c3d998fd14e9663e36c946ab317662c5fe998d8a9a56eacc5c79b0f6614ec2ff8a74b3131e6c3d983a117222e54ace98c10c5a291cc7e8b88b2e354ac5375969877a2ada907c7e3241e1f9ac34c29307ad5e4650d85590bce1f5c1d08a752f2218dc6b057fbaa365feabd7c20f04a956ce39e97e4a7b31eec3a1987f0d461b0c35293cf2a360f4cad94d1984ea0fd246bc1c729891afe39e87d90cfe1a046c48b8b171a1ca43d387bb0db25ebcc3f86c30d4a5ecc91299710d7e0b74a8d46ef8f764f7cc3f862d27b112ce3408c0b0db21cec37d86ef0e522ec42ac87a728be3524c3486a50d462adca8d840b0632159c68c876111ae0a9428b84b2b09b1774c26595d8c6e17aac73c3c90755638619c83c9038a0eaac3dc3c7145160ee19192810e265f4a4f2c1fd32b9008e4f28022aa631044258441bb07e1f6c31398e0804760ec011841a93cb0c8c11789e488371ca43d3987b064660ec9fe945f045e106c37099692a6151b63438a1714362ec4594946d31cd4fe603f93f8a39f122c8e744b18a3212c2cc1c6211761653eca78ae6a8db1f6c3d3833d28d962c63fb8806a6270f1cc935265891624726bbc7430d8661fc11d843505b613b455dc8c910d5279605e82ba91a71fe416d46fd870e2aea2ffc3c90bfd19f619c93128c131cb48eb85590fae5f2c3048539125a19fc37e867d1b1a0eac31a85a1031635dcbd880552e1e4ff45df89f9093a62c44a54609828a475c4f489e50c261864469853731c649940c5860933054996932861691a7234c8eb87d7125a15a437e8d8d02c253f40ee83aab30f4c9ca2c5265a4ca632409a8126b30b1cb439f849d0a9a190c8ed98e30316660e0cb83ab24ba0a0c91054fd821a53f2cc0c2890749614e29d9852af130c4cbc4594f8476653acbfc3fd0859524e8eb9267292565f61898760b2f72f340a58a52b2f32094a915977870e2c12cbac5db179957ae39687412bd565ce39f850e954f2a7c3108aa6ab531464ad459718e761b6435184c10ec165be3708086b2d30e4ccb454738e7e51cab73c6252dcd65b6395852708461d84242858ca927524c30059278f320ce41c3821b2b220ef4c93888eb2d711f42c95969810e0e6c05c822f0575659e55595911631659619c83ab124a0a1c53d59638e7661a2cb0ca6102962f9aaacc27f2ab1650eca1837cb2bf102c2c9595d87266502cadc28b057965663a082fab2af165c41c5529840a54a4110590f8e7e643acaac07502766002ca9c28b05f5654638487110ebd653e3df87470d85653603e807b073524ee49d87d2a47b0fd491e83eeb297045cbfc46c58e761b12ca4c32307e9651e9e786c4aa571a04a95932ab28b1b6c3df873b08961b02ca1c38507e965061fa83ef327f0c641f0584d8cfe1044c2658e7a6aa4984c738030b27b) (q (ReplayFast.packedGroup 6 0x191c5db848b0a3229741e483d325a2468c5548607050e1c9c37a903291ef1bbc5d0873d0f664f7c9bc8bef15b223f439b8bed0e5212ca460c5590f661bbc2ee88bb0bce1e6c19c87d717ce4bcc31585391b1224b446e995d14c122ee39e83390f7a4da4baf959d313647c45dd83c50c5a2e9c9798a6115b61464a1d8289118a230c46588c71106475c3fc88f9124a512433d830303ea0714ca146bf8fee008c377879b0ab21ecc19c87d70bba2deccc48b850c42179c29c8a47079265740a588dd11ca24b444386bf32ee0df23fbc02305ae1bbc2ac87d7172217745fd8baf0fee179c5f8853914e218dccae8d6111ee23841e9927d118e2b8cc04943b17851fde5d787bd26d215343228a7123e214ac5e198e315c6146431c80c70757037476c40238f660ce40118b29070e0eac5f9853914ea17ae1e4814b0bd50eae0118b29070e30342ee8b9505ae2ff450d8a170dde1e6c19c83a114ea0f241d58c050e521fdcac88ab706466614c6783e132250eae53a83c900462ca41c38c0d0bba2e5416b8bfd1436285c377879b0672649c55b872d0fee0eaccc28bc489670ce4cc397e087572ec4310879b0e4654c445d88ab25ee4e4c3658e7b1815008e60686ef176218842ee8b950f3615643d983390fae008c5f985e70a723a1460284b3125a2374cae8a7480472e5460686ef176218842ee82d717fa15643eb83a10a9a29d44608c050e52008c55b82870e4e24ec605868107560e14ca081f531da2f1428c848b0c721cd4c58867a87571a041e48c0d0dde2ec431085dd0f361ecc19c87f70756062c8ed8bc50a32122c37a493b8e521b6473d46f58c720f2419c87d70e6a1fec48c88f5110a1bd2460ca7507922e5460685dd05ae2ff43778bb10f361ecc19c83a111822f14c7699013282302c1c293930d9a24ea460c7230c421e6c3d99531117622e445588830ada230497b939306f650ec365994f18151ebe46488928deb0df40e2867a85af1bbc3cd85590f660ce43eb85f30a7633346b186f525e617fc74e848d1d0a0b5c3de93692b3a29a48f88a4f0c5a28ac28c98750e7223b447588c70f5e13a453784350db228b216bc5dd0be61564377862b25e614ec3cd87b306721f5c2f389e505ad3a763d9879b0a761bbc2ac85f325e617fc5264e7b8f7e39ea742c79b309939ee39d949b0ebe1d743608329089614b24f2cd89275e4dfa46bc4810a591bbe46b8e850e7a08a41c3879b0ab21ecc19c85dd1d3a418c1e48e7b092e189c4f2989b0c8e52e431685e70dde64dc39589e9176e2b64be982891552477cac84e7ba0c60f2473d8229070e1ecc19c90ab17ce658429c85eb8c6e17aa855d06307923a742ee8e850e56235c39e8e7b04520e1c1a3879b0f660ce43de93692ebe47c45dd8adb051242accb391df9122223c434890328924c9c3e950ab8e5602f4191893325021d7c13c828d0d9608d4c5b945917f1418e74e88d71d0a1cf473d82290f36156419c87d712ba256453089e52fa6626c323862d1442179c52e8a4f0a72418c1e292c52da629ba831c3bd0fae5644c6e888e9d3b177473d8229070e0d1c2ac83971712291ccc498710bce2e140a58fb89d0b39ec46b85590bba2fec53884970c4e5d2c2f38bf130e218dc47b45ebb17e17aa73dcccd0e56235c39e853b0be608a41c3879b0f66358c2ee861b0bfe363473d864b0a424a54bf2875d1456288436583c72b224fcc3e94e7b8f661e6c29d861b0bfe177466688d704520e1c19c87d70f7a4da4baf8a4f078a61d4475888312061ebc1bd87d3313e29ba6c6c3390fae4f7c9bc88fb14de28ac1e290629ac714ec3cd87b30c3617fc5234ccd8a761e6c3d9861b0bfe29c2516c7bb30fd15761e4855c91af08a41c3879b06721bd450b8a1b17fa29d41e48b950bba303439587f72b2260ec55b47f78f662244447890f1106240c1be837b0fa6052c11d86cb17e64bfcbd28ae73216302a37ac79b0f6629d431998fc8ddf1cac39e87d907a64de418c92ff252a4b146b18647321214a4a8891fa8b4f1b649ec455d878e28b2114c55d04521e6c2ac87b306721f5c5948a350cd2186c5938b190e7a626c2f38b1730e214e40a5944332b9157611486190f3615643d983390fae1bbc32b86710cd2186c336855d11ae179c37a849730e223dc39e94b913ca191c73d8ccd0b4e07f40ff94b90e561cf44f48bb7325e36345548527323e0f4cb398ad9018e1fda666cf89199a052c4f44e7b8e561cf43cd87b306721f5c52e895d0a7233340ff81fd1b1a149cc8f92d3010e0f4c3af86dd14561b2ccb84d8d8e561d74ba48762999b1cac84f8527323a41bc1fa87cd0eb642aa4f2d2930f0a56ea47bc79b0f660ce43eb8a710b4e2fc237ac5590bce1e6c3d983390fae65845fd8be7286a14e437a88dd1b1a24b246bc79b0ab21ef49b4998b23e2191456d89ef14c227c45fd8bbb0512031c39c873d0e5664bcbaf8aab278e149c294936d323a1fdc1fa8e6b0eb61f3473d47f783fa0f9c04385f10ebe09e474e8e8505423af22aec2290c362ff4606855d2f222fca2aec22914361bbc50b8c0d325e2adc14383a113ca1cac53a83c90c362ff433486710cae1864253879b067215348ee91e3178a062c0cd819707562244447889325fa220c481946d1082477c2ae81ef070a1f34c278ae73282301497f81ff2f66) (ReplayFast.packedGroup 6 0x175446d8bf30b9256b421a8c0b0e6e1ac233dca75142e286cb678c0d21c64d045fe863f091e525c5d8867b15ce61d45ca88ed11ea64bc55b48f58cfe49a233dcc0d2d9e438c5fe8a750c7e525c5d887410e5618fc50b8a1b0bba186cc3a8b9511ce4a5418c88f50a2e149c33d991d25bd46b6a2582dca1c75b3c16a90e31762285c50d95c705b91ad624b872b0d69438e39189e50c4254c255dc72d29192346105829c8f8712dc3ae46c18eba5da43af44ed849a0e4491e444f80fe4894ae4444b8f624ed216ad6cf0d9a1b2c3d387a90efa1dec3bb8c0d142e2f9460586c10e764c04aed82d50c32188430d98df17fa1cac666849723c6136c26995bb016a065c1078521089e194216ecb7900462d5216ac7a917ca17743bb96cf0d8210d460686cd18161cec36582d517fa0b745e2863130ea123c8e088ed31be231c395875d0ebe145c2748739172a0c6457342dda936643c5f98bb10c5e4f0a16ac7a917ca1774b678c0d0d9a302c39d86cb0eee0b545e2949b321e2fcc5d887b111a218dc53a42d58f522f942ee87a70eee5b3c36095db086a303436586cd18164c0439d8a1714361f0c22582d50eba1d943958bb1082214648d687cd27f24b5c8ae42d589be1ea45f285dd2d9e1e9c3bd82dd05aa18e453a42dd97ca1d7c396872b2d422adc9148bb12be217c42088e13226e0a8c87142d58a2e137c11d8303020e14b4666828305ba2b9c53a8739018e13b455d82d48f871ddc980873b0f522f94b67877b17e618d43e198df0e5633349e4875e8f8717643d888d08d831b346068c0b0e761b023b6c76d0f864dd25dec6391779637e3d48b9f31be2d740118b3cb1bf2ec496283d116f5637639f850a85570ab407582aaa4d31c9493458d3889a142ac67c5db0b5154c6acd9530b17f06bc2695103a2623afc1659102b1631b2437458ab85126172c0fd81f0c01628e1e89302b0731484249873f2666142cc1c95db17d9627e3108dfab13b1ba43b2563b893a1cfc3bf877b0ef263b48ee864323b6065c0d6963b06c20fd419198292f0e082cae195d8ac771ea43be877707260554b1d58938e5a5dfc3b15319a632435235ac62709a516ae35a85aab0ff14e42eb9438b0f31ddc8f854398fae0ce40a587b92871618e0a591f2ae2305a4b8858538e160c641949203276160ce3239832b09f1d04666584d87a64c0ac19c49d0c2d1bb623c82790dd95f4e3ab871ea8f723b4463947aaf67145cbf2579187a25092ba4c72b1aed5bee2db85e6ad9f1e9c3d4877717b23014b678bdd26063002b69d36b28595b3e3d38b8aabff1204af2559fb05a4b0a5eec3d117b9562607b80d497bb2d340118b6e969f2d3c0118b7097af2f5c3668bdcaa8b0f9c3b1552b8e92142aa94c47708ad544624e86470c1d53e620e98daa9730c8c94054a98646632aa4cc58b0366164296ec72d25b951c6bbc9832a8db02640d1546388461632a2cc13d0b1d510e262858ca86b120cb7d46a58f4a1a929fec729092610a4290862909a54fde1098344a7e7112428653d98e562d729e4c26f041e0b7412644ef918e13ba4fec25913f9216641888592a894f1e04580c8a74311f4021804f01f24b5a9c9c67723494e360a58fb4a64f124c29084d2a6234df43439391245a4e32926d24d26552e3e1208b8ea5ef1f549bf853d275d379e36682411bcd4b46399828f124e02f421482252f6a136a953c1410f520da28fdc3df27dd477e0ce91daa15705043d49406a0c714f431d935e917705049fe88bb28fe1084a7c4ed9821a541a48cc48d12313a7618f95fe9d0b0964a944d8d8e4a637a6c4c79131a535de3ee98aa9ac711acc314d618e5e518a666c7db23f5324631393f698071e7ca544bed8e56624a4f2c79f25ed24ee392949891fb12149d048f9841a5b3a289c3850a2523de3bf92a690bf097c42f48c587226642460c31107e91b0636586cd0d82302a45dc73102824ff411782c328fe1084059976e8fef0c44cad46ef8e4a526410d93108d7f1cac3af46098db24dc22f5c6cd180515b62b693788b4f1c8ca9845678672644433e44b387ea0c8c9a642d784ae0912011c6ef0f3615643d983390fae0b5c01187f70d7e177445d85e71182159c29c84b3070a169c0a5995d11ba24b464894b702ba056c93e83f5004a045403d832330f1169e01187f70d7e1ecc2ac86ef05ae177445d88c10ace12cc3e68387070a14e43cd83390fae293451a86211d0a1bd45348a2b0e521e9ca9585a714dd12ce29c87b3067217ac39e86ef0f3615643d983390fae29346c686210c8e3a145278a690e5215b451583c70e7212cc53787bb0db2567cc8c987f005e11d4229456d8e7a47c41e9831925fe4a543dd990909065d9a2b3c0230fee1afc16b88c10ab21ecc37785dd1176179c3cd8ba114ba18841e48567070a0e1c3e68b170c12191c5db86f515b20a24a1d88c51196494c2b687f926562fb4a248bef060661ca37ac3d306320fb2304cb1714ba0f2439e87d906724f7c9bc929317de2b64ac4932b2aee0904a8d890b223a18248eb81dd32c9159e3d985590dde0b5c01187f70d7e177445d88c114ba0f245d086210bce1e6c47b862d0c8e2edc28c86f517de1eec8f88ad905121ce4a1d80c7118a159c6bb46f58c8e2edc52e83c90e7a1f5c34087350dea2b64144824109661c84a3846f58d02))) (q (ReplayFast.packedGroup 6 0x62be19a837ab1571204299588589064b7ac3cd8790cf219dc8db5879a14e19cc8504b25963e1b3459258678e161c4c3af547d85aa62e4a3e586581d2618e0b481fab0b7040cc1252d989024b62c29c6e5121a251ac14c7bd0a9a5ce29e1c49d27854a8e39f8055009e124c95157fb8e861eecc2d57b38e7e1c24279875caf5b11dc240850aa0c714f4485891124ce238c83186690b455e4659b83c715995bae02096eaaed309c4126573980a201542e9522f8f0e48ba9c5d38b01955b3e9958b72ad5701542a687db0f2a64d4345925d00f211524d8c2e1241126be4d789b1010d5a861b88246a8c30454a30563b80aa5ce2aeec155322d169e31085a6ab5b4aacbed82daaa630ce4c3142d98c52070a168c2d90df20b42683c68d04aa341a169c73705a550fe1e4943ea9875aac21f545181aa4eb4a28548d838e3b22a3dc5470c4a5442a1cd4b707e54f0e3a48514a76b11d422b52d587a64b523d4c7b50f51128e16a87db0e2a128cc3253758fb6619c30b530b8f0a182c3f145678f6e159a8e5c28928924c2c8e5531f816a136a96fc6890d0e1ba295dc67f0fae0a1cc7c48078cfe1c8c2458806a5331b2436184032b990b4e1e3867d04824c2c169477985161de2936c27f073549a613c8232a49f0d0414c83baa43b041409d8200a0ef3ad483b81cd1f81478e1b191c584e2532a8d6c2d506d20d9413b940c93333a940e68fb291b310842c947a98e6a493a3d3c73d2f591de63a592ba8edb0f3498f45d9812600c2227c2d5008200fc1b343dd8db249b4bfd86c285ab17642f989990b2e23643d482d52d9e1e9c3bd87790eee18bc9e1876d17222dec39e929326061cac325990f2662124c290976307ba09f416f850f2bb6113ca618bec8edb23643b691f305aa1ddc8f8876d2d9e17644cc88d90c5e4f0c30d85f30a72165c3d3877b0ef21cf4949864b235a28f45978b3d031e4cc4bb185fb2792577447586c9258210d4a6c51ad9332165c2ec85f305aa1ddc949864b26061db4b6788d90c5e4f0c3d485e70efe1dec3bc802316ba2694c7b990f26621484bb183e707c60c9cc29813b031260a4015815c8bb3236416a87770bb22fec5c498a3244917662ec82d50eee62945bf877705aa62942ec88d90eda2d7c871c023167d1ad673a81e51f11176646c89990bb214e416a96cf0eee1ad48718635238a2dd45c883d124c9438e35a89990b2e0b543bb929309be192cb6788d90bb214e431691c526060f143d891ad23c61ce490e98a3148e2cdc8718b8ca43b478c39c877705aa23648d689990b2e4a4c26f864b2d9e176429c862d238a4c0c1e287b116e6290c59790e3818e052ccae81f111c210d4463943b24391ad626f88d91332176429c85970f620b54b67877707421f5c0118635238a2d4c949864b147a438c8f18b51018e1ce414489e5167a487421a93cf0b461ad4c9888e0a4cb4b149818c06a38b1cd48e2522596da008c5a4521d85aa1cf43bd87770d621b24c6f820f1999483e90e82529333236416a89990da65e445c2499985aa478c46c96cf0eee483c9b482c70e7a4c0cc4d85dd244a0f5c93280231332265451e8b490a362cfa932d34516be290c5b69875091e23b446388f5285a5ecc54a5225a52618b439e98a3137226d45bf8b890faa4704c3a848f16f623b439588f52eba2a6a907c8d905aa47ccbc88b908da71b4c5a351f396a6008c5ba51e391b20b543bb91ad15822b340119791158d46b646f90e3a3e2241e5ab8023166d1b4e0118b668d2b1f5c483440f881e1b4c34a4dfb8e7a4a624eac7333109274629e818f0c01241e31f818f091e62ac44888ed1bf6523a46cc7a905aa1ddc48388d9256a2eca46cc7a914a6241c3d488d916c60b54b67877d0eee274456b9401241d274631c87d713a2275414480c70e7227945cf851b2b762f5228dc6390a35241e3d488d916c61f5c16a96cf0efa1ddc3168b8314a6241c5ea86470c8a2ecc5f19303168a0f141e9997b06722b5c14480c70e7247cc0c593ed173e279633f872324ca4cf2483c5f30f5218b446c8b6313a2275416a96cf0cfe1e5c4f28ad70a362ecc3248bcd29b6176ca1c8b448a370f2c0c7848f1076146c44888ed120d37ee3b986008a3707dc0638739091e0f2c14487d710d2231c47a944905b650b412d851b2c5527963d48b8330f20b5241dc18f091e07bc41d926723ae241e300877325dd23663d48be30eee0b54c5187a917051db6bc882d58f520b545f24095812a0ee2358c73b2ba119ee06398590c7e51ea16ac7a70f521dec3bc867b178a1ac45fe82d5172a303499885212ec61cac18c8329315e1ad216ac6b117fa19ec5e282d52d9e1e5c5d889e50822241c46c876d23ba627c5f9476d972a1e5cb678bb108220b544f2890711b218646fd8bf30eda1ac45fe867b178a58ec606476d9762438c16a96cf13ca4bf44a0890711b2104433d8bc50d622ff43cb85dd0c4237ec5ca8c0d0eda2fcc18c87d323ba0e140d483f4a1c70b54b6789e5120e2364208867b178a1ac45fe849d0f2e1df48ed861517e618646fd46b1972a1ac48d68ae68d6317cc33d8bc50f4e1ea416386b11762438c5ca8c0d0f4e1dec3bc93310a425d8c395864d0652577422893b0a1c760e460646b18a7619ec5e28a7505aa5b3c3cb877d0eee279430f949726ea1db447f862d0c7a) (q (ReplayFast.packedGroup 6 0x1a2449b91f905f266ac1898c0c926f24dc4228b69155d24de4f587910ef60d9c5aa8375078a1c3438b82f90602013c4ba89372d022d62650c70d0e2e1e443bd8d8906c666ac17c4c7b99b633bc1b6884519ad0dd61ba8b5496d31a24346826f04a12c9663e81d9187927ee2be85e892ef1c145044975807e1a343458099022e00c22f5c7050d964bfc2f5496b8ebe2b92422c6890d1a09cc128437586ea27ac3c8877b12d63224422946106c921164228b2892d721144f58d250f221a1c344868d0ef60dc467b825123f209cc1b18b251ab121164f583871a490f6640a884503f50dd650d897712d60f6438687170f221a1c38286890d1a1a2c5ca89752cc659ec57393dd06220af48fc961b046a0bec0428081012253cc0188b290e0a1c5cb3186870d1602f421683750d0e30145bc8a7516d2518409b89fb17c92da653a89eb0f1e1e44093815b23b62ff40c78c5b069632921bac78f0d0e1a34345877b031606ac0d793072bc6164c9a08c0517622ff41ba8be492eb1c5c3c88a0727ba25d41dc4a0796f265a4594497792d60f644f587910ef60d8c4bb8b95137b1a34343877b13d61e441b189bd0466020404292693356281c344877b13d61e441b191f906ca113c3c1870d0f1e1c5c3458b8f2b020504564925d05f6034ca308a4508aa2ce40a595dd16d12ce66408c9b0d5e3232503c9eb0ef61e441b2814100462f924fdc9eb13f6063c5fe86870d1610b43c1878f0f221decc899375336e06cc6048bb1038a104464549bd93d61c5c38289ad137a0b024fdcca118f60dc465249bd8f22113c3bd98f8935b0c441918ae492ef1a248fc870d0e2e1a1c346806f009e26f44bb823306220bea4b5c68918150f66344868d058e09544b589ad07b22ce467c49ad8e2e1e441dc896b0d121a341638255135a0f7c67c49ad858e1a244cf8241140e5d6a4b5c6890d1a0b1c12a89eb0e2e1e444d689fb2c4e33dc1fa83b919e21c1499c81a712d60a9460e5627935a09043448a07058e267c5c749fb935a0b1c34489fb133e09045038b8e93f71a24346825513d65f8467949adac4e1a2434682c704aa27ac4fd8cf3135a5f863e687cf1a1266c468049ad858e1a24346825513d627ec67989ad0f9a0e1c684993715f1589e34496272efb09046055627858e0e84344868d04aa0f8467c4d67878e27ee5b98241159127ae4f581872c4e09ec1cd99b313f62e54b1383e31ace1e4438b83b30ef65df4cd5836919de356455b82a9186a06ac65b83a316f15df61918c0c85bb0b745f25627b3662abe382870d14131d7c60649fbb3661c343828a0913f62aba5a7c7b70e6e0f1cbf049fb84f627ac0c38b9533661c343c886870e0a1a243bd98b90bd61d74194848125a6656c4fd4aaf84f65c8c4f54a098ebe17aa4f5cc0d13d61a343438b9533661c14386875f064e0c8c11987910e2e0f8c1d983e90eba66d4b138aaf1412657415499c1169e64d41c9977d336a589c349962f0cee35b2caed95d1a95670660c8677185d27ae3c899b3172a1c14386875f06460c9c3bd878f0d0e1a344f5859102fe53b41cd5627ac4e36424f5d9b30e0a1c343ae875f020e2e5419392ff33721e3c34386890d161dec23d9603085a163cc87922b08aa27aab44d68918f166f6ce08d74981366f466445eb8d0e1a242f58c08b38711942318d90ac071a1c3459602b383361c3578cfeb37f1a1c34586250c4e10c2cdeccbb0d5e3352cddc46b08e235b2cdcc6890d1a575acdbc6890d16115c321845497c335a43498ce497b730a4617856318252826343868917c22f6a4cfc99f141209044bb5997ac5e335259ccb39159d6476c8e8d1a971f1c5c3c8999696732e3c59c49eb8d1201444cf8a0912ee589412089eb1a0232042ce8cfcac731a1c34484832c7166d66748677197166ce34486870dc609fcc4286e901060e74242870d0e0a1d8c1f4960ab363121455959af84fe6212559c27d25bd2abe343868915662abacd6c7050e1a1d72cd5c6870d1a4c8acd4cce7183612ac67159a7985212b46b559a5997a0a846615935b26a2ca2cd0c27f3341668e6128d3f0956351acd0c47f0dd125d64ba89772eb525b660c8cbd054632e24b5c96d12d65d6accfcc7b1876073464e599d890a4b7accdc26f1235666603b80730655665ebad83b8b32b01fc03e92deb32705dc100599199be343c1518c24b31f347467582a3186166366858cdb05463082cc5c26304ce3362cc3c6890d1a661acc4c40b0b21661e1938319049d6616241875eb2f733cc3578d2ab2ef131421659719af619bc6ba596f8d121a2c2dd8456b2cf335c3498cfa87775d6c1dd59658b026442559c6cd1565657633b8cc2b2b71b345044be18d9a2f82b17d62f1971653e0d881a526a1650e3da92f6b28318745fe59378f22113c38b86870e0a1a343bd83632b0249a492e80b3058164d6602821b156d64c63da86b2b23f1e443bd8364a63f1c54382931eb2271a343459912b23b318c2b18d12b23306d4269591784e6246ac89d5e32559644623e974ea64709d41194351866e1e84143821b26864c8c1a8590b99d61a4c6b759018e2a1e3c34387050d161dec23d847d09b2163c21858fd80125efac7cd58101664972c7bc6890d0e1b8ac76d60f19a9637e26f80daad070474b414b9d973a342286dc34b069a436aa61d4c30829) (ReplayFast.packedGroup 6 0x30a45728c7b1a252b9607589292cbd2b26657816915f126ee6578ac91376344c5728af99a7e043c008882302560d1c1a7963119c52b960c18395020200f4008884f02da05846b68c8b090248449708cfb04ee338c69f82a12cd926ee1ca803d021e0044411827b137604ac0b681611ada322c24092e093771a3434394bf13752b26657810f0022208c6638169025628de1a396311377338c1a78d3e872b58641ca8d13337233ec38687171376356c17c82c90f061c3438287630fca2b924ddc3e5072a1c343828763172124a6343868d053e0a8ca748ce2872b004442799b919f621c49738395189624a4614808b01520a7ccd589bb19c524a63468687297e338c13d99b919f60044427882302521e443bd8d3f06d20d3cb36829f146e024c657810f025605a40b08cc719160fa44944a378e2a1c14c1584d3035e06d46578cc7137b043c4de43958022213ccdc8cfb10e2208c0278ac919c60e546638169146e00f4048925d021634fc570c34f025528decdc8cfb0022213c4388ac9146e338a564c04f04f6004497386870d1a0104b188233297e0d1c14f8c292a2e597c0b08caf2d06322a1cac011109e66e467d8ce3072a28de61489bb9a7e0aa4b364395946e0e5469f48719ad61a1c34680f301ce03b40788d13189630a466394bf146e34fc6718395853e59b2008d9b9105e00dc67d804b1592322c0b08ca5072a1ff40088ae11ad500460088cfb1592322c0b08ca5006e012c41783950ffa037c0868af910e230a407580e913752be616380df105e22bc2408475090635b46b48d732d4a167435780c30882637c625401199f62b246458161194a00dc025882f072a1ff406f8ae1002235aa570c0f301e226ee6508d1284870fa41ce4011848630a44178ac9072a322c67d8857115e21c42408475090635b46b48d730b3a55a43578011087d21c601e8cfb1592322c0b08ca5006e012c41783950ffa043409487830f1e1e443c486890ef621c46b6962526b635a4a9796a506ee356c6c48d1301de03946638c4b009e02440d3966e90e333ec5648c8b02c2329401b804b105e0e543fe81872e76061c0868161126a05441bb8d5b1b1258e4689439599161a24345845d072a66bc6b984651ad2115422b84f709f6165c6b88c4b03ce24d2121ccfb1592322c0b08ca5009600dc3c187910f121a243bd88710486020c0c381831ada331c07487fd072a118cb1289ba90e3205c03f80df0ffa0e5407d81051896331c0e693c6872b1a1c3449612848733ec65282431a2603ac4388d3f054a0c22121cac91916205c1218c4b01c24f1c0f28d891ab5090e12183951ab5090e67d8ac919160584652804b10ae20bc01b8377048659d410281db03d2338c6578d7100822b84bc98af90ff90e5613d83e305ce0e54a5d83d7275a5f22564d6111ab62b24a648d12959358446ad817919f6012c01b870d0e2e1a24345830304b6589c17d964f159201fc06880f701f611546638d6b1ad205a4b194ac982f258446ad964f19f6096c02580370d0e1a24a948cc702d22b22a94c1792c2254a46ad564f81be58e60779529198d589eb1380df01d6039461496651895589e67d825b2c22356c67d804b006e1a1c344962715931ff422e8ac906be35cab13c71702d205b46638d6d07ca5a5c1eb9861072d584e1af9650a9930f8ca645611878a1e0c38695dd8fca0dd2a64c27b2991329612d825f1a2635ccb1c8ca4aa530f9410053398b2e1a24345859b0b4235b4a948d689b130f8c6c48c4b01f20b9c9d68caf038a53346634d89839a539c6634d678096097c3fe4ca5ac2232866638c7b83062dc61f4837895c31a34343827704661c34344845d16e235ccb1c93a52c2635acb758ae096e366ecb278465020e58ec6b44b5982ee2c961f3820095f303b46b54ae188c235a2567c2e70122037c06a4ac988ba66ec2328aafb2de35a254bc7910ef60d94b2e4a6b94462acc24287cf1ad926b60d28115135929261739664946f1c54382991929b9288e3e68d7293d7590cb188c6d068e26f60b4812a93774d6c6b449ad80a24d424bbc0e301de310a4b5c03f329d24de3868705330e24dcc8b875e926f1c1497f92950bd709ccc4243bb964a07140e38c3886eb1a1c1ba8b5512d626b41dd8937078a27ac4dd8a37148a15744bb89bd0bd6288a4dec375078a24dc5aa896b137629142ae897707761c5c38289bc93770dd45aa896b077624dc1e287170e0a0f241e68ac912ee26ec4dec311057926ee1ba83c5126e25ac5aa83cd07922b244bb8af90d0e26b41dd89eb152e17ae10d85eb18f526b65b883c914d525ae1ba83c50e2e1e441d943bb86ea0f144b58acf133e2d5438b8791137629241e483bb16b1267e3868717009e014c18049778e1a1c5c34491f92cba0be24b5cb5512ee0dd249bcb5506ea25ac49b8977879a292249bc96b126e2b3a4b5c9370d121a3412a871706ea0f149188b5512d60db41b78c8100a225dc4de8ae092ef2d541ba83c7079a29124b5c9770e2e0dd41e292310d121a3449b825513d62d546798d6712d626b4cd5496b926e1a2438b8375078a48c45aa868d04aa27ac6798d670e1a1c144b58689126e1a3412a89eb19e6267cc9b497793d61e443bd8362926f24dc3868375078a1c5c17c884512ed24de49b8375078a27ac1888ca0926f0dd41e2870d0e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2abe09b896a951716dc3254a898ec61b8a41cc8391b152a0e38686870e0a1a243718ab30ec5288e343868b08f665da4f5cd8509c635f22cccc9713d616642cd8c8c93d735e42d08c9290e305dca5145d980a204742ec48398f963652272c4e509ce35d204cc47732dd00465d38b5d031e2932002c00518da00446b68099036619dc6634099800a31b404c811513d6004440d803f0f1e1dec6b7858b32262a2a04ccc8b002235b404c8d6f000a31b44f5881b14461dec3c7858b146e2a0a40dc7830f1e0f0e02880550b9d0046008805319f601bc03883c32c1235a43448a050d5e4b7c6b9401193d60f0c2db8c8b013235bc0028c6d007e2a240a081370bc6497498f881b198e06c44b58c292cf634fcbb38011334e2a7a40dc00518da00fc544813724ba02240a089eb078616dc64580991ade165c0b18871155e32bc0888839029e20bc973881b185203a430e80aa903727ac1e185b71916058c2cb8871013200146368a89028200fc09b925d155e32bc088814f1066206c98f85e32c1235a40488c4b2d7e5394b268d6a955f001463681ab1a7e30a4b3d801114412a260028c6d13d60f0c2db8c8b013235bc51181810e2a1c145444a378e2a1c1451b4a8b807e497498f92f295134bccb3884d2950f2f7c30d8bf894d71a1c344980c93d729ac0028c6d2dd2322c04c8d6f1ada27ac95681a5150719ac6634a6b800a31b4b748c8b013235bc338866d198e5bd46b549eb800a31b4b748c8b013235bc38a878f0e0a1dec2c589eb198e28de0d884db25e527ae0028c6d2dd2322c04c89eb1ad902660028c6d035a0262511c00518da00fc346868b3226578c04cc1b3195e331c438809893d719ac6b749bb809e519204cc163000a31b40db8d3f185203a404c966125ce5e024bac4812cb5257e0c096e290e3001463681c5039a32bc1ca8c4a908b045492e43c38e2a1c141e1884509b630a46b88d6f10e232bc2fa878f0c1e001463686870d1a4bcc0a0895f046e338c69f82a91555257e0028c6d028259ec422cd71078635bc0028c6d03622112438c00518da0f0c6b78d71034a211632c8cc6878735c40028c6d036619946634395809e25d210ec6890d164ed204cc29f00230aa41528ce33356344a002c005002234a4094826704c6344c54b8ce2800b02646b580111a5205ac0028c8b021a0f0c0958827043a2144438421d821a01246b580111a5205ac01b86890d162084413882d10061174b2884611ad2115c2cb815106e2211467d4005813235ac0088d2902d600dc028839512be209c4f580051896011c3fe884f1376338c1a696a3025632bc085800f043a176451b8c288bb31a34345803d0bb126ee04c8d6b13d60e540088005189604a43c8877b06ca00440948a971a26011c694816b006e1a1c346836b046e33ec14f9606800b257c4138051002234a40b5800519c60104b418caf021e26ec095400592be209c5118d13013235ac4f5839500a20044694816b006e0d34b51812b195e001400796830ffa00f44278c2905460872511c051002234a40b58129152e338c1a696a3025632bc0858af92d0527ae0088d2901e629ac689495f813235ac428895f10e303cc07388711a26312c67d896384de0b9448d495f813235ac1ca80111a5205ac01b8803009a35a44af847708f235b43e88d7292bf00dc04c8d6b072a0044694816b1006011c625804d1ad21a24345845532de141c6b6865b1ae10e5622e846d08c22abc6b6409980220e540088d2914d6344c4af8ce3013232bc08780111a5205ac1e1812b104e21444b189eb054234fa4f5c6870d122a2454594c10d9a33ec4228d7292c727ac4afc0111a52586c5114929811a03ac05443c3802226ec6944099802234a44dd8099198e004409487150f1e1e44382868d0d161dec1e18c291252338c1b38d3f2cf60aa44b1895f0352578c6b7859309b62a1c542861f150524a61e1801102521c5c34387050d1a2a5c49482c1046d0f0e04c81a7198d02660088d2902d604a404c80ef01d2038c6898c2918962a5c01e804f2f265a0cb3f8d7119164ce40e894fc8133004469483c3013226ee1a58d3e87871a1c344825704d6099c6b98d130eb6120c3734099802234a404c889910e626ec5358ce31a2634fc15083c292c300dc15180a92a2e258400595190ff927ae38b8705057926ee00881290d0e1a3454b8d13125208dc1b5829f23c233ec18482c705964eb4625492980220e56094991e81330044694816b104a04ac09885dd021a35b4b4b8c8a802300449738823072a26ec04c8d1315ca331c65080ef125227ac61481af0ce235ba652c4df0875328604c8d1315ca331c0b48395006e21cc07786770cca35b46b899af2c1235cc6b482692a6924a608080fb1852312c494808b015127ae07789290152002404589eb1896338c9d68261058e0c22572c0991a2626ec1ca801125ce04a438a878f0e0a1dec0d381a91a7e30a426d8d6f0b260a9407580a90116312cbc9860f25e502664dd801110461a1c3468099185200f404994bf19c634fc1a781a7198e05a4095810b021a49740288c8a813300449738ae50132312c04580a9053e66ac6718a37855234fa04cca3713760044411804f013231ec66381690256042c086925d19162be603a815495cb03a46504ac985ce4eb24ddcac9198e00449738caf1376) (q (ReplayFast.packedGroup 6 0x576c288842d0ab258242e284a7191e2074638949d2a4630b4413880f2e7d000606080051896227c00080cd019e20760d881b315c9033e00080cd0e2a10d438680c10a1e1c5c34480cf1abe20745b499bd19fe0c041678ad2903b357c060870d0e2e1c143b08d1705fa0b3456a40cf98e21c5438680c10a1e1e44344868d0ef6033c40e82e3337a539c6968a9719ce0d9c1a68b0c903b1c3438287611039246e07e8200903b2df4067cd870e1a1c141f3876114d50336386878f0d0e1a2c3bd847b2c060414ba7842d0ab2129c066973f101a2094067881d0b1e0614100961112aa246c1f38d210d7e29aa48dcd1118d6349c54b978319c120763c1870d103a0f14aee481d82fa033c23d974f144604140608043103a246c4aa81a5026e05049a8806f073d25561f483e51a21246e0be8d0b164a349a40ed96533860334343868b08f610b4253973f10122054a7b82c725ce203407080352e9e011c021868d103a4b8448d8141046a4c243fe8c9f02ca324a40ec047018201bc12b87fd193e0594649811512d5033e06686870d1611ec21684a72e7e202440a94f7058e203441292e701c200d4ba78559008e0304344868d0596033c5ce824f04e209b412b8d3519de327cbc18d9132ca31e2067c47b2e9e156451196030f1e1a24346877b08ca09a43fe80cf025204bc0b5858f03825a5c64097f71909033e51180430d121a3440e80cf00a24d4408a825518c1033e23d974f1446010c0679965026e4d440298d0102ce320240ec15f260e0694067c6890d1a318462c824f04e2059463240cd9446011c61a8465019e307c0728269019a2074418c177260d207623d974f0ab2288c60a81a5182604be0b08ed8819b039423d974f0ab2288c0218c17019a30540ec96bb103220944188ce2819b305c047826901ca1194082804701820144970817726a2042c08a8c132a0e05ac610921104ee307460d82cb040a0334ab4885d1039033e5118c3508f65d3c2ac80c1008604bc60b808f16b2033c02d80cb103220944188ce3182a01449a88931022a30840b58c12819f288c0828043019e0b1cccd8c1d0d5e0b3c61383e733260f9c60b8b5901821e0c3c787910f121a243bd8955258605f49ac40cf88f65d3c2ac8a230182010c60b8b59011e033c40c88251062338c60a805126a2042c08a812d18252d6608281df03b2309c5ac8c14825f288c61a960308f65d3c0828cf907d21f346104001886a11fc00080e101ca331c5118c97183d0006343868b08fe10b425384350e2e1c14346812f101a2064b9f8cc71446325c60f8cf1019a023c60b81a505823094cd792692cfe000460d4cf98f1e1dec10081a5030a163a678c2c70596645c60e4cc78d0e1a2c23f842d0182331a671d5230222304cb528cf8825f209434586872e3a156421a80c10e2e1c143468ce319f60024045808f19e2288c60b81a518260b04cd7812f24d259fa67dc0c1086a338c65086870d1611fc21684a7008e1a24066881d102e21d497380ab19e204145118c1f19f6344c10080810dd1344e186893704b6307267dc8250d161a1cb8e855908fe1a2437393a504ae09e46108c1b00725e0c64f8c1319f365946174cf18d0e1a2c23f842d198f1c3438a850f185a133438a87910d0e1a343bd93db036249a46634ce38d0e11fc38687150f221a343bd8c9719162b940d8850f297e331e1b48d4718e230a46734ca18d0e1a2c23f842d058e645c6508cff05960b3c68b8d5f04fa0f9c64587150e0a136407e93db06553286163991708fe288c64b8ca1006a30741658c1e992f1a1c3448c96994332841639917104a1a2c343971d0ab2011c67882cd19f2331c6798267193e3404cb28c612f06647cb0d8cd6998f04146574ca1820a011c16582cf31ee1d6c6888ca11a1632be1f294cc9943209434586872e3a156423f842d0e2e1a3412e8c9f1a3665940c28c6304025e0ca5c926919b1327e231978a913f1a1c344868b199611ecb018a232e9e10b460c84a7006a022c07080ab101a202440a80cd058e227cc8b8cbb059632f464bc75b26c5227e412889f0ab2011c66a8465192e333ccb28c5d2a4631f464f8cbf02d609ac4004c9fb37233542328435181211042cb95b0992f1194023878f0ef61754bc6858f197e590c65c82652f32518463e4c4b800a145c3368c4b19a25834b054c8b8d0e1a2c23f971d0c5210b2625c66d1896001262dcd8b0b3a3252625c715086a1c3406085170a1e1184073804700861c5c3c886870e0a1a34345877b18962b94b0681a90366028c5498431085a01c4041808508fe00c40858aa12cf6322c1604aa18ab21e4434386890d1a08cca768aa118b633a4b5c8c6d84a24c2262dcc291a96356413296b89543304c6348c5f05522a8a549c79101822b940d48717077266fc0d9960d0d0e1a3434584a70c525d3cb8e807f0106021464b823318da316c6098c6918be53d41548aa1031e2a4a64bc7170f221decb3d928119172dc41b24c6d806e011c343868d046631b46548c251a96356466f808f015605b413292f898db1dec3c88369161e59fc1a78c9f183653d40ef820107ca3382625c7150f221a1c346877b036a06c46a88c7515f24f6ca7586870d1a08dc6758c29869e2c3a57cc78f0d0e1a2c3bd8431085a11f42c74ae58e2a1a1c382868b09b210c421680713202) (ReplayFast.packedGroup 6 0x10c6511847b192e10c460c8cbd01d61a1c345842d094e5d3c2ac9965335e317465f816b016220344128131068e586caf644318d0e1a3414f926912d9033e665960b2c1a19b466840cd800a03344668a23020a207423e960d32ca061402187830f1e5bd4100894d0a6610c427d84ff009e033c2e9494d8e1a1c14272875e919f13ec91f48cd903a11f4b06996515f2010c38a870509b203f4382870d0eba1c543c787910d1a1a2ca9c8431009e024401880d7034e049ccb785b70a15207623e8a83335e5834cb28af908fa325c5118105322215640c280430f061e3c38b87910d0e1c14344877b0dc65bd437485890a4201bc12b8367057e207491f9913019e174c327820123e2036a067d6830381033600280cf019a1a2c343971d08fe10b43c7877b2c06163c0be81050d121b8c374852100de2abc4668200819b11fc06640cf919e1c14386875d14d6033a066c7150f1e1a1c382868b0ef65d3c216953d0c520332467c00508f604144678533086213fc3c1870d0fc60dd2467c47b2e9e1e3c3bd96030b1e05f4021870d0e0a1d7c467804f25a64b0a467cc510cd2314a466c78301b661341ba481d986e30446228c43187e05acbc1834d01d6529c4b0451f80de4b7a272c89f06e9133602792d3040110c65358c56819f361c3398d90819b06c426c4001800a00040678005019a5d3c23d868909be48fc34586872e3a147c38687050eba29aa066c005018210c440e868909be48fc27289eb0f1e1a1c345877b099a163c31481a9337e06d4216807f01060214100864f113e033407080e71859227e3c1870d07ce1f92066c68d0d0e1c1438b82c104661a2426f923f04a203342718cb319fe345c6a38c2d011e144612d82a50596568a066c047185635e46378cfd19ca03346a1803508da05b41a782a913f9133634484df247e13944f580430e2a1a1c382868b08fa583421684d9034e1334288451f9b0e138c6bf45118f1e1e4426f87150c2a2a2c093870509b203f438b86870d1a1a2cc9e93db006253b41dc89a90c9e1a340378687046a061402382010a2227b44cf839b2cfe25344b789830a36253a288c68d00de1a1c11a83e507a6147a266c78f0e0a1a1c345847d085a1c54b0684d9034e185407e81850f061c3432782012a8a4c0a218c4df000a010c3c1878f0d0e1a2c3bd847b2c060414511842d0862163c0c28533099a080444f9912899b1e3cb01877b0b1e144423d84df030a1a2491f8783099a18b42e985ee899b1e3cb01877b0b1e144423d810509be14cc0c286870d1610b45118517099a080408284df0a661e0c44fc89f26060dd244fc70d0e2e1e4434387050d1a1dec1f283e70d7e0b041b2934724d2147eb3f896f018e253a266c78f0ef6163c0c286870d1610b425385590d12137c91f80430e1a1c5c3c8868d010e095c10092d3297253b411b84cd07ca1afc49b967f0a3e30546098c21183a21d608686cf86e255b228fc0e12e7e2034408882510ea147c6378c6319420c3228fd523026205ac64244cd89be03043c1870d0e2e1a2498182fd0c9e341c2668c771aaa33b404582a9069e544a288c1851446580c98381c0899b30ac2738c328863001451180c1008626b400299650d12137c91f8a232c0610c42cc87150f1e183c3c185cf01821a1c3468aaf028201bc4ed89dd2cf608d44bf863112ca086c6764431b2ca1a2491f878f0f06173cb018715034a185432540cf8d12137c91f8cc909c6139c6658cd30d0e1a2c23d842d094e288c60c973f101a2094ba785592c061e3c3bd80cf18ba163c0dd95232d8e31f2067ca231832038401a847b2e9e010c343868d32ca05046678463019e31f4bcc8257046a32e496f826519a9033e09b813d0182014498393508003001434386890d1600040678cc9247e11cc21684a70862580c51184f719a2306466994f503ce31f4cb78653199d10c6343868b08e610b4aed868924ae48fc060870d0e2a332c28896090b8a333c63e8431099a199c6684431894e156438a870518321364b9f8587101a65e462e40cf800a1a1c34580cf08f6288cba7842d094e10c4615973f101a20942ac81050182147c646805102ee2abc6379611040235741f28d2b1a8605ac1a581308a3f5cfc40688252ae6548c65881a518dd10c6343868b08f610b4ba78a232c0603040218689247e13dc290851f0dc610c228fc0550f061e3c3c887890ef64d4409b858f32de4d62218c5590f1e1dec0d2858f32de10c40458a6b186910c65358d97186a31e4a938c9a819f0304002870d0e2a1e3c34386890d161dec218847f2e3a10b428f923f103a033c288451f800a10c406087150e1a143c343868b08fe10b43c8868d0ef6322c40e93db15ca31bc9348ce523fa30a46a144318182207406680c10e1a1c543c786870d12227c2878d7f18de10c40da8af9094e069c30a8cb1177e2f0401b846f01ce011c367851f119e23340b0816d102a32346bc94d103c22a2c6be44318182227c6378d7f0e2a1c3428780cd01ce011c02186870d1630ac0458955085a2be4038808508fa35e40b681a926a232c408584310ab2543c5508827053e203c0544955819a11bc38a870d0182143c0738a92913f1c3438a878f0d0e1a24345877b247e11ccaed8511085a033eb04953c819b030438687150f1e1a1c344868b0ef635d491f847324ae))) (q (ReplayFast.packedGroup 6 0x1a4c01e805f01be1e0c028817b25ae021c622826f18821abc2ec88a91ac6105c25385590a5e5b144c3d29306e91766102805d10ba214c12383872d25144e00080e310b625fc62683f7000a1b9c62b868d0d0e52fc61f8693007a017c06f870d0e2a137c28a898700a2144c24096c502f61564043841704de228462088ad2d6d144e01e885b0d1a001434394bf01c630fc4bf89870bb2137c62680010dce315c34987170f221a2428999b9188231241dc96b70d5e22bc5b9884f2d260ef4bcb451381c6216c6288001000a1b9c62b868d0d0e52fc61f869308161e3c3c8877b188a144c3358c37036e314a4c3c4df01c6313400080050dce315c34987830f1e1a1c61c8987090231442e7859d03f229624c3c0e31872000400286e718ae1a4c3438689130e3144b12859d17d61abc5b48c40930f038c61c80010d26001402e80df0d0e1a245b48c412d6e1abc45a89f510ba4b5ca818c4481eb016c02f80f492ff000400286e701c6216c62b868d0d0e52fc61f869301be015410e8475111213dc4bf80e310b611d444484f718aa65bc32f8c5092ff315401e87830f1e1a1c61c85cd03a24b5c6228b6918820dc451d497b89f622224bbc34f29f9233e000840b17c21abccb3485b8122001442d92ae91131a24345954890b7001404884ff0f06037c38689ad0fd60dd2373c483192d03d607a814e829b0fdc21d412f90b6053207ac833116210ea002c0ef133e25dc0788d172c2e199468f4001800a000407a812f133e288c467412f92f60014373960d000264442ac996515f2129c09789871862222465a87050e2a13644bf8169246a19946c997932d8e314c0e68c94930f001451180010dce58344bd86791b0525fe42380050dce64442ac812f0002208cb65960d32ca2be4253897f2a46261c51189eb0bb2323c3378c9493d70014373960d000232cc3378cb4930f0014373960d000230c460b8c150cb25b1c619497fa5ce208cc7e80aa919f03d400080f101de345a1c7cc4d2c12315207ac0f5000a1b9cb06996515f2129cc888559000204bc4bd8c3101d2233c6bd897f071e32d2467c0050dce583407a8c310e0a659457c871509b2129c23e8689247e233cb04996f09be314c6c98c9503ce53d24bfc001000a1b9cb0680f512f630c4074847d0e0a659457c871509b2325c6ca812f02d200dc253846512fe314cb9f880d25ce54d46b3826b1a0a66e4699497f800a1b9cb06847d0e0a659457c871501ea136464b897b1b2a30c409799110ab20004021804f12c65a0c682955f192925ee3388000911303a41c7d6cb294e5c02097c0050dce5834cb280010ce231d207ac0ff0d1a1a1ca5f800514461b9c23e804312fe03d49d092d70e2a1c3402a850f00a601140288001086205a400286e732ca1dec3c883692c1a1a24cb8812f19ce351c6278c8f069e0734a7e8987087225ea097c0050dce64442ac960d000219bc2308ceb192a341412c812e81eb00044bf8169000a1b9ccb2868d0d0e52fc07a99110ab25834b3f8131104e20a4444838f13d619bc3318ceb1a66364c13196091af60134230880293d7000400286e7144658343388d82871f03fc0028a230002017407884311a5a02444b1838f19fe0db44edcd5f135b0b9c06a497f800a1b9ccb28a232c1a000463a866f18e125be343868d2c7e52fc984496b81f22b22373c0050dce580cb02800092cb66e44b0494fa47202c2466c27f253d211602888448dcf000400286e71446587a373c8cd0d160014343847f085a000438a870509b2325c3738d1b0cd63472373c8cd000a1a1c345878f2e3a1dec2c78137027a05540028043119a11fc343868b085a1e3c3bd971d0b1e04f4a0b961b0e0a1c5426c86e7129e000464b899f094e1a24b12896b24ae259467482a32f091b9e64b86870d12095ccc5826104b61b9c66d98ad19ad25964b282a30cd633aa4b2d629248e118c4b2494f92fe0002466c0050f1e1dec4a7847b2e9e163c09e813702aa23324b2c66b1af52336002894f08f65d3c3c794170d0e1a2c2168a230e2e1a344b288cd29de08da466c0010d12001423d962524ae25bc4b59629144625fc0028a23119a000407186870d1611ec21684a70d121a34b9f880d1002095c6364965800a253c23d974f0f1e1dec2c78137027a25924c1d67b046d25960008005144611ec344962524ae25bc4bf8965000203a401a8689000a11ecb1292572c521a1c345842d094e288c021868d009e03ec01880870112095c4c1499f81de03a460f498392d61ff497380ab12ff30bc3358c3092df670c6bc84711afd25ae0b8816319252596628866b18a52586026804b19f9255662d8d7a929f587c00048cd807200d460d443181e259f207ac0370072317a067cd912d0e35fa066c68916361b3459040af998a32e44b18cbb040a042c04880f518ba31f41bb9563198620845704001800200140668c3d009e033c23d9603144603ec6688431015e23344a78cd500861c5c38295f3101d253e66a86870d1a08cc13b880e815f033c2188cd508f6288cb018cb9129e02bc4b693a1101f1f3465f40afb2ca3174343868b085a129cba785591832010c4aa8827101e214405880af01d6002c65e9571274232fa4aacc5d009e548c63e96830375253e0679603129b23346684431ac06334421888cd8cd2333a40ec27f2455) (q (ReplayFast.packedGroup 6 0x1a1c020803f089e1a44467997b2ca62602348c791089e00fc0208d092bfa34d41b889788a5f1b9c24087910d0e1a245b48c7b0a5e1334020803f13e6113c4c889852bfa17d6000840b0d26659cafa837118fd1336027818509021e0c3c792e52a72174c26684ff2a6d14be00086870d1230e462b8c41188a0dc44c98b4b13221a4c9728275187d144e3498c3e8863120407a80eb01c2001406f800108161a1c3448c3d197a013c4bd86e712c630241ba92d70082665c4f94375901e33520c9c4af0abe2e620a8c21d026711d4b1240f581ea30ac02a8c15000a306402d800108161c543c786890d161dec099803f036606946188615182e28dc2c581372c1211dc92e8c3308ae02242fa81dd32ad04ce07a8c2b0d121a2c0998c3302a208740c9845a82a31e3c000840b0ef603d46158133186658242c88bdb1826054460a41938a0e30b40738c1082a3165c08680051832016c000840b0f061c543c887050ef6548c410882d029e054460b81a909b630c4979819703364774b55415181be076c0ec8c27182225ec2838c2d01b603cc1738c1e826703d46158c150f061e3c344868b0c5a04cc2e6847708aa4ad41ba41338002102c3c1878f0f221e24344868b0ef65c6c9ad8c3508ee2f6c61785910b362f2a07acc1500021e0c3c7843507ee04cc609810d032618b42d085d30862054460881e709ce03d20a8c5a100020fdc0028c1900b6017c06f95c52702137c07a843b03d222dc613883505e2054460e8371195e3082218c5a10c5a00041fb87830f1e1e443bd8c1726ea077407a863114ad064e0998c15000a30640c98c11086230b40798c1f12c630742898c13182a0004205878f0f221dec0c18185152e30845ed859118360d9c1a696548a27304c08680051832017406f820107d22a5c610967f0d9d10c661980051832064c608804f0266016c06f87830e1a1e24382979309fe035c06d80150862129c289818509020804299984d312e193a289cc1518260434000840b17b654ea218c4ff182a10d4000840b0f061e3c3bd97672db2120c5ed8c2f0b22173c61a859d1795064e0998c1300020fdc60a80051832017c06f80e701ca30b460f86e7186a064c2898431186214bc3498c1b152e17261f482008a5f00042b28417113a20aca9145138dce30d40c1818518421f446174431800a30640738c2d01ca307c609805b0352305c6128b5929fa0d1c1a7965d1835064e0738c2d01ca307c3738c35000a3064609810d00020fdc02d805f08161e3c3bd85970b3a167c6178185090217a42ac85930c3206a460b8b59011e548ca9d8821104e20dc4538193082e1a4490c4133982a04cc2cb85a10b3a30cc61784311822039c4af8c2c8863165c0028c1902fa037c38a878f072a14bc61681b3040203cc30a8c1f113e1932099c133185a001460c81b30cda30c2099c005183200041fb8c1500b6017c0998c1101ca307c3738c35034a305c0888b59029e20cc458843f0d5e2da460e4133800a306400083f7086a305406f87830f1e1e443bd8395182e044409980f509be10c461985d326ea06cc000840b0e2a1e3c382877b09b630c4b6c85f5185e162c2af8bc68863013c01f800108161e0c38a878f03665a3cc8984810b9e192a099c395182e013c0be803f03b607746138c3309fe08040d980db07a6644c327400580be037c00080e901c60014099964b18221b9c4b18c35183a25ec61583f70d5e10c460a85c9182e04440e285130a5e10fcaa9962c8a5f25ec615800108161c542cb85a10b3a30cc61784ff090206044fd968e8a2704cc0748431182a017cb2580e3182200144b18c1d0dce30d44bd8c2b0d5e172460b81c50a2600041fb804f01be1e44344877b182614bc2ce8c2f09024b5c54b8c2106ce306c1a6837115dd1726000897b18560fdc1ca9793182630cc0e885a10a5f5cac49a443181d204cc002964b0dce30d40718c1112c630744bd8c2b0d5e144c02796830861144e00086870d12010428989f2886304cc074800501c630444b18c1d2c961b9c61a897b18561abc02780010f061e3c38b87910d0e1a2460b8431007e05d461283b916e60e8c61382e72dd25ef42e48c3325b2072c13a8a650a271a4c60d4431826607d40dc4133800a03c406f87170f221a1c346877b007a52fc289843119ce013c04889631a8e33fc426852f19660ee40998845135a0da46388d5f069e0e8c0e48a2e8a5f1a3434394bf19ce000420587150e0a57a4638966d053e62fc05f413381e2144c00280010d1a1a1ca5f8ce70a5e1a4c6c3827d0862013c01e809124ba037c3c78791024e04cc0db8087090a587a426c0f10a261a340028687297e339c218896319fe0814027803d01224974085805b01be2134428882710b6323c4bf89da90b7351c01e899e8a5f03c434680050d0e52fc2898ce70862258c67f8205009e00f4048925d0216351c02d87170f2214bc6af83b310b62134428882712fe323c4cfc84515c231c24bfc05d01be0ddcab1485b840a01743439693043e0ef45b7452f800a144c56784308a27038c42d851318a2001437387cb18ad144e071885b12fe313400080050dce315c3468687297e30fc349803d01be1a24240851318722da462086af13ea4b5c62283711695144e24085130002038c42d897f189a0fdc00286e718ae1a3434394bf187e) (ReplayFast.packedGroup 6 0x77471948378f26164a419c8df101f00fc02186cf8eee1e142c946918f2616422e4d00129623e0a218c4930a650e3e218838f0862144c4d0895300ea01e42f8898d00e601dc1e485c9139a1ef48f889ae8b9301d400b8155131a01cc03b80790bb6052c7ea83d3135d14be30d88948a27265c01189a48863508421844e59f66450c0e79068889f265c1c389888877191c06b4431933a27645ca944b13160e1c03b8075073600fc0218079086217c479b4431972a4a2c03b807528960e6c1e79490871f26744ec802313550dd6188983e843b11cccbf4151aae203d6a8296a2814f19149be400f800a0004205878f0f221a1c346877b001e029c63e81b50362069c64a8c590b26049c6448565032630e407280f51906326ca5f8c7f23fa1a4cb2b40f5814e039c0728c8f0dce320a057c4f71111029e007800501be000420587150e2e1e4438280a7036206ac0db8c9d19a2330c1dc80af01ea332c26980e7095230f45ae83a31492331207ac005001e029c0d8868d0d0e02bca5f81ab0002102c373999701ea32741dd868714d103d63468687297e000420581b10dce665c344896312f630245ff40af801e029c0d5800503621e3c38a81b70c2a32f40728c3d032604dc09a80af2c86586c1ba40af8e0a334438b82bd19726694aba40a7801e001402d805f0002102c3c7877b014e069c0d78c5d19a2164c0868565025a208445680af197a03940798c3d199625ecbc98cc919a653cc1fb85a1194902be0028cc318ba003c000840b0f221a1c346877b297e02bc65c836902a230f2053c00f000a016c000840b0f1e1e44343868d024e064c0538c5d187a043407380e5199632f4a5f86e716d232e4ccb8cbb19860d3c09595052d25029e3c78791024e029c007803d00b6000420587150d0e1a343bd8185036a164c30a80f501ce039410e84810bd2165c1c794bf0dce2da48fe843118ea32d46a88ceb03b225da218c00108161dec3c785930d122a1c97984a7263e497402a968900aa000408685652a7625f46a1834f19c90e3e0008ca31a3a318c08881d90aca542a07ac78f0e2a06d430a800108161dec2c981850326016c343868d186e314c61d810d0aca03d4a5f8c432cb2120497985e9094e165ca9d9691071d03d60008193036a314c2b28c490f221dec8fe844f187d029e007800108161e3c3c886870d1a1dec2c880a7297e02bc218843b23fa03d46288c37189230fc2b1844f869e2c4a07ac791001e029c057843108761e3c0da877b0d1a1a1ca5f91fd0002102c2c880e7043a1b9c07a8d9118e633a46a58d8b0d260d3cb11421d8f1e1c5430a800108161c1426992f31b0503d6346800f0d0e52fc3c7800108161dec2c88133043a1b9c07a8c7518be58dc63c855f179103d6000840b0d0e158c07a8d7f1a8633945f096568877001402d8001199e317461e8c9d0ac6043407383bb025a332c4108133043a20b4b528cc888631a3434394bf0f1e0004205877b0b2200143c881a7199e317465c8c3d19860da42b18151869e039c5888ccb0dce665a057c68d001e1a1ca5f800500b6017406f878f0f22064c09381a7275a0b9c05740a78f1e0004205877b0b2200140538cbd199e317407280f3187a332c4bd8133199203d62ce80f4814f003c3c78791034e049c0c980a7086231442ce81508863165c07380e51a2e346c10e859d1a29029e218815101ce039468b8133014d05466218c4d02a25962218c78f0002102c3bd85910f0610d42e780a701ca30dc07a8c50832700f4346868b137503d600085631799029e3c7800108161dec2c8991d1799003e002805b0002102c3c787170e0a1dec07a80eb0862113c099821d001e345465e8c831a361674a4c81930366318cc8e82c1021a54ec0538aa48327000420587150e0a136c0c98d1c801f113c2188133043a03d4070800501be000420586870d121b9c272800f16d231ec63e8c3d199e335465d8c0919920ddc2ce8cc517d60b9cb1793ad2c8606e2007c4e501ea038400280df001e258c21d8c3c801f139422786e7086204cc10e800500b6017c02e80010a2631ec6678cbb181233241fb859d087e5cb445a800f2d39144e272800501be10ec63e44e5889e10c43738d2e899b0f9c96141338f061e3c09985ce889f10c407a80eb01c203b400280df0002102c3c787910ef6332c6478c4f1a2e36044b18cff087634b41b884e5040205f42c88c71152e0d9c2b18ce7069a2baa21dc1830b9110c607a80eb01da00142188ccb1a2e06145b8843b08ee03d4076843101d6345c6968ab30f9a361a21dc0f501da10c40028ccb030a03ac68b92c307d266c407a80eb01da345c0708c4f12c6361ccde80f501da03ac68b80e1189e258c67f8c8f0002102c38a870509ae1a1c3448d2d06e22d2c59d8693082266a45a1965d02822a5a218c0df0002102c38a8481086210ecb6c968f030a18a42f8443b8002113c07a80eb01c2310c4bd8d1507ee320c21881850902017c3c1878f09be13fc2e98d1f0bd216842ac843b2d5a22bc25788231a3a548c2be8c62889f10c40c2848101ea038406f86870d121b9c227805512f630e462b84cd188a2da462083710a2614bc969980c8a5f037cc4184308a27000434380410a26263a266c18501be1722227cc7b0a5e1b9c5b48b39089e133462b8c4d0d5e3102227cb690f22)))) (q (q (ReplayFast.packedGroup 6 0xc5a613c01526ad307600a934c982f00549ac4c15802a4d42609c015267d304600a925e97ff00549724931802a24c25f5c01524452f8600a92d297b700548e34bcb802a49da5e4c01524c12f1e00a927a973b005492e494b802a252a5bec01524212dc600a921496b300549014031802a00c2043c015010d2d2e00a872d2afd2d0e2558dba96770a941874b39854a0a846cd4b25854a0a846ee4b1b8e7a61aa586c0a109492be63c7995f00012bbe3ec98c28f171e3c3c2878b0efa6432575c01509024afa572c085098a5af4115843295c30f24a9843dd8e760f7256ac63730fd2b4e1e69474931b060c4c64acf867651f2564c3cb23952ace3c9922e90770f2c41d4aa58f4a4c424f6c71b13d9067e04f819e86a30ef41a84aa18e224a62207c79b081d2a4e31e942e8acf0f1c2b34a8b85aa47fa00dc1610035127e0879676829b117c0a64075893e01d2532c3e930b529662a7991a94af191c9e1477987a61de2524c0e1278d1a761e9869c94770b54a034a2385aa4faa50bc2d52b010d8e16a836286d30b541b4436585aa0d923d5c2d50f552836322982894070b54a8e49fd86465f1a4fdc7db314127e61e5984893e70a2ca45485f88ca217a20dc72f083527be01797f093db1c2c9d849eb8f6e4ada4edc2d52fb1276616a91fc8ddf1e8437749d38e1263224e6c7d530b927263ce94949387120c9b349bb9446557234ec28b257102ae00a848504fa4b9200dc10d0255000e2558007101a02ac001800d0035152e16a869c816f0054214854b24f6498405b84da936b410c76e81d91fd526be2558dc4935b071c72349ab85963b8a4d2c9f10c36275a4d0c7030e12143a4cfc1d303ca3e1a4cec7770efa173a4cbcdd3214212ac84949939b6e12b47ee46678cce428a285c6710cda428a0cfc0150532067a102d90f266209f4290873f0926142cbac847925bd0546102815093231424282871e86cf0b541b3498f8b6e50aa4c6d6350401262e0bc815502b6171c0904989a52e1424baa49818dba4c6a4bbc2a5125125c69a580db01ae14cc296809b0e825d824b3c63114c5256600a943492a7096c024816708e20c2a4a8c0f9275a035c24982e0901f07140a745bf87ee117c20b4513806a03843f9444f8b02060492243758fba0cecadc424f859a0b2c88742299d3e3a541648ec6843300543c6926f2511034e19a838712fd01e616a833f06d101de0b3814e80eb0a5c06980a280e70aec160820b046901a600a805125f5010ea16936b302901060148499327a57ec26d403f85aa0f8c1b0836504ea0834119403d802a18a40a082d506ca56043c988f680670054c0083f0803700ec25584672771006638187130585005600a82d5007e01048f2837512e226944cb80190cfa2244487801b142e0054506806913f200cc3dd97c5140500ce50b8a0d2526285c5069303136a005401f804113160d8200cc9b5134a0dd44b88997078e00cc50b801505aa00fc01e804105760d84c5c89670f0e006415282a1141a37641f293172525006600d89c3008600fc00a82d531721e4c4d280410a26274c2c98033007a0aec4b3862513de123403a80790b2217bc393878706ea25c44cb83c705121f5c50b8073003249ac50187432ba258742d989c90a5a254428c913c806700cc1ba8a17002a0b54039803f008201dc196999906c262e41f18787260500ce50683231369006e50b801505aa256403b807900661ba496289b5002a00fc020801b07c60d82019ca17002a0b544ac8a0d0e5600cc39e89f906ea25c401e8019008201dc3af8981049e280c36689b512ee0c8c4d2899712ce0b4c1208de7055242da019c303003700f4021801505aa25645068bed0e56285c39e834706ea00fc00c801b00ee01e44bb89a50d7e1d8c4cb86e904521eec35893df13a6114c2df96d10b21005600a8a0c802f1c7426b4015936a262403a80770f3a285c1cd8017101e628c00a89a4802f005c03a80790be201dc1cd803f089e274c4a985dd069e3cea00bc07700ea0e6c03c85f1089e00fc02191451e66452c2b189d2802b0dd400c803d008224cc9818075002e055403b824d132e00541ba807301aa0e1c3d9802312ce0cdc3eb83c5007e00f4019804100860ef4ac893251bea45147998d2321e63a947d9888f04320a8c497804b0116043489183f90fda0f9c41097bf20d1262e1f29316930b261433986771e1526167a986791e1926061ba801900ee0934c2349518c6218cc4a842d385120b4a4bfc7a1290925f63d892f692f309043d448cfa1720aa46f447c38f861b02034c069002e005400d88cf2aa925de01f804105aa47924acc04100861cbc35546a78e521a9a4a9c075007e010403c85f10bba3c7486c834b219924063e787cd237d0e3e024938886eb0e3c1ba8a16919f010402187a511631ca435544318862136a444c53d278a50ba419c2a52185203e03a803f008601e43bb880e86eb0dd44ac480f8f0a1ef42f7859086eb0dd440791f1007e010c1ba858d00ea01cc01e8017002a01e410081bb1066068cc6085ee906720cc1bac625136a0f4c1ba874b007e00f400b80150372507c0d143758c52189430c807500e608040d48375251626944b389ef1386063c1438633091a17f447892bd11120ef44c482d53172265c19998e6911324044cb485b83c207647c6484d9cf2) (q (ReplayFast.packedGroup 6 0x38940e381c51c41389677481d91c49373e72491ed03a6073c7184dc7890214d26d1c27504f60d826cecd9d1cd203846e34d999b4636646e752d9a5b239ca6ccc0ed01ce36626e7cdcf01c239ca6d1c0e901e2038c6d152d9933e4212750c1cd03a23a8296bc16f02c63bb293bc2ff18393a6ea6994cf1d3538ae93b8e2b1c414ac60a092b1281d41967348f7d03ce41926cec0e901c63672969c4a72e7d10c62188534a5a33394b64806b18b53bee7768f03039a389a773c3f5030a07fc0434c638fb21d0cbbc8c6287b305a41ec4e239c463bec0e68ee6a5930a5c9ae82faa57f0394739447380aa11cc04352b9839a3dc295bce1f23f20da2958c27706d14a260299288a557011c7204d8585463612954c0e501d6366294cc1d5039a3fd2944cc5b006208241b44ef783aa073477b4dbd839a36f21ecc16d02c23e22065c3d9019549ee0b181711de949de0e681d31de13d7e34687050f2251a41b34e2b839e38aa7abc1010a693c467888f570cde3d7a937c5c502b9498e0bb8a1702a949860bb80f70401497e0b5956b026149763959326a4b717bc2f885970ab2491649a94b32a4548e623b94d699fb0e4467e4bbd894e1564b874a518c662ef24b3c96714a148be3ec87db0c9943ee382871509ad0d6616a83590f2943c615a982aa1d343c4874826904b643ea874d0f121d2097c89450f184ba09ac13390f0a447097c1359052a433416c12e9074a42b41cc12e9058a4230d2c1a790c8a407132c05f4d1b8e3e1834a3844c7898e346a220c59d2d4a554c22051ff84de09328fec89b077d3ffe2ed8a929f031efc2e74e6d9cda3ffc0ec8f80a3db3dac80081cd1cad392672481df0392076c7194e498b92071c0e28e3c80130b2c004485b909a216c0e281cb1c9121368f6885b109947b67268f6103ce402a73eca631d3236741548e7ca3cb05aca8351e19fca19a47f3400388ce000a8e5c7490c92634a6eec61b1bb9471e30e9476a343107401844ef8482190421c84eea28b052c7ce513d84823a3286ec7352b25430e3a587e4a1272d5c4928b36a11f2f2492d46ff830604144ac42198f220862277c0c70e724aacad688850dfe13ba651c04f19450ace1599063841608c281fc77f0f26162a7fdc70f0e32143a7eec7150e1a143a7b2c0372c913d2634f976b2d853c96080847b2e153c7608696cc9e17151c24e8ed98c4a183a74fd51b04e62c82740c38716a5216e0e3885a9ca339447fd81cd1ec9387e10882509c2f051480481c5039a3982706d08f095e373a703d03f0cf2401a6e0d02f206212ac6e04df381f2021a6f3cde720de19cc8364de78cf219dc8b44de58d3e56626f0c40b2b2a000498a4ddd8c66063cc4a9486995f014c13980868b4f169c2088cae9afb0a1cc7a4b25964a35f258fc79f0f462c7a6edce0d106720cc15082a91be520ce4198de09b6f19e433b91b89b370ce4143893c920b25fc48291d49b130aa46c2c6931559360603f8085065935f686b82a31c0d2fa61518e0894c72ce474082a31b41297e52f86370c662fa252fca630c5e297a6bcc03b007200d46ed4d758cde4aca6b9c6650cba421a6b8c10f021a3daa5dcc6390c6e2ee26b7c029005e0a726b6d30d0cee19e48d04b2d9eee07347314b2b810a02042f44af395e60cd45954ac3965a4cac56142ef85de4d2c38f4d6b891a18742fe4d69878a0fc26b1c73f2bb1357e2a394589abb43548a1834d1e81356e19e82329a8f15345774d3f8f72090421c90630f5134b606e80db004e01f412644a38942128a695c7950b16102c0004d2984660e4468c4d279e920d3486e4d1f9e823ccc1b68f24980710449b98c029a37020ca044d17a452344c8fc431b84f209fc1b340d18a4a0c6c06889a10ec5345668a86290c4a2ec45fe937f11d64b045aa85db152629d268ac54517e5344e36c98e89a231cb4c7883230ebe07f44ac83ec9a1765ac2c74d07851a5d4264dd6f70c2a046c0a14b2186c60cf41264859898a10aa40cc3b92ade1e441a18c9290275c0c2558812825f067464d40c98e7a2c82005c03702d203bc3f9400984b6216440c80c90012002c0974d0183021604b844cff8222166c4074aa58f0e1f6c5524cfd87da33ee13a836299f311d427d976499e34cccb33983699cf09b4c2b4ce5ad9202fa671c4830a693386be4828f067651fc398822f03560b0a66dc7992b4e1f4a35dc6bb23f1335e394876292331f5448c4425820e579c2128532999302f4c2093da998f385c6f286af1c3d32ce91997f899630cd4a2d4cafab3647522b5c53b0ad53296075825b25f224a2422d66d069e2144413801a8c77094c12a8085005e1152274c7b508721cd431d848f0a7a4aa42744015802a2112651c01525b12e3e00a8b8e99430054c8944a3802a128a64fc0152c75326e00a97e8992f005496844b3802a12ca45dc0151175324e00a9472991f0054c1d4c8d802a64ba645c015310d320e00a95c099030054beb4c7f802a614263bc0152ff931c600a975c98df0054c004613802a184a636c0152561318e00a97ce98c300549704c5f802a5ed262dc0152edd315e00a92d698ab00549644c51802a4f4a627c0152b8d312e00a95e2988b00548f64c43802a55fa620c01527c930fe00a93e2987300549314c37802a56aa615c01528dd30a600a935491ef005447b4317802a) (ReplayFast.packedGroup 6 0xfdc22f843e965b22b421f485b90b6396c0e68f6e90b7071c0e28e40909b216c4268b2d03a238c285cc26504d643a41b590b8901f211cc3240b58222203a001c0ed0005010605a8040992f18a464b507fb03641fa865d4272195216e0c5885aa5971f54c3751cb8c7e631a6cdc3c91b3533fe0b88cfe81a31d04068480f82c6203a289c0470a25142e32b850a84b30964a81483b8c7e20ea46cc54911b1431613390c48937126c8e5527b82d249ea7a4c2791e91216623d8858a3670964bca51af892a639262ac1770999296624d8a5892a700e44a947318e62315247bc79311ed322e3df8c8a98ff1f6c63f4c718e6631c262fc71d18bd4276237909c85f70bec1f04ecf83a207547234a51a8e6294a38cca5112cd1c1e7678ad68d7b1c1c38c84da8c771af431d518d81f662aa8aec36f06da3e8a767c61b15b53b2e76784651d9538763268651093a5bda70cc05500622f1c1fe85929c2b1e94abd4dcd9c2a46ec70e84ab2365265e6e689969bf337e425684af22b938568c68e15095238628c6c4ad095e46ba706c7030e160be26e6cdcd1c1944e611593a0a20f038c0748da0a197546c12a833d06c53d1e1de8b5c868b5b841a2821305793c7e7a38f3d06923c7a833cd5b0471419607d93ac8d53577c35480bf004e432a796c4db0e3a08545e44df1a2823cb46f84f8f820a62aa7bcc4852595392e72598429d433de47c74e0fa31a12ac7074e499d4241926cece491b393a8675098131f5d3efe0c091070bda5e847df4fb189021342751d0671f6207347514f2da26243046c491389b9b12b42548dcc9e273c4c79653e5a0c61c7a9e9c6290bcd3efe23e84d09d673acc0e68fbe9fd307347f44ff58fbe3fd29b9c2f127314dae30597eaa6b35f342ab44ef879a13ba95fd2c526e54ae6107824ca553125ca144f13a7ca3cac1a48f12a20f257c72ec58109a10eee1dd999e9c9303bc9544e439c924afa4d6c9ad1c86071c95c4e439cba07147214e919c863aac1b88e90a03309748834fab9d3240640ec8faaa1db271c30e89f0a04f2a7c30e8aaaa0134dac5bd4fc79f8e3aec0ec90269efb14f44fc4e7185ce4a5a734c07100da17ba4d8c5051361396613388489c7f39c472c81c7038a38fa728c27927a938de7288e69038e071471b4e73a6b22932734ce6903b23df270bc0f7310526b67c38e7303b24012127d3d31c2e26b48044229849e08a48769134a8e7186c530546f9f16079473b54658c362e22a2cd0851f0e076c80252998a8e5442772c49d092618aa725d2991dca392aa1ac165001150c604980be802f1c2c00b542f8c0e18aaa0fd407036e43ea24cc4990145387e8fc8e1f06cd502636497b904224802a03c7050e2a134a9fdc7050e2a136a6adcd5b06c946865e491a121ad356e6ad8360a1db0b3c87653eb920e2e0a9a6c7910f1e4d32858c28d1295403662d83649f1f3e3c85881dd20194f96796834f069642e2004c3710011488e02492229dcb074477253e3867a0d9a400d0e91d3620029e9ce171ee94f1e042954e8dd71cc4375523584fa37ca4a7c94f2469093e1278228a78b09bc70f43ffaa5a5b541ff95210932316a15bc7050e2e0b0a158c2b1056e1c7a9e1c7050e2e0b029dcc70928614b5e38198ea9e074b5c78153b588ee11629d8d5510e96640a9d2c09d01b923663d288d8a7431e94ab353898e960bea85dcbcb0a1d3cb685d9123069a3cb29b9c74b273d4dae30e8b88a6cf3ecc8a1837721e54c6e15c96fc8ae315c498a842ca55705a442450d780622f1c20450cbae2a1e9411a4f1b9e36432c7a1834d21ad3c6e865834b06923c6a8a4cb7316ce2d7c2748b6ca197432c79c834f22913a3e026804b008e3a3a94ec48525393b0e0e781cd1d85488e02692aaa05f07148174f03a4463ba40b28f02800f12bc00344a5a09212926d5c037007200d46d55049805260d27fac3af0f293de67bc81c503963fd27bccf7903a2412266cc0010576307c6878d211b1233628aac47726cd442e2d986c8a1cf4c6c131826b21cd2be63bd8af8a1ef43dc8aa8fd306e2442a87bd0f71f6e0db47d050f786de0ddc87b536386de0ddc87c4dcf86de0ddc82945c99b9e17229aed82b21e24fea41bc77f106d4b96972829ca6b3187453040cb811e032a9a6c12717394c563459314a64b548c9a64f9f80924c9272cce59039a3db2718c1d51c61267e721899f1fa53a6e0248f9e9c9303bc74d45c98b92392472681e51ec14d5e1b68f7aa57f4afc74d5355838a073c0e89036a6a33ef40e58f66a69b4c4409852d782d24b5a95fc0f3257d001e003934d001b00ec400880d095e5b7400693b8a69b2034ab2509d88c242729a3d77900614316131826b21894cfe1508aaca6730434a9d5327833200c27cfc04d00963e7a992c04b008e38d2828d05120ea0994825531ba19e09948ba505184c609ac828531780a609bc04353119f263e441a78fb29f270d2c1a68f92a61b3a9c0e78e38a5f7011c723513b8f0a5aa22ffc53d0bfd262633c8677227513b6a8d898909d936de3328db69c4b1c2c149828b28d1388e7128e22a5f300dcb23470f9ee6073c81946ab85aa1c0c387835d0d554bde01392e58056068a4c4c33d06d11f9e8f887e70fca1c0c4c452e181165b02911c16b02d205847bf5219a44648628f6c467082d37ce0278df29c4b))) (q (ReplayFast.packedGroup 6 0xf64786449f806e4ffc24f5521864664aaa8ec3e5131954163bd878f3312000285cc269217143ee000840b21f5136626c8be2a8b30a6c051536b8bba65d2972c12526d5427e833835d04710d669e18359057536b601b80351b5934ae3bd87910f1e34aa239c21d227211ca843c277046140d63c899ab06d12e665cc862132e92e662ed8b989eeb020c03d85329ee3027c9724f559ee251625ccc5dd173139867308ec71fae076481a4e619eea39840ed8e46993b3d548b5834b232130f664e81df18791c3e3879007210e076c7c44ec59476412480646a98f4a1aa272fce5f213e3f540ec8ec4a13f076c0ef8e449b6f36dc84f50f18cee43c26dbcdb72a09427e6db90a90cc2427aa8cc27920cd2cee1338b3aaa2f03ac1338976a9ef1b8436f8086a8ff082c9915033a8fe40cc843440188f61002819d47f200e077c73a4f73aade0eb414d81270061397e72f903303ca3dcaa53d34b0eb21d4cbab4977854a202c4bb548d893e529c4bb4d8f9b1e28d27c6cf771f193f66764903703b23f628d2c58d08f65052822d1a51fda076c822510593ae18844e34e1188fe32ba35ace110d693b068998ec105964412731ce6303925232731d03703a6398a7bbd4f71eed542e18c97869eef4d547bb81d71ed5338e083875b19c55416339865d2145540e0ee81e31f0553f63398f86a9f7197473c50f18ce6401215ad0f1056a009cbd44f719ee207240e28fd29ee340c40e78f70a09f1d4c82754f7839207147ec40cb838e032aa7ac1c7038a38ea858c7db093a42c493c544181fe0ac4672470fa8821c3aa3fd47f2066071c762547f8392074c72f546f8e7e0c6419493ad2bb1363e51083bd1485334e77b8e2e85f70beca378a5f0c9a364c669866b1b1d51be65082faa8172f1ca0580309b7b0a3ca544da99baa36f46d44def9d923f640e6908a95e75b546f74aed95da2bca844d47f28de4222a75c33306c9466ec05919aa9cf3f7c0e68ecca977059c0b98f7e9bbf05bc0b18fb897d3377c86c8be9225d52c619494b09f1b402c0ed8f8ca09f1d6419194ba9f2f148c292922a9d0f3a1c7cb81cd209d52c6249873f24ba0c9c239850ea59f058c0fd494f81d2253a85fc393010d41ee3c2858a85f70bec32690a09bdf0874a3e4a55a0f629521a2c3450f292dde24b849d0a551096212852a94e72d4c5bb8a729bbf377c6f782a9217d437e8a5910106e23f226efc2a50542377a708c1cf03a63912663ce112336469c6c490de940300d46638a00a283660c5f250af820250c2771c1651f110bee17d8c0c801342bc8a0917522423b8c7f981cd00110bee62882faa36f0a541e792ce8427234414e821306c5194e23d847508110bee85682fb0a4252c217dc2fb215912e638f96c911a10bee8db81bf05f62e54a73865329d612e4ba954eb837e57c424194d1037a2e5439683230ebe6544bbf835b1935539e0df81010fb6127439f86150aaa53ac672875929ce0fd2a75c73f093a1cb45f551b7a36e42b2a74c02316a146de8db819705f62e5432994b129cf148c2928c1d02fe48ac1c881428ca752c48db8523172a0bec1fa8be132aa194aa6bc75b07e9194e5038652a36f2e54a5887db093a5f0c1f098f08ca72f945e791b717610bee17d937d0ca2148485642fb8ca62e54a6b90a1215a0becb7b84b9037d0bee1fa83f12f260bec32854d7972a0c9c194865318de04f404390ad0a4652c632890a085f7148c292873f183a04f440e8b7d30ce0bea329cb950646194ca58988d0ca152c65ca83232afa52c2329c5470c1e18443298f0b277206aca59cf250b1952c61f890ad07ea3a74a5894d1073552c63ed849d2f860f828ddd5952c021d828dcd04725e5199e33b8d8a8ca7194c33351b78c4246525c0c5db0bba2e025e7c5dd0bb62f3a856d4b130f142868dc94b28ccf199c8dd865f0cc646da333d0a7215a196c85046538ca6199aa69c5290a4e021aa68c08329f552cea59865d0cca429aa67c28d006146ee8dd8675237953262a38e1d0c2153063388669210d52c633686710cd2427a8dcc6572961199e8dc866721514a46526862114a519563ed92908ca7194c32c8655213d46e6335866f2371032e07180caa977040467254b3a37a19dc85654b18cd219c4854507b8cd219c483d4a55a32a19dc83e4a3f948a28fc0118a54a4f31cb493c52e995ce4ba45bc54298e7e1484a1493308997132c3b154a3a9e625c4268549d8e7651d4c4e4c2d800212bc2548c2c95071c343828a830eb9411e000840b017a4fea4b8c0fb12e13b4e39e97e29d973b2c235845f1da53fc67f8985f208d480e08092029eeb077c0f28f74a68f4bdc824811d268d46ae232846b23555256395993d11ed52463a099090ebd522ea328b829ecf3d9c72981cd1ff9521624284810ec151fea3f81cf039a3b1aa3fcfd703a6391aa3ec73f0a2951de2409766a8eb121424087649f6311f47d84b31800211ac22f8d7e95fb2cc41c38afca8e70444c445429aeae143a9d0c4d50eb90e96cc083a5050e2872994c31f064a021a7b7c7090e221d8a5fac4b70ec52e965d2841117e93b8629d932930e92bb619c833715d9136630d8bfa85c34d24170442f885e1362175c2eb252d3b3e0c292c2885f12542174e6f8bc61794b6f42df85be0ba438f4e5bb03a3b3c7f881cd1dc139060f08e6e9c63) (q (ReplayFast.packedGroup 6 0x33b638686870e0a1a245444a67ac4a0d92349c6890d0e1b8c6c7869314cd0cc60418a830661337e87d800108161a1ccd1869317512f5e343868917ad26fe40d805500a226fc882895482a3354468e8d331a0a33ac63a8cb505420542619cc331aa932a66c58c858ce6360a619c0010d0e365c6198d8919d90afe38b86870e0a0afccc78aac98e7347468282cb18a531a663980008fff2cc45b48c85197e1ffc65c46938002337c3498d5896d32da4135825f19e52da669a825d1a1126f65c78a972cfe1e441b380010076003c642934d16d202cc98494df1006330c6348ca9104e26f299fd61913fd352e38b8705057a000420586871aa234746ca8ceb32164cfa626c00100763132687c2a1054a306a632c68d0d1618ac62581b898b305a40b18c58989b2124540c16902de31924b1c7170e0a0af4b0f999115012586626896312c133de65c9997334a2ab2652c0010076352c6549623184a337c6878cf708d20a8c0258ca49b0b0adc00086872c2525360008687184a337c6c28d588ccf25343388666ac5319dc6a54cbd800a32f40758c1898e7157c2b28c72ac4f17140ad56258002102c382868d04ee51a24e7c005199603cc65e49bf80021a1c4df89cf08222772b11ccc302e2352ab0fc79106d21c5c38282bd29bd3136026804718995876b359678ac37364c6c1866319a15866cde86791811585e13c8362ac2732e46618c191b123352b08c70d0e0a65f229ac07100d614d225cd31b09710f6ec9f83daac1b51d42f756078bce0beab02c2d500a6345c62d8362ac071abc4ef55fd94ea57ee94b85c8abeb021cca28250abe71c34382875f320a1d8aaf0c6432dd1569e38687052b4d31f638687052bc21d7a28fc0710a3d1ffe65d8c7d001e000401d96290ffe21746048258990b321465f816518f932160b1816f19095786cd78762a9235784a4855e38e7a555aab6c4972ad94fc62a393f12abd52760bd96e32939577639e95dc94731cf439595df27d228e2aefc5050e7e13fcaeed7570ec51d463a897d2a51f13fc2954cd78e7a335a917d22f251d2b163ec873d17e929065208ac516a52fd63958bf50e3d571e394872b0d3658043b250b784d6097413190b6ab830ca4389870b17c253dc3ae847b31d156b6a69930e94832d4cc3d8a40a7c723449f1829cab571c2c107956aa13715f42f3485b9c7e11a422f885b2135569e2db95a6a74b2f1c2c7520d8fb64832196c103065928e638f8991274928c6518838714714a3e326928f0ca1569ea4296f0a1e31cfc38f84f30ec53d9e7b390f11cd607647bf50f1838e071471c50758fca3032835c3d118193ace7599074a0ab41548354e07a1e2381a82ac37120a90076013801d004a0a4464955a388ea55fa8a8d59b0f9e4542acdc7cd0f96452a4ccc99920d1565604180850735564e2bd87aa9cab3da40e68e54a2b71f2c3e7915aab03263c1dd557f899257c295cc2732571555e3b295570ec555ee75a8fc103b24082a0ad41508fe1632771c5e50311377e5f4830e96832d046ef8ee320dd486e1338261218d46a6325975f0c9d44d65f6849324ae50a2536d3c72e4528a639e873f0c9d159e5148a6d0ace29025dac777176943ae15d992905813d7690d84549e7f3cfc3e78f5c9f0311447c042c9859243aa870c5452d66417e64f85cc9d8f4184339905e92a708a489a910f21c246a47eb8ec7234603944a94f3f9e761f2c79f5573898a5c3a9b3cb05070e2cda7cdcf9b26ce3f041b890fcaac713e4ab14f5d8f9a3d72ab5d56b04994c3e385930eaadb3dbcc829950aad7260412a501984d640627cdd36706de0db47cd53638a8a164a25ec4bd304145769b1915d1f7526ae2e689ab0f2630aaab4d4f726e1222e2a685cb0b9a1efc44555679dda3c8c1bb8f34859b15142e742c985920b32a5dd0fd22560b2c75a417382e605ac7a24f0d82d63c3293dc17f24d94486329852c87b349ec1ec4f0d82ca3bba774c551157f0d0c09349ab8eee1df42e646fd935644822dcc6fd157d16be2dc85ae96c303ecab343d987b23c340b38ee888db11b42339090968305c4a5d4a8596822d8253eca7f150a008c53e556789f6558a9abc41f09a948469ab8f7e868b48cc1a24f17a4223c5c1a48f34859b0b3474550d9a1b2452aab2c2790461490e138924295af2b5c5608023158d47ce8f98be2aac711d429950d99e8a0d3486c555f8a8e163a875d0eb1d3155760b68eee80e71ccc03953e5ab3209e439793e4855b086c39282acaaab0ce41bd55518a322eba599c52126a525f63cc897c95ff2bfc1c38b3292331a0439b8918aa9f0e1c5a34b0196020e1c59a510984824422aa2c387066a6012369c6d317992ed63c2859096832ed40118b40aa7b0c0cc954747810e2f844c04459a4361162125c74704961b2205bc733016d54d62018b0caa631e94c74552d8e5e54b2a97d2311882288aa96c4290f4a5f9a8abc7cb0f9a455a3d4c3190f52251c11d86cb1c1a4bfa695c7831a5554a614a993aa93b5c5c3ae44d3a1a6134aa1ad49d0ec5464e3a083132fc5349e693914ea2530394a1a50d38e121c443ae4e0f9c1e464a5e5cbcb21ad4316bd99972a173431485c90d304c244a27c6d4752a713dde7c68f7721153d86a81900103d23d8295bc271256e0e6aa93c6791da94ffebb4923c8a23022c2884f0da4f6) (ReplayFast.packedGroup 6 0x206c28f805500a6014405786891b2a34146bd89552c050eee3ae83318d121a1c5d486cd17590ade5d286cd174504ce38686870e0a1a24cd88a88819f1a1c3448b02819b66bca6b40af815e033406780712a720b140358629056e02bc03680cd0f1e1e0c06780712a725ce4162862503660154027870d1fba2a0c4a684cd0fca193a067c0cd015e147c03687830e1a1c1450d87e5099a1d7c06740cd815e01b403880cd0bde17c4314806b00e204cc15bc52d26d2286a099c0711506147c02a80530d124cfa066c0af0a3e1e0c38680cd14361f9415b80af009e014409981ad0776291a15bc3e31a5d04ceb0580af103604cca8282b70372181ca1780cf2546192a15bc0af026601c4264957f0c56191c50d40cdac1602bc28f806f00e21c3438b86870e0a1a343af85352a8e4a0411980cc8267147c02a805300a21e0c3c786870d125ce4734859913ba277c36696851811033e40d851f00aa0144343868913c227dc4ff86cd019d02be0578133036606dc198848712ea1b9c3c1870d0e2e1f8c15b849f0199121e09981b3036e121a24fd9ab29522e52198c13303660cc2243c7910ef61e3c0578783026606b49ba90fb0c5615f4b1e41338266121c057849f152e59fc3c883650f061c343f18b28893f24c41f4954c826702bc09987910e2e1c142fa82c10d1a1a1c93483690d121b8c05787830e1a1f8c63e849e8beb06d4243c0af06622e3c3c1870d0f221f8c2438a9706ca127eb3f8b28890f1c343c187e3090e1c145ca8c0d07c60c643ae92e914ce35946624487b3621b9cb1e4331815e1e0c38687050fc60cc450486870d121b8ccd794d7172904ce382870d0ebe04ca198c70d0e0a1d8c15bc70d02671e0c3f18c0c815f1a4c19880af036631ec54b967f0f220d9c099889f165104ce63d86e72b0a34ba057c693066204cc24380af12ea06dc0d682b685c713fc32542b78dce0334b2e99ab142e0c44bde8c14819b000434382b71b0a58a433b8d91185e362467440af82661a4c54b8487323e0cc437386870d121a34b3f83ef05c602bc0dc8b2907a634bcb638af1163a2c8c55e85f504823422057c6e70d1a1a241f782e316d22a5cb3f991f015e2cc44b0870d035e13243ff849f019a5484c1580252d3e34ba243c1330d260cc43738791090e25d40db81ad171e2124cd583631b0a537cb144849acf6285c60a8b9106265ef2243c1330d262a5c3c8836706621b9c5c78487056e537c6ac87cd1a49121e09986930e0a2e4419886e7015e2cc44b0870d035e13244de84870b6e5272243ca972cfe1e441b380010d0e541457d41338d260cc43c1870d04f6121c1f187e5026606dc0d68c0d06323e5cafe87150e2e29f2099c7830d26121c38683e30fca0cc453386e7015e2cc44b088490372181c32693ab026521263c1870d0fca1b9c343868d297e06bc2648c0d2a4224dca6e93091092333c3e58cd4890f1a4c2439643182d121e349833114ce54145c780010816121c0dc8c650c0e30d481a8b9115762fb41eb91a8986b597460b44878d261a1c34694bf182d0cc63498487036631ec198889f152e59fc3c8836516510cc624381b503661a4c63d8a97056e040c1988200890f1a4c000840b0f2230f461d8c35189a06dc0d6941f18b25974cd5940f0276285c1908311182618ac60a80db0002102c32185072136121a62cc693187a31340db8c351b0a1c34382875d14d6583a626cc35152e647cb3f8c5895030094c1547ff8f1e1e4400787ff024e31340c983ba893f356466a8d3519de31e465b80051502098c24f4c598e1a1c143ae80cd31d930f634987830e1a1c1461a8c3b07c630f261dcc3b0d2530f63ae9074987730d438687050eba2e4261ad9b12c15299e0838a66982f09ec3c8877b2995299e2408c5692cb1214b2d46938d2606cc349800108161c3438a8705035a25944ba909b2cb615f4a0f94850c5662f460649658d262e3c60b8a670e1a1c143af896494cf1a4c5c78c172c86299c63e8a6b0cee364260bc7170e0a06dc16081ad0f221a1c344868d0dc649a467699af0bd6535c1b194df19492a365c08be894fb0054bde80a294cf1c5c38282bd0002102c3438cf692c713fcb39469392c61e0c386878f0f221e24382877b0d2606a40da894d290a569c53e82c4929b1c5c38281b505821e4434386890dc6299c1b48cd9129a343c34486870dc629aca5e8a8c94cf1e44343868d14ce08da349cc170e1a1c143af869312cb0fd45c84693982e1c14386875f171e258cb04871712ca1a4cb1293c3250202e46e38a6b31d91a4e382870d0ebe582459887170d0e0af434981b9197a361466c96c718b229ac4a68c7919de30d4a5e826105423d92349c7050e1a1d7c38b82bd17220fc40d7879106d22e4460683d32cce56043494c1792c61a1c34484850dc64b7c1af807d278e50f431483f52be62e6e9b48b9494fb18a460b94770ec52126b0e80010076102c00288490ffa30ec4118c6b19562e6cb6549638f061c3438289630ebe29ac5c88c0d1b2231e46908d590fca19dc66a81a9036a0f9465b8c35291a34d24b1cb8f0e0a541438687170f221a1c34486e30ec631f4c42836504f20af4b3f8963036a29f45f487cf3319258e34486870dc631f438687050ec6621413c967f0f220d94a82800129ae258c2648afa987730f40e481d31875)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc2048c33f11ed011605084a4802b118c220400f8f3e300a002c7430191000638287150002102c0578005002a01c403680910be22be400781a503624ab426d90ec801f02bc00a807100da02442f88af91cd2165c28f8055166201440078053008a000401d840b0d0e1a2464a8d051af6365412f83f70d5e27d421f990b115a590c3f981651a65024600a84870f1202bc69580050002102c4df89a527f6069c9564015802a02bc0028091030a000420587830e2a1c1406684810be22be455781b109b651dc4c340cd819e005600a800501220614057800108161c140828481086217c40d88af8802b02bc65080cd002a0014000840b0d0e1a34a0392f315f205040d8967b171e30b454f823716123d1c66f40cfb35a03360028091030a0054057800108161c543438689332a66c4242999d2e4a5c5c1af827915f205040d8967b019a12bc6168c211836307c612968f1a1e0d249b48a8e819b02bc000840b0e2a1c140488005030a5c9457c81b109b62e3c0a0967b333a09e4cd88b09153e3d1ccc84091819e0334048801518d202bc65087891a560014000840b0e2a1a1c38286890d164bcc54384a727f649740d38f5d0b3200046c88c79196e35fc0b696a6819f03340488789015e34ac00a8c6917ae19a46c840cd815e32843c48d2b002a0014000840b146d024600a8c69015e32843c48d2b000a000420587910d0e1a3497991b9280e4fec93499af13b259fc5894015802a03340488005030a1c34382875d0ebe12045f09582819b02bc0488a6b1b2902460028185015e1a1c34499b1090a5c9468e835f15f234cc0d281b11aa232d4a8b8c30802b0014057800108160054a0393fb0362069c0668090802b02440578d8b000a00540d281b1196a30c464280af1aa21b9cc428d1d04ae02660758976802b02bc6c5800118ea158c0b68099186200040578d8b08d21e246958015173d026600281a70132033605786e7335e62142f5827902a102660578ca8812302bc41c40158956360c37398850bd6347412b827901d60992002c689000a014c02a851f002a302450240158ce2001424380150b2e39a200ac51f00aa2cc4028800f00a601140578001007632546828d7b1b2a058c12f83f70d5e003659687f2800b02bc000840b0d0e1c14346849f000a0034a038481208e4c7c5ce809115f20054a1e85f118ba6674a3481870aca33547af962f2bda2c42048c1812e7900563388004801b001405786870d1a0034365801515f2050404880991306361204cc0af1942001400680cd000a1964048800d002a02bc57c8141026e3284365849f0d0e1a345c781bf2cf6409c5848395046e30cc7a3969f1ce631240e68c888123127c0578005001a005457c809112be165c240868d0d1604dc018814119421564af880b309be2e3c81380cd161202647a386591985033634386890c3a17d45fc409980025ab45848f471a8658246aa4091800a0034365870d0e0a024461683ba81231a3434580af000a003400a8af9026e00c40a08ca1000202cc5c790270ce2332c66184a91e8e2c2200ac0af0d0e1a2406786210c3a328415b400d800a00343388cd4801b127c057801515f200344af80050d0e1a243719995320a47740669008801b127c057801515f206042ac800500021a1c344868d0d16024466a8ccb33626654242999d195e119c25489cf06be095c13c8cbb197e32e402581370062022404c8c1912da00341c69512813302cccd28a9e812304cc3378d86802b001424f80af0bce4fe4a1e999d19aa19bc6c388d723ba4bca002c49f015e000401d840b19a200140a6855915f206041988d9508d604e4253940727f612044af81012bd2165c0438cb504ae005464a804902c64e1c05a40158b2e02bc00085b7013200546c98d7b01225ab42738c52827302bc24f814d15f2060419886870d1a1a2c0c9895f046a04e409b81410062352c0598236846b120438687052a962f845cd86c0827302bc6188001093e053457c8181066236542358cd1000a00ec68e82bf2c8634cc0b7813904da34140258b3b1aa104e60578af90d0e1c14346868b046a08cc09c8c42857f02bc000840b32160afa0c9c001015e127c0a68af903020cc46ca846b0ab2102c343868d0d16360c09b814100620224b0d96091af60fdc4098c31032602cc7ee8c53046e138cc858bbe866302bc6688005000200ec20586870d1266c43719995090a667468e835f195e095c13c8d331a0a05bc0258331061e4e54132998f058e31cc92e9640866302bc000845f08ce35ec6c1960912f6026472d8c5322523252132c0af1a0a012c68e800100760c3c9ca829f331e5374639414d815e3344002849f0002102c2f393f9287a165ccce8667010e327c2408d7b1b06586c02683f72df632540b1814d280e09920a6c04d000202bc6ca846b00761a2434685190956053461888ad0fe609444b74265800202bc6ca846b19a20014205870d0d0e1c1434683310ec20994a34979d0d260a7cb088c312c86666c5b4924684cb000423580af0076102cc858ceb082a09949db4693815e1a1cbce81c28ccf0004057999d1b2a11ac01d86890d1a057c0c0818702f631d46998c95021a09ac1c7837104a234122fac6cd17ed16663668bd8856f2f443668bd2819f02bc00086870d12033c30d8ca1056d127e0578666890f) (q (ReplayFast.packedGroup 6 0x7e61378b2083e30f4452183d103e21eec5b987bd0f5a0f8c1e983e7078a07e41918a95158e2d9c14282410e6e052c5d488671106494c1c087cd0d650f7675082bf1c9507e61e88b7483e307c41e283e707a20f4c1f189a916ea07e49494389a4fa06f20fcc98f06461cf4a3087d903f21cac1c48983037206f43c484c9097e379c9f1838715ed0e26c62987083f30ca41919461096607e4c62860702ba2a040dc41f9952a2d743938ac7050a51841818b6d268a12349358b7303f206e4c158027004a49bcbdc41f9a4fa4bdc2e297b883e30f445ba87b307ce0f441e983e30d5a2dcc9ef874312922b1c4d483c506460ca4193897107120e2c1c38af705aa07c45b687cf03f26514043813b1dc60f746ad41f987a20f4c3568b7327be18b45638323152a0a14521832706521f6418183c516ce14f454988e111ba21a4933944916be17e49ec8b5d2552643c4c886d916b204ec01f41f19486269c4d198c5314a2d9c5af814b0e72031c71d8e3303e20f040fc84372c8925c652193df0e8625245638f6712de6314c528b6716be052c0638e3892df0c9c19483230e864f7c3ec92f720923dc4bdc93ff308e1b643ab87510db62d644b78971243e1eac09b8ee292934a5c07c80d50a0e009cae846ad87a60f4456383d11486090435691f707c60f441f38303078a2f44060896b12922f5c3e68f99038a40425ebc7cd20a52f4639b82410d5a0c0c5e987cf0f9a25249958bd112261fe45d4828517ae415c7bc832315292f5ebb881cd0cf23e825e9d0531d1207347cc4bd184822f4a4d4c3d117a226a25e9c94920b607347d34bd187c60f4c1f383c513365fec502897305120ce43db82410e6e2ea443388651106475c1c192ef12ba014c02798e103b2399a5dfcb6d15560ef458c4bad821a15940964ba987de0fd41e2931c974b04840ae4ba3879a4512446c8c504f206c415d41ef85120f2c0f7888d26ed2e7636c93012baa5d125cdc0c7079a44f22cad1b7252a4d2c3ff409da7d2027406e438f8c7e123c39c80c7293e0a241e5818f159220ec44888930b2a03bc43488c71082150c16d91cb285a07cc12d846102c60e3a5c7c1bf037a599ca30824e970f0a1c19b83bd1bb92da636686ee9643546c5904b3b837e070c09b946c966b47240cb94f916630a44a6744c3898612d43734b2d8b3a166c8b34b1d890a434cbd64b1184e25fd215fc3ef12d60fd20ebcf7703ae0afa583d3191aba479c5834b0385aa5f42386c72d0e192beec16932306f20d8a57cc72929ee1d72579c6e90eb92b2e59a8acb26562e1a577c35703712b1631e863f176d2abe3d994a0813b02743734a539486294c0118a3c953f052c59b4a97aa521d9a547c4a50f9e5eda17ad36d05ea0bba544c0fb27012a0e1f183b294fb1a04144924c800300049064a6b8002577251cc0012bbd0076000801c946f0004aad475180021d42511c00117e928260008ac493ff000489a49f7800248ba4fac00114712786000987693bf000487849dd80024f922d7c0010b5d0d16000834493b70004a9749d9800251024e7c001216126fe000909e937b0004a5349b18002413a4d2c001309d26460009428856300041584655800219524c5c00124f112e600084b8930f0004a51498380024d1a16fc00105bd25ee0009202899700042654977800226c21ffc00107fd1f9e00087e692eb000498d46ab80021aaa4b8c00118c525be0008d1a92db0004847496180024b424aac00125910bbe00082ee92a300046a3494d8002339249bc001196524c6000898a91ef00044a8489f80022642444c0012e912126000897090730004577481b800251c240cc0011925204e00092728fff00046bb47f38002482a3e1c0012ef11ed600094888f3f0004666479580025f0a179c00105e515de000857681b3000406c479180025d8a3c7c00114451e2600096c88f070004b57477b800254921aec00106b90d5e00083568ecf0004ae1473180021d9a090c001024112fe00084be8e3f00049044717800248ca2e1c0010b851c56000922c8e1b000490b470580024882373c0010e3d1b8e00087948ae30e342b84157a066055c38746af870e32c2354c2d5044e22c2349c25b2c551a361fb843e8a1f000439f870b0e3a143a345c70b0e261d72344c15d02b6009403d80d68d0f1d04bc4466f884208ca219c0830865143eaef850e815f1dcc057466797ce2eec5fc8b4915b62db419c84ee8c6b074c7da45f59d4e3a341b88e3c8bd700043ec8ff48b57456c8ab91a68b33566c8a891988ae304fc0c4451fa00640142558dbe8a1b36c47c384ab1f09139e7b684ab1b5d12f66698f0e85c34a5c00080f905c11296252982303aa074472244a5a80a42a224fc9ad1ce23d5215fcf77057e3d849aa8f6a890f2cfc1c38b0e83af075c7b041eb890e127c0f181d703d6393224fc4871cc6402c0ef8e78890f121c24f8e412001127e0e581d51cad121e731908a88e747fcab54459a18a1432220d1c308b110c6239970e87774ccc57943958c363b821c6d92d13b502863ed80a0812318a40484331a79256aa15fc1cb2a050ade19c98e6812f025c25e42af855e51fa132c47d0ae108d615d8df083271ee4444415185aa31da0a6cd112fc904e638487c282674dc435440cf8c6a34fa066c7dd103103266948236815f1ed42d540a18c4e) (ReplayFast.packedGroup 6 0x116e1c0925708b65ca4aa093b5005237ec6c7982b149a437c3e58e0e874b0df424883d307c607c4094803d26d20f441f38323074a15c46c7830326a6133c2908ce327be13dc51643a587ce0c8c24883c507a60f8c0f88129007a1d249b483d10fb20c0c0c086670fbe191c2ff832306720e9444988ef28560c0c267896f14ba29849bf81bd27a629322ffc3230bfd199e9ef92b50f0e0d9430acd8f099f29bc1698a2a89230df41e989a9007a0f9c5f085230922133c3ef874926d20f443ec86152e2e455422c896b2cce2cec2be81b88c2b0c8c1f393530bff00fc6c744cf8a461d2424fcb1d1b6d12463a489a70c8e57621bec03d14e10b4633c8f88842318ac979824e807b0f141f383d107a60f8c0f88129007a0844168837d0e7a2b8a1bec3d3078a0f9c1e883e303e204a401e821105a20c0c9b4837d15ae4a5c3de87d915c60c8c53d8d9b007e223c55e8883155e0e1c1de814513310b46181936906fa1ef419c8289291e22444478869110651240118bb30922127c168824117821d0ca2e86ad0ea10b4619c830306fa523c4478883051222444349449093e1ecc0c7838305a249440a281cd0e6e3fe45e1896f1781127e3d9823b03f2121c1bd449185120ce4a47889110d2512444988ef238e18a45cb437d86722b6c5dd922505122f54a24886510d6475c46492ef0c2a18a4a1d8ba6842300f40f8812906720f8c1e983e7093e1d241be821109222b6c5f39961099e1ee430a8925111e220c56985ff17f210d49ef862d319d18560c581bd037e51840a096671ece0e1c58c45ff867250fc569823b17f217863dd86c8892308441be849f007a07c4094833907a60f441f387d9078a124456c948f112623bc8e38ba10bc22fc4191879124ba3dc4bbd45e1a15a14845f84491831e0ce431e853d292623747ff42118c3200f40f8812906720f4c18183c50422176c2f085df15b2279c4f18be7051218cca4788951122224c2a0854310d223bc95986f709224944a62823d047e4962108c37d007a07c4094833907a6084456c8be7291e224c47791c70c522e82108c1290f6600f40f8833907a60f140a5863704222b6c0c7929b0a7a1696a4988dc842304a40a587b30c320df424f8749007a07c419c83e307a60c0c1e285a50a6e14f426785a9086a08445fc873704822b4cbed925084231f643dd86c92ba208440fc802b0dc62c640ae857b070e3ee2267c12902960df424f8749007a07c419c83d10fb20f1426745a583e20a24094814b0f660df424f8749007a0ce41e887d9078a169444a84cf91ca221c5578ad316322fe43dd803f17f50df601e812903e20f4c1e886d30f72052ca6d837d0c324dac31b85a511ba008c56b926723ae47445ea437d807a0f4436994db0252052c3dc849f0e9207c419c83d307ce0f142f3936b0c6e428485685a50fbe13dc4728887287e0df411d86c92ee224043838ad3150d12ce1be87c90b49127e1f383d107a60f8c0f88129007a192c9ef92970cce12cc562849e89674f7ca1585e72f6e133c1c387cd0f8e4a4c72587872bce503c28585ff162d127e6db95e722ed00f61e981f1025225c432286470fc2269c1e883e70fb200f42f386d326d6052c0118ad7176647cc0638323097e391201ec3d303e204a44b886450c8e26a41f183e7078a18944d182890a8e0ce43ec830311c2127c0c5819b25de22445408869282e050401e944917860bfc259449f8a8e47240df8b8f0c2a19b424f89b116ed2a06448888f10d2220ca248bb7161e27e60a58aae93470f9c1e9812912e219143ef86250fc226a41f183d10fb22b640a588e113462af41c38f7f0ce23eea4d1c547282e2b8c17f8323097125c64d383e71346189c9be98bb11c225c24d1c9a7134627e49ef83e307ce14ac54094331b6e5a5c2674a81a7be133ca158db693f31d24c528a572bb21e1423a95bb2a95269e1e9896b30124a5a4d1d2930f0a631419483e713460f4c1e898c506461cf41f387d9097f518425f49a3ab7625c4312947b1cb6428446b850a92e3179c4a3d36b094923a63a4980926165442470d46131760e22267d7b7151e1f347bc8e4a8973151ca078141094620dc1b08c1d0386133c25c45ff8f7217fa433c63d1ef91e2609092f087bb4a4c3c3940e857f2ae40638ae8825307c41f183d307a20f9c1e28b53025263141918303158228f45488b4705120afc3168647252e2cfc39c80c72892219c432886b24a6475c4649591267a2bc459e862703f21cac1c0844116a210e44a387cd1d510afe5a38a3d15824f7c5a885db0c6e1e2459f9809057e49f4a3797b70eb61f341ee478989be031c21c92971dbe4ed47684569a892123c474886482530f4c1f181f116a60c8c5608a3d15222d243198129168a15a43c387ad0f7a2d1c29e940f25da2bc43ce89f88ad30f8c0f883d3158228f45a9832315222d240948b4505121cf41e887d9060600fc9768af1291e0ef444888931592218c4778b3f2686471c5a693fd167900fe194832307c60f9c16a8a17028200fcc6b87290c52206c4a681b8825318cc0c7879b0bba186c29d8b8729062bc447588f111aa4af42b4948f025253aa0f8c3d103e22cba3a8d5e721591ab69ef8743221512fe93e815d037206f4015802530560a7425f45f9a5ee06e21c0c7bb0e7a1f64c2386c915421b6c2298d6f0ea1))) (q (ReplayFast.packedGroup 6 0x2d225dc5730dc512e61b8816329a9124627f884888b716c41ab4453890632ba211c4f7279d0ffe27f847b10910e064a687292f550ba62bd856f0bd50b7e5969162857f02cca78420d88324cd481f40b1816218a4174881305be574c9418c4f017a083418883d107ce12e432781c31cba4282106c0b1017a18a416f956f2ba61ccc01392830fba23dc1748813051e249c106838108a612e4268842307ba1c14104822504ea47ec22d87df0aee0ffc1cb8a4709760afc339916f1dba465488d84911eb10afe8b58ed7223232741b882be897719b43349169222e3b548c78f5309230dc41a582be88b74f7c5798b9088a7623c248438185be574c1c0988f07aa511c5c94381817a4a0c147892705be574cab782e9016218a41c0802707ba1ccc382822504ea1f7425c84d10846114c2c0845a88a709d485681a52a7e114a25cc0b10c520ba440982df2ade574c1478927250609d462780bd0fba130c25c858d034a04f485094d30c9e0f44a9944b98c523ec4575818108b72ffc16c445389a2108c1ff91e10cda19cc7f5438198aa0c86a3081c281630b7c013828f2ade0f7439982e90e0a204cae98927044a313c05883210c9e4aa42e087ab0bd50c8616f8027051e55bc1ee873305d21c1405e8c4f10260e04ae99283016231540e184b7064110be8b8834b1eb5109633a9170865f198c32f916886434a0c62a96971b6d02c662782df05d2204c013828f2ade0f74399870507024a0c0c595d3124e0824112802f017a0cbc2128321085e06a422983d10c9e02c2229cc4f25060b7cae9956f0e66009c3ee82e91026109405e828f124e08941ee8705070200bc104818b064210bc0d4845b065e083405892a908a60e5c0c444538f561c52058c0bd0e660b7cab7802725061f7447b8d99094e0a7c1d0981720fe3c3c22980b12f6e20441a591fc88b74a0c22d93291721116e62782df005e0a3c49382250412574cab7818b0e66009c94187dd11ee0ba41ee870510260e042128321065e083495280bd0e664a0c21781a91026116a248c3d51725116e781845d1b323e7c253829f0fba1eac22d97250bce486438a9247302d116e3ee8db71bce4d4c95485c315fa3c241a58b048643204c94180bd094e0a3c3ee84b70986579c0e18c7b07ce5614ac192c702be623ca458517172a611caa483211e6e3cf48b2916126723eea212cc4f05be0ba44098027051e55bc1ee87330e0a0e04ae99283017a109425b81c307ce291a212cc4f05be0ba44098027051e55bc1ee87330e0a0e04ae98927044a4a0c05e8425085f070c21783e701064b0a212c32f0e660b7cab7802725061f7447b828f124e08247cf8c4f05d2204c1ee87050702574c05e84a7053e06a425d8d9908a63c0c52383d10c9e259c8518dd5212a48542339246865f0b7c1479283124e0834212832e88a74a0c147892705be0834212ca83072d0cbe62782df05d2204c013828f2ade0f743998705070207d405e81c325061f7447b89270316574c112820d0f5612dc0fa8813017a1f742128dbd311e47ec22992a90e2a379c5188afd065e19d42dc80c72a4d114e93885e71b6d10968358b9087031cccab7802725061f7447b818b051e249c1048225041a02f425383dd053e49040d281ad028605fcb4d97f90106057c26895e50a2e579c6de988f0f56428495485c3070210941978dff0cd637f2212cdd30cd237421c0cf9f07024864846924701c239dc3348e74870300d407480b125ce0cbca45917521f246ac6b3432f94620c865808aff15fa010c2dc42e98e220b7cab792830fba574c1478927044a00bc13a8c4f017a0c849ed84d50c5206a4b4c980305d20e043c88c0c85d30ba41e8873d065d0e063278db686434a0c174828f124e09d4083875320d60cba16fd283017a1ccc1ee828f29de317c4b6838105be114cc908321033200c420f84d7084a1df4ab191ae884b107c39984d7051e1f7435184250906484c375445387ba0b7cc90906b23a50f761a1819527450b7e05e828f29de317c4368927250609d439987dd08a6474c16f83dd0e7a2e52229c0bd051e53bc62f886d124e4a0c13a87330fba06642298031311e1ed416f841f2736135c3bf842488a706540cc83dd00621d4c9ab43dd98be52941978143020657240dc841f264d0e0614780bd192e53ba1bec62518a107c60ca8ee882531edc39b824124a900f6094803d07a2294a094c03d025207c41e983d1060600fc9ef83810c2a0c8c1be43a582aa43821c0c37d007e0f8c1ee403f87a21f643f087df06fa0e041d298c5007d0e961e983e307020df43ef89a906520c8c3f083a507a20f9c3ec864b0c4a12e21c0c37d13520f8c19187e1074a00f409481f107a60f441f383031b1e114c267830306460ca422d838127921f64373864b25520004302894d037d116e6c787d9318a133cca28747027a3b8c4c181bd037218a44a6445387a20df4191803d1b1e26a41f183a5025207c41e983e706061d64229845b099e65145f0813d1dc5116e4c7935288a707c401e832302520f4c1e283d10fbe1f841f183e70fb212fc18183231b1e1ca42b882d30eae124422d91f5247a5d1c01784528ae328745129927144d12463ac8d8f06060b4c22d91f527824d4a22dc38108b60ce43eb8a5b143e28cc3dc83870f3a56441de8fb31a46451c447859f125d) (q (ReplayFast.packedGroup 6 0x3a7c516406b80421cf419d82d50e561f643af8763090614a4035959d2ebe1ef461388391856170c1e886e709962824261854f0f8630449dc86a900e258141b186c9244d01c6010827f281a20740e1406b80421cf4998872b0ebe1d8c241806b11f64c0c96294ab128a1e14aa0834506be46bc0cf91a880d7008439e93310e561d7c3b184830a520cec16a87d907a20e3403592010dc655043ef8071068a09fca06881d06be46bc8508a0907623dca1a2c02106760d941b182790276534a038c0a112be0d92035c0210f0a4a4c61b806a80db0084036803d0676620439e872b00e255bcbe483b908e660b457d871d06f2126c1b182750656534cae485890eb901c6010806d06760b54395873d0fb20ec43e18c6d0f221b9c24a806f0f764804550877b0aae0504944406f80421f6439e872b07621b9c24a87c3007a0cecc408c7100421cacc16837906ca0d8c08b827500620caca69822700fe2bca036c8fb315201ae39587d90c964aa44c888890fb21e4414c8331321e11e439e881326621cac03587bb0fbe27fc49f81af295501ae19d82d50fb2628c9ad849b15f50156b0a85fd091a2e82029cf63039a393a028c73d0dcd013e3149416807f399c0ec8ff8804314d40108a1b0baa1f243de83c2804314d4244806b00e2013c50d80210a5a51ec87640218a6a013c50d802113e2122429a804f143600843e585212ff601b402a805300e2283450289cb13d210e42f787b522290086bfd87d90912145c036806b004201c430e89c7140a01bc29989cb0e5613a44f4803f26de1ef42a287a526e205043ad89b92a5a628c1a2404f8a6a1d4450d8055009e0144bfd8a0513e2295c5068625139627a44ae84391fc6052c4cd47cb891201ac0388533142651ec4f847518a6a286c244806b00e21d44253848d0a5a4da44f4895d0f9624aa3a8d7fb0912145c0358053009e01c44e38629140a01bc29989cb09d227a43da87bd13723a54c2687f280df4a8c508403faff61224035805500a201bc03886e913d24da43de85330a5a5acc39e93030d7e00fc4dc45358a6a286a37dc7230df514d603680710be2122429a89d71422014c02785210f6a17744dc89cb1d261d443f9c973018e257229ac071091201ac02a804f0a5a14d452b862b00da01c42f88053220a275c2ee911b0f6b5fec4dc87510f691f262ed89e88f6b1ed44b94489891228423dac7f31409122640887c91372266c3da8055009e272c4b989a10e7e4a8ccb997e50ec6271c244849d12d20c0c4f88727050a1f5450d97fb140a25741e6926a902326e43e4881114361ed44b9805500a65fecbaf8a0513d2266c21c9108902326e43da897313360f344ae47c9937201bc03887c914351fce120899a8fc30a1448c47cb91d64b04549899a8f9326a4bfd95e2878715141e147b580a6013cc7747578c9e49d432647518e7a5fec027806f06320f4c9cf46f18c624d7a349c1bf3296070a2ffd81926a207440e2901e89d70ce45a785ff28b5126e36c984688974dfc3ea848d050a492a217c66520dd106e3dd9408881f040405f431385aa316c37141ef96ea2c9c1de8ab481434f1cb77401d803a2e4204cc73d0f3d00765ab94df0fb62c1419b842f148e00740c5819b013212743a885250f2a2dec06a8acd07964bbc44788d501422e0c3d1844b08165c3cc4f947d0c862e12050d47b1729026600e818b148e10bc28b8b57160a0cdc4db89b31372537c14f8b7f093618e45bd80bd0fe61d5c56680a10f3e0a241e58739018e4bbc0f78b8b166a22440fb8b8325fa21a4463869309d61bc4207401d885e26e4a6f872d003a106c04c874115760c4c05c99050ebd0266217801d29be26e45ab841b29a2560c5bd8a4716fe2c1419b89b713662b349b6828907961f2439c80c72876232c3fc944905b6096c04c8b950e7a626ca6894df053e2e14b7185db1cea36940fb962b08ba57c200ec9b929be1cb43ed801d139e191c5ca444b96ae537cc6d8b7b148e1f6c24d849d0f2a2b341e5844b1729126e5238b57160a0cdca6f87b516fd112e5ab81970316291c2178b05066e26e4a6f82c725de1f24832888f16fe4b0452b849b086a2e1431b844a885f537c5ab8c9116f610bc5bf8b95148e464c566828928760f2c46587f9289a3b4a3dac9b90fb6062c0cb87c9159a1e543da89d28f9350ec1e588c323ae4bba217cb9529be32444dc8b050e5a1f6c24e864728f6195400e952b0f2a358c4e78b83051a5c3c625861314b2177452380d5035a2e142f396350c6e10ba24dc49d0fb619543ca849b1661106e31384970e6602f4648841b0eae2faa24dc49b089a419452b47b5851a2aec3a094f30f131cb4189995304120af23abc75325ad1d46313988c8e0f51840e04693818e1ce4a24869305b51bee29d848d2795106e64898db08f602f4a9b95e5083601ca37bc7d90e960f4c34e828b062227cc44f93b10579078e0f181dd1f811bae96c8ec3133d1a8e0c791c7107e35f21d2c07f010602141d24667907e471a090d403296e1ef409046158f1216f4a1545ff8d9654f22f5d53924ed170639b8a7c8b731becadf45b18c52502a27ec3ed2b9642fa263c48300f64cb451b8f75098e13f4373445b822a0564bd3845a8b3f1ddc83d4577855221122b8d5f90e7e57c22b7c35b2ba9135686998dc899f009cb8244bfaaa6) (ReplayFast.packedGroup 6 0x11ec03086771a910186083817b140a20fc98b825704ea355c67a806119b9056613d84dc808f05a46608d45008e03fe33a8d48808f05a4660816d1a46351402b86850d0605ec23e82431aae09f491a8751188e03fc0238c23006a022c26581592dd2042c63380130ab217b2265c6830b2e16dc2dd8d531a824b8440f84e0848705ec07880570d0a1a0c135846f0486337413a80871be603fc6238c23008e00d4ab0808b02c61fb40858158848709ac01c81632d6a5ba46538c6701eb03d4110416982da348c1218d4908fa02ac26581691aae406413a8cf519ba50ac030c0390d0219fc03081630bb222d2121c10302ee05b46918695010e09f4121469588fe090e3e88d5682db05e413d816d00d211f434a824319811a5634a8d4882db35140818cc10ed205b46a447698cc61bee4c78d528d2b19d46a244dd88f6041c034445b88d205ba110c6850cfe0d34110424584fa1d420b8c66b198105be341867f0ac6105a0b6cd45020619d4660416984de132a0b1c5bb1a82013402b806108ca5cd208ac0f101de3514686826f12b1018e33c8d4480c31a0c34085970b763504232843e80b7096c12f8d0d0156355a02cc6830cfe105c2df845d1a8216eca9c405780ae33040b18c8702d2319c08a816f1a4605c46a4806302be303c34186810cfe5ba422d95150b2e15642c08d412e4234f202bc0571062321c0b081a518cd015e02b8d2302d605946339461190d015e653805b18ce0584643816d1a92303c02b82d50c29015e653805b18ce0584643816d1a92043c02c805700c2057c34286830d2a308c07e86fb122a21543f6808f188e13741228cf48df75eec6ab806300c21a0433f86d68d2b329c02d8c6702da3524bdd8d57021e016402b806300c21a1434186810cfe02343f789170dad016e02d805900ae1a1434181b30362353c611808d28c2321c0b381111a921fb440496dd0cc3113c69e46418362308a2e9c1a5194d09163428681048a0b1c06a802525e1137607b827109ba2dc464f94b72bae490cad045cd9c563c1a277cfd909de07840ee8e3c89df395c0f38f6a874b15142e685d30bc6115208ed855023a0e9422a4219b1021cac10c40af89de052c3208439015d187e2b095228aab155401845f38796123c31f818f0d2a1dbc3b4876b0ee2607a2b5c61f181a1cac2b5873f0a422e542f980bd0646624487587608be7187c606856b0be61a3c37d866117c91bee249872b0fba1ffcc1c864d13221f743c8829b053217f4290872b2bb611342e292a117da00c40db81af157d15ae5e28be5181a186c2f987190c3e4d8447688eb172a1a3c58f88d50ad61cac3ea8bc5091e1bec0588ab711ea2b9c3a0821927b91bee53a8a190cc22de4a23851b15cd19865948b7914ea2e1c55b42c38e5a0b0a30fcbe50df62ec43d0861f0cc1004e00996688cc3296c330949693a318f44e846fb962a2b14585868f163e187c8e086610df52b1632e8b15292e2c2a55ccba5154350aca30953e951f53446db49e58e722792486c3ad0a691deec6b877b03791ea65b28b6b15264e749bf46e596ae1ea448693790c8e1b945af478badd250ac0ae815b0f16163c2c6802d0106504a3d4cb6d0f52290c9b48b670bb64dfc47592c115262cba3d4c7a9121b2d9cc8a8b568f532d7c5ab86e587a64b145ba8b730f5224343724a87813e4722408c029004a02cc4084a81a2e6447c1b88fee94cf60f40df4a5ba92e197437d4a598e2e1dec0dc4a33a9a2560a518c6770949289e13f806885a30b44837906d0cb641ca512d52109065f9250fd41b131a45ba50ec18b056d286e30c92cd25e5284eaea982e94234c3c37f9866907b220c41e42498e761b74124945c941b1c4c38580fb0e3d28160bd895893ff108401849f391ce1bc2189c03d25890086010831289fb008427e40b1804202c21bec02106f916c601085b093e3008459a49e980422be24f3c02114cd278e01095c093b70084ad646ff80421bfa4ebc0212175274e0109606939f0084afa49cb80424e924e3c0212ad126ae01089aa937300844ed474780421d1a4d4c0211795269e0108f7293470084a7b499f80423b124cdc0213245260e0108f9685f7008417d49738042534a4b8c021292925be010900c92db008479649698042435a4b3c021234125760108ee6825f008409740cd804203320a6c0210299233601088cc816f008405b419f8042067a10cc021043125660108aea929700845a5492b80425ac2055c0210155249e0108958903b008440e44a38042128a45dc0211175206601088189233008464749018042323247bc021190523860108c809197008463f415180420542309c0210c2522560108c5a9113008462b486d80423142435c021189d21960108c4a907f0084622481380422b3a408c02118851fce0108c408f97008461f47c9804230e23dac021186d1d46010929e8d53008461545fd804230a2048c02101210c5e01083168a6b008461345338042304a274c0211821132e0108bfe898700845f0448980422f6a239c021179110960108bc6878700844a54345804248aa018c0210061021e0108086865f0cbc6e79054865f48447c142d1865e10948b6406fa9ce4242036c06d0cee53f2036c2d11fc901ae010833b310201ac036975f007a1cf43de82d518561f64638982d2b3a170c03783790d92)))) (q (q (ReplayFast.packedGroup 6 0x3463380470016321c341867f00ce353c2b284170b7e5424922846b1a820dc42cb8d57240e33d2033c6830cfe011c0658c2300ce129c20a845f1a8211ac6ab802d1a8a12dc074800d18ce002c643810d00ae303cc329711129e211c1a3834d053e103466e89dd188e1d3c5b0406781d200b46a2800b190e0034633810d0076019c22f8d4119f2311c206880e81970034633802d1a8a120401d8057035e551c264957f194e137c071806708be350467c80cb188d019e0058c870092015c72c80671a1a09ac6718d5681c71cfc60780ef01c63434623875909ea2762033c00b190e0124955402d801a319c02386830cfe119c8f684150aca12ac6a78c23036a19e4660400d808e00ec341867f001a355c2358415005a33040798d2300ba002c643804900ae1a0433f89e71a1a09a4077806711e61b5a079c00d0f9a355a016c67f0d06011c0068d5708d610540d88c23095e00b2006c181008e1a0c33f8485001a03c6b98841680bf06b4653405d9a8a12ac2548c23036e353a006c1810d0a19fc032846708be35146a0883f1a1a00346608061020a215cb75884f19ba087c151864080b307140e681d1194e311cbc98d52801b06044e1800c808f00ec0058c8711522284451885d102a211c0238cc100b21174032805f08d2119c235845f1a9235146ab8d4100ba34340788c6700f203ec0808c471846073452496f3058e0b2c26f863b19e903c60058c8700921a14341810d30c61fb40e680892a3e311a03cc00b190e1a143408181103a32bc69196a119e9017602c845f1a8211ac6ab84671a8a11a46a4845d008e227441588a1102a002c6438057020e20fc3ad818118ce2eb46a795e72a8e2d8490284df1846311c83f96f280b3011c66088a1105a227401d800b190e01646a480f300ba319c0c0810f01de03c408a80791a1a351467a8ca713ce12e4691410f807622740238cc101e6228c423800b259e321a02ec03b113a011c66080591a92228c423810f008e330444e882b1152214c0058c8700ae017407780e901e234346118d4513ce006c5d68d23068e353c11084c9056a3372087c0f330c503fe607826704b609a41308d2319ea355c66e97bb0412152cb8986bb06aa109437140f38016321c0248057038a07340e78ca7188e34dc4b58d0d01de019c12d826904c233d46ab8cdd04120bc49dd4059808e330444e882b0016321c02c8c67021a158cbdf40ad8b3a38c203cc0e90356308a02cc03b1142011c6608059194e011c66081ad00b719ac6a74059905a002c64380490d0a1a0c05a811119fe16743f68d531a82023c0468c472e6e308a023c8a10076016402d8d490ac6011c633405b9152217403088a5101a2274450803b0016321c02480570d0a1a0c03c8d4501e6037c08180f701fa019c6868c471846016c1338261015a022c67a8d2319ba0a7c3f6856f021a319a079c0791a8a0614454885d00c201642ac88a1115a00ec34080f31a825cbc71840f3913a22a40058c870092015c340867f08ee327c12b806701e6343498b888904ea33d469185d919b901e60c280590ab259c2030c00b190e1a04234846708d6117c6a48d451aae35040c2810508a61bfcb758cf51a46096466e4059913a20ac0058c8700b2548c6334059914200ec023c00b190e01243428683036206946118ca7011a04443f6402d8366353a005c169005a20c4653810f001634f402b8681296e165c02388af1c6235042dd8d490ac6550c22d4047805a20c4653810f001634f401d86850d06228c22d8d490b7601646a08565009a353c3f7808d036a308a016ccc128c2319c0058d3d0d0200b46a484690cbe158c0b78d5311422274456882b2d965efc653810b24fa49bc2cb868d1a8100b64c7800c8017002c6a2802d198219d433186fb1a9100b60308ca728c2319c0238d0d181e05dca5b9403005a00ac01281631aae01e40ac8d2312de2144bc7882701fd058ea5b859702ee51846338037008e34340058d4501e61a0c340867f04d211bc0b186d71a92245432d88ad1aa610fcb138d4082b30094015802d18ce303c03c8d2312de099c110978f19b903feb518cdc80f31544936807906ba1efc2c4406180163514418969701fe3302005cc0f001635240308cc1106211ec978861528c200b42bf8859085613040e040618016352460781f52d2e4bc430a9461005a15fc42c81b8801b19946a9400b88f6011c686805702b23304005816d28c2319c0ba81791a46018413380ef009a118c00688030b2e209c2eb815d02165efa006c6830d02118c0064175a8c2021c9838101037105b601b803518ce308c0ba80f58202021a030cd4107fa543432f8d528017095c040807d02b2330423d80471a1a1a14341930702aa056ca308ca7004a042c2cb8c6700c200dc69188cd16fa355c67a8471009603d40058c47011e1fb20acc47b008e343402b86850d0605dc6308831020a095c65394b7280651842cb80250216319c01b80611a4623345be8d5719ea11c402580f5188e0394047924881eb1a14a8f885f1a81018663380250d0219fc3e88d5704f2114c66e8cf5069a3a1416382cb01aa311a023c04708f6056469180f5198205dc41f8d5700c21f446a44169a8c2319a030c0612de903d602381591a4605a4b748c670cee352450296b504ae09d465380f519b905a602381591a46) (q (ReplayFast.packedGroup 6 0x16466084c1020a14b426f801b1a9200e40058c87005a319c086803500921a143418681036a308c01d8d41088622bc3f7808d0352329a01dc04709ee016c6a940158d061a140058c87005a319c08680350092006c6a4803900ee20bc3f78089001a34f4023847b181e1a0401d84df002a35041fe84f709f613c46a98c4700b6023c6118ca7098a5d0c7ab9573035e46944c5828d084900ee34186850016321c0168c67021a00d402487ef1046006c6a4800d1a7a011c23d8f251846187c0458d4f188e1304bb2401b803600ec623800d1a7a011c23d8c0f1091006e023803b188e03ec02e8d410036308c0058c87005a319c0868035001a34f423d80490d0a1a0c34084df09fe354c2d08443115e22d445b87ef10ba20d404689351e3a329c0f48cc120ca34dc0c282c705e2021c16b8cf4807701746a0801b1846002c643802d18ce043401a8047001a34f402486850d061a04070808b0fea1fbc42e88af00be137c01d844300c210f402c814b1aae01946608247030a04147088cf480bf1a0c342800b190e00b4633810d006a012400d8c2301161fbc41788170fda01746a0804700ae017c03189352cea29242cb8437058e144c12b823d19ea0934a8d802719ba03fc1318d0d13ce348a031c0470016321c01a802d18ce043400d8c2300921a0c342808b0fe2203402c8cc125a65b6202fc6830d0a002c643802d18ce043401a80490036308c04587ef115e038402e8d41008e1a0401d844300b2165cb7a8cc080bb006c611800b190e00b4633810d006a011c0068d3d00921a1434183fd2da2354c02d96ed0b2e0174623808b03ce4b6a02ec05f001a34f41fe801b1846011cb688d5300b65bb42cb97771a9e002c64380fb279a129c02e81dd1512329a02fc01b1846011c0068d3d07fa5b446a9805b181e037c07480eb01c24f346608d0d188e12d47c7968d0ecd01760168c670016321c49a882f0cb24b9c66097012e9a329a02dc00b190e00b4633810d006a011c02484df09f6311c070808b03ce00ea00dc00b190e00b4633810d001a34f4023847b00ae303c262810100ba156402f85971e4a3d5c2b884df070202cc396812d003620846ab88ad00c2350410e805b0d490186341868108ca10f202fc05d0ab2011c080800d1a7a13140058c87005a319c086847b00ae303c34186811e4a3d5c2b884df070202cc09692450036208402c88ad1982110c0c284311a8101760068d3d008e00b4633847b0016321c02e88b7106a5cbc49a8059058a330202ec00d1a7a011cab98d4110b200a400d8d5708ca1a0c340843d09be3c9200dc047001a34f4ba1829f020200b4633800b190e303c4dd8cdd00ba2144413801b069a348c0c3892680bb00b463386850cfe46ccab88cf516e2348a016c02d001a1982016c047001a34f40058c871a9200e402e8c2300c2353cb458d4108c600b40d988b7198220d405a805e80bb017401c8047001a34f40058c872ae606c40d58d411982329c23184bf005901863358061198101760068d3d0b0e353c0b8805d184601862e98039006a003469e804708f6002c6438049181e1a143418111011a1fbc417807703ba07646a98491188d01760068d3d0b0e353c33581b1198100e62cb803880b7040426283fd279e1a8427c84f112ea253201cc047001a34f40058063190d00d6023800d1a7a00dc01c803518ce337461181b1198201746a480610b0e016a031c59b0b3a354c2118d4080c3003469e8047006e319c01c8cdd006a308c02e8d490202131423d8ae529c60d146ab87d11a450176080847b030216045728086808f011c0318cc0808f003469e805d1a9211f46a2800b190e012402b86850d0606140308ca70222019c611803501da02343f787ed104220240238c4701ee021c12b80790ffa319c23097012a1e2ef46a040478016321c08881d9008d01e634186850016321c0308ca70222019c6118035009202343f788571a8a03b40068d3d00ba352423e805700fa095c3fe807908de355a033c0670362319a033c05d1a92018465380670ab2032c2cb800d1a7a11f49e3892a8197002c643804900ae1a1408880370d06004c0478c47025a208445680890d025a446a998d52e6e02b626f84431a81019e0068d3d00ba5c346a44061835235143368d4e80bb19cc6a2404781ce003469e800b190e012402b86850d061fbc01d882f09be138c0a78d410b2e4f3a01dc6850d064e2a016c6830d02167421f400d8d0619fc023800d1a9211a422d841518ce01740068d490cfe1a0c0238469082e157c6a7845b18ce002c6438681035a329c08881b31982016401d802d1a8100eeb529553015900b60168047001a352422d8c670d0619fc2348415094e105c2af8d4f0366330402c800b190e06b465381110076012402b868519f211d4ad18c470a5a308c883808f020e1fbc3f68d0d102e1ff44048929060a2922016c047001a352422d8c670d0619fc2348415094e105c2af8d4f0366330402c800b190e06b465381110d02137c00a8d4119f213dc6238d530b365392006c0470d0619fc0168d450902019c660818501e200b46a2848100ce33040c28105010e095c0068c6708d6117c0308d571a82215c37f96eb109e348c1108cdc80cf00b46a2806700b3002c02c8c8680cf0034633802d1a8a12040058c8700ce348c0c3925a80cf) (ReplayFast.packedGroup 6 0x610402f8c9b1ce500661f38005034a06cca5683e928c2004c02b81b102fa012c188831d00321fa4033c6690cda43dc4ac97bd1cbd012e1f383e91f3600140be866d21ee20fc07380ef0b56256419381ee80270f9c962800528c20fa48fa93c523f20c6418882e506c629c40f7957b07922dd2002c3e7000a574c00991ff063250846064013800a0f9c1f48089015a28ec02587870026040c07f807500ce09d49ea8311064651445718a71181a17d43b680c7258a1f943a48bc080eb0f9c00983e91f3603fc7da810d02c20e84095804d9052226c1e0404b87ce001400995d307d228ec0568089076a0ecc9f781a727925ea47cd80ff1bee3ed4864857721e9004e4188076800b00140fe831706320c54056808902060fa41f3804b0b5611f464f8959181a29c49bc991523e2263c2f387870f0a15643678365035206d43128d71024e192c03a89a90406013404780130716051c7da408fa2a61f348cf404d87ce039c8bc4013809a00dc1fb953b00261b940c68dc0809707f40028319020602ac1228c0d23e22ed48f9400581ae02b41f483e7000a450c02592c523ea43d4120808f2ebe03c4a5b8fb502962fba047c3e7258a301a025c0ad07d20f9c00280d7009647d4bbe90f4809702b41f483e7000a303453a804b064e040cca281fd010d012ea5b938d17e5001606b80ad01120fa41f38303000a032c074833933020b4c447804b011e546c0338b28811f040c7cd8831296e500c810802501aa3ad43e7917f015616dc2dd918303c25e6c537404b9a7234ec005816b006e4b148fa8f9b21fa05dc41894b7280604840258373047e4084b7f95b5004a042c3cb98d50b6e589c4978eb522fe45ec2ad808f07f6004a074c0e9258a47d4a0e8b7281d3040c57b806704ea546c6068f9b21fa05dca5b8241010e65145b9400581ae02b404483e907ce001407981f924c60d941b08da30f0e03a47ce824116e64b14606832326021b6483340f386962bda002c0d701e60ce4044834b015a0f9c0878145296e045460687cd0f7a55dc00287e4822b0f9cbaf8b28821f03cc1f3810f23ea4b1408a8323140d04561f380b4821f02b41f380ff81d203fc3e68fda81ff02ac3e78fd481e702b41f483e703f2498c1b080e90f9a3f6c0558fd50ce603cc7e940e986e203a2079d76d045e5dca074c7cd0f9e4444055910c81af022407480f301ae0d2c55e40f381960e1c55e40e9958e02b41f483e72286035c55e83bd14f60c8c57140d787d20f9c1b2878715ce4c0c57140ad87ce02b44189403023e0ed406b40ad87ce0fa405680ed0206035ca2880f3079a2b8c19380e915cd03ce53880ad07ce03b406b810328a229d419383e902060f9c074d42329565094981878503fa06740d480872352342c02b85232962286a06bc3e707d2035c05680e925d203bc52080f187d20f9c19193030f0e0d946c740ef879a0f2456340e981da03a47cd40eda3fe47d4ae992c525d103a60818831296e500c80d802b004a047c8ff80d5076a43cc75282cf03be2b1c2ae92c52ebe159a056c0d707d20f9c18c80e914e203b40568fb281db05140f28f9b05ca3a92065c3e907ce498c0658f9a81d30c641f483e701ce0d9451d8787218629ca073c31106323034a1081ee81af02241f480d701ce0d2c0748a3b28422ca2074c3e901ae0224073834b06220c6407491f10f0e0d9457a83c91b1d03a606b831914e5039e06b80e7015b20c4a5b928b0159039e1b787cd0f9e3f3c0558fc881af0db41b7808907d20f9c06b834706960d340738f932a363e6a073c1031062500c015802523fe03548598e8b20265ea40ef80e3864629c206bc3e901ae28ec55e83cd1469035e06b83c7079228aa06bcac7079a290a044c0e907ce02244189403023e0ed401294b701c60fa406b8d1f02060db477f83a3015a03540738ac681d30f9c04488312806047c1da83e924c652dc07180d71a3e3bf479183a301d22b1c056c319015903a61e68387145d039e1b682cf1c4d035e1f483e701ae022441883e727920edc081817704de52dca01802b23fe273c056d91514e5022607383e901123bb477a80ab0f9a3be2044c0e707d20f9c04480e3015a4f24137836f01d23cec0c289591e7203b41db8eff0746290a076c66d03523cf2073c3e901c6175433980e71e7e07f441f40e986de076c0f28eff1c4e0b94ae240e79e720dbc77940e387d20f9c06bcf350f9a1f3c7a880ab1e99032e13783e907ce07e470f8319016b4b1460640ad9e663d041b78eee8113559c0448f2706e23bc2044c36f06da3baa02bd15d00ad01e63bf869080ef0ed41a1940280cf3c5c6ae40658f261e1c82f8ab280c7018c7e6902d03b6460a031c1e3204207a47b4406182aa056c2a8811f1071017e05e82bb1992275423d853280bb0b9494b405b88ee5a5202cc50105de28343c14057a21e45747eb837122b1011e2428cae807704b491d986280730e4468c8362806b0fdc22f8412805b16f4398401b82fa021a00ac02f0cdd0036262847b020215c41c095f88017011c0168c670036352401c801500b233040068d4f0ac2002c61181a70196329a005c01b1a9200b4633800d1a9e1584023801500b2330408280390016321c08680350092015c34286830d02187c00988210112022c4568c472a3e02b406b400d808e003469e847b002a))) (q (ReplayFast.packedGroup 6 0x515419d836f06db06941b68a8a86df0fac5ca436d84ee0d921aac7130e160d8c13c875e869b03ac18643218676041c18b9528863b0c741c98b94863b04ec51d4247828218aa016c48106760c841b2818706d209dc04385250202041465189e705aa1f74b3896db0bde1c5401685af063a091c196871d05360a641a680e900620654a2a434d802a1022196c24706760ee40ce871914ea41fc7248da9054a2ada190c181028259c218ec2f10be10c5e13d8cfa862b041cad24301b01e0a54bfa42f78dc22c0a178c54510710bbe14b895505e60bf2172cae705bf031c5e242d78c0e28a451142d385ee5e7c17c42cf80fa2c4215cd0db219e0d3c8a640fd9e5e3ca41658e2c80cb03f4bbf97c705a60a3c1dc878700ca0b5a07ec24701fa019416997c9051e0ee447b81b1250606d41a182b9156608040c2928725e64d9c9b58a1e85734a0c1238065051e0b4c1dc82cf0fba55bc1a180b30062100c4ba8b1b0efe06d4be481b11c320ff415c82df2e825c5216fc6ed0d6e5fba16bc7e317250b4e0d38246859f0b3c123406580ca091c07e828f07ba4a0c0d380b3036a06c4a01928b076e0ee447b80d5250e0f443c392f31356297c7f88a7480cb091c0c280fd051e0f740d380b3036a06c4978956f07720b4ca1e80650bcd0b4e3c9877f1a1638645599538859f069c8e942c5833a23da12ec26704ba43ba15acb19070e2d2213ec56508d6001a137d7f90b0612ea123c247051e632c6064265976a18aa123c28f31964b5c123826387a22e42130c831064109667878ef71c42074425e4247b16a4fba122d0e5069e3d62121c72b08fa1214269416db2822ec2015c1810986121419389590652327c0b6822108b200ac328803d0282023eaca80f280570c9c0c0895902da0884b74802b000a087c047423f909a29d20b6c181064e256401585e7098612141948c9f000a434c22c81b728c205b20dbc03d2ebd05b62f3816d011f023c53a416d830216d42d6864f266a1f6cba9819b00426112015c02b030206dc261848508fa0c9c4ac872b274100ae0c084c3213615f4242847d064e25641948c9f064606dc315854d0fb606b42be81810d16434c051816d0c2e16d40108143126e00acac997a90d4d01463ec8050844317942f184c2843f00f447d421983b24052106c04925f500060cb819d27ee00020fcd081205e3f420f7c7c10f1d07a639e821883cb1b24ae686c283c7180c1e141df9b7607340e28da72f2637120eec5213115064eacb988b0ec906368468ecb0ce207348d58ff282eb036c39f871e81cb05d40728dea82eb3a640758da082e343fc89682cb1d7505be19c82890e6e090499592eb2aee244c0ec88d282db154c204416b89161f5c144943b0e7224720b4c101124d058e0c792ea82b307143398e74829f1d043c441458e86106a09cc3c90d4504ae0a282de824303ec4b140e7867e039a071c50901c5035e01e80d680271e94009411f8f7a1ab202dc5b300b5046624a958a822b1c6c506410f8e7a5482081c0051d9d03fe00292c281e70fb400283ee81e315fc13240ed8faa064a074c3b1134d039e314897081c703e44bb40d78fb21f9a065c78d12c102b63888138811f142c72d4089811219c43369078811341f433c919080ef06e4a1781c2803330142b58bfc800b001403b80ad0f4e0a6c18c83e702065144a55873d11f65d7cae981fd324a0654261864b0062148c22289d6800b01dc18c8005147a2b0403b832300320fa41f3808916522adc5bc83bd0796023c8a14089811201dc18c8323003200141f388fb0c8e012ca5a805f1d6a031c59f408980ee0c641918019000a040c1f483e701121cfc056975f03fa130c29189e926ca017c025917d0ce619b48bf91810156426c9e9847d036a2c1a056c00516a9023e3e687cf230a02ac8bf4089a35223ec38c8b29156e2de41e583bd230501de0028b5280cf2fec5ba883b178500660028b5300ce0064002810307d20f9c18c8b550fb24c0cbaf88fb0f0e0d94a0781b3034a179c0258a3d26d6397c8d180db13ea286a033c3e9142e07f40aa405f95222cbc1de8af0809728f459783cb158100661f4801902fa28ea00cc2d507d20f9cae9944b27ce48c419d8cfd06c60cb44f193228027109c4d198e8800b004c002817d07ce06cc0d280192ba651541db83b50e3a0a6c3c981190062050c606820d0985006653a83e707d2040c00281a528c206cc0be80191cc2015c17281f900cd00661f383e9000a518400c804b1f36281c18e805e809700641f38103000a06940d9817d0096019a03ac66d1f8d019e98b946101da47d48ff8027005603540a184ef1c3a6514606401987d2006402f804b03f1017e0029461034a05f41f483e700be012e18c8c0c80330c9c6064013800a0fa41f381b3034a5184a56801300ae00640a08a530cd219b487b804b064e54dca1e96e509fe397a025c00502fa0f9c1f494610cda43dc41f8669258a040c043805f12b211ec18c93791cbe2a04947946b301900661f383e9000a06cca3081a5295a004c02b817d003209d402580670462418c013866d00be43dc3a593792e660c02033c3e700960014a3083e902fa0c4402fc6690cda195c03390f712b24112025c3e7000a51841f48f9b01c6363a00cc3e707d200140d99461034a52b400980571f3606c40be80191b1e) (q (ReplayFast.packedGroup 6 0x10945da86aa824b0cec00480710eca067c98781252461067e042807d033e0c6a092c33b07a20e74a07411b824a050408d419f810e2074b0b4125823601c4a3a833b00124c3c1dc87651ede0b543ee836506d20c6c0c393ab010e0bfc38a85af2d6656e4b7798dd0b12512c9cc93bd0d9d046e038833b00121d9408d972706c9046e0c0972480e3049408d833b05aa1f7403887152b3a2e52038c071024a060408d833b062e002417f971721a62e5439e98810e1a0caa092c009215a01c4092806b048e06b409dc33b24fe0b543ee83b5077255bc47b871d03c61f7c3714125972a046e038813b033e01c419d83630652512c00482d502360ee49d6802b0249067e194807100120cec4cd8a8307c61a2ca2a8485024b06b4856407186760b541b2836900e22a0c1c9811b93c60aba038c33b06ca0c5c00482d5172a1cf4c408071073a5534c168ce10e5a088c3ae92010dd101c619d8365062e5f24c16839c8073181c3264009803600245ca402d953e2e1200dc2d500120834016833b003649fc01c836506d20e4c1c8807105f60674be483b92ade1c7411981e303de278cc394071800a0f945089230807300e400d820d0012194416240398036149429180390276021a01cc33b007206cc436401b80120834016833b00361494290852300e2001408a8a3b06c606940be83b9010e09e4c33411587260e44043407180720bec043824707260d9200dc20d00121934016833b00364f9c91895d301e633f4ae5870b0726249c4b9808730ce11ec0029469024a0da200dd44b26da0834004864d071a0cec03883b9047e041400283e530ce28ec1b1848304f2006a038d44b041a0024326802d06760dbc038839307ca25cc17d81250c5606bc1b484ed1b7a3454a2981ef279e3d243624071841a00240168a3b034a06b417d4009841a0cec00483d131461e9cade945501e633f4ae587850e3a0e4c04385230ca6067c32540098012067408a400980e200243dd8785067601ac106802d022a046c08b81df024a1f7cb9492312ba61c7414d832130ce00c40a0840931163d2417b41df80d64f9c3ef8125848e428208dc33b31020454832820d00120e34038873d00d600b41b2954d023633849f3870d0fbe5b545da826525e6049208dc00906760d94c088369310204543dd8785041a609408d87df2e5248c4ae9871d0536619c2c48409032a00c208dc00906760d94aa6981131020454832820d00e21eec39e806b005a14b48e6811a824b396c523411b86760d941b4827700d6065460e862b04ca0eec00a8227006104561068009071a01c419d9881076a0ee43ef8115109a291a038c33b243a46b2004c33b00d600b416a87dd0dc601c400487cb0fe61524949818d00a21d9cae3811b034a06a42c6411b841a1f7416a833b0dc600242a4806b00e21f2c3f9838d0e7a088cc40906525265c7c0c68a372e8e01443948767148e402408d8ea3024a2e2a0c6c4f31619046e16a86e30a924a4cb8f90af20ca062c29b830302361d5451b89df1619046e1818a47252618b41c6873d0ebe5d1c39087292196046c1238369042e2e2c3cc81250d2e23fc47388db0bf62b2a092c6cd1719046e0ef97ff054a2ab453c8a990d9a1bf2004c7dd05aa0cec371800900e31ed4949400980d61f7416a833b0dc61004c40820d005a0d1c1d0862b00e21c2c39687290eb21d541dc929320ca0494857838d0aae4d64017840521963a6c0c6836d02362d046ce92f30012280452391ab2ffe200444c83bf03be0a947d641df83be374a0c6c2331605046e106838d00d642bc19d988120ca00b412b827706da35e49798235148e4dac0c690a717d207dcb154071a526046c106806b0c561cf432585250a4613cc028870d05360c84207873d00e21d7a08dc7dd05aa0cec371873d00d6083451d83630236155cbf6802900a21c34190840f0422091c39e829929a2560c0df4211b1020454b74873d0a4a148c14c875f04f2291c043817d04210a661d887e4841b00b419d82d5053201ac39e883912a20bc43de854f0c5614d435498a304460c741968a3b28c208340288b0d09e219242e5420d86760b5414c883900d60bc43de86a90e7a2544c51853504460c74979862b31024194857832d1476518401681a516820c546ce820d2a3610041a387dd07421d549498a55308e002487485c3140246ac3fe889707810cb6c0882772a9a50341a28c1c863b0cec16a8363238a0dc2111c33b05aa1c34274822323c65f2a14cc29906760ee41aa81050a4a041c07d8101063a4c1c1b9864f06590dce19d829927a10dc610a81990bf90d565ca833b05320ee41aa836f86da00e21aac31d06760a641dc9307005a021c23a85230b9606743274299863a0cec16a871d05360a3c14c85fd06aa041c18b832113c6021c119865306c60da401883e3022e51521aac33b052a1c4c385831d06de0f7ccc28371020a0f941aa808686e30cec18e870b0e260a3c14c82d50a6a0dbccc28295076204543df829b0bfa1c7401687dd06e225cc043840f0a4a06fc0dc824728c204d444580310b861024c33858914ea38dc5738ab7178a031c531437186760a541b7803907bd0dbe18e9455260e0a5408a8299053617f438e802d06de25cc0ce81950062194c04381050a4a193c2e583fd28a60dc41f88a4686e34bcc315908886df) (ReplayFast.packedGroup 6 0x4f5c23d834480af4b1496a83f323ea0cbc338805681c351d468580e10055040e0818f8c880348945ea413184fe5032076cbf116a629c45718bc3015e301a004c41328ce104c1e884010f761ef43c3800916a6301ca5693dd076649f4538813115c50026209992501da106c2098787081a00241e884010f7a176ca5693dd24fa03cccb08a6115b629b41e68fd482635ebc2e840ed88261e1c2068009083618b41e884010f761ef43bb94ad032a06649ee83b32ba649f4079818b2f5e29b4098879d01d904c655e8b230ba228d2076c5db066a03b456f841514dd03b629e87d50d020a640768131149a16c4528441b88261e1c2068a9100120f4420087bb0f7a1ddc5a89925295a06540cc93dd2ba603cc5a4864b00622b04aca8417167a4cc4c878d61064e1ba220bc727089510561e6824688272e4439e84010f761ef420a87df07aa291c209825531fe094c8fa8405005e009c35f808500fa1d9422b80d50a2a14b220ac4010f761ef43c38b37171a62041d983b524fa2b34bd782411746291a209c6370bb62cdc5c68acd005a09047d2942b223910361e893ee880b63fc8fa995088031eec3de87ad0f0e2d1c5f78b8507a24fbc5548401162e553c19a8bf127ba1e9cae980f314ba2b6414197af210e0f3439b8241216a43f415097dc88031ef43c383d127de2fc4004c3d12462512c004930f003e299407943fb9a6227221f6c47309b50f9e0fe81ff0026268c89c8086873f1cec39487a531d21a94a8d97a5328d02be1208737015d0db6927980f076e0ed4389829b0686322a001c00300fe05f42f7431d863a2fca0b2cfe716863f82055c4ad095e461a001c17d2e2e34042f3836d07ce06cc0d88fbf02824f1c1cf8b910ab25bd40d2960d21a61a2cb7c83b7172a0144b74872d0156537c80490e71f96462c8c88e0b229a059400143eb90da00721f3c36d0bce050453680f2815702ac68093652a62179a1b6d883036606941b68489295a0f9a1b6c00502fa0facb0681a5036606c46808b531f7e17546e38a7106da1ea45ad436d975e2fec0c7861d06d90fae1f683d30fb2069400283c51a0205f41f587df0bde5c5c2f394752782160c2b9814116a60c54bd18ae314e260345ba83f782de301a1f6c1a503660f9c1f58e1d0bcd0f9e3268a5f036606c468096f51f7e0f9a1f5d6e70bcd0fa62548e0487cf37345d842bba8ea303207ad77f0576624c74e992b090603d21efc29527d10f0e4cd832318390f0639e803d0ec50ea62428187010d026e2e789d70c95005e00b809b2e650e763ed855500410e2639b87b72fbd0dd68ca91b11c3646fc6c490e486e70dcc1ba919d0ac23d2a1bac5630abe3d3a1b9d19b23450dc61a1803082cf3c147a286751e8505860b38fc902c23d120b3c1672ab905a63ed89a50f2a02fa070c319252d02a655d95eb02d2464a045c08b01c2202c054436f96262bdc0118af085730ae478f425f84d6097c5e9419f837e070c972819e86db41044d7903c86cb00949d4435d85aa0504212859286b319b41aac67323290cb6a748b72864318dc5f942a986420aa46f682a11bb10aa615482a521790c8686a912b0546380a18eca7502962d5218dd5d52b324c02108c72716e61f8410843178cfe25f217ac7270fc1016602c82f4862b1c5cb7086e286171c3c2e4867309fe3d5217bcd732726422a177c86d31a2067430287c885af1f64c8787910a424cc4102850f065200f423c811501e50b26ca6810529ad08be39e89012fca043c51282d732920e4408a933b017224cc11782c90f761ba2164c2d50fb24a4c164864b14b2252c2a9835c85af07f4446822685931cb440893e105aa1cf43ec9369318a17f4c8295f1103604141ac81b8855f1214079803d12ba23140a08b2a85331a04ca14261866e0ef414382612b2108363ea820c824b26f49b681252e6509c66fc983122c109b613f96ee84cb448c3e7912e84c3076c1d44247866a1e743ea87b3029614f4557888124ce16e4496423f8f621e7419b8866846b0984383423388be0fdca61422d8282514c68a858c844f120c082808684475ba4a5b838884231b94563420d86720f2429e91eb13a214f4c7d4209859252ea0f0c1a50411075698681cd0c69072e0e58e53203e07547fe41cb83c239ac0e58eb083c3071c0f0907284130cec8d641f7806e05841854135826a06e20f1d40327520fd20efc105146e1274c82419f822e0d5a09fc3c913f104c63dc93af2c29003e29c800e824b1d04177411b841209b467398730465042613880f2812755b430b404d843a1e4491f4039845a004c043401f8012046c00f8039027e15640af834707424d4c4c2804d026100e608d833b001201c498783b90fba00e4856401f823600248568009023601c4987833b0772007c3ee80399b6e0b5ca17401f867600240388765033e046c01c833b00124c3c1dc87651ede338439697e331264b5c9f0873b0b12024c374801f08f225a201cc0090236049419d80710eca067c98783b91ede0b540ef81f70e760dd436d876305f6021c39581af0072042410683691e92078a106c00906760b543ee85750dc61ae4c6e939928962e520fbc009023601c43b286e908fe42b40a082d503c734542c841df82360cec0048071261e0ee43b28f6f0e52268c3b1932f0ffe4e64084809302820d941b482270d3e))))) (q (q (q (ReplayFast.packedGroup 6 0xa9475793ad058e096c024830903ee21cc22e88250bd21564a91420382962fc20b2c20302c909765b38aa9077a2c5a098cb7316460ef45584047808e0f4c098404783fe061402381a904120f8412e802f25ee23a4b768a2d278e094a12ed3c7049908261e880b48253449c7988faf226643bc12e834b10e9044e31682c514bd02d60818c0c80c702d408281850902021c13b8b7d13ce04a4ac181152a72044c6068b5514ea03d4508928d15ce0f340318a07076e069c1548ab680c7082483297bd01aa0d940314113aebe4da47c740b5816a061407f8765181a0a640898003030a03fc05a8129258a430c3c39539278e29b495b847d257e09ac1b442998532044c5364299822602d40c280ff0eca04a460685e705322dd400489b885332b8c5a98a71079a54e423e92c50bce000c076874928f61f9436781a9036a4f4c5d78dc1031e2fea089c0b5030a03fc3b2812903ea044c14c8c0d15c629c4c5393690f7a204c0334299822602d40c280ff0eca04a4b918277287a30345718b5314e21ef43f283cd0e061a949629265164e60343574205adfe3032089c205322a02d40c280ff022509ae7068e2505f20b4c160874d28d2009cc6a4205830a02d407f8765172104c6a9c8005057502d60948131016a23f2098c27f07525c64094975f03fe2e52094c18507ca2e44094813107ca0de43b2412987ca2e545c8873d0252041437f89e7084d080e4c984af095236e2094d3692831044e3b28c0c80a7014c53a401b8036007c002930f30c248c40d283e51475033e155826a80e707f40ff808680a729c40398a5d147a044c521833900a62984067864b0fb2294c101812914d20c5c526872b255218a449f89908253080c0948a2b019e014c039864b0e7a1f643948a4725fe0c641e98a393211080e0948a2b0f76613452341298252291a0a2c6d90936546cbba412980e6297451e87b90226290c19c805314c214f4067864b0c5a1f543ec85db025229a433f8799062e248c52688e30e564aa42d18435132104a63948129062661ca094c113148628f41e38289058e033c02980730c9629745308a6f300e1cdc0a28303169e1f340944145a6624c8452686cb26fe4b8cc984073819e014c39e87bd0c92291c981984d036e28f41e28a2b028a28d40398a690e5261cc3af8a6f0d961aba039ca47147a051451a838700a6044c52180cf0c921ef498183c5309a28ac19c81b70e7a1a3cc9389eb144229bc39697e5021e28944c082c90a5a02f4039414580a629840898a43019e19245278a47147a1ef498183c5309a28ac144873914a615143d981b7091e18b43ea873d05aa08bc5108203112219f41028a690cfe1c9495d83991192242cbe28a6f028a10d42d995a9009e2932102c2890e5261cc3af8a6f0d9629f41538128840728ac39c890f11ea29a439498730ebe29bcc0398f2819f044c521805314c21f64523959d27be23ec9bc8a5d14de0f1451e8a2b019e0ce45278205149a0a643e287c728b5014e0298113888a291a029ca470226294c9be8645272229a452e8647149e1cf439587d923921f0c0c586230f3e290c0298a3d0662015c51587b9124a00f43ef85db0f32224444786bf121e240c36589790fa629bc1c381e5146a00bc20e835c83230a4c14b839c82272934529947b149e137c0c88a690226014c5234191891629c439e8a430fae137c3948a4714a6014c51e805714560f1c19c803d0e7261cc3af8a6f0d9629f4a2d8727070a28841f399488227291c5218a2b05121f5c39c8723091619fc38092bd100a494c40388c9117e1e644ab895b147a1ecc19c97c5124a247c537811327be18b42338a610a7a06442a085f72b5212c421a845f087e5ee445782030fdd119e233992514e9119e26f8a7108ce11a42538a750e7a294c02b989b2afa18940a0803d28ea17aa234c323319a08bc53a446794e2119c53a84a709be56cc08782c93209119e51a8a7109be288453a844500a6290c51e93131455014e1e9874b00ad00fe233803f038a014a233cf7b1ec6071c71a44639cda53d472a44618c4a532222dc19d027704ec436445986760b540a090ab25621514b77858e88af18ac34944538a464fca192c32525b9112e0dc84c9037910f60ce862a880f13c4a9a4107801214ac3ec94d1020e14b446b9293010a11d454b84070c0a18ac325934f02aa0b32203c009020e14b404288df06560f7429587d9020e14b40428a9700121cf43f2929329a2133446f832b08ea235c0aa801f087a0bbc0de864b031a101c2e744458012628a0dbc64b036e193a221c0052b3d10f61ee80b109e60bbc327852d29a2192c0048475059a050a21bc0f307ea00f45944431a13a087484b442b800a57ea213c6bf11ad108e3438f2515750d4e324933284d7086c455887b127647544bf835304d611ac8f2441b91262104477888f25822a4cb0a866b03d9105629d86330a5d104e333893c83db052c31b81ec881b0df432643fda09a3e540e68e8287e7191c89d9832873f1e945ce432f8db20e7a070c33f067a22541fe896680af29c43f2800914a61fa43f287bd0c9618943f487e50eee1ef4523864b258a015c08193d701e60014508879f01c204149e640e18eca335ccd040578fca1ddc3ec87bd157228f43f48785148e192c02b83f1064e0ca419790ad01c22222197c9e72abe) (q (ReplayFast.packedGroup 6 0x14a034c03d01e600ccbaf8329000a18ac1e1802b13ce148c32790a0805700141918c6f215a00aca6e8308807700ec0348033000a179c06c89d30c560c8c194803d01e6042c075812f022a281a085c03d01e600cc00285e701b2274c31587db179e0c8c18c942f021635b470383a3022601dcb33982b206606845224113979e179caf0870f14e9042e0198327000a260c4d8807681b300cc194803d000a087c07986470c5642b429183c280d300ec0198323063200f400285e700d21f6410f936b021642b43ad8c6f13625ba406c410b8e7a50bc0ab805681b30014019821f00ee00f4079832706520d14047835b26061ddcba28323215a06fc23d950b06ea331c35a929080d300cc0028bcf0bce0c64194803d0ca2036c17b8edf2152074c029403b807600cc18c803d000a179c9b58a5526a6465c6a687590ea650bc06c903300a500ee01e80f300660c8c18c8327000a179c9b58a5526a6465c6a68983285e0a640dc403382f60c9c194803d006601a40794033864e0ca41818345006600f401d975f063200140dc96670b9229d2019c03b0442044c019810b000a00f418c975f05c235b2085c005007a0c64baf84f705cd00ce002803d06520c9c18c803b022600cc110950b05b25d7c19182cd0f0e042cae983b32f5227b41f7898305c229d401e800520ee17341fe834f1651042e191803b0442044c002803d06520c9c18c803305b2172c321899d06260b343c0810b2ebe3dc497b90490f225ea421697450eb60b02085c03b044215140898005007a0ca419383190066542c16c8f810e7e5d7c2ac83230106117400985230892114c9b289a132e63fec4f682cd2446267432187c309261e1c189943107665654129847f1b32299c0d18b41035a042c5038167264a541c4119051216e211c0ea81fa85b30b64041930685b301a41f74113800a0ca4193803b04420d5418182d9007a5d7c019832306c60c5c08942d98eb61d643a984750d820d14314944305b10d8e6db90a10eb61d643a984750c521b021aac327006600ec110803d000a5d7c1f78363062e0d521b1d7c10b950d5601e800500765d7c11080330646193c303833b940e295218bc37d0c9d0c4e9df81ad266d0c26a8581be860700f4079410d807a00144f383ee80e30c9c194803d075203ca01dc03d064e00cc01d972301e500ee019855906460c641938329007a001403886290c4a0c0c3ec93030e7a1114962808f01e61ddc3c2942709860d14034859102be0e040dc950b20924bdc21697a92e8a1d6c6b6804b1b3201b49a98d6d130a043402f924500760ddc2ed9056860701c431282fb8c9a0be618c803d000a0b9e17b82e196aa29d4169c3cd15cd0b069748d6c845b43348b9915f1b1237f20bdc033007a023a089ca0726a501c6019803d000a01c409e808f098501c6a9f930305f500ce194803d01e6045401989e708f605040bd4033865200f40798115000a0c8c0898141045a01c4019422d8c52090a038c00500e2044c110862527a600f407983290726050408a8013064608b401e80f306520c9c1d48393193e001418c84ed0d8a01c45bc803d01e60e1418c830315ce2d545a78c0a822705040028319007a01c46b692e9000a00f4191832901e60454089957d0c520e4c0098071045b4c0c3c3836929da5e742fc417b976a4c0c11641138282518c019403d807a044c002817b00e20f6a135ca3b07c107367558fb7039a41b212cc3552321044e1f18005086e09640bd8113007a0f8c0028b55070e379c3ad91770cba10ba12cc17b06460c64089803d07c60f140028303156e2b9c14282590fba2d5419a83870712302c39d8de70eb61d6413584f309ee1b9c9e486c484d700f40db86512af239ea12cca070b32535c9a9417b807a3032089c03d181a0b041f18005086e05ec01e831915ce0c8c55b828507c60f14002830307b62d541c3833520d2044c1c486650442302c8a7873b0f7e5bec4a4899882f700141f1803d086e0c64573832305820f141818a0716aa0e1c19a8ab7050a0e24605873b02260884ca287bf098609640bd85b3129264cc7b3819d0031044e5aa8bf30bce044ca15814b06fa19347de425982f6060412c896b04d606e212cd7b706960962160c03d14e90aee19d83628533001422581bd13623604aa3426b85ce599a104c5f31599080ead8943883ef2d4c1e68ae2826718a4c364103960a2a6c10d8b8a81df301455b8b2917622f142d38be481c7038c170404b81de012a07ec75d08f61b02075c73f0a46127a05ac959193e5c9426a929703d629d2055c0ab07d1000e001804980c603ca023d10301fa0d2c75790f905964492001c0b52a72000c0818209078a0f4c9e08b5314e22dd43e683f715c5000e9e39539000602d41e993c104a5000e0248063030a5c5ca9c847708fa040c9e385e7008e08241e281ff000603ac9e98625016a29c45ba83d315c60a245a98339175e104c5fd40eb838220dc3679175281e1b1c099980c8093040c0c296e300c652dc5a98299040629c2023c1ff000600140318185034e06a443880472a72179cb71810308fa3ec441b940f01d607dc1388ba100920a641358b52853319b47db426b8296292a024c0491f7507de7408b2681d706a4023818502065b8c0028c0d07a62b8cae281710cda440a024d0f91e7a37fc892851101d6) (ReplayFast.packedGroup 6 0xaa1e3d95100550f0e4fe802a815b02b401543b5ab6600aa1d5d86700550ea6ca2802a874b5ecc01543a38d8200aa1cec6b100550e26af5802a87032aec01543798d7e00aa1bbd3fd00550dc69ec802a86db52e40154369b2da00aa1b2d8b300550d8e2b6802a86b7658c01543558dea00aa1a7c81900550d0648c802a86772404015432db16e00aa194d7a500550c9ec99802a86474a54015431fb0e600aa18cc9fb00550c5ec47802a86231e7c0154309aebe00aa181c79100550bee34d802a85f3567401542f7a67600aa175d30300550b9e998802a85c34bfc01542d991f600aa16bd29300550b3e36c802a85831b84015429b8dbe00aa14cc6dd005509ee36d802a84c71d5401542438e9e00aa110c7410055087e39f802a84371cf401542058e7600aa0fdc72d005507de395802a83e71ca401541f18a5200aa0eac5250055074e291802a836f148401541a3863e00aa0d0c527005506363b1802a82ff1d84015417b8ebe00aa0b7c75d0055059e3b2802a82af11140154005800a00aa0a7c34106e104be13d82ce823b1f5c2e041198f4a4e5a089c60d031904361e6816e82170a4c0a740f980065062009c083002503c60028cd681db09fc1d440eb8a92046206cc3c709d5035e31f8568816f03c4c3e407783ea28c2038c7d914d5019e3ec89f480b7016c079405d8c8a1ef41d296970239016e01e83f480af476411280b71c2900ae038802b00b6015c2a2805d0f4a47649b884290c524e5c13c848526c6179494e8141010e1efc05d86bd0629015e06c8bfb00562dd4538818f01d62f8c26c80572905017653880d917f600ac5ba8baf238e015e02b80d917f6303447892bd00562dd4538818f17222d4c1e9892515c5016e6008a7100562dd406c8bfb00e2282c5078c0d00b62b8c28d807680b7015c1e98b9080af00ac5ba807114e2015c1e58c0d01da2e4202bc06714e203ac03880d70216016c60696ff178657fc02b8071181a5bfc5e185b70b661bac33c908280b701c402d82051785016e08580f901ae019c06c8bfb00562dd4538818f01d601c426f92af27064634a7982eb2d1a01749a48029206e32b481881b9037e1b9c02d85b52aa2259439786c9301a40e2085c0d707e22e4206bcb910092019e538802b16ea03640388c0d0f7a5bfc8618bc315c6019c5c881f50cee0fc406b98d880572e445388071181a0f445a996ff2ba62f0c015928b076e0db4571825507be2e6c603402b981a01c41e896ff178629c407580d917f6062c0158baf1ad623b4463943b01db6454571402b981a2d4c03887bd07a2204c59383352dfe2f0c06c8bfb0faa00ac5f1853b30ea1e8c475945724c900ae0388c0d0f7a0f4440980b1156a574c0cc819500622c9cb7f8a710fba03ac20e86292a5a00ac4c38c01046e086ca1289670c5200c420e85b126c648e42d981a51d0d03ae53880d917f601c431f80771819036660680d914e201c431c807681b33034038936900e22e443de864528022b8c538854d1786031cadd98e30a5655441d54077a6d22f0a038ca71181a2fc431b8071001250841318076816b3e2c3348f8880ef4b143f2874901d901c65ba8b53067229c41e483a117e2052c8f985db00e230345c88bfb0a8e01dc0c5983323922f0c29595510c4a1e2c7f28fd300060bfc1e980db135901de19c814b0f7201dc2d48435016a2b8c1448ae10182031c52b8bc2816b10d41e4874b016a2ad41438d7d15c2223c060888314ae50fc5e1823b0872178460340b58792052c34e8779018208ec0f9883d287d01de31b83c90296237447291d71086221c97782b71afa07cca1f8ae305062ad45c880c104760c449c44071879218dc29e8fff031e169202bc7bd0fd61d2c57180c703ee3b2201dced9034500ce29e944e805715142238118800b015c0158323065200f400280f300e200cc01d90ad2142045429081b710da0cea019c071007a0014019807700ae00ac18c83270652189c05a8521036e0be205ac62701e61cac6db8d6d0c9e3b94c8780b502f205fc97487dd2ba61e444c8829b089a07c401840b596b22334cb9966717d901c601e800501e600cc02b802b0e560c64193832900e204344448187321e434c01d847d0c4e135c0db81af016901de02b802b006600142f389d30c4e0bea02bc02b00660c8c18c803d000a1f64981821f2ebe27d407987770bce24c403b936b00ad01debaf864b00ee2cca02bc73d3132189c02b90890d6a530203bc72b2ebe4aa402887d926061ddc079893113ea11143258f7105ae17246c74069865a2f7a01dc527048642b2015c03306320ca401e802b0c5a087c01d812f00d21534c7180d5147e18e45428d63021a01da034c03d0c5a04bc01985e70c5a087c18c803d000a4ba417b403b805618b410f8033000a01a431589d2805700ec019803d2ebe0c640028069005601dc038810d21a6036421e942f2f0e4ba402996971bdd03662a6803d2ebe0c648ed86170b6e10ac53a407781b200cc034802b007a03ccbaf832306320c9c19480051ada36dc30392e928aa0684aca982b068a01da06cc03300d200ac3ed803d01e65d7c18c80051362036403b82f7025e4ba206cc32706520d140d6898308ea153401e975f00660c64a3085cf08561e1c1da8a3e80571f6c01e80332ebe4504191800518de00ac4de94612112))) (q (ReplayFast.packedGroup 6 0x4d9c4cc4007800e00541f58625007651ec5448088800f1894a3d803b002a15648e496f92dce1284322800707d65ba402987d908c601de38480e3006d01969b38f66800f5ba4384805304360014175805907820fd41e38e371c7e093c4af971f24f6120cc828b4110b63d9caf880df04ce001c3348dd11b86071c6d2403b8a8e05f40d2983323925be407f870900760bac0ff83c1320a0f1a01dc0ff2b0610aa00ac54709465be40a080150a8e0b542c9860705ad00562a384a32df2151c25187d905aa1b8c032821d00ee0cf410d803b0dce07ec00a9269028212d4abe826d06c101de32295af0af25d2a00ac19b0a8e086cc4d927d0fc6181c3ec84a300761b9c0fd82d50dc601940a084b52afa151c3c782eb04361f8c1eb87d905aa1b8c19f833d00621064029989b314a019410e8a2d09461b9c0fd83470ab24fc405082ff278e3c0c21d852d02d2094400a8e8f1b32027c03b8efb0f9a3c4203bc07725f1027e12f90b71d6501de03b809f0cf210c204fcedb1fd2429203bc46508de426433891b480771f642a382d50dc6019419f833d04361c2c04f8031083200ecc5283a280771f642a382d50dc6019410e8077067e0cf404f8031083200ea04dc005045d00ee2a387d905aa1b8c19f84a30f1e00ecabe8645012f4f1c37440778fb2151c16a86e3067a086c36497b905da4b12032c0e1150e0262010c5470f76086c3ec849b03e60b3c0a2843d0f4a11e4371842100ca517c0658021094606443e182f30145019616787bb07120e7a02cc7d900b20f0201bd34b0855007e01b801b003d00fe4cf81a500b5007e01b801f2f9100de04b828f064a07ec1ee87dd172a00141e1841d092a078ca8d805302ea019402d82772e4600dc724807720fd00de04b8b95078602c4002828f083a019402d82770736057cb9183252b2a0d141ee81e30fba07ec24a81752a363e7c5738b5500a60a7c25f8453089a63440ce837d0f6a53443bf878711f200fc71b8e2306b6173c4d68e43047a00dc33c923f08da0c3a032c1fb051e1f7403281a7036a122425f4097851e0c940fd80b107ba1f74028815704360024a1082ef05ae025c04d94030402620cba081a701060b0ca8d80cd069e13a432595350b9d03360178225161a0e9428198b081370a3c10d8945012e0ebc00482d702ae0e5c9b381fb064a1374029805105de508405883dd0fba0e8414f809b005e2c340899369089a0e94281815d13320334167947904f60dac65782c323de057c0d581891df6179c2ac93251052226c1df9009057103360d181fb241e341cb108de681370a3c10d8945012e0ebc0cc800905ae055c1cb936703f60c9426e805300a20bbca1080b107ba1f741a784e90062192ca9a98210dc627bc04d899d12120f6c0b781cd0346280cb1091ef0f4a4bcc056c67920e1026e0aa898f29a2379a04bc00905ae055c147839726ce07ec19284dd00a6014417794210436251405883dd274655bc066877f0c96026c7b3815528c21714041808129a206f40dc95d1015a0f6c059809726ba1ba204dc2ef03f60a3c066864b27461e4cab7832507ba500c10098831466026c041840308aa053c19682be89bb01443ee81752692227c94244a58c3221b40b643ed9cea415c1659060817b2d743108b6280af18a405e873300ae47642148137044a0fb203bc4a5109a19748508077035e53ecc0b851120b1136e15082a51bb639f40f38db289b33fac8ca911b21ca21147ac41d783ae014a26bceb1069638ba0b9cdad02e61f3c6ef4171a25a05c478d8b2514ed135600283f089a70de40b383e9215d13361318058899718cc5fe44c99f66406c0ec8ea48987191417c44c18e6602f431490eb2772136a25fc44d0c9d12f63658166897707c473744b98d961b340bd81f3169912d6abe86250282000c93b44af93e20c4213ac5ad0bcd05fe00981f3086e021c352827502fd07864e58425026e27fc2c5401f83c2007a256d4df02822e0a1f5c62507d500aecac802a81fb03f40154145828a00aa00dc01b00551016202802a873f0e7c015432f865e00aa07ac0f50055108e211802a86a70d4c01543e787ce00aa00fc01f00550c96192802a87830f04015422f845e00aa164c2c9005505a60b4802a86370c6c01544a9a64200aa054c0a90055077e0ef802a824b0494015449f942200aa04cc09900550136026802a80a30144015411b823600aa01cc0390055024e049802a85870b0c01541e983d200aa0eec1dd0055064e0c9802a82eb05d40154013802600aa24eca250055043e087802a84930924015410b821600aa035c06b0055036606c802a8937126c01544958b2a00aa249ccf100551216ca4802a88fb4a340154479aa6200aa23bd193005511ceae3802a80e301c40154471947200aa235d5e3005511a651b802a88cf276c01540f181e200aa198c3310055117e504802a88bb555c015445393ee00aa033c067005511364ef802a889350d40154447a61e00aa222c9c7005510fe869802a887b182401544398e8e00aa21bc9a3005510bea90802a87770eec015442b9ede00aa213c65500551076a54802a87fb262c01543f7916200aa1fad1bb00550fbe4b9802a87d364ac01540e781ce00aa1f1d49100550f7ea3a802a87b73b4c01540cd819a00aa0a6c14d00550346068802a87a3344c01543cd9a2e) (q (ReplayFast.packedGroup 6 0x1760008005002e00543238645000e086c038805d03e603c40bd94d10582089c02d4071802e03ca02ec7ab000a014c10d87d90fbe0f4c5d2805d2ce6048469680dd00fe01f401481e508d501761e980050326055c56b936b0da6017404e8093173e1c8c5ec4017802a014c3238645000e000410d87d9002e00140ab95b100e201dc2e4803b01121f7c1e986030c4e534456b86d3013e1eac0c986e31c7e23e4049809d01ea2a745ec409fa9a200140f9817b090610dc16495f1026a2bba049c1570da6024c04e8b9f17b22ecc33f816a813b055c0498bdd0cfe1e642088ad51679024e5ae8b6f08222d8a03bc05307ca4dac72f4071802e001400a864700e252d41f2808f099e6352038c0150c8e53cc0008017000a001c10d87d900e201fc03e994d01f6117485687bb037204d4301835680e3191c322967307e1005e03b8497013207dc00a86470fb2023c00e94f300e20ffc00b408f98f6127a03bc0150c8a56c40298647000e00043ec98112a9a5334296801d087653cc01290ad0c062bbc3ef936b0e1d01960558fc680bb3f7c76681d9207500ee03689ad1c0e07640ac403793123b1a00ec053000200749f5845b072e019200ec0150c8e191400e815b30e2534200ec01500a619140038001003a1f7c01b401d802a19143ec801d174900de5c09032803b0b5400a8645000e56c49b38de6802b086cc4d80153012005400e97b100a6001c01b884d151e056a01bc015003a086cc9c821b007639c401b86168077014ca4083f303ae1a240f5401d802a0074308878505ad00867dc8ead03b2407200ec01511ee007400a82d7000a1e14c0481ff012500760008007043606cc3f187870f7a46b41cb801d26ce4dac8a5401585b2000400384c3002a00840ce93eb07a6014c0d48db720ca251a010c0070fb2008416b80050f0a4284307871d092e10ac0ef83c680430084ba0940d004206740cd803b034a5f54003896f003a033201dc6130436560cc34831111d25342010c00721410056261927c800f000410d989b0bcd00060108001000e1f7c9be87bb0f7a1e1c3bb8547043600ec02e815b0c4a4a64308937b2abe4f5c384871d022e03f44708589028208549b9801480bb00ec31280010eee357a01dc0530042000400387df26fa1eec3de87870eee151c07c942b05fe028401d81810c4a4a64308937b0b26235c9c0843f0b125edc1b393668077151cb8b96e3087e3b62010c00707a6001400087df26fa1eec3de878728f61894309937b0e3a0f1c2158405042a1624a6896e30b3d001e00380010f7a1e1c3bb85470c4a0504abe8d0b274e503a003c0010f7a1ddc2a3821b0c4a008402e80f92932001c01d405d8002014c3de87770fb2189455c84d507d60e5c9b384e480430b640008aa503e61ef43bb87d90c4a2ae4a3d802106c60054092807700e100860f987d928f6086c04e8001154a1ef43bb87d90c4a2ae4a3d8015011e03c4ae5852c802b014c31283eb072e4d9c04f84c9000f06949f840018c4a21b400387d90a8e1e9437180010c4a151c251833d02825bdc46c8864800351ec003801503e6086c000801d000a03c40bd8483059214b2000c7d905ae151c00387a50dc607cc10d80012df201dc38e802128f61894c968053002a017400280f102f653440ef96e30113093c338824f0cd202d473a81d9200d0176029839726ce1322010c62528f6001c32292372faa008402e4015814e4e42003c015000e0b5c322864701be1894075860d011207dcc83815d07d6027e0298223072e027a0aec21b011212bc04c82d70c8e189400380df01d6066c0ce8645000a47c41b4837906620a7401781e506be016a0a2d05d1b9239ac825808b8546022a089c11320de19a483841138ce219dc8b740898c4a037c16b8647000e044c0448145076a3c940e141458436005416b800701be03ac0c5819d0226102c3ec86250c1a051404481fb032e066c382828307d6086c17583e9078a1b2c5ab83a711224bf45c58b7b0e464eca044c015000e037c31280eb0226066c0e18c1d2e8605541f5808882ab653402d4145828a31ba089c2d70436001c06f80eb0c1a189432287d90b1a0bfc0898c1d028b0ac40e1411385ae191c00386250b1a191406f82ff11ae4f1c22481fb183902b633680ac81d718940de40df8436037c3f2403ba3925be438484a12b1a00ec1fa40df800e189416b8645043603e42c686470a8e037c8e496f90e121284a0a80fc81bf0b5c00a821b2a3a0f143238645000e189407c858d279e07d40298559031606740cb819b034e21c406f8099095e03ac4b382830526083c10583d7088607940fe846706f2095c36580e1022619a47a290d921be497c8a54113a29a1f3c8ca40e180be038442081ed15522fa433482b9162d03864498911056e5b3c56340df85ae191443881a70c8e5d34306819d002a5474003862501f21634029854701be07fc0fe80e101ff4484b0040e1a3e200142c683b502ce379470880e100be03fc33682b9161e146458440ff9d223c6c58780e3818e2af2070c35902e1037e3128a3307d6033612c80cb86b219a48c7403b810603fa003c015043600eca3d80b13136001a058c21b000a016cca6959524f6059c051c3790a59001e00a83eb0c4a00ecb748053027a001c05180b12e2e2952058c16712be2952051d2a5013f) (ReplayFast.packedGroup 6 0x206a7094df0436379c05080090fc61df4000864b0102173a050c1f7096e1b9a040d4df1bce11d43be81af035a002400094e10c56041c203852d0f4a1614234807d137e08b485c8677028901ee10d930724fa020c03d84c7305a19240514047a9be4d9c1cb83d507620ebc0ca81990012086ca708047038609bc089404780a6599c4bd8de7015a5a5c0e6403d879e029a001c0a7008e000c00f803d02ae02040d288f703622adc0508dda8103029c1f280470576000c00f803d02ae020447b8b29156e02d42658d27054243441a58f208103029c1f280470576000c00f803d079e055c41895c5034e2ca455b80b51bb639f426d81e726223c52023c01b014e011c0d2956f003e08c40429565046e06cc0ff81b1007a0f3c3ee81f30102059c1e383ab02ea14b4b4783b90932107c0a74047814e0f3ca8d8003003e0f9401e81570fba09ac5738b290156011cab782372aca07fc0f9808102ea1c6476082df09ad011e05383cf2a36055c00f8ab715ce0f941358b290156000c01e88312b8a069c0d480cb0926011a065c71902523b0415284d71c02031c24340ab858a000e05383e5007a0f3c0ab87dd00060ec4ae2819d03520694327826b060602aca8d804795ce2ca4252804681572ca425282b88007000c053956f003e00f40ab81ff00365594118816701020214327852d0c4e1222040c01b095207cc11b4003814e55bc1e7815701024eec001837d0eae1b2c05383e505760f3c04f815716aa2ca457386af1815000e05383e50576000c0fe81ff079e55bc04093bb007a055cb928437015606cc0da80b50f560aecab7801f0fba2adc5948ae717d219cc78d84cd04c6120c121932d28b2298c37385fd018e0eb44868bc50b86171c0ee840901d102d67898b2881570aec00f84890c9e0b9c97980ab218244948988349165102ae9798ab716522b9c15c94610362050c012958914c602ac16582188007055c2068003014e007c01e81570c9a12240da8ab717ca2fcc2eb8be8810302d4053803d02ae02040b381050ca207f40e980868103029cab783e5007a0f3c042807d01020a0412a84390756059c0fb83b90a5a1e1c27b839c816b029c1f2956f007a0f3c0ab81ff016a021414082552936193c2448627017b14b40b340b5817a029c0fe81ff016a00f404380cb07721e4c1a194030b9e11d40b340cb814e00f41d540bd814e00f43c383ab077102d605383e52ade00f41e78157030a45542da80b5287a0a041be82550e8a193a05ac0a707ca00f41ef895c815f3c0477781d91c5102ae6dd8fcb1c8e14447d140a7800a0fc40ff8049014e007c0d38831013e574c079808f030648c41d9819d03520694aca908707364a1c5be82a9025e09fcaba93ad12a5029e1db808f81e6001404783f0813f014c0538157013d029e00283c507e207fc180810903fa512c1cd80f28143132c029409f85a62d52032c065002902764cb8dcd03a2059204cc0532dd206b40d9884c8127403c4c68ff6811750b43d7948e80df18f40c7853d0f620ce4106814b0792524c44088dd096501768718bb28083063c20d82b6803b405c7d481d91d2d005e59b8b85160a091c5c440159f9640ac0ec8ebe8023014c0c786e50021001e14c827b010d0006000801d002a005c322927d000a181c3238007008229540d2974d02c201740d380e500de4dac8ca406f819619a4082912f1e8a3824c82852d233211ec134827d2311017600b80150c8e007430380070002010452a974d02ae001410d8099093e0d5456b8331220619a4897831905964402020c001003a055c0028015002e181c3068645000e086c3ec80410fbe0174037805b215a067c0d584d30202120c234827f022a0acc1b7936b048901be02e801500821f7c00e8157000a005c303860b0c8e1914003800104361f640d283e500de069c044808b01e2059ca8c836105720dba045c105320a14b40bd808508f64dac0f989bf06e9022610d849d2dae0ed2037c05d003a01041e98015002e191493e8157000a181c003800104361f640fb80990f860cc41a081a511a24dac0d38be909b1017600e804107a60f140ab8005002a005c303818b00a6191c322800700ba0a0c38583ab088e1b2c241806f03ea06941f281a703fe07f4c82822708720d0413c88c501c101be00e8005008201741e98331002e00543239399000219140ab800726d62b5c33883ec80bb005c00a8647003a0f4c9cc80010c8a49f40ab80050c1a014c003821b062201445cc872103e607ec0c9805d00de024c56b405d800a064c5cc83d302ae069c56b8093226e384c1528aa68083000400e8015002e19140ab80050c0e18340298647000e086c07992c507e2060c04781a52e9a4adc188805105fa07cc0c98041173202f456b98d907960dcc5d94041800a08a456b40219d4a448c6fa90c72436022a00ec00127d6067400bc01500a6017409d8041002e191c3228007000250849b38089003a52dc9b58020811352d4bde8de680e33f1c33990291f92076475e405d80024fac020c05d00820bac3c293ec80830054322800702ae000402e87d9000a086c0fb818d06f2120c2488071296e07c43658099002e014c323862d07a601fc0fe83410c4e4fb421c80410a6e084c9b586d300d2008486e848680ff07f421b40778da62cbc0578b5e80e3014cc3886270111)))) (q (q (ReplayFast.packedGroup 6 0x3c40f9831f02f61b2c14d82c109fa2db45a48bf907a6043456d40398016176c2cb80010066055c0218039021e01741c6806900d61b345fc406b9fde65845a44069800a4f1c1ef93a712b901765768bbf17f22aac58c82b516d100e62cb85db0086014c31b80050d1e002410d8001007202040fb862905ce0634220864b03420b5c04b835f0f0a2a847f6804f056a04aa01cc6cb0b2e176c021805302ae001400087d916da2d245fc810d32c20f24c298adb17760f4c9bc83e3040611c427f8fd5007255641574043800a1a3c00480010f764b149ef91f1078a192c01f83b502ce00e414c8141071a356c5a483e52e326584036403f8f761f6427b84f3145a51e495c84688073055c00083b516da2d2458c9927155500ce00580c4805b086c002837880470014078835f02cd002e29e862f0bb61ec42cb800900a6002c0028157004601bc016808126fe00cc47688eb11e2231c96092bd29b210d401f804305d60384962878715222d44130841715e22b041aa80d1011e4a9c1c98039245211f2021c0430bb618bc29e800500a6055c011806f005a02049bf88eb2582536421a88f1257a063c00483c507a61f7c05080d525de026c19992a71522046c20b947916a1010e2ed862f0a7a00140298157004601bc016808105b24de49ef80a101aa2d4404d8417152100fe02980010c962cfc16c943b014100b62cb821b00020b9c1bc864b167e1b2c9ef90dd16a1008e029862f0bb61ec42cb821b00022cbc0a5803301020dc4173818d0c96145c9ef91488017014c31785db0f62165c0048b37005a2a4c037803311ba22cc5ab808110f224e400f806b15360034582936701a61e7405687d28013002400f93eb00460004004801f080218bc2cb936b0bce07ec10d87d9000a0ed437b800b036e075456b862b25e605d489f8edd237a0b2c03d83312235008e00481fb0002008c5ea8bcd1706055c1da86f701364da40298b630a2e2b5c976808b1765008e0118009003e000420040238046014c004801f168e241c597936906120ed40c7805d0142145c021402380a6002400f81fb0002008c3698907244a4da41da86f70c3614ec3198b5f0a2e2b5cb69935e801300040048157268a1004029803f0b2e4da41849915078a2b5c034807716c62d7c54a85dd0c361e6cc3a848f018e1ce4142867b072a23b443488c711ea0b6ca1d8241046501de0c78339016a24945d98893091e20ec04588ef1ae901a65488995168a2cfc5978083050e0e3c29d818f054e035a01fc0010012055c20080530c66001410d87d90bce4dac369800b05ce020431592f326fe23ac9608a9315222d1459791c1031e2e1c5a6904306de03c40f987c303a6075408a803e801700040ab86d329b64dac20080530c66001410d864b26f24f7c56b806900ee01bc02e84b921b9002659b800117122e0c02986330faa4fac30d853b0f6600240358b05001a0cd400588ef11c66164a1b8b7f01be2e12005c79b0016248a004c5dd0a76186c31987d500120004040862b12424e3c8e088eb170a2e2c0f98151072e4d9c1fd8b04816b02d4143841481c3086c17b814c81bf5bfc1ea864904361f641a981f7036e01ac0ba89e1072e4d9c9fc82d081bb408c7e181d91d6d03560378ac1047e2bc2066c287051229ea065c0cd0a3e032c0ed850c819b3d5406680d50392139a06ac1f9095636d2066c1cf038a3702065d0811b9612ac84240c580022e22061c50307f902d60118a90815b563c5c540ab8c863c2a051cbf30f62176c5bc8b5500de07cc5fe84610316028c594879d027e0e1c440888723ae250c49287d315ce029e36582e081474e4445d84b481432b041e98b36812b122c2468bba81072d240418b3e81272d5c5bf82091711020e59785f3158102065bd8bb100022e9c59e80831742020402940839762055c5ae8b3d067200045d389c513824da4c8a8053172e2b44045851b0a2e03c45d540819762055c0378b5c80f707ec1ed83e9089a6412033c21f08b900760c6816703e6566200bc8cf054a0a846eb400da9be53840068017033206a40d2801d2b8a5d3407b8e17250a620414a81e90a0a227c2838201250e1e4c0a781f30866102200ed4df28424d9c54d800d002e00040d3898d0886007402981a5035220c459b8acd018a030c0338fa91bd244947958149028e4024a32812d094e53fa033c2a505420b2c6eb95d51bc500766cf82a51d2d005ea6f956f295e0034ba0824d0462110c0299367072e07d410d800129c22b345828b89153618cc033801d2cce52d470b801710661924546401d80a601ec150801c80f7014c0498e7f03b23e42033d46102ee4984789891b16720a941658de2802f03dc4f095891c2e080438581f303ee00a4041813d077210b403c400da9be0004a708053002e52bc1cb936700ce51840dc81bd2cce072c4c78de708960034315840f00f20252033c05300023d9c2ff96672f7a06e40df8de700ce15f422b4017a9be002410d80170fc9011e06a80dd2dfe0bfa00bd4e129be0ebc004807b0dc6011c9b3839707620f140c58053043600043f1862d0102379c050862b05e2005a040c2e904e901ee02381af29be0f541d8800100f615ec22b93f9287a0cac22f407ba9be086c00494e1072e4d9c02387e30c5a0f541d883c50316014c0008de720ca01ec0409369002d) (q (ReplayFast.packedGroup 6 0x7fc1f280290f7a15149b48007004a10dc017802d006a005491f80b71bc211fcbd582cd0b0a08d200ac043001a00a49b481ff004a00d4c828081004e00bc0fe843700120f940169599009e0be40fa805302ae00140008f19004216dc2d99223002e00fc0d38015177e187415c8048802b01d400a4017836a06a400b84c91f8e14642434021804a0034013802926d200bc0fe81ff086e00241f2802d2b32010c78c8035320a0204027800731fe0be40298157000a00042c681b50352012cb138e8f002e0084072826502e2099c28e817280973e7c00b807080870034014936903fe009401a99050102009c017800907ca07f421b802d000e1ef40298157000206cc0d294610362010c166923f04e201943e78bbf0c3a26d201ac025001a009c0149369005e07f40ff843700120f940169599009e001cc7f8005043607dc314818d006a012c2c6903f026e06c44b6404b8f7a002491f8f25046a0b3201ac00d000a086c0fb818d001218a42538025004e00a49b4802f03fa07fc21b83e5005a566402780070d960be40fa805302ae156400085d50b6e16cc9118043007e069c2628f1926c61e5c01a8bbf00be1ecc02483870fa62504098803325fa243c1de8d8d158501265878abd10762bda01ac4c901ba02bc7869325104e229c01a8fc51d720764812403f808600a400682f90b6616dc9118025004e4da401781fd03fe10dc00483e5005a566402983c5009e055c00280011b56012401082b5090e00cc01f8e7c80930094006802700524da401781fd03fe10dc00483e5005a56640218dab05f216cc2db922300a6013c0ab80050002005a021c029001a0be42d985b7244600940139369005e07f40ff843700120f94016959900a6013c0ab80050002113c0d88d790086005e5df805f002e0e1c023cb0f008e038c73e4047955a29fc28d8a76802f005c0194043804a0034013802926d200bc0fe81ff086e00241f2802d2b3206c42278d79034a0be42d985b72446014c1e2804f02ae00140008fab09920ad4243803314c600fe0638add158e0284c938abc805f055c002800901361304044402d828223146ad4025801a07f40ff8029000e4da400485450f7a009c1f28053009e055c002821b000200b4087817b02ce0f1c46b81f30a5a03fc042847528a6094c11c8e8f059a500ca3080251e3202fc2cc8bbf005e00ce5568aa314f6146c54a402f802e1f3c5f44007a6d200141d48007005a02f2014c00d03fe07f40278005000200a49ef80070c9600fc0b34029801a002c0298157000200a40fd81f701022f9c5b38b4702722aa2014c00d0016014c0278157000a086c000817b0d962f9c56c8b67168e058c5f74027801a0014000830905b2192c01380f103e60754254807f07e1009e006800500020c2416c864b05ce0bac3c2877702ae00240198027209211cc02483f0804f0034184800500020b6432582e705d600cc040820300a61e143bb804f00160024013802f2cce010c023816700520bec02480ca805f000418482d90c960384002820300a60bac3c381570012012ca76825d2af5009e18480050406014c17587850eee0024017802708e6011c2e4804980925262023c309000a080c029800105b2192c02780472b120c2a027c157000a002400087d923e20f4cc8a93790eee1e143dd83e30c96010c2388053040603c40b38e0d04e60944033962125ee11fca4c830a801b00349b4804e80231ecc12098ae801b003404080010022007c54d872700a62e243ea809516fe402402b805d159a0a14a1d88c324ce0e643b786f080bb5084008405780222dfc39c942115990046006808116fe00045c48631012a40245ab805d0022014c98288ed11e223bc45e92bd00d612c48f4840b014a015c37c806e80af015c14383811535015e0008b890faa0024403984b1716015c5c6406b8de601ba02ecb57001a02045bf851900022e248048009159a1ce4144805d081601ac393872315362e2c45d8b05066e022c029406b8a321f5425891cf11721dbc4f9405d96ae0034040800100ba024c029405d959a002439087270e462a6c5c588bb0f4a4e141e88b050d962e3459b97910d5d015e3d283d0809f002c5c2400d801a007c004805716fe2e2c18b8b57136626dc0008b89159a146c029400d801218a400580010fb22e2454d8b7f170a1f54318848f0f7a01745c5804f159a23d4448800d05aa11640a0873126c6424c0738f2503160702006c0011712123c3ea8a9b11ea21f40068b0501a62cda027cb7f284201745c587990f7a0024314855900021f645ab806b095a003416a804f2e821dea035c05300022e240c78a9b050e01745c587250012123c4db855900d6218403b8891111e224c96588ef171a180412487730a86013c5828103019d013e00485450f7a1f64398804f01ce12ec048407780022e240c7828700df0adc59b406b831e239c29886010ee6521a02ec0090a8a18a43d2937123b2385417881411ca1010e00082e28073074c0ea81148067001410d817b031a120c3dd835f0dd201f429680330fbe03ca019c005043605ec0c684830f76025c00482d900b20eec5da80990b3d002e02180390016086c0008033000a055c029805d0d9605ec0f98bf680bb176c3d88b6d16922c6415a813f0f3a444c3e940438072002c019821b000200140ab805317ee) (ReplayFast.packedGroup 6 0x9cac88d7d002e062c0a08133037500360408015001e002c01080330156007400c87370019006600580210e4e1a04019839912164cac00640158916123401180ab0039003e3eb804906fa009a006c02f007a014c09c80268017000c0f9800d001e006400a85450f4a001c00297f3083a0c9415e80b30456002c2f2813d266e078421081af0062054c093878d0f0e531c2e780c3247d006600a8003059e003c1b2832f03e6108c9c2400f801e005600f8050801f000c00f80070002014a006c00300661c6c389871d051e0a2c148828d005e0154006801700a21e940078425002a009400383e700761abc98a86cb0062540452c401580061c4c167842f000d003e147828b00a2000c007801186ca0cba007c033051600bc0128713051e003400b8027070e0362006c00311760142001c00f000e0014001833b06820db400680188007010c0408723000e003c33f8011005e00540ff80530006009c01b816b029a087c0114015801e001c008800507e2007c01b4011805a003c00381fb044251143fb803d0712005424e80b904f201443748073010e04f42a287bf08a22304008824b2b0d00b6007800703f600b4110944505161fdca2380b906460e2424e805300d209e40398087118200440bc95ef00be57c402b810b19321e0a016c02d004e00bc14480550052003c003803300a600dc0258041003a023c213404b805a014c013802f051200a4019805900d62b840c5818f003a019c028402d803e003e003800f004200cc016801b004e01443148625010200e600e813900a500b6010800f00861e6400280330f661c9401c8a1700960504a07805b005a356c1b0878d106e4f1c10b922908160ca434c802511fe236cbe2802f0442059c1d58379009a00aca3b8ab28097012c00740398072012e00d805080730e441c9879900661ecc16a81410036009c02d80630096070c01c848107de57c202dc1410036009c16a80332afa504400e8029041a014a025c67f0f661e6400283850fae0ce4025888f00c606f40c58d691af9012e481892f0a6e163c2ea84bd0fa5003e00780290066005c19a806500860084392867f070e1ecc036804b000e00f404f802f13d60a1401287bf0636016c11d837b110a4bf449d80710046273400e957906fa018202dc01700660e1c0368007009600f40178335013e27ac01283a9040a1ecc010872528ba49d436582990046336c039805b329a014c06d80c70cee3992036c0330f66005c1c387a1066a0084392867f008a00fc06989050dde21f443b86cb0daa1b34431887f0a620094194823b06fe0dec003809f00de009c03a82c70fae0a1c1a8811110960ab41558207061a0fe404695f6801f01940218079001e001c0198021002e034c43b853110fe21f44318335070e1bbc36a87a10cfe01dc01380750fae0a1c33e813f06a256dc156834d0a7e0234b83886e801f01e400e804b06fa21ac03680350102175c007407980661ee400b87a1066a008433f87d50a7a56dc3ba8877110e001c069804b00ef027c4fc805280eb005c013802100964fd2038c6cb0d9a526c012406f813e0152000c001014501b600084a480d700045dc406980020c72033c00108c10196000993480c30004077405f80020c8202ec00103dd016600082e48033000400c40578002114a02ac00125d1014600082dc809f00040b6404b8002281a024c0012681011e00092f4808b000450c40438002301201fc001142900ee00087c0806f00041f0403580022f92019c00116a900be0008ae6805300045f9402780022de2012c0011815008e0008bc48043000455b401d80022ff200bc0011651005611080050516511c1f48477064a6412008c485072602a2006c4c10755002e0098086800f2e54000c001001600340ab804f004e0f14029800700b21c840fd81f703e6020400880cd002a0ce42098be715b62fdc9b4867f02d62eea00ac001168e4da40414011801a055c0278ac7004e001c02c81f7010207cc0fd80c100a600049a2800b16ce2db454a8b6f26d218cc14289e516bd00261c38010800f0034029804f02ae00140058001000e4da41738081001218745f3400997ce18cc00a8009168d00560c78b668013015447892bd15b224945b34007801a001c02d804f02ae00140048001002a005c30c8629010200840dc818b20924bdc9d5804527fe3e7c00e809b1ee2014439081f308e60324a768f1900f21e1c03482d7023e18b4006804f02ae00040118bf7169202545fc8b6d15b61b3408e4023801a014c027815700024c144768033010604e4108401d801a009c003805b002a00840dc93ab009e00040ab92f727fe3e7c824818b000a367400480170c52020430c838500a60f142ac821b2b2a055429683b501e2059c011801d085a1b2c07687bb27be07946d5831307b200dc9a9806d0c5a1e5c5df805f0292261402393050f660cd4475888312060dec3e9825b0bbe541a010c007002e003402d8053000a06bc010959502aa55fc0b38a2701da00ea010c007002e06bc006801500b6014c027800900020b54276839300c221343258021266e3c9401d4021800a0f7c08f957f0045005e006801500b6055c0028009043600043ec98d7038606f409184d3002e061cb8b97bb0f7a1cc200bc009296642b200ac009028202c2003c00d004e055c00487d903fa))) (q (ReplayFast.packedGroup 4 0xbc04f801f006600544428009001d0056019802f04821cdc005802110d20bd416d801d23be01640294013801a014401e802f013e00d43cd80332af2012400e853b000a0094008d545001f006c00b4005800a0c7c001400d800607cc3d2800d023210a431485e52b9e11141f780bb09a100360078597003e00cc3d9800b0042000c022803f01021c9c00a800d005e01bc00880250d02090439b926b00261c041cc8307060a005c3fc890b00360b6c35980270da20ce444392bd2aaa35f41c1838b03b251ca009c6810e6e00244438700801b001400180130816003418f8024802700f4013808100061e94002800b004207cc019847907ee573c14d83cd00e6004c23e802b29ba014c00c81390039006602985450fb618949eb84cd26c6185404e81410b6a0c52009c0030f4a002c1fb81f32b9e00f4013802100660a5c149906306ba189401c400d80661ecc00181f3014e1a0401e80270442020400a800b00421c9c0078003003e00340118735304e1fec44888b90026006438e8221001600840408727000607cc01984b10c32013c4658a1d00a5004e0fe81ff002614b40bf401f801600841428287005e00f401340198102005400580210e4e1a040078005006600340118735304e0e64448890b0d664cac11d802f08fa00ac01e83c529ba) (q (ReplayFast.packedGroup 2 0xf4017809f006a1e6c00480290a720014012803300920042000c005004a0024014800300020df400e853d001602041bb9371008e008c36585db21b9002e01e802f0016105c010400180a6002400080028013002c00181f3001a01440098009004a0b3c3df8327065205445094009802602040068051007a) (ReplayFast.packedGroup 1 0x38033001200a40028025000200d4028936b0a721e6c01e809f005e0904001886d033a23dc30185e72ade017412a80171a065512001c00100a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41197 : (runProg 6 (evenMask 217) (s41197,get4 s41197 0) p41197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h94 h112 h124 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u48 Z3270 48) 60) 64)
  have u62 := (R u64 (R u60 (R u48 Z3276 48) 60) 64)
  have u56 := (R u64 (R u60 (R u48 Z3281 48) 60) 64)
  have u32 := (R u64 (R u60 (R u48 Z3283 48) 60) 64)
  have good : Claims4 f s41197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7298,(R u1 Z4 1)⟩,⟨(R (R Z809 u79 79) u112 112),(R (R Z4701 u62 62) u126 126),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R u65 Z1694 65),(R (R (R Z5858 u56 56) u62 62) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2321,Z6836,Z2321,Z2321⟩⟩,⟨⟨(R u68 Z171 68),Z3574,Z7453,(R u68 Z171 68)⟩,⟨Z1018,(R Z5075 u32 32),Z1018,Z1018⟩,⟨(R u68 Z1862 68),Z6182,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6949 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z3776,(R Z7592 u94 94),(R u68 Z373 68)⟩,⟨Z1181,(R Z5344 u32 32),Z1181,Z1181⟩,⟨Z2013,Z6430,Z2013,Z2013⟩,⟨(R u53 Z2736 53),(R Z7058 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4290,(R Z7737 u94 94),(R u68 Z587 68)⟩,⟨Z1366,(R Z5608 u32 32),Z1366,Z1366⟩,⟨Z2177,Z6654,Z2177,Z2177⟩,⟨(R u121 Z2935 121),(R Z7192 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7353 u94 94),(R u65 Z26 65)⟩,⟨Z888,(R (R (R Z4919 u62 62) u79 79) u126 126),Z888,Z888⟩,⟨Z1746,Z5986,Z1746,Z1746⟩,⟨(R u48 Z2359 48),Z6884,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3632,Z7475,(R u65 Z219 65)⟩,⟨Z1087,Z5140,Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z6242,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2605,Z6979,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z428 65),Z3806,Z7628,(R u65 Z428 65)⟩,⟨Z1222,(R Z5408 u56 56),Z1222,Z1222⟩,⟨Z2059,Z6486,Z2059,Z2059⟩,⟨Z2753,Z7092,Z2753,Z2753⟩⟩,⟨⟨Z645,Z4382,Z7782,Z645⟩,⟨Z1447,(R (R Z5678 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2207,(R Z6721 u94 94),Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z7221,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3465,Z7384,(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R (R Z4975 u56 56) u79 79),Z935,Z935⟩,⟨Z1790,Z6050,Z1790,Z1790⟩,⟨Z2419,Z6910,Z2419,Z2419⟩⟩,⟨⟨Z281,Z3680,Z7508,Z281⟩,⟨(R Z1126 u94 94),(R (R (R Z5220 u62 62) u91 91) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,(R Z6309 u94 94),Z1961,Z1961⟩,⟨Z2660,(R Z6998 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z485 78),Z3862,Z7683,(R u78 Z485 78)⟩,⟨(R u121 Z1279 121),(R (R Z5463 u63 63) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z6541 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2836 117),(R Z7128 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4505 u62 62) u126 126),Z7846,(R (R u78 Z703 78) u94 94)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5745 u62 62) u126 126),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2228,Z6770,Z2228,Z2228⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7248 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3527,Z7429,(R u4 Z155 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5034 u62 62) u79 79) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z6118,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6928,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3721,Z7535,(R u4 Z335 4)⟩,⟨Z1158,(R Z5306 u63 63),Z1158,Z1158⟩,⟨Z1982,Z6366,Z1982,Z1982⟩,⟨Z2705,Z7031,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z548 4),Z4127,Z7708,(R u4 Z548 4)⟩,⟨(R Z1335 u94 94),(R Z5541 u63 63),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2149,Z6581,Z2149,Z2149⟩,⟨Z2908,Z7173,Z2908,Z2908⟩⟩,⟨⟨Z720,(R Z4608 u56 56),Z720,Z720⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5782 u63 63),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u60 (R u48 Z2261 48) 60),Z6803,(R u60 (R u48 Z2261 48) 60),(R u60 (R u48 Z2261 48) 60)⟩,⟨Z3257,Z7268,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7303,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4708 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R (R Z5865 u56 56) u63 63),Z1706,Z1706⟩,⟨Z2330,(R Z6843 u94 94),Z2330,Z2330⟩⟩,⟨⟨Z175,Z3586,Z7457,Z175⟩,⟨(R u53 Z1038 53),Z5082,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z6194 u94 94),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6960,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z384,Z3784,Z7598,Z384⟩,⟨(R Z1203 u32 32),(R (R Z5361 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2023,Z6442,Z2023,Z2023⟩,⟨(R u117 Z2740 117),Z7075,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z595,(R (R Z4306 u62 62) u126 126),(R Z7743 u94 94),Z595⟩,⟨(R u60 Z1403 60),(R (R (R Z5630 u32 32) u62 62) u126 126),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2182,Z6673,Z2182,Z2182⟩,⟨(R u121 Z2939 121),Z7197,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,(R Z7357 u94 94),(R u65 Z30 65)⟩,⟨Z901,(R (R Z4933 u56 56) u79 79),Z901,Z901⟩,⟨Z1755,Z5998,Z1755,Z1755⟩,⟨(R u78 Z2392 78),(R Z6891 u94 94),(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R Z249 u14 14),Z3639,Z7480,(R Z249 u14 14)⟩,⟨Z1093,(R (R Z5163 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1935,(R Z6254 u94 94),Z1935,Z1935⟩,⟨Z2610,Z6985,Z2610,Z2610⟩⟩,⟨⟨Z440,Z3830,Z7641,Z440⟩,⟨Z1228,(R (R (R Z5417 u62 62) u63 63) u126 126),Z1228,Z1228⟩,⟨Z2072,Z6502,Z2072,Z2072⟩,⟨(R u117 Z2780 117),Z7103,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4416 u62 62) u126 126),Z7792,(R u78 Z682 78)⟩,⟨Z1472,(R Z5694 u56 56),Z1472,Z1472⟩,⟨Z2214,Z6728,Z2214,Z2214⟩,⟨(R u121 Z2982 121),Z7227,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,Z7395,(R u4 (R u1 Z90 1) 4)⟩,⟨Z950,(R (R (R Z4990 u32 32) u63 63) u79 79),Z950,Z950⟩,⟨Z1796,(R Z6062 u94 94),Z1796,Z1796⟩,⟨Z2444,Z6914,Z2444,Z2444⟩⟩,⟨⟨Z302,Z3686,Z7513,Z302⟩,⟨Z1134,(R Z5234 u63 63),Z1134,Z1134⟩,⟨Z1965,Z6322,Z1965,Z1965⟩,⟨Z2665,Z7006,Z2665,Z2665⟩⟩,⟨⟨Z505,Z3875,(R Z7691 u94 94),Z505⟩,⟨Z1299,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1299,Z1299⟩,⟨(R u121 Z2117 121),(R Z6549 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2846 117),(R Z7134 u94 94),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z708,(R (R Z4546 u62 62) u126 126),Z708,Z708⟩,⟨Z1565,Z5755,Z1565,Z1565⟩,⟨Z2236,Z6782,Z2236,Z2236⟩,⟨(R u60 Z3068 60),(R Z7252 u94 94),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3540,(R Z7434 u94 94),(R u68 Z159 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5045 u62 62) u79 79) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),(R Z6130 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6934,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3735,Z7567,(R u4 Z345 4)⟩,⟨Z1164,(R Z5316 u91 91),Z1164,Z1164⟩,⟨Z1998,Z6382,Z1998,Z1998⟩,⟨(R Z2716 u124 124),Z7038,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4184 u62 62) u126 126),Z7718,(R u4 Z557 4)⟩,⟨(R Z1339 u94 94),(R Z5558 u63 63),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2159,Z6602,Z2159,Z2159⟩,⟨(R u57 Z2916 57),(R Z7178 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z724,(R (R Z4616 u62 62) u126 126),Z724,Z724⟩,⟨Z1649,(R Z5795 u63 63),Z1649,Z1649⟩,⟨(R Z2290 u112 112),Z6818,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3261 u128 128),Z7281,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,Z7321,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4716 u56 56) u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5954,Z1729,Z1729⟩,⟨Z2344,Z6851,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z202 65),Z3594,Z7463,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z6213,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2572,Z6965,Z2572,Z2572⟩⟩,⟨⟨(R u1 Z398 1),Z3791,Z7603,(R u1 Z398 1)⟩,⟨Z1210,Z5376,Z1210,Z1210⟩,⟨Z2027,Z6458,Z2027,Z2027⟩,⟨(R u117 Z2744 117),Z7080,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z619,(R Z4350 u91 91),(R Z7755 u94 94),Z619⟩,⟨Z1431,(R (R (R (R Z5648 u32 32) u56 56) u62 62) u126 126),Z1431,Z1431⟩,⟨Z2186,Z6682,Z2186,Z2186⟩,⟨(R u121 Z2943 121),Z7204,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,Z7364,(R u65 Z34 65)⟩,⟨Z911,(R (R Z4939 u32 32) u79 79),Z911,Z911⟩,⟨Z1763,Z6014,Z1763,Z1763⟩,⟨(R u48 Z2403 48),Z6901,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3645,Z7486,(R Z254 u14 14)⟩,⟨Z1105,(R (R Z5185 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1945,Z6266,Z1945,Z1945⟩,⟨Z2634,Z6989,Z2634,Z2634⟩⟩,⟨⟨(R Z466 u14 14),Z3839,(R Z7648 u94 94),(R Z466 u14 14)⟩,⟨Z1234,(R (R Z5432 u32 32) u91 91),Z1234,Z1234⟩,⟨(R Z2080 u112 112),Z6517,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u117 Z2786 117),Z7115,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4432 u32 32),Z7808,(R u78 Z689 78)⟩,⟨Z1487,(R (R (R Z5707 u62 62) u63 63) u126 126),Z1487,Z1487⟩,⟨Z2219,Z6749,Z2219,Z2219⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7236,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3493,Z7409,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z5011 u63 63) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,Z6082,Z1808,Z1808⟩,⟨(R (R Z2452 u79 79) u112 112),Z6920,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨Z317,Z3707,Z7519,Z317⟩,⟨Z1150,(R (R Z5256 u62 62) u126 126),Z1150,Z1150⟩,⟨Z1970,Z6334,Z1970,Z1970⟩,⟨(R u60 Z2674 60),Z7019,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z517,(R Z4078 u79 79),(R Z7695 u94 94),Z517⟩,⟨Z1310,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R Z6554 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2892,Z7143,Z2892,Z2892⟩⟩,⟨⟨Z712,(R (R Z4581 u62 62) u126 126),Z712,Z712⟩,⟨Z1583,Z5762,Z1583,Z1583⟩,⟨Z2240,Z6788,Z2240,Z2240⟩,⟨(R u60 Z3072 60),Z7257,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3546,Z7440,(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5052 u56 56) u62 62) u79 79) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z6146,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6938,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u4 Z352 4),Z3741,Z7576,(R u4 Z352 4)⟩,⟨Z1172,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1172,Z1172⟩,⟨Z2004,Z6402,Z2004,Z2004⟩,⟨(R u53 Z2724 53),Z7044,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4246 u62 62) u126 126),Z7724,(R u4 Z564 4)⟩,⟨Z1349,(R Z5576 u63 63),Z1349,Z1349⟩,⟨Z2164,Z6618,Z2164,Z2164⟩,⟨(R u57 Z2927 57),Z7182,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z730,(R (R Z4644 u62 62) u126 126),Z730,Z730⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5812 u56 56) u62 62) u126 126),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6825,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3321,Z7287,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R Z7333 u94 94),(R u65 Z22 65)⟩,⟨Z869,(R (R (R Z4731 u62 62) u63 63) u126 126),Z869,Z869⟩,⟨Z1740,Z5970,Z1740,Z1740⟩,⟨Z2348,Z6871,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z212 65),Z3601,Z7468,(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),(R Z5122 u32 32),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6224,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2585,(R Z6972 u94 94),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z421 65),Z3800,Z7619,(R u65 Z421 65)⟩,⟨Z1217,(R (R Z5395 u62 62) u126 126),Z1217,Z1217⟩,⟨(R u48 Z2032 48),Z6473,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2749 117),Z7087,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4363 u62 62) u91 91) u126 126),(R Z7761 u94 94),(R u78 Z633 78)⟩,⟨(R (R Z1443 u91 91) u124 124),Z5663,(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z2194,Z6716,Z2194,Z2194⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7216,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,Z7368,(R u4 (R u1 Z38 1) 4)⟩,⟨Z916,(R (R (R Z4953 u32 32) u79 79) u91 91),Z916,Z916⟩,⟨Z1782,Z6034,Z1782,Z1782⟩,⟨(R u48 Z2410 48),Z6906,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3671,Z7501,(R u78 Z268 78)⟩,⟨Z1121,(R Z5193 u91 91),Z1121,Z1121⟩,⟨Z1954,Z6294,Z1954,Z1954⟩,⟨Z2647,(R Z6994 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z476,Z3858,Z7663,Z476⟩,⟨(R u57 Z1248 57),(R (R (R Z5442 u32 32) u63 63) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z6535 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2822 53),Z7122,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z4464 u32 32) u62 62) u126 126),Z7834,(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1498 u94 94),(R Z5724 u63 63),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2223,Z6758,Z2223,Z2223⟩,⟨(R u57 Z3015 57),Z7243,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3501,Z7420,(R u4 Z149 4)⟩,⟨(R u4 Z973 4),(R Z5023 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z6102,Z1816,Z1816⟩,⟨(R u48 Z2458 48),Z6924,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z330,Z3713,(R Z7526 u94 94),Z330⟩,⟨Z1154,(R (R Z5283 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1974,Z6354,Z1974,Z1974⟩,⟨Z2693,Z7024,Z2693,Z2693⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4114 u62 62) u79 79) u126 126),Z7701,(R Z543 u91 91)⟩,⟨Z1322,(R (R Z5520 u32 32) u63 63),Z1322,Z1322⟩,⟨Z2136,(R Z6562 u94 94),Z2136,Z2136⟩,⟨Z2901,Z7163,Z2901,Z2901⟩⟩,⟨⟨Z716,(R Z4586 u63 63),Z716,Z716⟩,⟨(R Z1601 u91 91),(R (R Z5777 u62 62) u126 126),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u60 Z2245 60),Z6797,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7262,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3564,(R Z7447 u94 94),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R Z5060 u32 32),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z6162,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6943,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3761,Z7584,(R u68 Z366 68)⟩,⟨Z1177,(R Z5339 u63 63),Z1177,Z1177⟩,⟨Z2009,Z6414,Z2009,Z2009⟩,⟨(R u53 Z2729 53),Z7051,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4254 u91 91),(R Z7733 u94 94),(R u68 Z580 68)⟩,⟨Z1361,(R (R (R Z5586 u62 62) u63 63) u126 126),Z1361,Z1361⟩,⟨Z2173,Z6634,Z2173,Z2173⟩,⟨(R u121 Z2931 121),Z7186,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u48 Z767 48),(R (R Z4686 u62 62) u126 126),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u1 Z1668 1),(R (R Z5830 u62 62) u126 126),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2316,Z6831,Z2316,Z2316⟩,⟨Z3339,Z7294,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,Z7299,(R u1 Z8 1)⟩,⟨Z811,(R (R Z4702 u62 62) u126 126),Z811,Z811⟩,⟨(R u65 Z1698 65),(R (R Z5859 u56 56) u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2322,(R Z6839 u94 94),Z2322,Z2322⟩⟩,⟨⟨(R u68 Z172 68),Z3575,Z7454,(R u68 Z172 68)⟩,⟨Z1023,Z5076,Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z6186,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6950,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3778,(R Z7593 u94 94),(R u68 Z377 68)⟩,⟨Z1182,(R Z5346 u32 32),Z1182,Z1182⟩,⟨Z2014,Z6431,Z2014,Z2014⟩,⟨(R u117 Z2737 117),Z7071,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4292,(R Z7738 u94 94),(R u68 Z589 68)⟩,⟨Z1367,(R (R (R Z5615 u32 32) u62 62) u126 126),Z1367,Z1367⟩,⟨Z2178,Z6658,Z2178,Z2178⟩,⟨(R u121 Z2936 121),Z7193,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R Z7354 u94 94),(R u65 Z27 65)⟩,⟨Z895,(R (R Z4920 u63 63) u79 79),Z895,Z895⟩,⟨Z1749,(R Z5989 u94 94),Z1749,Z1749⟩,⟨Z2379,Z6885,Z2379,Z2379⟩⟩,⟨⟨Z225,Z3633,Z7476,Z225⟩,⟨Z1088,(R (R Z5146 u62 62) u126 126),Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z6246,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2607,Z6980,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z430 65),Z3808,(R Z7633 u94 94),(R u65 Z430 65)⟩,⟨Z1223,(R (R Z5410 u62 62) u126 126),Z1223,Z1223⟩,⟨Z2062,(R Z6493 u94 94),Z2062,Z2062⟩,⟨(R u53 Z2759 53),Z7096,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4413 u62 62) u126 126),Z7787,(R Z651 u79 79)⟩,⟨Z1450,Z5681,Z1450,Z1450⟩,⟨Z2210,Z6725,Z2210,Z2210⟩,⟨(R u57 Z2956 57),Z7223,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3467,Z7388,(R u68 (R u65 Z65 65) 68)⟩,⟨Z938,(R (R (R Z4977 u62 62) u79 79) u126 126),Z938,Z938⟩,⟨Z1791,Z6054,Z1791,Z1791⟩,⟨Z2438,Z6911,Z2438,Z2438⟩⟩,⟨⟨Z289,Z3682,Z7509,Z289⟩,⟨(R Z1127 u94 94),Z5229,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1962,(R Z6310 u94 94),Z1962,Z1962⟩,⟨Z2661,Z7003,Z2661,Z2661⟩⟩,⟨⟨Z490,Z3864,(R Z7688 u94 94),Z490⟩,⟨(R u121 Z1280 121),(R Z5468 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z6542 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2843 117),(R Z7131 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4506 u62 62) u126 126),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z5748 u56 56) u62 62) u126 126),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2232,Z6774,Z2232,Z2232⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7249 u94 94),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3531,Z7430,(R u4 Z156 4)⟩,⟨(R u4 Z984 4),(R (R Z5035 u63 63) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z6122,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2463 48),Z6929,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3722,Z7541,(R u4 Z339 4)⟩,⟨Z1160,(R (R (R Z5308 u56 56) u62 62) u126 126),Z1160,Z1160⟩,⟨Z1984,Z6370,Z1984,Z1984⟩,⟨(R Z2713 u124 124),Z7032,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4128,Z7713,(R u4 Z551 4)⟩,⟨(R Z1336 u94 94),(R (R Z5549 u62 62) u126 126),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2151,Z6582,Z2151,Z2151⟩,⟨(R Z2909 u128 128),Z7175,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z721,(R (R Z4613 u62 62) u126 126),Z721,Z721⟩,⟨Z1637,(R (R (R Z5784 u56 56) u62 62) u126 126),Z1637,Z1637⟩,⟨Z2270,Z6807,Z2270,Z2270⟩,⟨(R Z3258 u128 128),Z7274,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z7304,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4713 u56 56) u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R (R (R Z5868 u62 62) u63 63) u126 126),Z1712,Z1712⟩,⟨Z2334,(R Z6844 u94 94),Z2334,Z2334⟩⟩,⟨⟨(R u1 Z176 1),Z3589,Z7458,(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),Z5083,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),Z6202,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6961 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z387,Z3786,Z7599,Z387⟩,⟨(R Z1205 u56 56),(R Z5362 u63 63),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2024,Z6450,Z2024,Z2024⟩,⟨(R u117 Z2741 117),Z7076,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z599,(R Z4310 u63 63),(R Z7744 u94 94),Z599⟩,⟨(R u60 Z1404 60),(R (R (R Z5641 u32 32) u62 62) u126 126),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2183,Z6674,Z2183,Z2183⟩,⟨(R u121 Z2940 121),Z7198,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R Z7358 u94 94),(R u65 Z31 65)⟩,⟨Z903,(R (R (R Z4935 u62 62) u79 79) u126 126),Z903,Z903⟩,⟨Z1760,Z6002,Z1760,Z1760⟩,⟨(R (R Z2395 u112 112) u126 126),Z6892,(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩⟩,⟨⟨(R Z250 u14 14),Z3641,Z7481,(R Z250 u14 14)⟩,⟨Z1098,(R (R Z5170 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1937,Z6258,Z1937,Z1937⟩,⟨Z2611,Z6986,Z2611,Z2611⟩⟩,⟨⟨(R Z461 u14 14),Z3833,(R Z7643 u94 94),(R Z461 u14 14)⟩,⟨Z1229,(R Z5423 u91 91),Z1229,Z1229⟩,⟨(R Z2077 u112 112),Z6506,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u117 Z2782 117),Z7107,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4418 u63 63),Z7799,(R u78 Z683 78)⟩,⟨Z1473,(R (R Z5696 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2215,Z6734,Z2215,Z2215⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7228 u94 94),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3483,Z7400,(R u4 (R u1 Z91 1) 4)⟩,⟨Z956,(R (R Z4998 u56 56) u79 79),Z956,Z956⟩,⟨Z1799,Z6070,Z1799,Z1799⟩,⟨(R (R Z2449 u79 79) u112 112),Z6915,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨Z303,Z3688,Z7516,Z303⟩,⟨Z1135,(R Z5239 u32 32),Z1135,Z1135⟩,⟨Z1966,Z6326,Z1966,Z1966⟩,⟨Z2666,Z7009,Z2666,Z2666⟩⟩,⟨⟨Z512,Z3881,(R Z7692 u94 94),Z512⟩,⟨Z1300,(R Z5494 u91 91),Z1300,Z1300⟩,⟨(R u121 Z2119 121),(R Z6550 u94 94),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2847 117),Z7137,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z709,(R (R Z4548 u62 62) u126 126),Z709,Z709⟩,⟨Z1567,Z5756,Z1567,Z1567⟩,⟨Z2237,Z6784,Z2237,Z2237⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7253 u94 94),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3542,Z7435,(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R (R Z5046 u63 63) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z6134,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u48 Z2467 48),Z6935,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3737,(R Z7568 u94 94),(R u4 Z346 4)⟩,⟨Z1165,(R Z5317 u91 91),Z1165,Z1165⟩,⟨Z2001,Z6386,Z2001,Z2001⟩,⟨(R Z2717 u124 124),Z7040,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4186 u63 63),Z7719,(R u4 Z560 4)⟩,⟨(R Z1340 u94 94),(R Z5562 u56 56),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2161,Z6606,Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z7179,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z725,(R Z4620 u63 63),Z725,Z725⟩,⟨(R Z1653 u94 94),Z5802,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6819 u94 94),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3263,Z7283,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R Z7322 u94 94),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4720 u56 56) u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z5958,Z1734,Z1734⟩,⟨Z2345,Z6858,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z206 65),Z3595,Z7464,(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),Z5104,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6214,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2576,Z6966,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z405 1),Z3792,Z7608,(R u1 Z405 1)⟩,⟨Z1212,(R (R Z5380 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2028,Z6462,Z2028,Z2028⟩,⟨(R u117 Z2745 117),Z7083,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4352 u91 91),(R Z7757 u94 94),(R Z621 u14 14)⟩,⟨Z1432,(R (R (R Z5649 u32 32) u56 56) u63 63),Z1432,Z1432⟩,⟨Z2187,Z6690,Z2187,Z2187⟩,⟨(R u121 Z2944 121),(R Z7205 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨Z35,Z3427,Z7365,Z35⟩,⟨Z913,(R Z4947 u79 79),Z913,Z913⟩,⟨Z1764,Z6018,Z1764,Z1764⟩,⟨(R u48 Z2405 48),Z6902,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3647,(R Z7491 u94 94),(R u78 Z262 78)⟩,⟨Z1108,(R Z5186 u63 63),Z1108,Z1108⟩,⟨Z1948,Z6270,Z1948,Z1948⟩,⟨Z2635,Z6990,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z467 78),Z3840,(R Z7649 u94 94),(R u78 Z467 78)⟩,⟨Z1235,(R (R Z5433 u32 32) u91 91),Z1235,Z1235⟩,⟨(R Z2081 u112 112),Z6518,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u117 Z2789 117),(R Z7118 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z4461 u32 32) u62 62) u126 126),Z7812,(R u78 Z691 78)⟩,⟨(R Z1495 u94 94),(R (R Z5715 u62 62) u126 126),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2220,Z6750,Z2220,Z2220⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7238 u94 94),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3495,Z7412,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z968 u91 91),(R (R (R Z5019 u62 62) u79 79) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1813,Z6086,Z1813,Z1813⟩,⟨(R u48 Z2455 48),Z6921,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z323,Z3708,Z7520,Z323⟩,⟨Z1151,Z5263,Z1151,Z1151⟩,⟨Z1971,Z6338,Z1971,Z1971⟩,⟨(R u60 Z2680 60),Z7020,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z523,(R Z4082 u79 79),Z7698,Z523⟩,⟨Z1313,(R (R (R (R Z5504 u56 56) u62 62) u91 91) u126 126),Z1313,Z1313⟩,⟨(R u121 Z2126 121),(R Z6557 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2895,Z7158,Z2895,Z2895⟩⟩,⟨⟨Z713,(R (R Z4582 u62 62) u126 126),Z713,Z713⟩,⟨Z1588,Z5763,Z1588,Z1588⟩,⟨Z2241,Z6789,Z2241,Z2241⟩,⟨(R u60 Z3076 60),Z7259,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3547,Z7441,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5053 u56 56) u63 63) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z6150,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6940,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u4 Z353 4),Z3756,(R Z7578 u94 94),(R u4 Z353 4)⟩,⟨Z1174,Z5332,Z1174,Z1174⟩,⟨Z2005,Z6406,Z2005,Z2005⟩,⟨(R u53 Z2725 53),Z7047,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4248 u62 62) u126 126),Z7725,(R u4 Z566 4)⟩,⟨Z1350,(R (R Z5579 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2166,Z6622,Z2166,Z2166⟩,⟨(R u57 Z2928 57),Z7183,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z731,Z4674,Z731,Z731⟩,⟨(R Z1657 u128 128),(R (R (R Z5816 u62 62) u63 63) u126 126),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,⟨Z3323,Z7288,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R Z7343 u94 94),(R u65 Z23 65)⟩,⟨Z882,(R (R (R Z4732 u62 62) u63 63) u126 126),Z882,Z882⟩,⟨Z1741,Z5974,Z1741,Z1741⟩,⟨(R u48 Z2349 48),Z6874,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3603,Z7469,(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5125 u32 32) u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6226,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2598,Z6976,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z422 65),Z3801,Z7623,(R u65 Z422 65)⟩,⟨Z1218,(R Z5404 u56 56),Z1218,Z1218⟩,⟨(R u48 Z2035 48),Z6474,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2750 117),Z7089,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4364 u62 62) u91 91) u126 126),Z7771,(R u78 Z634 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5666,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2196,Z6717,Z2196,Z2196⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7217 u94 94),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3462,Z7372,(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R (R Z4960 u79 79) u91 91),Z917,Z917⟩,⟨Z1787,Z6038,Z1787,Z1787⟩,⟨Z2412,(R Z6907 u94 94),Z2412,Z2412⟩⟩,⟨⟨(R u78 Z269 78),Z3674,(R Z7502 u94 94),(R u78 Z269 78)⟩,⟨(R Z1123 u94 94),(R Z5195 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1955,Z6298,Z1955,Z1955⟩,⟨Z2648,(R Z6995 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z478 78),Z3859,Z7673,(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),(R Z5449 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),(R Z6536 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2833 117),Z7123,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4466 u32 32) u63 63),Z7837,(R u78 Z700 78)⟩,⟨Z1499,(R (R Z5730 u62 62) u126 126),Z1499,Z1499⟩,⟨Z2224,Z6760,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z7244,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,Z7421,(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R Z5024 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z6106,Z1817,Z1817⟩,⟨(R u48 Z2459 48),Z6925,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z332 u79 79),Z3716,(R Z7527 u94 94),(R Z332 u79 79)⟩,⟨Z1155,(R (R Z5290 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,⟨Z2698,Z7025,Z2698,Z2698⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4115 u62 62) u79 79) u126 126),Z7703,(R (R Z544 u79 79) u91 91)⟩,⟨Z1328,(R Z5528 u56 56),Z1328,Z1328⟩,⟨Z2140,Z6570,Z2140,Z2140⟩,⟨Z2904,Z7164,Z2904,Z2904⟩⟩,⟨⟨Z717,Z4592,Z717,Z717⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5778 u63 63),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u60 (R u48 Z2248 48) 60),Z6798,(R u60 (R u48 Z2248 48) 60),(R u60 (R u48 Z2248 48) 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7263,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3566,(R Z7448 u94 94),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R (R Z5071 u62 62) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z6170,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2476 48),Z6944,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3762,Z7586,(R u68 Z367 68)⟩,⟨Z1178,(R Z5340 u32 32),Z1178,Z1178⟩,⟨Z2010,Z6418,Z2010,Z2010⟩,⟨(R u53 Z2731 53),Z7053,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4272,(R Z7734 u94 94),(R u68 Z581 68)⟩,⟨Z1363,(R (R (R Z5596 u32 32) u62 62) u126 126),Z1363,Z1363⟩,⟨Z2174,Z6638,Z2174,Z2174⟩,⟨(R u121 Z2932 121),Z7189,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4690 u63 63),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u1 Z1674 1),(R (R (R Z5833 u56 56) u62 62) u126 126),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2318,Z6833,Z2318,Z2318⟩,⟨Z3341,Z7295,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z7301,(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z4704 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5862 u62 62) u63 63) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2323,(R Z6840 u94 94),Z2323,Z2323⟩⟩,⟨⟨(R u68 Z173 68),Z3577,Z7455,(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),Z5078,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z6190,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6954,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3780,(R Z7594 u94 94),(R u68 Z378 68)⟩,⟨Z1183,(R (R (R Z5350 u32 32) u62 62) u126 126),Z1183,Z1183⟩,⟨Z2018,Z6434,Z2018,Z2018⟩,⟨(R u117 Z2738 117),(R Z7072 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4294,(R Z7739 u94 94),(R u68 Z590 68)⟩,⟨Z1394,(R (R (R Z5623 u32 32) u62 62) u126 126),Z1394,Z1394⟩,⟨Z2179,Z6662,Z2179,Z2179⟩,⟨(R u121 Z2937 121),Z7194,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R Z7355 u94 94),(R u65 Z28 65)⟩,⟨Z897,(R Z4921 u79 79),Z897,Z897⟩,⟨Z1750,(R Z5990 u94 94),Z1750,Z1750⟩,⟨(R u78 Z2381 78),Z6886,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z228,Z3635,Z7477,Z228⟩,⟨Z1090,Z5148,Z1090,Z1090⟩,⟨Z1919,Z6250,Z1919,Z1919⟩,⟨Z2608,(R Z6982 u94 94),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z431 65),Z3809,Z7639,(R u65 Z431 65)⟩,⟨Z1224,(R Z5411 u63 63),Z1224,Z1224⟩,⟨Z2066,(R Z6494 u94 94),Z2066,Z2066⟩,⟨(R u53 Z2760 53),(R Z7097 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4414 u62 62) u126 126),Z7788,(R u78 Z679 78)⟩,⟨Z1469,Z5682,Z1469,Z1469⟩,⟨Z2212,Z6726,Z2212,Z2212⟩,⟨(R u121 Z2980 121),Z7224,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7389,Z88⟩,⟨Z940,(R (R Z4978 u63 63) u79 79),Z940,Z940⟩,⟨Z1792,Z6058,Z1792,Z1792⟩,⟨Z2439,Z6912,Z2439,Z2439⟩⟩,⟨⟨Z295,Z3683,Z7510,Z295⟩,⟨(R Z1128 u94 94),(R Z5231 u56 56),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,Z6314,Z1963,Z1963⟩,⟨Z2662,Z7004,Z2662,Z2662⟩⟩,⟨⟨Z493,Z3866,(R Z7689 u94 94),Z493⟩,⟨(R Z1282 u91 91),(R (R (R Z5471 u62 62) u91 91) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2112 121),(R Z6545 u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2844 117),(R Z7132 u94 94),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z706,(R (R Z4507 u62 62) u126 126),Z706,Z706⟩,⟨Z1553,(R (R (R Z5752 u62 62) u63 63) u126 126),Z1553,Z1553⟩,⟨Z2233,Z6775,Z2233,Z2233⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7250 u94 94),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3538,Z7431,(R u4 Z157 4)⟩,⟨(R u4 Z986 4),(R Z5042 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),Z6126,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6932,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3724,Z7557,(R u4 Z340 4)⟩,⟨Z1161,(R (R Z5309 u56 56) u63 63),Z1161,Z1161⟩,⟨Z1986,Z6374,Z1986,Z1986⟩,⟨(R Z2714 u124 124),Z7034,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4156,Z7714,(R u4 Z554 4)⟩,⟨(R Z1337 u94 94),(R Z5555 u56 56),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2154,Z6590,Z2154,Z2154⟩,⟨(R Z2910 u128 128),Z7176,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z722,(R (R Z4614 u62 62) u126 126),Z722,Z722⟩,⟨Z1638,(R (R (R Z5788 u62 62) u63 63) u126 126),Z1638,Z1638⟩,⟨Z2272,Z6814,Z2272,Z2272⟩,⟨(R Z3259 u128 128),Z7278,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,Z7305,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4714 u56 56) u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R (R (R (R Z5871 u56 56) u62 62) u63 63) u126 126),Z1723,Z1723⟩,⟨Z2336,(R Z6845 u94 94),Z2336,Z2336⟩⟩,⟨⟨(R u1 Z180 1),Z3591,Z7461,(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),(R (R Z5086 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6962,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3787,Z7600,(R u1 Z389 1)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5368,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2025,(R Z6453 u94 94),Z2025,Z2025⟩,⟨(R u117 Z2742 117),Z7077,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z613,(R Z4330 u91 91),(R Z7746 u94 94),Z613⟩,⟨(R u60 Z1410 60),(R (R (R Z5645 u32 32) u62 62) u126 126),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2184,Z6677,Z2184,Z2184⟩,⟨(R u121 Z2941 121),Z7199,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,(R Z7359 u94 94),(R u65 Z32 65)⟩,⟨Z905,(R (R Z4936 u63 63) u79 79),Z905,Z905⟩,⟨Z1761,Z6006,Z1761,Z1761⟩,⟨Z2401,Z6897,Z2401,Z2401⟩⟩,⟨⟨Z251,Z3642,Z7483,Z251⟩,⟨Z1101,(R (R Z5181 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1939,Z6260,Z1939,Z1939⟩,⟨Z2613,Z6987,Z2613,Z2613⟩⟩,⟨⟨(R Z462 u14 14),Z3835,(R Z7646 u94 94),(R Z462 u14 14)⟩,⟨Z1231,(R Z5425 u91 91),Z1231,Z1231⟩,⟨(R Z2078 u112 112),Z6510,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2783 117),(R Z7108 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4420 u63 63),Z7803,(R u78 Z685 78)⟩,⟨Z1484,(R Z5698 u56 56),Z1484,Z1484⟩,⟨Z2216,(R Z6738 u94 94),Z2216,Z2216⟩,⟨Z2999,Z7234,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,Z7402,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z964 u91 91),(R (R (R Z5000 u62 62) u79 79) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1802,Z6074,Z1802,Z1802⟩,⟨(R (R Z2450 u79 79) u112 112),Z6917,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨Z304,Z3689,Z7517,Z304⟩,⟨Z1137,(R (R (R Z5245 u32 32) u62 62) u126 126),Z1137,Z1137⟩,⟨Z1968,Z6329,Z1968,Z1968⟩,⟨(R u60 Z2668 60),Z7011,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z514,Z3910,(R Z7693 u94 94),Z514⟩,⟨Z1302,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1302,Z1302⟩,⟨(R u121 Z2121 121),(R Z6552 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2848 117),Z7140,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z710,Z4554,Z710,Z710⟩,⟨Z1570,(R (R Z5759 u62 62) u126 126),Z1570,Z1570⟩,⟨Z2238,Z6785,Z2238,Z2238⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7254 u94 94),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3543,Z7438,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R (R Z5047 u56 56) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z6138,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z6936 u94 94),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u4 Z347 4),Z3738,Z7574,(R u4 Z347 4)⟩,⟨Z1166,(R Z5319 u91 91),Z1166,Z1166⟩,⟨Z2002,Z6390,Z2002,Z2002⟩,⟨(R Z2718 u124 124),Z7042,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4188 u63 63),Z7720,(R u4 Z561 4)⟩,⟨Z1346,(R (R Z5564 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2162,Z6610,Z2162,Z2162⟩,⟨(R u57 Z2921 57),Z7180,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z728,(R Z4636 u56 56),Z728,Z728⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5805 u62 62) u126 126),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2292 u124 124),Z6820,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3317,Z7284,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7328,(R u65 Z20 65)⟩,⟨Z859,(R (R (R Z4729 u62 62) u63 63) u126 126),Z859,Z859⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨Z2346,Z6860,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z207 65),Z3596,Z7465,(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),(R (R Z5113 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6218,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2581,Z6967,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z415 65),Z3793,Z7613,(R u65 Z415 65)⟩,⟨Z1213,(R Z5381 u63 63),Z1213,Z1213⟩,⟨Z2029,Z6466,Z2029,Z2029⟩,⟨(R u117 Z2747 117),(R Z7085 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4361 u62 62) u91 91) u126 126),(R Z7759 u94 94),(R u78 Z631 78)⟩,⟨(R Z1441 u91 91),(R (R (R (R Z5652 u32 32) u62 62) u63 63) u126 126),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2188,Z6694,Z2188,Z2188⟩,⟨(R u121 Z2945 121),Z7206,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3430,Z7366,(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R (R (R Z4950 u62 62) u79 79) u126 126),Z914,Z914⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R u48 Z2406 48),Z6904,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3649,Z7492,(R u78 Z263 78)⟩,⟨Z1114,(R (R (R Z5188 u56 56) u62 62) u126 126),Z1114,Z1114⟩,⟨Z1951,Z6278,Z1951,Z1951⟩,⟨Z2639,(R Z6992 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z472 78),Z3841,Z7656,(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),(R (R Z5435 u32 32) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u112 112),Z6526,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u53 Z2818 53),Z7119,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4462 u32 32) u62 62) u126 126),Z7819,(R u78 Z693 78)⟩,⟨(R Z1496 u94 94),(R Z5716 u63 63),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2221,Z6755,Z2221,Z2221⟩,⟨(R u57 Z3013 57),Z7239,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3498,Z7414,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z5020 u63 63) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1814,Z6090,Z1814,Z1814⟩,⟨(R u48 Z2456 48),(R Z6922 u94 94),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z328 u79 79),Z3710,(R Z7522 u94 94),(R Z328 u79 79)⟩,⟨Z1152,(R Z5264 u56 56),Z1152,Z1152⟩,⟨Z1972,Z6342,Z1972,Z1972⟩,⟨(R u60 Z2681 60),Z7022,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4104 u79 79),Z7699,(R (R Z540 u79 79) u91 91)⟩,⟨Z1316,(R (R (R (R Z5508 u62 62) u63 63) u91 91) u126 126),Z1316,Z1316⟩,⟨(R u121 Z2128 121),(R Z6558 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,Z7159,Z2897,Z2897⟩⟩,⟨⟨Z714,(R (R Z4583 u62 62) u126 126),Z714,Z714⟩,⟨Z1594,(R (R Z5766 u62 62) u126 126),Z1594,Z1594⟩,⟨Z2242,Z6790,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7260,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,Z7442,(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R (R (R (R Z5056 u62 62) u63 63) u79 79) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z6154,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u48 Z2472 48),Z6941,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3758,Z7579,(R u68 Z361 68)⟩,⟨Z1175,(R Z5336 u56 56),Z1175,Z1175⟩,⟨Z2007,(R Z6409 u94 94),Z2007,Z2007⟩,⟨(R u53 Z2726 53),Z7048,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4250 u63 63),Z7728,(R u68 Z574 68)⟩,⟨Z1355,(R (R (R Z5582 u56 56) u62 62) u126 126),Z1355,Z1355⟩,⟨Z2169,Z6630,Z2169,Z2169⟩,⟨(R u57 Z2929 57),Z7184,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨(R (R Z1658 u94 94) u128 128),Z5823,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2299,(R Z6829 u94 94),Z2299,Z2299⟩,⟨Z3325,Z7290,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,Z7348,(R u65 Z24 65)⟩,⟨Z885,(R Z4904 u79 79),Z885,Z885⟩,⟨Z1743,Z5978,Z1743,Z1743⟩,⟨(R u48 Z2350 48),Z6878,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3613,Z7472,(R u65 Z214 65)⟩,⟨Z1070,Z5128,Z1070,Z1070⟩,⟨(R u117 Z1911 117),Z6234,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2601,Z6977,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z424 65),Z3803,Z7624,(R u65 Z424 65)⟩,⟨Z1219,(R (R Z5406 u62 62) u126 126),Z1219,Z1219⟩,⟨(R u48 Z2041 48),Z6478,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 Z2751 117),Z7090,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4366 u63 63) u91 91),Z7772,(R u78 Z635 78)⟩,⟨(R (R Z1445 u91 91) u124 124),Z5667,(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7218,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3463,Z7373,(R u68 (R u65 Z62 65) 68)⟩,⟨Z922,(R (R (R (R Z4964 u62 62) u79 79) u91 91) u126 126),Z922,Z922⟩,⟨Z1788,Z6042,Z1788,Z1788⟩,⟨Z2414,Z6908,Z2414,Z2414⟩⟩,⟨⟨(R u78 Z274 78),Z3675,Z7503,(R u78 Z274 78)⟩,⟨(R Z1124 u94 94),(R (R Z5206 u62 62) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,Z6302,Z1957,Z1957⟩,⟨Z2649,(R Z6996 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z479 78),Z3860,Z7675,(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R Z6537 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2834 117),Z7124,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4468 u32 32) u63 63),Z7843,(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,(R Z5731 u63 63),Z1505,Z1505⟩,⟨Z2225,Z6761,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7245,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,Z7423,(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5027 u62 62) u79 79) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6926,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R Z333 u79 79),Z3718,(R Z7528 u94 94),(R Z333 u79 79)⟩,⟨Z1156,(R (R Z5301 u62 62) u126 126),Z1156,Z1156⟩,⟨Z1976,(R Z6361 u94 94),Z1976,Z1976⟩,⟨Z2699,Z7027,Z2699,Z2699⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4116 u62 62) u79 79) u126 126),Z7706,(R (R Z545 u79 79) u91 91)⟩,⟨Z1329,(R (R Z5530 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2141,Z6574,Z2141,Z2141⟩,⟨(R Z2906 u128 128),Z7165,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z718,Z4600,Z718,Z718⟩,⟨(R Z1603 u79 79),(R Z5779 u56 56),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u60 (R u48 Z2254 48) 60),Z6800,(R u60 (R u48 Z2254 48) 60),(R u60 (R u48 Z2254 48) 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7266,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3568,(R Z7449 u94 94),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R Z5073 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z6174,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2507,Z6947,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z371 68),Z3763,(R Z7588 u94 94),(R u68 Z371 68)⟩,⟨Z1179,(R Z5341 u32 32),Z1179,Z1179⟩,⟨Z2011,Z6422,Z2011,Z2011⟩,⟨(R u53 Z2732 53),Z7055,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4276,(R Z7735 u94 94),(R u68 Z583 68)⟩,⟨Z1364,(R (R Z5604 u32 32) u56 56),Z1364,Z1364⟩,⟨Z2175,Z6642,Z2175,Z2175⟩,⟨(R u121 Z2933 121),Z7190,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z796 78),(R Z4692 u63 63),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5837 u62 62) u63 63) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2319,Z6834,Z2319,Z2319⟩,⟨Z3351,Z7296,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3359,Z7302,(R u1 Z11 1)⟩,⟨Z833,(R Z4706 u63 63),Z833,Z833⟩,⟨(R u65 Z1703 65),(R (R (R Z5864 u56 56) u62 62) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2325,(R Z6842 u94 94),Z2325,Z2325⟩⟩,⟨⟨(R u68 Z174 68),Z3579,Z7456,(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),Z5080,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1865,(R Z6193 u94 94),Z1865,Z1865⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6956,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3782,(R Z7595 u94 94),(R u68 Z379 68)⟩,⟨Z1185,Z5357,Z1185,Z1185⟩,⟨Z2021,Z6438,Z2021,Z2021⟩,⟨(R u117 Z2739 117),Z7073,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4296,(R Z7742 u94 94),(R u68 Z592 68)⟩,⟨(R u60 Z1398 60),(R Z5627 u32 32),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2180,Z6666,Z2180,Z2180⟩,⟨(R u121 Z2938 121),Z7196,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7356 u94 94),(R u65 Z29 65)⟩,⟨Z899,(R Z4931 u79 79),Z899,Z899⟩,⟨Z1752,Z5994,Z1752,Z1752⟩,⟨(R u78 Z2383 78),Z6890,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z244,Z3637,Z7479,Z244⟩,⟨Z1091,(R (R Z5155 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1924,(R Z6253 u94 94),Z1924,Z1924⟩,⟨Z2609,Z6983,Z2609,Z2609⟩⟩,⟨⟨Z436,Z3823,Z7640,Z436⟩,⟨Z1226,(R (R (R Z5413 u56 56) u62 62) u126 126),Z1226,Z1226⟩,⟨Z2068,Z6498,Z2068,Z2068⟩,⟨(R u53 Z2763 53),Z7098,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4415 u62 62) u126 126),Z7789,(R u78 Z680 78)⟩,⟨Z1471,(R (R Z5685 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2213,Z6727,Z2213,Z2213⟩,⟨(R u121 Z2981 121),Z7225,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3470,Z7392,(R u4 (R u1 Z89 1) 4)⟩,⟨Z941,(R (R (R (R Z4989 u32 32) u62 62) u79 79) u126 126),Z941,Z941⟩,⟨Z1793,(R Z6061 u94 94),Z1793,Z1793⟩,⟨Z2441,Z6913,Z2441,Z2441⟩⟩,⟨⟨Z301,Z3684,(R Z7512 u94 94),Z301⟩,⟨Z1129,(R (R Z5233 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1964,Z6318,Z1964,Z1964⟩,⟨Z2663,Z7005,Z2663,Z2663⟩⟩,⟨⟨Z499,Z3868,(R Z7690 u94 94),Z499⟩,⟨Z1288,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1288,Z1288⟩,⟨(R u121 Z2115 121),(R Z6546 u94 94),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2845 117),(R Z7133 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z707,(R (R Z4508 u62 62) u126 126),Z707,Z707⟩,⟨Z1564,Z5753,Z1564,Z1564⟩,⟨Z2234,Z6781,Z2234,Z2234⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7251 u94 94),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3539,Z7432,(R u4 Z158 4)⟩,⟨(R u4 Z987 4),(R (R Z5043 u56 56) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R Z6129 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u48 Z2465 48),Z6933,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3733,Z7562,(R u4 Z341 4)⟩,⟨Z1163,(R (R (R Z5312 u62 62) u63 63) u126 126),Z1163,Z1163⟩,⟨Z1995,Z6378,Z1995,Z1995⟩,⟨Z2715,Z7037,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4182 u62 62) u126 126),Z7715,(R u4 Z555 4)⟩,⟨Z1338,(R (R Z5557 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2157,Z6594,Z2157,Z2157⟩,⟨(R Z2911 u128 128),Z7177,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z723,(R (R Z4615 u62 62) u126 126),Z723,Z723⟩,⟨Z1640,(R (R Z5794 u62 62) u126 126),Z1640,Z1640⟩,⟨(R (R Z2289 u112 112) u124 124),Z6816,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R Z3260 u128 128),Z7279,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,Z7309,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4715 u56 56) u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5914 u94 94),Z1726,Z1726⟩,⟨Z2342,(R Z6846 u94 94),Z2342,Z2342⟩⟩,⟨⟨(R u1 Z186 1),Z3593,Z7462,(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),(R Z5087 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),Z6210,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2560,Z6964,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z392 1),Z3789,Z7601,(R u1 Z392 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5371 u62 62) u126 126),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2026,(R Z6454 u94 94),Z2026,Z2026⟩,⟨(R u117 Z2743 117),Z7079,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z615,(R Z4346 u91 91),(R Z7754 u94 94),Z615⟩,⟨(R Z1415 u32 32),(R (R Z5646 u32 32) u63 63),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2185,Z6678,Z2185,Z2185⟩,⟨(R u121 Z2942 121),Z7200,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,Z7362,(R u65 Z33 65)⟩,⟨Z908,(R Z4938 u79 79),Z908,Z908⟩,⟨Z1762,Z6010,Z1762,Z1762⟩,⟨(R u48 Z2402 48),Z6898,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z253 u14 14),Z3644,Z7484,(R Z253 u14 14)⟩,⟨Z1103,(R Z5182 u63 63),Z1103,Z1103⟩,⟨Z1942,Z6262,Z1942,Z1942⟩,⟨Z2623,Z6988,Z2623,Z2623⟩⟩,⟨⟨(R Z465 u14 14),Z3837,(R Z7647 u94 94),(R Z465 u14 14)⟩,⟨Z1233,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1233,Z1233⟩,⟨Z2079,Z6514,Z2079,Z2079⟩,⟨(R u117 Z2785 117),Z7114,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4430 u32 32),Z7805,(R u78 Z687 78)⟩,⟨Z1485,(R (R (R Z5703 u56 56) u62 62) u126 126),Z1485,Z1485⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7235,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,Z7408,(R u68 (R u65 Z115 65) 68)⟩,⟨Z966,(R (R (R Z5010 u62 62) u79 79) u126 126),Z966,Z966⟩,⟨Z1805,Z6078,Z1805,Z1805⟩,⟨(R (R Z2451 u79 79) u112 112),Z6919,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨Z307,Z3691,Z7518,Z307⟩,⟨Z1146,(R (R Z5246 u32 32) u63 63),Z1146,Z1146⟩,⟨Z1969,Z6330,Z1969,Z1969⟩,⟨Z2670,Z7014,Z2670,Z2670⟩⟩,⟨⟨Z515,(R Z4060 u79 79),(R Z7694 u94 94),Z515⟩,⟨Z1305,(R (R Z5498 u63 63) u91 91),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z6553 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2891,Z7141,Z2891,Z2891⟩⟩,⟨⟨Z711,Z4556,Z711,Z711⟩,⟨Z1581,(R Z5760 u63 63),Z1581,Z1581⟩,⟨Z2239,Z6787,Z2239,Z2239⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7255 u94 94),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3545,Z7439,(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5049 u62 62) u79 79) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z6142,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u48 Z2469 48),Z6937,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3739,Z7575,(R u4 Z351 4)⟩,⟨Z1169,(R Z5322 u91 91),Z1169,Z1169⟩,⟨Z2003,Z6394,Z2003,Z2003⟩,⟨(R u53 Z2722 53),(R Z7043 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4192,Z7723,(R u4 Z563 4)⟩,⟨Z1347,(R (R Z5575 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2163,Z6614,Z2163,Z2163⟩,⟨(R u57 Z2926 57),Z7181,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z729,(R (R Z4642 u62 62) u126 126),Z729,Z729⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5809 u62 62) u126 126),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6824,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3319,Z7285,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7332,(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z4730 u62 62) u63 63) u126 126),Z864,Z864⟩,⟨Z1736,Z5966,Z1736,Z1736⟩,⟨Z2347,Z6865,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z208 65),Z3599,Z7466,(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),(R Z5114 u63 63),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z6222,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2582,Z6971,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z418 65),Z3794,Z7618,(R u65 Z418 65)⟩,⟨Z1216,(R (R Z5388 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨(R u117 Z2748 117),Z7086,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4362 u62 62) u91 91) u126 126),(R Z7760 u94 94),(R u78 Z632 78)⟩,⟨(R (R Z1442 u91 91) u124 124),(R (R Z5661 u62 62) u126 126),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨Z2189,Z6702,Z2189,Z2189⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3441,Z7367,(R u4 (R u1 Z37 1) 4)⟩,⟨Z915,(R (R Z4951 u63 63) u79 79),Z915,Z915⟩,⟨Z1770,Z6030,Z1770,Z1770⟩,⟨(R u48 Z2408 48),Z6905,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z264,Z3651,Z7499,Z264⟩,⟨Z1118,(R (R (R Z5192 u62 62) u63 63) u126 126),Z1118,Z1118⟩,⟨Z1952,Z6286,Z1952,Z1952⟩,⟨Z2645,(R Z6993 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z473 78),Z3854,Z7662,(R u78 Z473 78)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5441 u32 32) u62 62) u91 91) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z6533 u94 94),Z2083,Z2083⟩,⟨(R u53 Z2819 53),Z7120,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4463 u32 32) u62 62) u126 126),Z7833,(R u78 Z696 78)⟩,⟨(R Z1497 u94 94),(R (R Z5723 u62 62) u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2222,Z6756,Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z7242,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3500,Z7418,(R u4 Z145 4)⟩,⟨Z970,(R Z5021 u79 79),Z970,Z970⟩,⟨Z1815,Z6094,Z1815,Z1815⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6923,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R Z329 u79 79),Z3712,(R Z7525 u94 94),(R Z329 u79 79)⟩,⟨Z1153,(R (R Z5275 u62 62) u126 126),Z1153,Z1153⟩,⟨Z1973,Z6350,Z1973,Z1973⟩,⟨(R Z2689 u56 56),Z7023,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4113 u62 62) u79 79) u126 126),Z7700,(R Z541 u79 79)⟩,⟨Z1317,(R (R (R Z5519 u32 32) u62 62) u126 126),Z1317,Z1317⟩,⟨Z2131,(R Z6561 u94 94),Z2131,Z2131⟩,⟨Z2898,Z7161,Z2898,Z2898⟩⟩,⟨⟨Z715,(R (R Z4584 u62 62) u126 126),Z715,Z715⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5775 u56 56),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u48 Z2243 48),Z6795,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7261,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3563,(R Z7444 u94 94),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),Z5057,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z6158,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6942,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3760,Z7582,(R u68 Z365 68)⟩,⟨Z1176,(R (R Z5338 u62 62) u126 126),Z1176,Z1176⟩,⟨Z2008,(R Z6410 u94 94),Z2008,Z2008⟩,⟨(R u53 Z2728 53),Z7050,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4252 u63 63),Z7730,(R u68 Z577 68)⟩,⟨Z1358,(R (R Z5583 u56 56) u63 63),Z1358,Z1358⟩,⟨Z2171,Z6633,Z2171,Z2171⟩,⟨(R u121 Z2930 121),Z7185,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u48 Z765 48),(R Z4680 u56 56),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u1 Z1663 1),(R (R Z5826 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2302,Z6830,Z2302,Z2302⟩,⟨Z3337,Z7293,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,Z7350,(R u65 Z25 65)⟩,⟨Z887,(R Z4916 u79 79),Z887,Z887⟩,⟨Z1744,Z5982,Z1744,Z1744⟩,⟨Z2353,Z6879,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z218 65),Z3620,Z7474,(R u65 Z218 65)⟩,⟨Z1076,(R (R Z5136 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6238,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2602,Z6978,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z427 65),Z3805,Z7625,(R u65 Z427 65)⟩,⟨Z1221,(R Z5407 u63 63),Z1221,Z1221⟩,⟨(R Z2053 u56 56),Z6482,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2752 117),Z7091,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z644,(R (R Z4368 u63 63) u91 91),Z7780,Z644⟩,⟨(R Z1446 u124 124),(R (R Z5670 u62 62) u126 126),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2204,Z6720,Z2204,Z2204⟩,⟨(R u57 Z2954 57),Z7220,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3464,Z7383,(R u68 (R u65 Z63 65) 68)⟩,⟨Z928,(R (R (R Z4965 u63 63) u79 79) u91 91),Z928,Z928⟩,⟨Z1789,Z6046,Z1789,Z1789⟩,⟨Z2416,Z6909,Z2416,Z2416⟩⟩,⟨⟨Z277,Z3677,Z7507,Z277⟩,⟨Z1125,(R (R Z5209 u32 32) u91 91),Z1125,Z1125⟩,⟨Z1959,Z6306,Z1959,Z1959⟩,⟨Z2658,(R Z6997 u94 94),Z2658,Z2658⟩⟩,⟨⟨Z482,Z3861,Z7678,Z482⟩,⟨(R u121 Z1271 121),(R (R (R Z5462 u62 62) u91 91) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),(R Z6538 u94 94),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2835 117),Z7126,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4480,Z7844,(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5741 u62 62) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2226,Z6764,Z2226,Z2226⟩,⟨(R u121 Z3039 121),Z7246,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3506,Z7428,(R u4 Z154 4)⟩,⟨(R u4 Z980 4),(R (R Z5028 u63 63) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z6114,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u48 Z2461 48),Z6927,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z334,Z3719,Z7534,Z334⟩,⟨Z1157,(R (R Z5305 u62 62) u126 126),Z1157,Z1157⟩,⟨Z1977,(R Z6362 u94 94),Z1977,Z1977⟩,⟨Z2704,Z7028,Z2704,Z2704⟩⟩,⟨⟨Z546,Z4126,Z7707,Z546⟩,⟨Z1330,(R (R Z5540 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2147,Z6578,Z2147,Z2147⟩,⟨(R Z2907 u128 128),Z7168,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z719,Z4604,Z719,Z719⟩,⟨(R (R Z1604 u79 79) u91 91),(R (R Z5781 u62 62) u126 126),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u60 (R u48 Z2259 48) 60),Z6801,(R u60 (R u48 Z2259 48) 60),(R u60 (R u48 Z2259 48) 60)⟩,⟨Z3256,Z7267,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3572,(R Z7450 u94 94),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),Z5074,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z6178,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6948,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3775,(R Z7591 u94 94),(R u68 Z372 68)⟩,⟨Z1180,(R Z5342 u32 32),Z1180,Z1180⟩,⟨Z2012,Z6426,Z2012,Z2012⟩,⟨(R u53 Z2735 53),Z7057,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4280,(R Z7736 u94 94),(R u68 Z586 68)⟩,⟨Z1365,(R (R (R Z5606 u32 32) u62 62) u126 126),Z1365,Z1365⟩,⟨Z2176,Z6646,Z2176,Z2176⟩,⟨(R u121 Z2934 121),Z7191,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4696 u56 56),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1692 65),(R (R Z5855 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2320,Z6835,Z2320,Z2320⟩,⟨Z3352,(R Z7297 u94 94),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41197 ok41197)
