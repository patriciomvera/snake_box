import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s21016 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1035953267681312868) (lf 286725) (lf 286725)) (node (lf 11879669927) (lf 9372081021903331885156) (lf 11879669927) (lf 11879669927)) (node (lf 14698569923) (lf 882806687403638840) (lf 14698569923) (lf 14698569923)) (lf 2089211)) (node (node (lf 9887652990688889487364) (lf 116559775957036) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638441930791) (lf 8559964867118130970636) (lf 34638441930791) (lf 34638441930791)) (lf 811043) (lf 3195163)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 8559964871516177481748) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 614443) (lf 3473749)) (node (node (lf 88859811120682653817520134) (lf 14362280022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 828747000140202010) (lf 6107537483) (lf 6107537483)) (lf 132506990739632) (lf 119855827861534))) (node (node (node (lf 1335435) (lf 981886979388424222) (lf 1335435) (lf 1335435)) (node (lf 1071961176328683662) (lf 828744801452490774) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1761367) (lf 8560181066288524214332) (lf 1761367) (lf 1761367)) (lf 8523604031)) (node (node (lf 3288473615) (lf 9371873825534146887724) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 846753701128798220) (lf 101717107859607) (lf 101717107859607)) (lf 9003074085041039229092) (lf 3244337)) (node (node (lf 12684845197) (lf 125356808634426) (lf 12684845197) (lf 12684845197)) (node (lf 14161600707) (lf 8560117993903508357140) (lf 14161600707) (lf 14161600707)) (lf 7584194661) (lf 3318163)) (node (node (lf 7046832169) (lf 138553901154406) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 7231952429390097743908) (lf 51132727140365) (lf 51132727140365)) (lf 1859795) (lf 963872583899070522))) (node (node (node (lf 319495) (lf 112158239719454) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 124806381568048) (lf 3959873587) (lf 3959873587)) (node (lf 1745097) (lf 1044943972181082182) (lf 1745097) (lf 1745097)) (lf 3416479)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (node (lf 12416630964) (lf 8559955861018387841038) (lf 12416630964) (lf 12416630964)) (lf 9076870067985174806694) (lf 3440955)) (node (node (lf 86441664369572064459407374) (lf 8855419042361449857082) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 6936768487716607623190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16980484301) (lf 3285391)) (node (node (lf 3959775243) (lf 9298239989218691383372) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784527) (lf 8560118003799113007142) (lf 52232238784527) (lf 52232238784527)) (lf 16980549845) (lf 16107233392))) (node (node (node (lf 1646725) (lf 126451891093534) (lf 1646725) (lf 1646725)) (node (lf 93091568025198314593337380) (lf 124807723843652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 68725718556749) (lf 3260687)) (node (node (lf 14295670933) (lf 9298122882434240004148) (lf 14295670933) (lf 14295670933)) (node (lf 9224227824150620029082) (lf 828740402130911246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132506789388489) (lf 3293511)) (node (node (lf 99517145063587) (lf 125358150811726) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 855766398747000854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958119) (lf 3391869)) (node (node (lf 33538124849165) (lf 981902374564741206) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226405969936) (lf 891809488611885104) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7986667575) (lf 963883578881130574)))) (node (node (node (node (lf 548875) (lf 918828887084204062) (lf 548875) (lf 548875)) (node (lf 11879637135) (lf 9372081028500401651824) (lf 11879637135) (lf 11879637135)) (node (lf 51132995624981) (lf 891813887597920312) (lf 51132995624981) (lf 51132995624981)) (lf 8389566557)) (node (node (lf 11610988683) (lf 131952938975276) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508519) (lf 738667311011233804) (lf 65424767508519) (lf 65424767508519)) (lf 1859747) (lf 3424547)) (node (node (lf 50031738707979) (lf 139650191573046) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705567) (lf 8559982885914686996500) (lf 69823216705567) (lf 69823216705567)) (lf 2056429) (lf 3490135)) (node (node (lf 127005875298467) (lf 126458467762266) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 846761398649716762) (lf 13758980291) (lf 13758980291)) (lf 974899) (lf 11543830572))) (node (node (node (lf 1597603) (lf 13825064990) (lf 1597603) (lf 1597603)) (node (lf 1369121227708629008) (lf 1022424877887946778) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12618104422856248672326) (lf 1044938474623057980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1148555360443678910)) (node (node (lf 5436219409) (lf 8855419034664868462636) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 8560145011103226118156) (lf 135802505322647) (lf 135802505322647)) (lf 1892455) (lf 3391797)) (node (node (lf 103364428988556) (lf 138550948364346) (lf 103364428988556) (lf 103364428988556)) (node (lf 55531042021443) (lf 8560145015501272629268) (lf 55531042021443) (lf 55531042021443)) (lf 7315693645) (lf 3424613)) (node (node (lf 12416524455) (lf 139654083887216) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 846766896073637924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157) (lf 13825531982))) (node (node (node (lf 1368199) (lf 1080977167783411742) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 1044959920468590648) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961290) (lf 6308986960) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529)) (node (node (lf 14161240211) (lf 12080578612) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 6789095451536813932558) (lf 1531963) (lf 1531963)) (lf 66528037642343) (lf 3244349)) (node (node (lf 3422871587) (lf 116561923440716) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 6936804516513626652694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211047) (lf 3424627)) (node (node (lf 11611234443) (lf 8855401038958056620110) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 828759093828583472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443416757) (lf 16912523388))) (node (node (node (lf 1006739467) (lf 1144052852273938462) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995749) (lf 124807858077766) (lf 103915996995749) (lf 103915996995749)) (lf 52232909938719) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 9371972909123995729972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 7010609502809062080526) (lf 1548349) (lf 1548349)) (lf 1049465172316979368) (lf 3490125)) (node (node (lf 125906229436579) (lf 139651802185806) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 891795195900248086) (lf 7047028807) (lf 7047028807)) (lf 1974385) (lf 3506557)) (node (node (lf 103915460059301) (lf 9298185951520720978006) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933395) (lf 1044931877553176624) (lf 5704933395) (lf 5704933395)) (lf 16577781975) (lf 1144027563976278094)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983951) (lf 1022424877082640398) (lf 11476983951) (lf 11476983951)) (node (lf 12544308438262509879316) (lf 1044936275599687736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139105000128748)) (node (node (lf 1171471) (lf 7600977387255553949740) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 792710505600253964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 107598678076773038304280644) (lf 3162407)) (node (node (lf 14698111123) (lf 9372026953419035902006) (lf 14698111123) (lf 14698111123)) (node (lf 17114325179) (lf 6789194534027151147028) (lf 17114325179) (lf 17114325179)) (lf 2056431) (lf 3473755)) (node (node (lf 2751782949) (lf 139652607492186) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 8560181047596826542106) (lf 14698537163) (lf 14698537163)) (lf 2023669) (lf 12080701492))) (node (node (node (lf 303109) (lf 15301640222) (lf 303109) (lf 303109)) (node (lf 11879686313) (lf 124805576261668) (lf 11879686313) (lf 11879686313)) (node (lf 16577650887) (lf 891820484533469252) (lf 16577650887) (lf 16577650887)) (lf 8523849849)) (node (node (lf 1812111379) (lf 9372080991117006307372) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 891789698207891468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731273252903) (lf 3424567)) (node (node (lf 34636696870927) (lf 9371864826031473524794) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681079912863791333380) (lf 81370169442324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315497005) (lf 3424615)) (node (node (lf 15637749925) (lf 927853681478058060) (lf 15637749925) (lf 15637749925)) (node (lf 112713499443340) (lf 90166262366244) (lf 112713499443340) (lf 112713499443340)) (lf 8121131061) (lf 14362402902))) (node (node (node (lf 598033) (lf 117655797940254) (lf 598033) (lf 598033)) (node (lf 12550824099) (lf 124807186874428) (lf 12550824099) (lf 12550824099)) (lf 104576584825607806998102042) (lf 3178765)) (node (node (lf 46732801155093) (lf 8412643138097551884340) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 6789149494732342476814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66527500738633) (lf 3547567)) (node (node (lf 1351717) (lf 126457528238156) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 828744800982728726) (lf 127007486189767) (lf 127007486189767)) (lf 7449927759) (lf 3252619)) (node (node (lf 12550758563) (lf 9298194954321929224270) (lf 12550758563) (lf 12550758563)) (node (lf 130855776895118) (lf 7305757426680649449520) (lf 130855776895118) (lf 130855776895118)) (lf 8121147495) (lf 17046741118))) (node (node (node (lf 9597722763) (lf 100067101294636) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 6789041407241773760524) (lf 134702591025317) (lf 134702591025317)) (lf 69825364418639) (lf 3326229)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570810925) (lf 882783597659455502) (lf 68723570810925) (lf 68723570810925)) (lf 893003) (lf 3490127)) (node (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 1044917583902113814) (lf 13490512069) (lf 13490512069)) (lf 7584161841) (lf 3441023)) (node (node (lf 103915460010125) (lf 1144031961552978006) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 7231970454783723536440) (lf 6107586579) (lf 6107586579)) (lf 66528440295481) (lf 981902375571374166)))) (node (node (node (node (lf 1204359) (lf 963870381587218462) (lf 1204359) (lf 1204359)) (node (lf 1071961176731369638) (lf 1022425976996937748) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16443416773) (lf 855787289602146364) (lf 16443416773) (lf 16443416773)) (lf 1139548161054703804)) (node (node (lf 9961593097067841052678) (lf 8486421102795223040044) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 105015777091763) (lf 828739302619283468) (lf 105015777091763) (lf 105015777091763)) (lf 130307766132933) (lf 3326247)) (node (node (lf 981886983751221386) (lf 113262180548666) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 792714904586289172) (lf 4765294659) (lf 4765294659)) (lf 1859755) (lf 3244381)) (node (node (lf 3288670245) (lf 138553766936676) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 1044919782925369370) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007219) (lf 12214919222))) (node (node (node (lf 1351813) (lf 16912449566) (lf 1351813) (lf 1351813)) (node (lf 131953275011240) (lf 1022420481317765168) (lf 131953275011240) (lf 131953275011240)) (node (lf 135804116066455) (lf 1044942872669454404) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 10134659219) (lf 7896044232040197341236) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 1044912086343974924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 128108608413863) (lf 3277113)) (node (node (lf 52228882882575) (lf 7896161328929044070458) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377247941) (lf 693636811356061718) (lf 125908377247941) (lf 125908377247941)) (lf 16175177901) (lf 3359083)) (node (node (lf 8560118009301034123428) (lf 9298140910026889052236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 6789194543922755797030) (lf 1695823) (lf 1695823)) (lf 7852564565) (lf 15301927012))) (node (node (node (lf 79791760605869320014184452) (lf 1135026961187029022) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538930286613) (lf 124807321206846) (lf 33538930286613) (lf 33538930286613)) (lf 1126020317460381850) (lf 3326221)) (node (node (lf 10182981059645083369476) (lf 8412670159695316156468) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124557991190806554) (lf 8560081961807954444302) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132506789404901) (lf 3162439)) (node (node (lf 55528894341157) (lf 139651667968076) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 846759198686937110) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175194319) (lf 3473785)) (node (node (lf 33538124898317) (lf 9371909876321398472788) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 8560136023695180660784) (lf 62127843418129) (lf 62127843418129)) (lf 8523800663) (lf 1144026463994478597))) (node (node (node (lf 13624270987) (lf 8855274919476792344620) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 8559955859918876213260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12913288357382577569822) (lf 3277079)) (node (node (lf 963870385950048390) (lf 116560447045686) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 1044913185855504398) (lf 16980091067) (lf 16980091067)) (lf 909387) (lf 3260753)) (node (node (lf 8412526040113757855876) (lf 139652204838996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012101) (lf 8560081968405024210970) (lf 15638012101) (lf 15638012101)) (lf 1085498367919587504) (lf 1089566)) (node (node (lf 8707655931444491223180) (lf 9372081016405773746266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 8560136028093227171896) (lf 14295916691) (lf 14295916691)) (lf 1040507) (lf 1135024762768031830))))) (node (node (node (node (node (lf 155655) (lf 1135033558995271782) (lf 155655) (lf 155655)) (node (lf 12819243179) (lf 9372026979807314968678) (lf 12819243179) (lf 12819243179)) (node (lf 14698569875) (lf 882806688208945208) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 9887797105876965343236) (lf 117659287601196) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638441930775) (lf 6789095450437302304780) (lf 34638441930775) (lf 34638441930775)) (lf 1876195) (lf 3244315)) (node (node (lf 50029859659787) (lf 131953610063926) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564735) (lf 6493947549655459119124) (lf 1564735) (lf 1564735)) (lf 109412288176133264657432618) (lf 3490133)) (node (node (lf 10847144912192706764806) (lf 138552827412566) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107553867) (lf 8560117997202043240474) (lf 6107553867) (lf 6107553867)) (lf 958547) (lf 139646903238686))) (node (node (node (lf 1597579) (lf 1080966172666970142) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 1022424877619511318) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 103360401899580) (lf 52232641470487) (lf 52232641470487)) (lf 69826975227999)) (node (node (lf 5435957263) (lf 8855401020266358947884) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669479) (lf 846753702068322316) (lf 135802102669479) (lf 135802102669479)) (lf 8707908163813707907236) (lf 3260721)) (node (node (lf 1220749) (lf 126456320278586) (lf 1220749) (lf 1220749)) (node (lf 14161633475) (lf 846758099175309332) (lf 14161633475) (lf 14161633475)) (lf 7584194637) (lf 3514795)) (node (node (lf 7046897705) (lf 139653412798566) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 828752496758816804) (lf 51132458639373) (lf 51132458639373)) (lf 1859763) (lf 13691297868))) (node (node (node (lf 581639) (lf 1135019264605519902) (lf 581639) (lf 581639)) (node (lf 12282405043) (lf 1044959919931719728) (lf 12282405043) (lf 12282405043)) (node (lf 14363033800) (lf 108857960136774) (lf 14363033800) (lf 14363033800)) (lf 3514795)) (node (node (lf 12013723795) (lf 119858847760436) (lf 12013723795) (lf 12013723795)) (node (lf 101717040857256) (lf 6789077437138304417806) (lf 101717040857256) (lf 101717040857256)) (lf 1908841) (lf 3473723)) (node (node (lf 2617548835) (lf 981886981401952314) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 792716003158392854) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16980484269) (lf 3482023)) (node (node (lf 1417387) (lf 1144026463994839116) (lf 1417387) (lf 1417387)) (node (lf 52232104501263) (lf 882796792604295206) (lf 52232104501263) (lf 52232104501263)) (lf 16980549813) (lf 1089656))) (node (node (node (lf 1646761) (lf 1135033558256893982) (lf 1646761) (lf 1646761)) (node (lf 93091568025198314593337364) (lf 124807723860036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1567303803656110156) (lf 3326223)) (node (node (lf 954862087049461892) (lf 9298140896832749518900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 828740402936217614) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 132506789388457) (lf 3342663)) (node (node (lf 125905424130211) (lf 131955220676686) (lf 125905424130211) (lf 125905424130211)) (node (lf 1646665) (lf 882787995705966614) (lf 1646665) (lf 1646665)) (lf 17114718415) (lf 3416479)) (node (node (lf 90673421238059478307651620) (lf 9298140915524447191126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 8560181059691454447664) (lf 1728595) (lf 1728595)) (lf 17114783975) (lf 963883579015348302)))) (node (node (node (node (lf 286739) (lf 981879282806915102) (lf 286739) (lf 286739)) (node (lf 12819243151) (lf 1144052852273938552) (lf 12819243151) (lf 12819243151)) (node (lf 46734814781461) (lf 8560181064089500958776) (lf 46734814781461) (lf 46734814781461)) (lf 8389566525)) (node (node (lf 13758472331) (lf 11543707692) (lf 13758472331) (lf 13758472331)) (node (lf 30239992635415) (lf 8560027917512914272268) (lf 30239992635415) (lf 30239992635415)) (lf 1876069) (lf 3195173)) (node (node (lf 10404368998033136959498) (lf 918834387595395126) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216672799) (lf 6493992585651732906004) (lf 69823216672799) (lf 69823216672799)) (lf 1941707) (lf 3359067)) (node (node (lf 15503646887) (lf 131956025983066) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 8560136011600552755226) (lf 14698520779) (lf 14698520779)) (lf 811059) (lf 963864887183458348))) (node (node (node (lf 7158066364012550996100) (lf 14227767326) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369155862660481040) (lf 1022425977399590938) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12618104422856248672278) (lf 104459913527358) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204511772862)) (node (node (lf 10035389090457605750796) (lf 9371981911925203976236) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135801968320663) (lf 7305793435686459179020) (lf 135801968320663) (lf 135801968320663)) (lf 61029942616103) (lf 3424565)) (node (node (lf 17044242358287) (lf 139650460008506) (lf 17044242358287) (lf 17044242358287)) (node (lf 55530505183301) (lf 882786897133862932) (lf 55530505183301) (lf 55530505183301)) (lf 7315693613) (lf 3457381)) (node (node (lf 15637749927) (lf 16912449656) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 8560145024297365651492) (lf 112713566560397) (lf 112713566560397)) (lf 8389599349) (lf 14228168788))) (node (node (node (lf 1630343) (lf 1135020364117164062) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 1130531062167699512) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 127550328897616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399027) (lf 693632414114856974) (lf 34638710399027) (lf 34638710399027)) (lf 62129454243913) (lf 3277117)) (node (node (lf 87650737709102135901454371) (lf 117661435084876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217785703672605851654) (lf 7010591492808599076886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523751535) (lf 3473779)) (node (node (lf 1400995) (lf 9298122896727891165262) (lf 1400995) (lf 1400995)) (node (lf 130855776895174) (lf 8560118009296671146032) (lf 130855776895174) (lf 130855776895174)) (lf 1135041811574325428) (lf 16912449543))) (node (node (node (lf 1812045835) (lf 98967589650476) (lf 1812045835) (lf 1812045835)) (node (lf 103916265447589) (lf 1044959921408114758) (lf 103916265447589) (lf 103916265447589)) (lf 69825364451407) (lf 3227925)) (node (node (lf 84023517438318590189256710) (lf 9298194940028278063156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064504365) (lf 846754800640425998) (lf 33539064504365) (lf 33539064504365)) (lf 1080992019110232232) (lf 3359055)) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 82469546754070) (lf 5436416069) (lf 5436416069)) (lf 62129856913489) (lf 3359103)) (node (node (lf 103915728511141) (lf 9371972927815693402198) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1044931877553274928) (lf 6107619411) (lf 6107619411)) (lf 16577781943) (lf 1144027564110495822)))) (node (node (node (node (lf 1138821) (lf 1080962874132037662) (lf 1138821) (lf 1138821)) (node (lf 12819193999) (lf 124804099981326) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726246480931749908) (lf 101161378742328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1139548161054703804)) (node (node (lf 9961376916589078724614) (lf 7822338316140471222316) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104730989123407855638) (lf 792710506405560332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 107598678076773038304280612) (lf 3227943)) (node (node (lf 12550627467) (lf 1144014369366933558) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 6936768486617095995412) (lf 17114325175) (lf 17114325175)) (lf 1958091) (lf 3490139)) (node (node (lf 3288670247) (lf 126459138850916) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 84668704227354) (lf 13893197963) (lf 13893197963)) (lf 2056437) (lf 963869285229969460))) (node (node (node (lf 565253) (lf 15435874334) (lf 565253) (lf 565253)) (node (lf 16174686381) (lf 1022424878693253158) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 891820484667686980) (lf 14430036119) (lf 14430036119)) (lf 8523849841)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 76972122832908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 108203214782563847118798918) (lf 3522871)) (node (node (lf 52228882915343) (lf 8412643141396086767674) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289283) (lf 1044916484390486036) (lf 117111747289283) (lf 117111747289283)) (lf 16175177957) (lf 3457383)) (node (node (lf 12416589993) (lf 9298086866831360507980) (lf 12416589993) (lf 12416589993)) (node (lf 129756131049612) (lf 1044925280483409956) (lf 129756131049612) (lf 129756131049612)) (lf 8389566565) (lf 14630821978))) (node (node (node (lf 335897) (lf 1135024762163740702) (lf 335897) (lf 335897)) (node (lf 12550824083) (lf 1044959920737026108) (lf 12550824083) (lf 12550824083)) (lf 137453652033738) (lf 3195149)) (node (node (lf 10182836929063844724740) (lf 8486430114392524308532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 7305658328797149446158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66527500738601) (lf 3359043)) (node (node (lf 29140078338083) (lf 131955086458956) (lf 29140078338083) (lf 29140078338083)) (node (lf 118211393151171) (lf 828744801116946454) (lf 118211393151171) (lf 118211393151171)) (lf 8523735119) (lf 3408249)) (node (node (lf 12550758539) (lf 1144027563506466894) (lf 12550758539) (lf 12550758539)) (node (lf 130855776862350) (lf 846773492338098224) (lf 130855776862350) (lf 130855776862350)) (lf 8121147479) (lf 17046683655))) (node (node (node (lf 10403029131) (lf 9371765739143089799212) (lf 10403029131) (lf 10403029131)) (node (lf 6936804533563976614036) (lf 6789068428839538032652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 52232641437727) (lf 3162391)) (node (node (lf 100065692762246) (lf 837769594302578742) (lf 100065692762246) (lf 100065692762246)) (node (lf 1423205656064065580) (lf 882783598598979598) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 892971) (lf 3178833)) (node (node (lf 8412490009117514285188) (lf 131955623329876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646791) (lf 6936768489915630878746) (lf 1646791) (lf 1646791)) (lf 62129454063665) (lf 3473791)) (node (node (lf 130304812884133) (lf 9372081014206750490710) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 846777890384609336) (lf 14430150867) (lf 14430150867)) (lf 8121032761) (lf 1026938371710943318)))) (node (node (node (node (lf 1335431) (lf 100063611633694) (lf 1335431) (lf 1335431)) (node (lf 1071953479747289230) (lf 124804502519828) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14295802005) (lf 882808887366418492) (lf 14295802005) (lf 14295802005)) (lf 2089087)) (node (node (lf 13892706443) (lf 9371864818334892130348) (lf 13892706443) (lf 13892706443)) (node (lf 105015777091751) (lf 828739303424589836) (lf 105015777091751) (lf 105015777091751)) (lf 134705812644037) (lf 3375405)) (node (node (lf 1269909) (lf 116560715481146) (lf 1269909) (lf 1269909)) (node (lf 97322144410151951708749891) (lf 8560081965106489327636) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1663147) (lf 3277149)) (node (node (lf 3825541157) (lf 139653278580836) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1044919782925385754) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 963870384875814966))) (node (node (node (lf 1613957) (lf 17046683678) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 846773495223779376) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 107758448508996) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227907)) (node (node (lf 10403094675) (lf 112162266251316) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 6493920524759159963662) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 9076870068535266394310) (lf 3309881)) (node (node (lf 52231030431767) (lf 8855401027962940342330) (lf 52231030431767) (lf 52231030431767)) (node (lf 7822338331541218279556) (lf 693636812161368086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16980484325) (lf 3391851)) (node (node (lf 1400875) (lf 9371927886321861476428) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 6936768496512700645414) (lf 52232238784583) (lf 52232238784583)) (lf 7852564533) (lf 15436144742))) (node (node (node (lf 1384583) (lf 1035953265466703902) (lf 1384583) (lf 1384583)) (node (lf 31339638464533) (lf 138001460740158) (lf 31339638464533) (lf 31339638464533)) (lf 51133398294605) (lf 3162383)) (node (node (lf 10182981059645284720644) (lf 954862085102796852) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105016045559963) (lf 6936804512115580141582) (lf 105016045559963) (lf 105016045559963)) (lf 128108608659625) (lf 3211591)) (node (node (lf 88253503491431971867082756) (lf 116562057658446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 846759199492243478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974511) (lf 3187075)) (node (node (lf 33538393350181) (lf 1026937271326900308) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396576851988690042896) (lf 882802289357127728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523800631) (lf 1144026464464650316))) (node (node (node (lf 13624369291) (lf 9371783753541599313964) (lf 13624369291) (lf 13624369291)) (node (lf 9002857884217955877012) (lf 6789077436038792790028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 827491) (lf 3293463)) (node (node (lf 1677910037) (lf 117659958689846) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 78071634558990) (lf 12685058221) (lf 12685058221)) (lf 909355) (lf 3342673)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (node (lf 1908937) (lf 6936804518712649908250) (lf 1908937) (lf 1908937)) (lf 1085498367919587504) (lf 1105950)) (node (node (lf 8707709976289488486540) (lf 1035953266674679908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 855785090444673080) (lf 14698602707) (lf 14698602707)) (lf 1007707) (lf 1144031962022789206))))) (node (node (node (node (node (lf 155659) (lf 1144052852273938439) (lf 155659) (lf 155659)) (node (lf 11879669903) (lf 1144040757646000230) (lf 11879669903) (lf 11879669903)) (node (lf 8043744303020015894674) (lf 882806688343162936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056379)) (node (node (lf 9887797121270128132100) (lf 119858310889516) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65425170178103) (lf 693631314737446924) (lf 65425170178103) (lf 65425170178103)) (lf 1892579) (lf 3522847)) (node (node (lf 50031738740763) (lf 12214796342) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 693635711844433940) (lf 34638576148511) (lf 34638576148511)) (lf 1958125) (lf 3424599)) (node (node (lf 127005875314855) (lf 139652339056726) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107521035) (lf 7010609509406131847194) (lf 6107521035) (lf 6107521035)) (lf 958515) (lf 139647037456414))) (node (node (node (lf 1335443) (lf 102262634922014) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 1022407285701640218) (lf 62125695672361) (lf 62125695672361)) (node (lf 65427317907527) (lf 1044938474622943292) (lf 65427317907527) (lf 65427317907527)) (lf 115457101795695841518534718)) (node (node (lf 3288473613) (lf 9298122878036193493036) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8560136003903971360780) (lf 135802102669463) (lf 135802102669463)) (lf 9003056068993060733092) (lf 3309873)) (node (node (lf 1548437) (lf 131953878499386) (lf 1548437) (lf 1548437)) (node (lf 8338874188302428700867) (lf 8560136008302017871892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584194605) (lf 3375461)) (node (node (lf 11342766245) (lf 16107110512) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 8560118002699601379364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1728691) (lf 13691314252))) (node (node (node (lf 1171591) (lf 1144026463994478622) (lf 1171591) (lf 1171591)) (node (lf 12550840499) (lf 1022424879901212728) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1044943972181180486) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (node (lf 12416630952) (lf 675618015605342222) (lf 12416630952) (lf 12416630952)) (lf 62129454243941) (lf 3506491)) (node (node (lf 2885984291) (lf 9372026955618059157562) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 792716003963699222) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 3359091)) (node (node (lf 11611234467) (lf 9372081008709192351820) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465414) (lf 1044926379995037734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443547861) (lf 1106040))) (node (node (node (lf 109962438164612) (lf 131949449314334) (lf 109962438164612) (lf 109962438164612)) (node (lf 93091568025196665124454420) (lf 1044959921273897028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 52232909938767) (lf 3408145)) (node (node (lf 1237015) (lf 8855464075059188760628) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 828740403070435342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1080992019110461640) (lf 3375437)) (node (node (lf 99517413499043) (lf 13825409102) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 882787996511272982) (lf 4899528773) (lf 4899528773)) (lf 2089199) (lf 3441021)) (node (node (lf 90673421238059478307651596) (lf 9371927891819419615318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 96763197915184) (lf 5839167571) (lf 5839167571)) (lf 17114783959) (lf 981897977524863054)))) (node (node (node (node (lf 548883) (lf 1080958476085461022) (lf 548883) (lf 548883)) (node (lf 16040583345) (lf 1022424876948422668) (lf 16040583345) (lf 16040583345)) (node (lf 51132995510293) (lf 101161244426296) (lf 51132995510293) (lf 51132995510293)) (lf 8389369917)) (node (node (lf 13758734477) (lf 138550008840236) (lf 13758734477) (lf 13758734477)) (node (lf 34638307581975) (lf 6936768482219049484300) (lf 34638307581975) (lf 34638307581975)) (lf 59930430971941) (lf 3227941)) (node (node (lf 10404369013426299748362) (lf 9298077847537477845046) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819325111) (lf 738671708118220820) (lf 12819325111) (lf 12819325111)) (lf 1941675) (lf 3391835)) (node (node (lf 8486322021408760414342) (lf 14630715482) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 855768597904474138) (lf 13758980235) (lf 13758980235)) (lf 679987) (lf 963864887317676076))) (node (node (node (lf 106501) (lf 14362001438) (lf 106501) (lf 106501)) (node (lf 1369155862660448272) (lf 1022424878559035428) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12618104422856248573974) (lf 104459913625662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140204511707326)) (node (node (lf 1204243) (lf 9372026947921477763116) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 882782499087351820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 65427989127239) (lf 3473717)) (node (node (lf 34636696870935) (lf 918836586618650682) (lf 34636696870935) (lf 34636696870935)) (node (lf 55531042086981) (lf 81370169344020) (lf 55531042086981) (lf 55531042086981)) (lf 8389501005) (lf 3506533)) (node (node (lf 11879653541) (lf 17046683768) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 882795693226885156) (lf 130305886822541) (lf 130305886822541)) (lf 8121131109) (lf 14228185172))) (node (node (node (lf 204817) (lf 963886874261880862) (lf 204817) (lf 204817)) (node (lf 12282388643) (lf 1022424880169648188) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 127550328914000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260681)) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 8559982882616152113166) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642341) (lf 3309885)) (node (node (lf 11208532131) (lf 119860458373196) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 7305739397988488773654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211023) (lf 3506547)) (node (node (lf 1532075) (lf 9298140911126400680014) (lf 1532075) (lf 1532075)) (node (lf 113813011087502) (lf 7010609521500759752752) (lf 113813011087502) (lf 113813011087502)) (lf 2023543) (lf 16912539772))) (node (node (node (lf 2885787659) (lf 7600869300864496861228) (lf 2885787659) (lf 2885787659)) (node (lf 134702859493557) (lf 15234482256) (lf 134702859493557) (lf 134702859493557)) (lf 52232909873183) (lf 3277077)) (node (node (lf 84023517546404981246148614) (lf 9372026952319524274228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 8560136005003482988558) (lf 68723570860085) (lf 68723570860085)) (lf 1080992018976014504) (lf 3440975)) (node (node (lf 125906229469349) (lf 119860995244116) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 1044917583902015510) (lf 7047028805) (lf 7047028805)) (lf 7584210993) (lf 3383707)) (node (node (lf 97318390243469) (lf 1080981566367072342) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 1044931877553291312) (lf 5839151171) (lf 5839151171)) (lf 16577650871) (lf 963886877416013908)))) (node (node (node (node (lf 1204357) (lf 1135006070465789982) (lf 1204357) (lf 1204357)) (node (lf 12819161231) (lf 1022401787740766228) (lf 12819161231) (lf 12819161231)) (node (lf 12544308438262509764628) (lf 1044936275599786040) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 139105000128700)) (node (node (lf 81605370651179753903570950) (lf 7896125292435443646508) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93696104703966975552176150) (lf 8560081960708442816524) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 107598678076771388835266596) (lf 3260711)) (node (node (lf 14698111115) (lf 9372080996614564446262) (lf 14698111115) (lf 14698111115)) (node (lf 139650796044470) (lf 792714903646765076) (lf 139650796044470) (lf 139650796044470)) (lf 1958059) (lf 3539291)) (node (node (lf 3825541159) (lf 131956697071716) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 1044919782925271066) (lf 14698504387) (lf 14698504387)) (lf 2007267) (lf 1026919680013271092))) (node (node (node (lf 1155205) (lf 16107044894) (lf 1155205) (lf 1155205)) (node (lf 16174686377) (lf 124805710479398) (lf 16174686377) (lf 16174686377)) (node (lf 16577650839) (lf 8560181070686570725444) (lf 16577650839) (lf 16577650839)) (lf 8523817073)) (node (node (lf 5570224147) (lf 102266661453876) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 1044912086343876620) (lf 1515577) (lf 1515577)) (lf 108203214782563847118798886) (lf 3178809)) (node (node (lf 52231030431771) (lf 8855364999165921312826) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377182403) (lf 6789095455934860443670) (lf 125908377182403) (lf 125908377182403)) (lf 16980517101) (lf 3506535)) (node (node (lf 15637815465) (lf 9371900864724097204300) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 90166262464548) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566549) (lf 14630838362))) (node (node (node (lf 598041) (lf 1026940568519524382) (lf 598041) (lf 598041)) (node (lf 1482805) (lf 1022424880303865918) (lf 1482805) (lf 1482805)) (lf 137453652033690) (lf 3244301)) (node (node (lf 10182981044251920580612) (lf 927840487338524724) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 6936768483318561112078) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 66528037642313) (lf 3227973)) (node (node (lf 55528894275619) (lf 13691191372) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 8560117995003019984918) (lf 127007486173379) (lf 127007486173379)) (lf 16175194343) (lf 3424633)) (node (node (lf 1417261) (lf 9372081009808703979598) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 846773493143404592) (lf 62127843434573) (lf 62127843434573)) (lf 8121147447) (lf 17046757502))) (node (node (node (lf 10403045515) (lf 102266124582956) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424759972) (lf 666609716033650700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825364418591) (lf 3211543)) (node (node (lf 117657878806662) (lf 112162400469046) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685107381) (lf 891790797719519246) (lf 12685107381) (lf 12685107381)) (lf 909411) (lf 3211601)) (node (node (lf 8412526037914533249156) (lf 14228062292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 792718202181648410) (lf 15638012103) (lf 15638012103)) (lf 7583965233) (lf 3506559)) (node (node (lf 6936768500368374268044) (lf 1080983765390327898) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 846777891189915704) (lf 14698586323) (lf 14698586323)) (lf 13872496543863466164280) (lf 1026938371845161046)))) (node (node (node (node (lf 1597575) (lf 12482723870) (lf 1597575) (lf 1597575)) (node (lf 1071961176731369614) (lf 1044959918052671508) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 16443416725) (lf 8560172059089269456956) (lf 16443416725) (lf 16443416725)) (lf 8523800639)) (node (node (lf 113259295359110) (lf 8412643133699505373228) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015777091735) (lf 828739303558807564) (lf 105015777091735) (lf 105015777091735)) (lf 128108474179749) (lf 3440941)) (node (node (lf 1269901) (lf 117660227125306) (lf 1269901) (lf 1269901)) (node (lf 13356277955) (lf 6936804515414115024916) (lf 13356277955) (lf 13356277955)) (lf 9224444023323630321834) (lf 3342685)) (node (node (lf 7046766629) (lf 131956831289446) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 6789194542823244169252) (lf 51132727140421) (lf 51132727140421)) (lf 2023635) (lf 12483354682))) (node (node (node (lf 122887) (lf 954875276826345502) (lf 122887) (lf 122887)) (node (lf 3691421747) (lf 1130506872374657072) (lf 3691421747) (lf 3691421747)) (node (lf 1761493) (lf 1044942872669552708) (lf 1761493) (lf 1761493)) (lf 3260675)) (node (node (lf 12013707411) (lf 113261777895476) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 6789068429939049660430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9076870068535266394278) (lf 3359035)) (node (node (lf 52231030431759) (lf 963872582892437562) (lf 52231030431759) (lf 52231030431759)) (node (lf 8412634141899923931268) (lf 693636812295585814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676941) (lf 3441003)) (node (node (lf 3959791659) (lf 1035940072535146572) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 792724799251415078) (lf 44535523106831) (lf 44535523106831)) (lf 7852433461) (lf 16107217008))) (node (node (node (lf 1646727) (lf 1080989262411497502) (lf 1646727) (lf 1646727)) (node (lf 64325255864341) (lf 1022425980218163268) (lf 64325255864341) (lf 64325255864341)) (lf 68725718605909) (lf 3211535)) (node (node (lf 12147925139) (lf 9371900851529957670964) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648923) (lf 7010591488410552565774) (lf 103916399648923) (lf 103916399648923)) (lf 132506789404873) (lf 3227975)) (node (node (lf 88255274414891845003001860) (lf 117661569302606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 846759199626461206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718439) (lf 3219847)) (node (node (lf 26941055082509) (lf 9372026969911710318676) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 882802290162434096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986798679) (lf 1144026463994478599))) (node (node (node (lf 7453250302387237781643) (lf 112161729380396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 6936651388628737638412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 843875) (lf 3326231)) (node (node (lf 3825410071) (lf 119858981978166) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 1044913185855602702) (lf 16980091061) (lf 16980091061)) (lf 811083) (lf 3375445)) (node (node (lf 10846928731713944436742) (lf 125358687682646) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 828746999200677914) (lf 1663051) (lf 1663051)) (lf 132507124990128) (lf 113258757996574)) (node (node (lf 8707709974640019669132) (lf 9298194966416557129828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 855785090578890808) (lf 14430134467) (lf 14430134467)) (lf 1007675) (lf 1144031962157006934))))) (node (node (node (node (node (lf 286731) (lf 11543085086) (lf 286731) (lf 286731)) (node (lf 12819243175) (lf 9372081023002843512934) (lf 12819243175) (lf 12819243175)) (node (lf 1744981) (lf 891813886658396216) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 9887797121270329483268) (lf 126455380754476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772698647) (lf 738667310071709708) (lf 31339772698647) (lf 31339772698647)) (lf 1859779) (lf 3359011)) (node (node (lf 50031738707987) (lf 138550679928886) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 693635712783958036) (lf 69823216705591) (lf 69823216705591)) (lf 1941731) (lf 3473751)) (node (node (lf 12282290339) (lf 125358956118106) (lf 12282290339) (lf 12282290339)) (node (lf 13893214411) (lf 846761397710192666) (lf 13893214411) (lf 13893214411)) (lf 974931) (lf 11543814188))) (node (node (node (lf 1597587) (lf 13690830878) (lf 1597587) (lf 1597587)) (node (lf 62125695672337) (lf 1022420479841370138) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 1044938474623041596) (lf 52232641372183) (lf 52232641372183)) (lf 140204511772910)) (node (node (lf 5435957261) (lf 9371909854331165917228) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 855760901323079692) (lf 105015642742935) (lf 105015642742935)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 1548429) (lf 12483231802) (lf 1548429) (lf 1548429)) (node (lf 1613893) (lf 855765299369590804) (lf 1613893) (lf 1613893)) (lf 8389501029) (lf 3391845)) (node (node (lf 11879653543) (lf 138554572243056) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 846766895268331556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056518695862450) (lf 13825515598))) (node (node (node (lf 1237127) (lf 954876376337989662) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 124806918438968) (lf 12148170915) (lf 12148170915)) (node (lf 52233044189211) (lf 1044943972181196870) (lf 52233044189211) (lf 52233044189211)) (lf 3178761)) (node (node (lf 12013756563) (lf 131953475846196) (lf 12013756563) (lf 12013756563)) (node (lf 12416614568) (lf 8559964868217642598414) (lf 12416614568) (lf 12416614568)) (lf 66527500755045) (lf 3522875)) (node (node (lf 3422855203) (lf 113263388508236) (lf 3422855203) (lf 3422855203)) (node (lf 56630687948871) (lf 8560081966206000955414) (lf 56630687948871) (lf 56630687948871)) (lf 1957999) (lf 3391859)) (node (node (lf 12550774955) (lf 7896161339924160348238) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465358) (lf 6936804530807277813808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443547829) (lf 16912449541))) (node (node (node (lf 1138699) (lf 1144046255204073502) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 124807857963078) (lf 101716973740197) (lf 101716973740197)) (lf 69825364451415) (lf 3178773)) (node (node (lf 47832447049751) (lf 1026919679140855860) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227823600260169882) (lf 8560117990604973473806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1080992019110461608) (lf 3457357)) (node (node (lf 125905692565667) (lf 138552290541646) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 891795194960723990) (lf 5436416071) (lf 5436416071)) (lf 1958095) (lf 3473789)) (node (node (lf 90673421238057828838834188) (lf 8855464093750886432854) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 96763332132912) (lf 6107603027) (lf 6107603027)) (lf 17114783927) (lf 1035941173053407310)))) (node (node (node (node (lf 548899) (lf 12080021534) (lf 548899) (lf 548899)) (node (lf 16040468623) (lf 124803965648908) (lf 16040468623) (lf 16040468623)) (node (lf 12544308438262509879364) (lf 101161378644024) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 114852565098911132447113276)) (node (node (lf 918828891447050372) (lf 139649520484396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65425170161703) (lf 7231916387398939181068) (lf 65425170161703) (lf 65425170161703)) (lf 57731139018789) (lf 3260709)) (node (node (lf 12550627475) (lf 8855419040162426601526) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 8560027921910960783380) (lf 140200551866551) (lf 140200551866551)) (lf 1958115) (lf 3440987)) (node (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 8560145018799807512602) (lf 13893198019) (lf 13893198019)) (lf 111830139851395718072385586) (lf 12080685108))) (node (node (node (lf 172037) (lf 14630469662) (lf 172037) (lf 172037)) (node (lf 11216124826914660876304) (lf 1022425978070679588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038389123694614) (lf 891820483728162884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1148555360443678910)) (node (node (lf 1543675923) (lf 1144008871808794668) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 8560172032700990390284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 65427989127207) (lf 3408183)) (node (node (lf 52228882915351) (lf 9298077849736501100602) (lf 52228882915351) (lf 52228882915351)) (node (lf 97926090784102505085681668) (lf 1044916484390387732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389500973) (lf 3408231)) (node (node (lf 12416524453) (lf 139654889193596) (lf 12416524453) (lf 12416524453)) (node (lf 129756131049668) (lf 90166128148516) (lf 129756131049668) (lf 129756131049668)) (lf 8121131093) (lf 14362386518))) (node (node (node (lf 335889) (lf 1080981565829988382) (lf 335889) (lf 335889)) (node (lf 12282388627) (lf 1022425979681292348) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 127550328914012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449)) (node (node (lf 46732801122323) (lf 9371864822732938641460) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 6789140487533087719438) (lf 32439015923739) (lf 32439015923739)) (lf 62129454227529) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 125358016593996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 828744800177422358) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523735143) (lf 3539315)) (node (node (lf 1400971) (lf 9298185947122674466894) (lf 1400971) (lf 1400971)) (node (lf 1071970524325265550) (lf 7231970450385677025328) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523817079) (lf 17046683653))) (node (node (node (lf 1812062219) (lf 7896017206044386557996) (lf 1812062219) (lf 1812062219)) (node (lf 101716973625493) (lf 127558583386192) (lf 101716973625493) (lf 101716973625493)) (lf 69825364451359) (lf 3293461)) (node (node (lf 84023517546408279781031942) (lf 9372080995515052818484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 68723570860077) (lf 7305793436785970806798) (lf 68723570860077) (lf 68723570860077)) (lf 893027) (lf 3457359)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094345) (lf 82469681070102) (lf 7047094345) (lf 7047094345)) (lf 7584161873) (lf 3408255)) (node (node (lf 103915728511117) (lf 1135024762164019286) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 7010609525898806263864) (lf 6107586627) (lf 6107586627)) (lf 8121147497) (lf 1144030862511161428)))) (node (node (node (node (lf 1138823) (lf 12214255646) (lf 1138823) (lf 1138823)) (node (lf 855780697633505422) (lf 1022424877485293588) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14295916741) (lf 1044936275599802424) (lf 14295916741) (lf 14295916741)) (lf 139105000063164)) (node (node (lf 9961593089371192508422) (lf 8043699245025388494892) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730988573316399126) (lf 7231952416195958210572) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 134706081112293) (lf 3309863)) (node (node (lf 14698373275) (lf 112162668904506) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 792714904452071444) (lf 1597507) (lf 1597507)) (lf 1859787) (lf 3178845)) (node (node (lf 7046766631) (lf 15301804132) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 84668704325658) (lf 14698504331) (lf 14698504331)) (lf 2007251) (lf 12214902838))) (node (node (node (lf 1220741) (lf 983070) (lf 1220741) (lf 1220741)) (node (lf 132503030833321) (lf 846773493613166640) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 107758448410692) (lf 118211661586583) (lf 118211661586583)) (lf 8389599345)) (node (node (lf 5570256915) (lf 7600896326860307644468) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136309) (lf 76972122931212) (lf 66524279136309) (lf 66524279136309)) (lf 135805324288199) (lf 3211577)) (node (node (lf 34636696838159) (lf 927843785873408058) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747322053) (lf 6936669408524805292054) (lf 117111747322053) (lf 117111747322053)) (lf 16175177933) (lf 3309929)) (node (node (lf 15637881001) (lf 9298122895628379537484) (lf 15637881001) (lf 15637881001)) (node (lf 129756131000460) (lf 1044925280483524644) (lf 129756131000460) (lf 129756131000460)) (lf 8389566517) (lf 15301910628))) (node (node (node (lf 598057) (lf 1035947767908483102) (lf 598057) (lf 598057)) (node (lf 33538930286629) (lf 104460249186366) (lf 33538930286629) (lf 33538930286629)) (lf 137453651968154) (lf 3260685)) (node (node (lf 83418980840614172431630340) (lf 9298086853637220974644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178115550791936065562) (lf 792711605111881742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 108807751456828358694338600) (lf 3342661)) (node (node (lf 29140078370853) (lf 138552156323916) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 7010609507207108591638) (lf 127008023109831) (lf 127008023109831)) (lf 17114734831) (lf 3449251)) (node (node (lf 24741897609229) (lf 9298122900026426048596) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 846773493277622320) (lf 62127843418185) (lf 62127843418185)) (lf 8523800679) (lf 963882479369502796))) (node (node (node (lf 11476787339) (lf 7896044227642150830124) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 666609716973174796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825364353055) (lf 3227927)) (node (node (lf 117659959222406) (lf 113261912113206) (lf 117659959222406) (lf 117659959222406)) (node (lf 12685107373) (lf 78071500242958) (lf 12685107373) (lf 12685107373)) (lf 1007727) (lf 3244369)) (node (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 792718202986954778) (lf 1646789) (lf 1646789)) (lf 132507124990184) (lf 3539327)) (node (node (lf 8707709976289488486564) (lf 9372026973210245202010) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 846777891324133432) (lf 14295916739) (lf 14295916739)) (lf 1024123) (lf 1080981567239487574)))) (node (node (node (node (lf 1204363) (lf 963872580610506782) (lf 1204363) (lf 1204363)) (node (lf 1071961176731336846) (lf 1130531059751780372) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098995421161226388) (lf 891816085681651772) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523735103)) (node (node (lf 1140973581) (lf 8486430109994477797420) (lf 1140973581) (lf 1140973581)) (node (lf 135802505339063) (lf 8560117989505461846028) (lf 135802505339063) (lf 135802505339063)) (lf 9003074085041039229124) (lf 3457325)) (node (node (lf 1548443) (lf 119859250413626) (lf 1548443) (lf 1548443)) (node (lf 13624713411) (lf 828743700665794580) (lf 13624713411) (lf 13624713411)) (lf 1941613) (lf 3277151)) (node (node (lf 3825606697) (lf 15436021862) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 6936768495413189017636) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 963872583764852794))) (node (node (node (lf 188423) (lf 981896874993221662) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 1022424879364341808) (lf 3959857203) (lf 3959857203)) (node (lf 1761481) (lf 108857825820742) (lf 1761481) (lf 1761481)) (lf 3293443)) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (node (lf 101717040857256) (lf 666610815545278478) (lf 101717040857256) (lf 101717040857256)) (lf 8781695141208057757862) (lf 3391803)) (node (node (lf 10551960982613777399830) (lf 9298122885732774887482) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 8560027923010472411158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676909) (lf 3457387)) (node (node (lf 3959775267) (lf 9298194953222417596492) (lf 3959775267) (lf 3959775267)) (node (lf 61029271347279) (lf 8560081975002093977638) (lf 61029271347279) (lf 61029271347279)) (lf 16980549861) (lf 16107044871))) (node (node (node (lf 1384581) (lf 125352379449374) (lf 1384581) (lf 1384581)) (node (lf 33538661720085) (lf 124807723745348) (lf 33538661720085) (lf 33538661720085)) (lf 68725718605901) (lf 3244303)) (node (node (lf 14295408787) (lf 8855401024664405458996) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029098) (lf 7305739393590442262542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 132506789404841) (lf 3260743)) (node (node (lf 95119098552483) (lf 119860592590926) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489772093574) (lf 8560136009401529499670) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911055) (lf 3375485)) (node (node (lf 33538393350157) (lf 8412697199984778100822) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716465226540187664) (lf 8560172052492199690288) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7986798647) (lf 954876379626373198))) (node (node (node (lf 1155085) (lf 113261241024556) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 675616915288408076) (lf 1499191) (lf 1499191)) (lf 811075) (lf 3162395)) (node (node (lf 3825410069) (lf 125356540198966) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 675621313334919188) (lf 16980091053) (lf 16980091053)) (lf 811051) (lf 3424597)) (node (node (lf 10847144904496058220550) (lf 131955757547606) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 828747000005984282) (lf 5302231115) (lf 5302231115)) (lf 132507124957360) (lf 117656804573214)) (node (node (lf 8707709976289488437388) (lf 1144039658134372452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 8560145035292481929272) (lf 14430134419) (lf 14430134419)) (lf 2072827) (lf 1144034161180262490))))))
set_option maxRecDepth 524288 in
private def p21016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183e2fb860e8c4b17e4312444d8bf61132228c5fb08a111262fd8448889717ec225444f8bf6113a249c47b0925125623d84949a5f01146974d29890e34a2314c6010c51344e2428d129a7b14dc68d4cc38a8a330a68ec5371a3933de0e18cf69973180465c4ccd8c02333266ac56519a932b63008cac997b17fc65e471389061c4a64bc037192d324e0258c92996f011c65b4c638bfe318a648c6031921323e3028c8e991b0694646418d809206321aec04b06b90d86025836086b7012c1ad435980960d621afc04b06bd18ae300862a8c5b1804316462f8c0218ba0b9c03902e5115e301845688ab180c22a42e78c0a0b9a229c60308a51166301845899db180c67646158bfe18520a7c489029d0c9624383248983121426040f5808e03d207cc04701f103de02380f6813b011404e408f806a023a071c03701c503ce02380f28943120c25044a58906129225fc485097d12f624284bc8977121425d4171807205c20bcc03902f105d601c817482ef00e40bb433d80760cf219dc03b06750d0601d8340867f00ec19f434380760d0a16fc60505bd0b8630282e085c7181417142e58c0a0b92251c4830945129e24184a68c2f17fc30b46138bfe184a308c5ff0c2134ae2fb8d2a9a2f14e468b4c8b8076322a313c6010c4d18e631c801080f301e428e4d3b80b2034c3348648978b15c45e24d398ade2d0a5e2c575178934de1fe83ff005534d628c851700fa3292699cbbb178e0a1c5a04d318a9e12d2697c0790139272e23a89ca9a5b14ac0ac81e29a5717ec2fc89f893fb11ec23e89fc9a530dcc1bb83249a4f15641c383d09a4b26841a389829a47011c02482b29a4316cc293847b0bee1c94353875f092a0994206860e9a3f1ab434fc7430d3d347601a803b076d315e1c18c569a3715642be46ef8e861bba68cc2610e571cac3a186ac9a2f00d401c8233038607e268ac7290eae1a72637cc6f0b1d18a62ab86289a27155425e4d118ab215da687c7430e55343618588f0812f00f404b464b8ea2192c02c4d0b8e521d5c3b246738eb619ca3a3c7630e8e163a43acd0910ea0bb44354d0985de0bc445a46698eba19a2683c0450092086a682c0af01d51ac63ab86b09a0716ec3a4c7570e92163a354c7630d51196e3ad865a99f7340c67d89e29a07119c23889cc8e0f177421487070965340637a86538eba194a67fc327081d104637e841099fb1afc357468d8ea21a3267dc46b139533e60de82ef05a933de119855b043918662ff861899eb0acc06080f499e7094c128838c8e7318042b2873899e31b1c368871499df18042f1855d0c5133962f08ce4837f06f40df815a8dcb17fc3724ccf999e18a2382c7570e0933b61fa84528de31c8c3784ceb8da21b1a399c7430e6532762fe8307193933a62fe8241060a0b42673cc6b0ebd1bae3b686ea99cb039c14b4ce3868e12ca199c3330055338617c86050c2d337e0d982c699bb0e1c1d74cdb86f20192653c4c30aed328e30281d305ca314c1288253194d31463028ca28cff1d6c33f464d8c9a01620e9c6050a3607440e98c5099b306c427546bb8e421aea66bc3eb0855335630283110c59334e25c84e899a314dc2bb4ccf8b3e0b7a39fc73f0a0533362ab8626999714e41c88cb2999318542cb84528ec3181408b845708aa146c2d282e68c8319043b04cc7839a1472662c605039a0c442b2862f0b3e0b9a660c5451981330e0e382f7198302340fd470b8eda1c2a65fc35709cd32f62e0861499770be43028c629973155c3164c898ab2322265bc0c101f132d61fb83f9005532ce2ac851c99630e4c1c7802a995f12142af83570bd21302656c5e50c4d1ce618886288e2706ac0d284a08c8b191439c85028c87190c3894cab811a07f2654c7630e19329e1cb839500550e361c68389005531a6634870c994b121c244802a8dcf1d0c3734ca399460b7c2cc861499471814286861699430f9c22d84488e631d5c39847078e661d0c3834c9f8a061c443a1873e993b090416846e58b8218421d3c449074e1c2c3b686e497db15d42b78bec99370fec21d4c998e161db43af4c978172038a64ac5610d7919363a0864c99270c741ad42bf807206940a6817484fb0a7415f427384e6166413e4c9187f61152647c24505bd139e2f584e6991b05340b94c8b8906121c19e4c898c0a071c28e4c878abe32161c3851c98f7070c63d4c83809206a40324c818aca0c5263fc19f057131f61c5851c98f7158410d4c7980960dd40324c77890a18042f185a698eb046c08f827a8db3048c093827a8d171d7434546bd834a01240a6818c8b0b1d6c36c45838bee160c22682d30e161614322875f0c1d160e2fb86bd0d8a1914321875f0e26112c226858309e2183a639c5ff0a7616fc3094c718bf2176c185862489df13bc307875f0c8a1af43a282d109fe163a277c4ef09e6163c1688c6f8e921d5c3604c6d87ea31763018c5c98d71db435e4c698c821dba62cc47b0b7614ac62c449f8906127a633c5ed0b4d31960a8822303c5318e2a0861698c3041416c4c5f8c060fec62ec39108a5316e2418339094d1afe3b186be98b3056424a473b8a061dbc3b1873a98af17ec1f3845d089131562fd810505a91dae3b6876a8c33170430c4c5388b216941724c5188b21004201802a89cf12142b0818b09811396272806309cd) (ReplayFast.packedGroup 6 0xede369866287630edc28583b09c3309440e882e49c2f034c70ac2b91c271aec337467186ca0c6406a8671065d3846258817e9c1f14fc2504699896205fc1a786d30d31321619f833b0a7a321225bc02d014e18f2218c4b708620d726f6cded0c8d3836286851b07650f4e2e384a6879b0f341e94e0b80c60b12704c565041618b2703c38b19d93816282851307651b5e2a28daa8ce31b5c3384e038bce18aa700c5eb0ac2062c25e4dff8a16146c0fb4dfd882e10642d3465f81f602bc09c80d50cbe02526fdc1390ef937e639986648cbf19ac32f4df7815e035224ec49d09d937d60698005800a02026f9c68d0caa020238fc6610e3d37c639b8def8cea37b633480d48d0701a43414deb8ca619726f4c249005508a6034809680a3014402b81df04511a0e04a8de90cb919de059810b01d619dc341449b8936106419f4de98ca6020a6f3c071013937962d1859b0561378e0d681749bc31724070827704f6377e0d7817299b700ec66d4ddd90ea232c44682eb1251376e038808e91b716e42dd85ad11b5376644582ef124d375e03780949bab0a7407b474f86e21d3a6e9c14302b537460f681729b9f18141258c6682830ef40a04dcb8496372a6c1c1cd1b05365e2da8d9688570f942154d458b6a3512170c2e105c6167c28a862e9b3f14a46cf4dcd8cae19b26e5c30d039a0b9a6e4c38107511d0e18887429b8f062c1594dc58bc61ce26e1c0c101e9370607382929b7f179c187862e9b7b17242d34dbb8abe17a41ab84ba9b7305642dd84929b6f08f43a44db588f61d226d9c5c30c2517462e887489b63070c0fd4daf838608726d6c5c70b4d36ae0e1851c9b53240c6d3c5e7062618aa6d2c10505ad368e0ac82609b430f9c2254d9f865a12526cec16f04f5364e17a82451add360e17a8c8e9b0303846c046b384820c146c9413f9b0604fa2c7c6b30b1d366e27e84489b1b16dc2978d8c9b33154c6384d978a5a183a215c0e7085536562968d469b271c543218ceb0eea1cfc27d8c709b2305bc2504d8f8bb61c3c32187490eea13d46384d8d85e2183a674c1bd05de33a26c5c64f0ebd335e0738cd69b13146c0fd4d8781ce178466b4d8584820b4a6c1c6850e291d0e2b281cd0e8536062e482769aff091413b4d5b85ee356a0f9c1f30a3910a61f284289afb05bc29f84a69af70e2c6b34d79837a08fc16b4d778a8635d617f86129ae70f9420742db85b60c526b8c38b08b135be0e682e49adb0e2c2294d6b8bc615743134d6982020b9a6b3c545011a0eca6b2c5bd0e91328e08b8ca2866703841238333083d358e196840f074a1b9c3804d618e121a1a6afc55d0bc6130425d81ab09d908be196822e9abb06bc1624d5b838e0b926acc1b709d5355e17a82e48de30e0c1f5872f0e6a32a4378870908a20f24095842e9aab1c143874d53832e192a6a8c1cd05bd353e6a3844c8b1b0c242c685889a9b16742294d4b898e1d6e294875a845f116c11787209a931dbc65487209a8f32643074d458a5e183a6a1c075013935062298d3f8a161842698c3870795348e2b28cac9a0b15943164cf9892233d620787030e59338e29e85c50672127a667c53b0dc933262b18cac995715043084ca187d6117c1c0844898c3144c3134c53835a05e23b6c53b0b7e18423b1c3e707061122117c40f0dfe1c3a02cc0590d2e08ba3aec3fb08a51d6e19684908eaf149c3074755836a13aa3a8c5630c4d1bb6376870508510f3628983cc8e9f0c741ae472187021c821d3c5fb074d13be2fb84ee8e0f11f4383474d9a4633d23a5c5dd19c51d163018cc88e87180466747418c0a314a39fc5fd18c11cf623e8d308e6f00fc6824729836601920dfc031037d1c9e2fe8cf88e47151465547218bf6328216ac5fd05a9124623d849081a700bc06944b388fa12ca0aec03102b9056e018815a866300cc198432f80660cba042c02d010902060168080810700b40414087805a021a076c03f01d903ae01f80ea81df00fc07740e9807e03a206bc02f01ad024e01e8092812b00f404a4099807a02620bfc04102fd0606020818082fb01040be40db805e036a0c1c0410305036601780d881ab00bc06a434b80860d2a1a6c04306990d260218348869f010c1a744b588fa12d237cc7630e4d193e3b6864e86371db418d46498eda1922008c74100211a563a086948d1f1d0434746578e82195a351c7410d4519863a086608dbf1d0437c46dd8e821b7a31dc7510c751b563a886d48d271d4434946778ea219da335c7510cd51b463a886dc8d671b4435946858da21a12384c7230e111c0e39187028dd31c8c374471d8e861cfa0a5c75702951c363ab87548d571d5c35546ff8eae1bfa37dc7570e511b3e367871c8daf1b3c36b46e38d9e1bea369c6cf0dc51b3639087368d4b1c8436646978e421a92348c7210d2d1a063ae86808c731d6c31c46898eb61a422c7c74f0b1d1a1e3a6858e8ccb1d2c2c7464f8e8a163a281c73d0a050c6e369831a82971a240a546498d0e052a055c6650155016632780588c8f192402c463d8c8e0162008c63d002118fe31f80108c7718ec00846c7865a14a42dc83a900fe07f40a884948b1b1b1c36887770c4916262378309020a0b4c2c685f905aa14042c484fb0c4a1dbc3b1870d08a10b462fe82d085b317f416c42d38bfa0b4a16bc5fd05ad)) (q (ReplayFast.packedGroup 6 0x32c00c864b0dee0ee41ed811d0e2e2a32019c03306d6193200cc36306de0d9c5ec8bd1147228f41b58019179d005600a82708033126c21885a6802b2f4c00a802506c60dec1b9837717b22f445e7831901ba048c3c18bd5151a19541d086d500320cc20ffc0eb02eb19d43298782817f04bc5eb40198916123c0ba8b9e802b2f5c00a8bd103fe2d0401f8e6917b22f4c1b780bf1626013c21383bb04e20ddc5e783190692161436984b70cfa2a3439b812f10cd005600c801504cd07fe00c801503fe2f44133c37300c907fe5e980bf1626006400a80f1179e0ddc03240f181822dcc6ba867117a902fe589805501f603fc5a08bc701822dcc0ff8a8d00d603c45e7805717a20c6405f8bd281e3030c0138a39147a0ddc1338e1b1bfa0cfc22185c701e20b0a133c435001902fe1cf88650caa1b5405f832e83ff2c4c07d8b4101fe2f1c02680551cd22f6400c80251cea0dcc1bb8bd1179e2f4c0fa8d7503fe1614379856f07b907fe18c8e7706962eec2548e6683eb0eec5eb400d801a110a02bc00d1c91014e0fa850d03fd013e0278bc703463a12027cdfb003e006400a8025004e28e451e824f009e2e7c0c8819d17762f64151805309720dd41ad83ff1a6e169c6698d59092e346a029cbd1009e2e7c0c88bbb054606745ec824f04fe37bc5a0805700a6063c056801f003200540128027147228f41bd8267084234dc07685a70cf2126c36e8bcf06320d3425484e913ea060236fc379067d013e02782a30bda2eec0cb826717b10ffe1ba835c84cf0034745404f831e28e451e83ff009e099c16340bf881a2f52027cbd9032e2eec14d8bcd04fe37bc5a08053031e02b40128597017e0fe40648b1316e604b407486750cf219a436f804f1d1205c60b88e4b02e9013e02b804f004e0ddc19d839b17a615bc1f04e8984aa034a1ffce89147228f413383ff07f23a2e1bd84429d13063c1634def9bde3a165ec818f1cd30dec1384dfb831e0b126f7c18f032e068c5dd8bc705420b126d6c09d15a935d61ce8bd493eb090c6d6471f863a0dc419d447981460f0422380950e3e11e24f6c06900de2a34433c11d16e51e0e3c18bd490cb029c1cf80828f0b0e8404147838246046c5468b730e37029c1d0871980d6020a38bc3a117a91a0e35d867a8cff03ec6f78e688cbf027c1cf83c10d050c5e1b98358853f0a7c14c85a6854f0fd422a42a58f0a1e0c032410d8ac618b2006cbd317ae2f54220843d080e003458982a7062e197c0c781b703522f642bf8bbb0ade0dbc02082a5168202bc07d8ded014e2a3408e8b73088e0432152cbd701ee370c6ea82a516e62f3431581350c42219a32fcbd317ae0b1c13882c50b92090c07a827b168200e4032804500962b541e683c11bf50c5e5898bd3178e03fc32f8317002609c407a8b41015e035433686df0cae19fc5468035023a31e45b98bd1084e35d233fc3a1014e020c742806917a22b54025809d19b60ee45e7836b07b5197e5e98bd90afe15bc2f9886513da11a44fa4317978e2c4c07f81b103562e7c139825b01b6199c33988c3088e2dcc6e18b411a6602bc074846901d90a9e0068b1317a62f5c21e840707ea31b422984551a5e370c08e8ad516822a3404f80690782197a006c441087a101c08d841b16e600345e74181836e0b1a086cbd317b215fc2b7898a801b2f5c5ea844717a60dac1ce8e890e321c5c38d86930daa19fc36f832f062e0024006800f0632042c0868bd1026a04bc164835906ba2f345a083b91ad612a418a83db04fe0a9c027818117753a262318e87888e2f5a138c01500320192009c013002e0192133c27104ce169a742c36707760f6a2b9c6530ae5384e70980da9d070e8c0414e81863e0cf273fc1b709d139f62af84bc9c8706947214e7b8256024a73cc12b1bad37b60178dec9cef0c64258834a9ceb00d40324e738a663442102c205041e1472338c0b1081a19c2738c0b104b6034a24ec379093937c60c8814302b935d607d80af025e37c2397c5430b2a35d237cc6f90e5d39be03a8ca49cdb011c0248de49cd703ec734c0af01d1264e264899286db0db4532836b14dd374e12f8dd29ccf0a840c64e6580d602026fac4830912378a1b6c36f06da297a2b9c6691be901662b980589cc719e40754e61898a267a72ac4830912395272fcc6b0d4d39761bd84e89cb714042274e59890612240d8817499f314a41968cf89917120c243833f1c82322a72bc237036e15e2521ca6f0aea290a72ac1af02e9394e11985789ca316543084e4f8e2a33ac1694e4d822a04440154d918b8e3642669c37519a5392e29f849e9c9310cc723c3730885334e0d58cd288730c7419f4437886e10e42d34e4583520632721c14d02e139062e08caa83a309440e882de9c7f129c0d8849e9c7b15140fe4e218b5a388271dc38b08ad38e61f584509b7b039c5b74d9587e636f22c0cca108be36522bfc5810a0a15fa3a5c47d0e9538de11e85e10c9d37a62f2862a990f121464341c9838a07246f44c5b8b8a316a71ac24b05bd38ce26c85550aed38c62ab8cac8ccb1c743324e2f9a1e1c42716c3a90dd21cb2715c379068538a611e864e9c4f18042f382430b4d38960de82d09c4705bc29f81f69c4313342484e1f8492037413b4d918a7e364270ec12b0d05386e06280c30b4d198e1c385670dad) (q (ReplayFast.packedGroup 6 0x327a0fac38703ea0f4269bc3d309420de419d4027804e0462693c5c71b392a6e606839f153531f629b8c7c99fb17546db4c9f993e3232679c5310e39324e18f8398991f0f9c236838308a10eb6236872087570eac1d6851c991b0f9c64646c79a1e1b9c3634c8d8702113a114cdeb04512f5622d8bd49913193c3924c858a0a316e28983ae97e30c7c1a04b1d83660b1219fc407163a10345f88377067d2f5e2a08cdc97ab16e429084cd07ce0cb41c084911c5e113a5e8c1690055015e1868056979f0c7c19d43ff87fe08645e6c1ad04712eee2628a0696e717ac6e3440587ce113a191c32308090b762d282dd08b12d0604e822095ab38fc275849e951b17ec1f38746947b14e42be4a3b839a323a51cc0b901e928de120810507d631bc6c249f58396061c0a749ed8802393422a845708060e5c015440188020e542294893871602342a283b490cf0b1413a4785848a356a3c1c55907a11d2e29c81c703ed13b60db84ec861f36fc28a830e8e8b070c29c851c8e7b0e1c6b347378a720e44644471f87f635b238bc5451c7a378c0fd46f18702117c6a746e18c2e185428285910c5d1b6e294852b11251b4e30b850b0e891b3611f82eb1c49124e2dd86c30d82343c35584930be60982359c0ff1c2d1a6623686f08d2b17e46c743a787020e9a072c5b501c911e603784788cff01bc73d467d813e3872215c5e108551636237858c845f16e411743b784820eda324c0ff1ce116160c88dd289b714e472b4481832e384223fc46f0d650c6e23f831a829712040a544d78902192225cc2fd1b6512760d8849c896f148471044a98aa21d2a252c5331c6508a604f8228893706b46e8449788ee366221cc5d70e7910d61b884388863171c6be440b86e2324a1ffc03919190ede0de830705a10c3e1878e3482eb09240ba438d871a33cc08782e4869b08cc6d8434b85fe185a198ccf105ad0b0e19e8023011d0a8e0d681ed04710a5e2e284a4851b159c6f3428980c607b46e88021011d0a06031855b0471097628583d0843f357c27242178a0a14540fb4211803a0cf20ffc1cb0a3907d6109851c82eb091c015415d8cb6025a0a4c559070e14dc28e40f18a5a0e0422f83a481df090414b8cfd05a103ae29b8387040a349a072c4611ae5035e1bf83a481ab18042b286270b361472064c5350dc9031e10f8515042d02ae30a85c3119102160b3814e80af092c6a84055890e120c19f404f8a6e06d466d83ae80330d1c2638706802b02bc33f400f81f637da006c33b0e3e0c7c1e54007802a018c00384210019001e0038bd10032015c5a0400780322d0400a8063004e28e451e800706ca0da45e78bd90936003421a8e1a800f00645a080b9162600540038bbb03522f1c0d28b9f04b606ac5ec805501822dcc0618063009e009c51c8a3d1ce2199c336866f0b0a1a3c35d8bd7010a0d3c1a4800f063205745e7848b098e0cfc15d827f01ee10d46fe4085803e0ee41e18dac800f03245e3805500322d0405c8b1301822dcc00a800703622e7c7388015000e06c45cf8019168202e458980c9178e096c0638ad5003e02742b383b9068a018c01386670cda161434783491be20c642458bcf1a620cf2003c0c9178e031c56a8015003e010c04e8567077205ec02a8019168202e4589802f009e02b40128bd9037212c434c834f000e052436d86e10b0a194c33486910d9a18f40c1828105122f3410980d304aa097415b84d7091602140ea8176810b015400c8b4101722c4c00a8063015a009c51d8a37147228f406a8407190a2f3c205832d0e8e021407880aa8193031c56a801f002a02741dc804f035e06dc5cf8bd902861a62063c0c703ea2f4a063c04300aa00645a080b9162600bc0608b73002a013c064834f09622f640d881b7173e2f1c063864d0cda39c2064c0191682010c02a80b9162600bc02785850c7a031e0518bd280ab00645a080b9162603045b9801500c6013c00f8055009a03fc5e381a900ae06bc0db8bbb17a22e7c5ec84b1028600342108bd7018e2b54099806f078602541db834e818f02741dc869880330064210801500c6003205fc3a1006701a401940bb89ca14f462d4033813e020a00ccbd3003203ec07e8b13178e00cc06e82c08067006407d8b1302ea02ec5b980ad04fe02fc077401980322c4c05681ff017602fc5b94019803200cc05380a3151a379c56a4033803200bc01f8015009e02b401980c7035206940d58bc7173e2f6412d836f1a7500ce33a86790cd200ca063c02f007e039400a804f015a03b40648d330caa06dc325836f17b100ce017804f006619340638bce8193006400f8737013a2b5409589ed16e60474546878517a9031e00a8063015a009c1b7836717b22f440d881b706b62e7c5e384db04b61b7c20380d6803300bc01f8015009e02b401380c70d1e032400c80330c9a19d45e7836f0cd22f640d581b1036e2eec5cf8bc70286096c0ae80d70916101c36f40c9814e2a3443380a315aa031c34a80bf015a03ac33a8669002a018c0278027147228f42b380d517aa101c2068bcf190a084c1088bcd17760a340be80071d0e19da063c01500c602b40138a39147a19b433c87370032029c0518a8d15aa04742b380d516e62f54203840d025a2f3c5e682131909006639b80bf16e6032406380cd005e00fc072804f004e) (ReplayFast.packedGroup 6 0xb2418a82410bfa16bc2158983192230b452b811b08121d226a4c3910ab2317c1e58c6d1c8d32763e5844298b70ddc20f47cb8a6e0dec1bb8c5b19a10fb66a48624876f376c047839307a10d5e193841e816b18d405a830718e6185c30a85c30a3e14d42a188c7132a3a3c444429187da232a05ac6310c6a36d44d380b50c6236d417483b71d5a02d41ab8c6d0c6236d418385d5048217f44c782910eef10f44c1429199d61ddc3188467052218942d6854f1332268426c8e728f8f33ac3bb86c50c860fac233862509f211421f8c9671d4a263a1abc6311b6a0ba41ab83b7876e0fb617d888c86af18c46da8ceb0eee3a544b340b58c6218d46da80b5134d0a4667587770d820fac2338e5b0e9102d63188db506ae0ba42ea82c90602232c29c82b70b6202d44b381c18466346a05ac7cb0f8e0c1c12080b507e2263a05ac7cb0f8e0c1c1208e950ee21dbc35586b10d7e0b9c131826105260a446c28c9d016a003c0a181010382199c648863907da260a1f8cea50ee21dbc35586b10d7e0b9c131826105260a446c283f107de003c0a181091ba53ab66da83570c6225da754c5351a353a663b686110a6a26526dac63506ae3a6417f825506ae0c1c6da80c90eda2204749896e9d333a64753c2fd118d3a6606482fd117d0d5e1ab85af0c62175474c898f18de20e274cc3570b5e18c42ea82e9060e3a643b78e9512ce047c6d84e9984821afc1738d8507ca040464889829d2b125c41c435785fa0d5c17f8db58c6a231c174824111120edc754876d13290d5e17e82ff0a6a0ba413f876d0c2216442cb8e9518ba344468d84c3036a36d421f827109d203cc1ab843a9b6b0c1c2ea8db50d821dc41db8c9d110a220c27d84670c4936d62d785d5048217f43868db5056e17d26dac8c3118a0f9c6da4e958eda16bc2ea82411d4e3abc1db8ead0b5e175474a88c31d32261a757c8851d2a21fa755c47112f53a9e3b6830704823a9c648810105a633ac3bb8eab10fe125c4034eab99d61ddc1208eab1d5b258475488bc9d57125c4078e9910613a9e3b6830704823a9c6c281011a7d3a9e2ea8ceb0eee3a9c4b088bd10fe3aa60ac852b09253a9e2a984970c4a11c44164ea58aa611ac3124d3f88aa115c2cb8d3e9d47154c23886249b33070c10d4b2788f60cb46cc440988122c9a25bc5af08f612da750c53317a3171c5e84e9b9d3618426b9c5af1d19335e2ea846919ad0b6612085fb020a353c6b982d89d3f339c1684e978aa6125c74b87729d3b0bbc6748ce799ce183a2bcc5550af11cfe234873e880703e465b840286a71aac130432586a60c9225bcc89096d3a6e2cb84528c53164431444db835e085c26d4e99860e3a4a74ac307048211ac74a442b88ea10aa6cdc7650ebe1d243858d9a8af314cc2bc4e238386388a72dc4f50c490b6672d82d89d2f17f40de8cf386fe33ca74ac3e70aa618943b782e705d2185a6a5c5af1a9531be237873f860a09042fe83e7020a353c22884fd8a0213f4637873e9a9f0c1412081051a9d345668a8d2c8ca317ac328472b82b236e439582649cbf08fc0de815905ae397c13244118b5e0f9432784109c7b0be471e4e938a563a3a748c7490e1e1122747c23f05d61b340ac84929d1b0cb42074e898a6a185a743c2d71d0b31ac3924e7b8b860bf430a457989b215e2393c2ef0e4e351273bc533093d045608a839708b139c60c38b408873131c21c4e69898e36e26becc6b1b4909361268d7c9ccf37a46408cac9caf14d4308472799ce1c9a726c45508ae16746304bd1894e2f4271ec6150b2e166471e4e3f8eba144c6564e3d822e0b94719c51b08b138a601c803704f50f4e29f83d29c4b11ac3b14e219952366a173c5fd0d7e0b9a689c5eb1a251b5e36b83009c3b070c1804cc78ab6331a3a2c55b0e8903ae0758d3c9c2f150425c47478b2a184a0e9c11703a50b9e1738746998308cc6604e11820a32326d5c2f900ad357e2ea8e288e5f150c3978daa9a6f0f9c6af44a7807600e42534bd197a234da117c3e7045d2cd609c8b348807100c6b84daf838636bc5a08de7029a07e26fdc53707160eca6fbc1171b25319626c8e008ba311f42e84a9998ca12821e9c16f07a62a646934dd3802219b24ddc46108ba26ea171c2410b6a0b8a328c55f0975169e0ba85a68b1716d42fb84ff87ca3542173c4ff0b160b42171c3e51ba50b7631c865084a3073417382e304a2094c16e8513072e0e545a08049005537c622e8da0880b11742024d57848a355a6f7c59708b1035e19680d69bd704ac57d4de38d1a19547324dd38bc213ba6e8c049009613026e4c45d08da1d8a6e3c2f7194536fe17a8ca29b6f14fc2514db3822e32426a8c47d1aa127d612689f49b630e4422b4dad87aa035a2b5c32d0b7211ec1c0845b0a46343c373871d0eb615ac1d241e58a56343c34f849103ca0c9c03f83b0892314ac2484d9d85f633060468e0d1981366620787030d0d363e22d8dc89afb093c01544b7865a12da6bac18b05592a6619380cd08252a5e54c839d152d2f5629083e70b5e0e041968bd5096e040439686e90e060ea4209807f019a04a2198c331191935ce360844f09fa1d226afcd4f191935462ee8748897b15742f184bc9a9f17f438787150e9233ac27f82d886770ddc19d4c8d88b6323234cc3470d3212a264fc45b0702)))) (q (q (ReplayFast.packedGroup 6 0x1664199416f822202d40b785350dca25e20b7c111016a09044bc84b7197a1db417482fd133632744668e97099a162c44740898a7e0bec070843102de07f46938335011205d22c5c52b1b72056468c44b785fe150c30c44118806184474d859118c1100e282850b03ff353431341158a0a32b2088c11103fe16bc120827f022a12dc2ab8e310822189c6b58cb90b3a0c0c22a8453196e0df41c8858f04661c1c20180e70b16118474e8b6f08e621fa2c5c5fd10fa25444a381bd0a5e11f42c585510a05100e413880708c2100a383c94b105a220c2308e9c8b1f142c2be4411896e045408885d50b5e38c438381ff048217f46b58cb9199a0c0c2c8859f100625344c4882f08c211f417184110b1e0ba417680cd056a09dc461480387ca07fc2d785d5048217f422e8eb505c6209c17482ed05de1d4c407880718de20c2383c97b1d6a20b225bc115022218dc0ff85af0baa0b2413f89530f821ef42308d2312fe0f9464089ed0a7a20d4012859d01ce03e42298b6f072211cc4b14115822218dc0ff85af016a175412085fd12b226a4230852d022a26141f28d850e0e02d425b47078c1e1d942c584a51345045608880b503fe256423087d50c6e26a43e885af059209fc383899107f6317c3ae89ed022a0c5441d850b0a263a7444782331b5d1c1e08880b50b5e175475a883a896f0ba417682ef119a31bc447411197f61c1c2ab8a8d096e16bc2ea82410bfa38c44c786271ad616742298391022217cc4c189a112ce12a41f2847d1bf1044667f840717f61c1c71884b7151a263c13f85570c4e167422a8cb70222045465c83031ad610040ff85af0baa34dc073858f08fa27f451088031d420b0269bca8d17f61c1c718898299ff2a3441c4707951a12dc4c7827f05922fec733898307ca35ac29e859d08a60e4441c89a71342259c2648549068e11cc3834bfb816a2a344d7458f848217f41f280e70b1d2a3625b834b1cf62a343b682c904fe2fec29e85910b3a35025fdc82f060a2fec4614c9d856e2332546c0b51cf623343b6834b1d591d4e2d78b26896f12dc3a9889307ce16bc2ea8e31151a116c6da8838951b07fc2d785d5136e1cfc42148939cae214e2c88ccc8ea702d43a989ae8f5f0bec637475387ce07fc2d785d5048217f43b6875308b62c9c05a899a8ea702d44ac44b783fe16bc05a85d504820b2413f84b7060a041439f8d3712b2399c4a544b78ea612dc691889310a512de1f381ff0baa09042fe876d106a209c25b88308ea702d44d78e7b119a1db454687530baa02d415b85af1d290d2e2a1834a83ff07fc20387af1c6232723d7c7af0c6e07fc2d785d5059209fc67f8eb51d1e262a75ac3e708ba36d267fc7af0c6e20d25fdc987085622123d7c7af03fe0b2413f8bfb1d1e263a3d7c1ff059209fc7338bfb11261eba5fdc1ff059209fc67f41ff9d6a07fc1768607056e095405a82c904fe0b0418a883b060a2fbc1808d7b17f611744c84eb5816a26bc0ff8c630eda0bfc756cead060a3ac605a899b0856223a756c0b510750e261d983b11c0a0e2436f8cd09d2f02d44d44a8d8b5e02d42ea8241151a11ec4cd4e9599ee17d272dc377088507fe72d81ff059209fc74788c304fe0b2472d8e6703fe16bc2ea880f0e7e230272dc1ff1d69013e29b8577009e15f2729cccd0b3a35b20ffc1ff080e0b2413f8e5308ba18dc72d8e671d1e32744c54e5b9ca618dc20380b51cb626a438f8c9c9ca7385c164827f1ca6399c7588e8f1126263a747c38b1d2a114a449c5af0baa3a3a0ffc8930c6e07fc7568421080e32744634893912607fc164827f119633fe65585910a79224e75a81ff9d5a3a5c0ff83e50842224a640c8351b6a262a449c6370b5e101c2ea82410bfa35ac64e899d106a11f474e8db50d0e22244c5870319fe224a201c2ef05c507fe74b8ead0842101c64e8eb91c2e108475b830501ce35ac164827f134e1f243e689a1131e13244f6840316e212245b084e5190207fa2c7c58f05253ae61f285af0baa36d475bce1710713a5e75683e51ca616bc05a8e97132235ec41d8e9d111d3a5e05a85af0baa3a5a729c39b016a394a756cead1182348c75ac0b511993ace0d882729d5b385c75687ae9d63385c3d7c0b5130618dc4c287af0f6225fc2ab85371d5f33442be81b50f971f2c0324e9d8a5e3a72756cd230e3e16bc05a85d513220f9c74bcdb510753a562ce853d8c4e320431541ff8c020e2c29e81fe9d1f1cfc41c4e5b9322117422d8e53935e385c4ac4e238aae3342253c53b094d374e28586129b6b0c1416c4d8593362c9c4ac4cf7933613344d44cf3846615f2637c2331c4530b61198578863b0c7419e4c2b8b8a392a5c6c5390ab6394a553c55319e5296e20f84410679296619e841e94af04041c884588eef144c1da442b8b5a090415b81590d9a0bac1a986c0881317f40de85250e3906fe26981be816b0c1c30d82c904fe18d431880b5134e10244c78315107211bc23f8105085625dc3bb8a5b14b22e346168c2b01d604744ab83a1154d1dde4c7810508de259c1c1845107d61dda215c5d50b5e31ba204c6350c6202d44d383070c360b2413f8315107235244b38477081225dc1fa8d6d14ae10ac4ab8e97111910ae2298d2f19ed10262ea83070c6202d431a89a71a92259c74a87710e0a20e423b827f0c36) (q (ReplayFast.packedGroup 6 0xb7c4c6868505950b7e1d685370b2a0e2c41b830913fa249a165c3030c3a11ac1c1855304c60fbc29385f708f617242d4859912ea0f9c71285d10e220b2c174871d124e06ec16f469983a60eb41d4c5c70b920a2a0e9c5c912ea074c380876707de098c29385a90f8a1f0c4aa8461065a183c1d482ef124e36fc4c683e7081d0ea61d68c6f1115074e1d489551a1e098c3ad84c3128e0cb41f785270bee0eb423d88370afe1a644b281d30d3f08cc445469984c6165c62e898d08de08ba0e9c6e706fe074c55346418a02074a1d4c69f07dd03963b78ca907de0eb42e385c90b2a164c320860d01ca0a2c68e83a90f8a222c17789271b7e263471289650d2307340a440e58b9225d41f787730ede190430682e90ee21bfc68783ad04c616a43e287c312aa0cb44a3875b02a2130c2bf80e5082a2604066843f0e5209ca320c6410d7e098c1f785270b52183c348869907521a7e23089548d330eb468e85c90b8e0a2c2cb87c5111626346df8d71106e249c08081bd06120b52348c3ef0b921a1622e8974852b17242cc82948c7f130427445d198ae11746a3454590a60eb225ac5e10e7d12ce1e58435075d12ae2628860859717e438786430e921da43ba860f059618921d6c3ef075a120631989a487df170c4d543c98bba1a621d6c9ad0b22159431343a98b9225d21d3c46919410d4e37f840e867311843ad8d0b0c1d098e2e3899704c6171c2e4896e863f156c4c4426d861a015c13685990b2235d214acb731c92139a145c08d0a8a0e22131c2630b8e16444cd8da70e720a2a149c53713f90a2e490811111fd098e31885c70b862662128c30b11e507664c684cd130d075e0ac81c883a7075c1d441c98e4238bc4a3417f8ac60f2a0abc37306b9054e6e6800e828301d408c40b78b221842049c0690125004600889af02de24ac17c8c7313361f443ea80b7132232ec65e861712b225e429a845b17aa26a205bc1d30e0d00460b7892b0022264408b8d93193a20ec0b7892b0022264408b833907721f442ea8df7119a08f40a087650d6202da0a0c011132205bc4958df7119a08f441d811706722a644ac83b90b561f543e885d51b8e328c648888f04a20ba44c28d8d0606039c31b8461052626a44bc86af07ea1aa422c82610a1605641a940b7992209444c283031b8100460a088cd047a327454c895908be14b419c85ab0fa61f3c0b7892b03920ba417b860f111e1d94355826304c2055c0a9883b0b5614b422f860f0ebe1c2c3b2870d0d621d9c377837f0bee175423683ad0de2366c05b810307de004431f866d0d22003c14982950bea04c40bf84ab09020f220e4c16f125607340a088cd193a09fc1608a9912b2117c19c83b917ea0bc444781c90a7208cc0fd874b03b2156c35e8de704350766119874b0a7207340fd8c2d1bce0afc63d41419532256422f844506720dfc29683b90b5617dc3ea87d102de24ac2ea82f518fa1ccc0e68a3b1aae20ec1818101021e044c2368ca50de2113438787150dfe1a1431b89a90d3e321c4bc8d7313361ebc2e3853319022f4444789fd13460c7c23e85510ba2127c64f84c303b212cc25a83a705160502643c83b087a0b444c28dd51b7932062e3853309b227f4649849e98fb0ce40b7892b0e221a7c63e435386a6266a54cc637153226a263ec383039a355c41d810108da114254cc5370faa1f442ad8eae8d3f0fac1f38985087a25e21a9c7d50fa2156c2bb857d036a13840324339839225a41a9816f1256156430285791322117c22e895912f20e1c69e8cd10a6e0ebc0da8339066e13a40e68c868af3045c6d8435392d216ac2ea8637135215e464e88cd047a07044478d8d06a61d944cd870d1ce6130c2fa43539b1a0bc40ac83530ec9070629c81c08af318dc4d485ab02de24ac13f82f5048a1a7c2bc86df81c217241688d5d04f515e64cd87d10faa0bd465189910ab225e41f385790986131c66889a312b236ec117898508d220ea34fc16f125618dc4d4827f0d3e39cc27182c48d3f171c2998483048a0bd43ea87d104ea387c0b48cb113f915e64bc8559133633e44ac838719a214dc66e86df090e27f21f1c1011aad0b4617a80e10b9235fa0e4c637135105be05a81110baa25e41f18c9d119a16c40b789af151a072444781bd087a0b444c241c9816a0f8c46685b102de26bc31b89a90af2266c29981c88af302d41f188cd0b6205bc4d786371352122c6378c811d610f8e05a811112f210c44d78c7d111e0bbc0de852f087a261431b89a90b5603842e482410bfa175466385f307c6266c67486c30d821a7c3998579134612a42e8896907d631b44c845798a6615e426c8a9887c709042fe83e319d333a441d43e388f61b0c3608d0f0e9212441f1835699e714dc2be4cc7816a04444bc8431135e31f444782ef037a10f44c285d505a30b44640c30510750b4612082d10d821ac414980e7107531f608880b512f210c44d78637135231be29c81c888630bf465e41c98ab633ca044c2fb01c210c40448d27066a0722630c0af1bd92fee1c0871c951b0bb446644db846e136a510c52b1cd127f63028cc69313180c63e4479826611e233fc0a10cfd25462ec8ea2928f16e46cf472f8bfe1cba3adc5b90eb5200e2958db88e830dec6ac470785f2045c17285991ba61d0230ccc7900ca163e02283cc8667) (ReplayFast.packedGroup 6 0x7e62d18595024e049413c830d03f20c02396c6a90906122438681ad046605ca386c6a90a1e141c2be4433890a121c219835c8e0f106c34c45ef890a1c1c24184850bde27fa383c9a3098e26b2157c59b0b460abc1038de48ddf048c08d8d3483f31464283823303f11ba65dd8a008d7f141c3a346af8a0e3942309c5070b2a049c309426d890a121c13646a98a0e165430885c88d330ddc02a46918b36168c105820905591a36241848903d61a160d681728c7f33dc4d6461d818239ba2fac4330795171e24185c68bdf268c263899a8b9326bc4d486371359120631884808b8f0fcc2e28dce84bb141412e400d86f200322e1c24d18cd15562c885970aa9169e6248afb077a310a2aec55d0bc637422ccc3730795164e4928587925218dc4934555808e012c21d45458a8a36cc2aa45458a8a155408b85871b62164c23a84711091164e42784771391161e08b85871b96240a2c3c011134915562a289450aaa24d423b88228aab15144a28c5f127611d441145458a8a208c1f8893508e638fc49d43f18ac60fc462e454586221d8441185451bd224ea2a2c473021a24d227dc7ab0f5a0192269c0b901e5099e0258266896717643e3449188e6039c5b444298bb211d4312439781ae180c28b83970b4d02ae17482eb015510562eb862487e3167431343ef87ce35921f4c485090613a21f1c7671a1e200a1d6c1b102e50ea600380f31a650d6e06b827b1aba09da19ac335083d0b2e039802a8403004448440f1903e044440c40e59202044449140198aa2006206bc20101ca0b2c31b835b01ae164439c80f101ca044406b8591199a24921adc0d70b2203941658637199a240a1a6c4cd098e26721a0c34112050d0e48e811111f50d060888924859703c406b80e50b86164439c82639252044448342019b4e035a0f2c4c7095105461f5810508a103c62e483ad01ae03942c88ccd0c6e25ca06bc5c902a225e42d4826303ca0b2c23080f101ae05442cb896918ba26441f38cf883cb0394165863702a2171c2e489a912b20794145888e83cb054410082f503c908060a880e50022242402b81510682223c0f2c92b037a0b2c17780e502a218dc4d4895901e2098c2d4855b040233cc4c8822308ba07943b38d448683054407282cb12b218dc1d489a885bf0bbc447426d86ea0d6a100c5c70b920b7c21a85950b22156c4c48cd119e60de411a82010c7d051e29c834c81e30d041a182cb02a2039413185c904aa16a41f183e904da25e419683e708be149c2fb84d30bde1d4c20787010dfa1bfc68786e70e161d944a380f11b1e32343078147014e07846f1815a87d3131c4d143e384c60394263815113460f8c0a8899087c71554261859708a6142c2bb43438682156c1a084c319a10d0607281510b8e33da16fc38b0a6e0eba165c1510b8626ba06bc5a904c6035c2c38cf881af098c19685c7073617242cb85290eb61cb437480d7059638ac68787590e0616a467c80e50b8e172412a85a907ca0fa420a85f501fe034c333867318760eec6188e4919a62d945e1828701d90b2e61e8bf1068234a41a1426d84da0b7c1658cef122e0394088831311e90b7e2e4894885973714136c95902a30394318815107de11dc13685c30b2e114c1c8896684db05441f7846f04d90a56318883884db0b2c2e1898e83c715641e541bf83ce02940f1415181ca170c1658635134e0b2c0a885c3125209b416582df052a098c2e18597037d09b616585c305be098c2cb826d037f255c11781bf131d09b62ad81cd059603942e189670aa60fbc16f85cf0b2a26244c783e30c861dd4136862487c70f8c64743ef8596170c41c42958b2a164c34841bf822e38cc6ab415181ca18c407280b50b86241c2cb85c301ca0b7c0a881bf0e0a173c14a84e7068a10a41f788391306263c65f858d0aa6259a1f7c0e50b9e0b7c2cb85c302a206fc382829509ce0d1421486fb04c63804261875b12ae1c7c4c14295852a165c2e180e505be05440df86fb0b9e098c2ca8635134e20e44d0855b0a9e352c2c68957131e33cc1018988852b165c2e180e505be05440df87310df60fbc14a83f101ca098c2e185990b2e16444d08d4b0872255c0bd871f0e9a35c21f8c0e50b9e170c41c858d131d0fbe2a785c3052a26820dfc1bf0b9e1b043b8862509f6154c41c8c5505aa259c52b898e83f70e443c1415181ca18c42e18151037f0c2441c41518b52170c13180e505be05440df80b50b9e17e423d859710722234483852b037a07ec1f787250eb612444ab83270a6e0ebc66e837d0716259c1f885530e750fbe385876b0c4a13e42a9896718ba263c08283e708a107ee26184c71c0226820a8c0e50b860b2c0a881bf8c6a269a0a8c2cb03aa0ba407282df0b9e17e4131847b0b8e170c2e482550b2e20e418482f30d921a340a8828b12ae14a422d898f18ba259c2a9837f0c4a1dcc687871d128e06fc3ad41518b860544660895682a3098c19685290a7216542c987450466070c1be8dff03f6054403f8e2d128d0eb62e185c912ed0b7e2e485c312ee0b2e31880e484db0c0c6c140e58a8a03944d641d388da1742072c0e503a61a6413683ad0b8e17244b283870ab214dc259426d84c60fbc29385c90b520b2c4a889751116260438f898d08d63a942e885db0bae0bbc482899f04da249a165c3ef0b92))) (q (ReplayFast.packedGroup 6 0x121c06940ed8a2e120c28384870766034a054c483090e02a41cd80d386ee0cf2054c367014601bc1ed815d0de502662be84e480e7120467d40598a1e120c283848509ca0fa42be401f803e29b41de8a68803f0f041e18a66800329840008a170a2e168428c85a30a0e048c08d812508b20ed45148a4d0d7e0b94354860d001726e449781051085000e28b8507075d0006000801f148a03340cf819b147e05f4516400194be007c52280ff0002288c057800b141a0164069866d00061a3c0548191147e28cc157875880b3007c52284830912095412d8259145a29340f881768017000451180af007e297c00f8a4501fe033401784830912029c00180d304aa096c516817d1cb205dc51f8a6506da002a001c0af007e297c00f8a4501fe00bc24284870cce19b4339864d06c60db41b38a5d06ba1084076827f050e1d2c519400194be007c52280ff005e011c04c81430cda00040018a11007a191c3298059145a096c32480d3145202b40cc8489090e00d4165405994be00040178099003e291407f8003142200f43238653028619b40238489090e00e402c825501a602b4058802b145201cc0ccca0d045600ca02cc01f019a05f451f803d148a03fc0178483091239640bb8a650017075402c400394be00040a1866d0132011c00f8a4501fe00bc2418489033228fc0018a2d0072187451480b101a6095412c82bf1cb205dc5268a3314ca07540f882bb141a194c0434003828619b40cc8a3f14be000404c8047003e291407f802f04b619240698a290006002c30e8647006a1a2c50681dd02b5066600f8a4501fe03340be8a2d04b6034c056869101e5000600f8a450152028c51f8a11000206620a1ca5f0d1e050c05480a3032228fc5088199841228ca0a1ca5f0132007c52280ff005e19340218a5d06e600bc52f8099003e291407f864d008610ca04cc36306ce10ca043c06b014a020200fc143147e007c34580991466064452f86530a1e141c0438a0d0c26049c5268a610afa15d430689a6810f01fc0cc822b010d0666241848903aa07746ef8a2c8287007c3458099146606443298143142206a45068069010207543868199145906a609384890906126c516814303660264519801f0d1619a4066850f0a32168c2ca8a4d04f6097c2c281d5035201cc51480b101a603ec511827d044106a628b8507075e023a0a1c0991466007c34581910352050a115c6a914c106a602281b3003e194c2418489007239540b9849b04aa075450685731cca03ec514861d1445050e00f868b013228cc5168143141a06660cc8a4d03c216120ccca0d003e1a2c04c8a330322194c08f8a2914c21aa438c4143824e1f3c0a18a4c8323297c24184890152028c0538a3f14222834093849b0f9e2934516814383aa161204cc29d14be026405480a3147e0824508409981321d1c1508a2301f60ad4017864b0c9a1a8433c84d3045a28fa04cc747053629541508a23090612240a1867b0cf21a5c3308191147e082450881370126026450683b9077a126c52e8a2d04da067453241918352120c2428489033206845168a6502e613940ea85690455007e33a801f02871d1c150829b04fe288c52a8e6b0276298a00fca33003e288c07d8143005e010414e86470322297c0548b1d147d0a761b18483090a188200fc01f053a28fa00fc1910a32143c111821b01e6007c04e80f70a1e145c2fa46219cfe0db2116c0a90aea08b214ec1b3058a06462cd850f0c420a743d78a54828706440c98197145a28fc532868d0285188613f8675144603ec05780ed14c610842428487084e055c52e44d383661214244818d040e0a84104827f14aa288c50881371cd50aee02081970c8d0ad6020803f14660a845114143819a337c2d18483090a165413d84e504661c32000c143056a1ae400080fd144602e4023859b0a1e298c31381f90c42295410586ee856b050c13f828709a6288a000ca5f056a168c24184890b2a0aec12a8001014e283424d812704e910ce2198a5c82870ad40be8143142e28b412d80ff032a206405686b901a619bc35d82bc82fb168c2ca868d04ee37d20a1ca1701fe0654516814304b605f434486b505710aee0ca8df5145a050c0be86890d6a1f1c15d8a1701fe0ae215dcdf5145a1f1c0ca814302fa1a2435a881f144603f435c82ba903f28e421e8c968fa702bc69d47c784aa37d4516825b0fa51ae639687c68003297c0ca804105761ad435c868902fa00040a1864d145a0db41b38039035a31e452e481984fe0a1c0798a228fa7095c50b812514991f3e28b8507075e376a3e3c5f314c91ebe531862f0c4207e2377c0370ddd1eb626384c513491eae022804904411d662428489034e06323a9c1bd1d3d1d2e242848903560632258ca6714de12c451a4747890a122472241f983f21d1610089ac867316e419c473f90061cee74286cc8e5b0dec1f4c1b507d11c3624184890d091aa650683a114bd07e635786a903f206dc24284831cb91aa6354850f0a0e15da2f7c9af151a24aa19cc527067107e639686a90e1a08cc0fc85ef0e63047c6e545ef8b461654180812504f107e6354870d03f2069c11982070e5a39b42f785190b46165413a8e350e6107e62ca872d0b461aa4386859b055a17bc736823503f209d411980570e631f44032873110ea26ba398c37b14a5) (q (ReplayFast.packedGroup 6 0x162e2898cec89230d1c248458584ca347c0f340e9825a03f414180e90d0631fa2bdc91705da22ea2a8c193050e096435943c58bba0d1c2a8846507060fac37683c4872f30fc1cf8ab0806b00d41cb4267806a099a2bcc0350b8515ce01a87ca811300d4044456b806a1862126c035049914ee01a89ec871b00d41c64175806a05d228cc03519450cce01a83328a2f00d439444fb806a32c2269c035196900ae01a802a80cb00d4032417d89a605f45f2839f17b905f61d1817c89a72a4c548839d151d12c61e4889686af077c0ed8a86800316841ab8000894f16cc3ab40e981fa03a21f7c5fb07dd074e2da81d2893713cc32043fd8b6a3ad202cc52b00b106660de8198879315441e443e985d60fa21c9c0d718e901f61c9807c855f0c34157432587fa0c92049c09f0125122606b8e1e890f035c713427581ae09d213dc0d704f509de06b82768897035c2e5443b8b722c9a0fac56703e90e2629b83888867035c36c440b8b76162a1f4c5bb1cbd0f762d88d5e87b716c467e43cf8bf615aa1d6c5231b590de601a837b036a0192004c13901f602bc21380091cc50ace41c881d05de201a062c2b3018a03d21b8c53b09710a3669883cd051a38121b6c7211c5e1d6a001c001064e000a1a4c537070e0ebc193800113f909e606b8278812b090c04a431d83be021a04ac5ed1b29002633086dd012a00241a4429b8836396a13ec36b06de30d204dc11f018203cc6e1807500ae027462f811880fb073c04d807c84db16d422e8d47080908762dd8da281db03b45fc825f1641034e0698af115e60eec57741f98a5608720f8c259161d05f61d08bda81db095c076415d8b6a11ac2e84061847a0b2a02fc45d0b6a14b46a3872080770cb423080399b1a342c62c4037807e057201ac26d006a18c43e14035806a09f43d140358f9207e43db87c3063a345c3c3806100be00d41628037007200ec17e827280770cb402f82c50f1e00e401d815917420adc3cb406186da0a6a01ac36d053607c402f806102fa07e402f82c7006a00dc01c803b176a2cc461d8c13065a096c3ca4035807200ec01a840d175a301412d878e806b00dc01a803b16560e8c53b436d84da1f0c31887c901921f0c18ec7bd0c6a09b216cc4670b010abe6e5824b197e062c2f5874c84db09b415787d0859711ec68142b587d635846c342af856a0abc6d3853c857f369c73342bb8a5a1bc215ac739055f00dc01d82a58b22167420f42a19c9e112a136c26d0fa10a761f583050baa17f42d582d90c1a28da14dc05f00c213ea136c0611a46110a116c52f0ea5087623d86450d3634b20d4c5b919f1066640182eb1a2905f60be80650ef205f40328199035211dc3d34209847e16f4230852d043906660cc83910eba08b40cc817d00ca082413681a8845b05f4032827d1b4e1f6c23a822d0fad09f601a803b076109b623a83910ace115c2bc81010f3e0c24136878b04fa1fe40fc87f3065a07c43c9873b18b109f6230872684db345c39787f70c661fe2116cc5f033108ae1968c58843b0bb467382d2841305f40328da7041208743f787e908e610f43fd421d88ea11dc3f0843d0fbd08266d3817d00ca06641c88c6d0fde11d43ae87ec83f316fc25341f185fa035c1218e288353369c3e8419982fa01946d387b30ef211bc3e8417d9b4e0114025819902fa0f343f5417d9b4e06640be82a4833306440cc81a90efe11c43be41a988ea11dc3f141998096011c2f6843b07f6066423784770fc906663be846b0f010646025858e82fb012c023846d08e61ffc3fe85ed193505de1b8831c8287179c3a840ed84b62c92069c0d3186e0ef461940d387860f046174097919618c4464409186d21932039c1b719b501662dd872a803f01c403a81288003007c00040558ade290a000c00100aa0ddc64580d30d32143c28b8507090a15dc1d9843d19da1d3c1e58de70b36143c31381f900e6284a02ac37700b1007e02a8001090a0ee4205801e80ab015404880010a1e145c2428097000205dc04885170a1e0f3c241848706f20cf428c85a3091216543838d6701da28641d6811d024e184c51786d9149e0b940a1417782ee024428785170a32168c241848502fa0f3c53580ed01a60e6c08e808d024e184c5158a4f05ca06640c889d112460bbc44f4199939e2274177893283230dbc05184c507ba1bcc32d8dd7026629a20bec50f0a2e121404b41778122143c28b848514ce025e1e8840a80ab000402a8707012e0d1428780910a3205dc0be822100760ddc641417d8a2e0d142878091079e146410e8a47143629bc2d18483090a16540be8a3104f2096c46988d1098e23520bbca1b0a2e143c04883cf0b4612142ca8177040e12c40c88a4702fa28c413c825b11a5064624287e700760ddc39441778a1e141c2bd8a4114de15c44b1415d81f63182054c447084e19da04bc345012e027c241848706f20cf404880a8812f0d14048809700d2057204bc091068a120c2438379067a0e6c04b865d0ca6020c0aec483090e0de419e80a98a1e145c1e78a0f0a2e14642d18483091216546b3811d0c26049c09183ad05ca09ec5288a1b028628c202ac517068a143c04883cf000214642d18483091202a4076811d0c26049c09182e5144e28540698d6706ee01546f08177144a050e12f88b711ae0bbc43640d38906) (ReplayFast.packedGroup 6 0x9cc2d280e880e722144418887079221fa002c005039e06dc2b480730b3a0dec077874080e7038406b841f0ad200140e78741036e01cc02584e70589073e0e785a5000a038430e859d06f615a40edc4eb01df03bc03241cf8ad2038400281a581ae107c24e82790486167c16884310a7a042e2e4848101fb18d44d540ef8ac23742074c49d083d02ce07f8e13057901e60e78079043502be43e83d510fd022e12485a501160cca028c4eb0aba0192002c22301c2101c02880050c4202bc2b8825501b61a2c05280b101b219b432b8e65063a0774074826b0aea3092057c571024e0014111862100a2038412a84070d1602c406c86670cda19bc32d86a5015e15d40178c4b184a2db430680fb05e6089c05940af8aea095420380e10d16001411186210162036433786a5024e312c612860d015e0bca063ce17096e31cc047802102e502ce01f822503b619345d98363035e39d4022867f15f102be0238127184a01440ed8bb3035e02841fc83f301e90016070811f023a15c412a840701b61a2c2ba80a5184a312c30681df05e61b24365866b0cae001406c409b835e09ea04acda701ed024e446863711150246190841e810f010c04840679c2e12dc63982c280a315c40708255080e026c0288b2100ce049c08f8a9f1706305405280b101b219b432b871907423042033c0e1164201242038d8104e62fe42cf85a5048632540d286bd015e028425d8b55153e077c052808100ce01a4035817515ce2e0c1aa8d4280a3038412a840700a2021c13f82431b02049c08f80fd033e065415c8a7916122ccc35b80a500d6194c04183a1165d021e203805101c20b4404d80c705fa049c08f8255010e024c007866f0d7603f40cf82bd012a18dc148409584aa067c028840701c20b4404d80c705fa049c08f80870126035c113803706c602cc04a81dd01d21af41348c77062903a62ba8bb2816701242d2859d07ee0fcc13c8c95029a1af426984bb00fa0d6204ac12701b5024e53c8b09166601ac0528215158204ac049865d0ca61a04041810b08be20e2043c569012a003c33786bb0cda195c07e819f032a0a0c554808703ba2eac05986bc818f026c0708d8104e632542cf86bd018e12ea06dc5751569031e0d282668167065415e8cef0d1d028607080d718b639d204acb29161202cc0744051833e026c12a840700a209fc0ca8094810f2aa40438b8e812b035c0708001143e2c0404a82ab0ce901460cf809b02f60b44063805105fa0ba420380d701c20aa407f825501b619bc35d83030ad2065415e85d50b2618dc07781bd0521014620380d701c20b4415480ff04aa036c33686a3005e067c0248273015e06945af8215158e00f4050864d06c6014473a8a808553287450f82a91601031e0cf809b0912101c07f825501b619bc35d82d101c215a40ca82bd018e0bf43478cef0d7a09e42cf862a8d1f05bc2c940c781c209cc35e8cef018d1226070868d160102be24480f28137026c2ba8c108137026c34780af0446064c12a86b3050e2f12347c0e10d15026e070809b0d1715d4597409b813609fc3458b550d1b10f407b468b813609fc111819304aa101c07f80db0cde1aec15e868b0d1a15d45b6468d85a2399c07b468b84fe031e31a82008137088c0c982d104aa101c04d819501ae29245258bff16aa031c154c31501ee03cc2f28e1a818f035c04a82a90ce9026e111819301c209542038303032a29245258b550d161a34348868f018e385c25b82fd0136376c09446918bce090c156468f8c6e241a346c0d7120a179c04a86748d1715a4345868d086218d42e4468d935a0c2441b468b85a2068e4958635124d065607f8e1501b5064e0ca81a30342064c5e041a3832a2ee40cb8bca832b06540d1819f177d0e5e266873e80130f0c004415382a60e5c618415387420e74555408182a60202341c0ff1bd919f65b38b4f15fe2d8c53f8b3916d603fc1d186708cf71414286821a8cf3049430a45d18256005227cc3c30cf1034e5ed8c2f01a62d8c5788c3701420022253c3a1077a19f2252c4830a7e1472224c46f08ba18c433d84490c861da43ba84a7082a267c24084a5132d1126237867b07ce117431885b50ec636842248101020a13c427c860f0ebe1dac20a842918e224146e589230ba2246233dc309061611bc02f86310902249c48289551b96156c0808cf30d3e11746f88c991a8907fe28d851503fd19e604f80088cef20b441d8467105d19d670d80f48ce7119c3904661953a0e7c60746498c921984334825b165a0e84598466998260e84607466197620e845da464994ee2a7412d8a888c8f01240d58064898b05dc1e5435786ae1312320c5b90b7a23a2310c6210aea15c45ca462196ea15bc5bc44c5974e077455043958a1a14143d540eb898a1cfa001c00301d50c361238172806b0e5401a4221898a200a0c5c32d19ea251a03ac561039a0c340c58dcb055e2d0403a82208c3b06c40db8278859708fc165461991b6239c2de89da8c27184c4b6845f1291184e22e8461129917d60ed825710d502160e280848bbb06cc0d7805289eb029c38c440989f213d4748410b816604ac08542d5837a102436182d48ba323cc65f893c882b153c20a443597ae10d414645cb8dca170e28286268b4714d42bb4185830a137c68945a18bf62fea2c7c4c30791))))) (q (q (q (ReplayFast.packedGroup 6 0x133e0ed80f8818f029406341db8c4212c40ed836689972f7c2ba8c388993242c31b890c80130a441ec83d70ade313c6228b3315fa00245b844bd87aa0a4225dcc1d073e2a9225bc38104d912c62b7857517da2d1c09c8ad887870f0c57b44a5894a110a255c3650521096e4d989b713720f244df425784ae096a253c8c90c6e232a0bac17504f512961bb83b0831b369c0c6449d81620eaa13ec37106bd087e1bd84eb043e3a2c08c805b0356053c13e44898ade15d45ec4459873a0e842b78aae850f202444c8891096222520cdc19b1515021e6068087175d06565a18bbd17920a1c0ca4259972a2b341de8b9081770dec74584eb036202ea075c80b1022208442a80eb10ad095e12c8b1104ae2c2a20fc9a1133203ac46542ab8b360aaa20bc5050eed0fde0f68db683b70fdc0ed43f9957e2bfc0958b0485230a4431b895687ef15c40958b6c87e72d64575812b170d0f466628300878b129418040db9b4e0b02047c08f0ae2036a141c2830ae21a2a1d5c8bb129e245c39f887c86e3184c4bb895708b6263a1b2c57502f90d7e1af857506c90d9e56b857115f10d962b78bea86bf2f942b88c4a80ab290c02a857114810d761d08a7c86b322d445f88b30222232219acc291716309c23c8aec86672bb41de8c20861b34bc22c427784ee0c34139432184c625da07cc31d106d03960728970817302e407c431d8c6e20e212cc25b04be09645ce42fd86ee2f3a179c0630885009e2008026840f081c10584bd01350b5629f8ad485a32f9c58a8ad715222f8427c8b4285870fd42008e0714b10af630080f501ee179c70d42b98a16362213ec4d304f907ce1b9835e83d307a40f942ab87560a92154c3091a190a464b283d512a909f62e28335005509c62e28e0e8437159410d425b973e2f1c12d8b1283b72dd40ed8ad68493041416a421185e221c2107cc0b182a2b9c5aa8b83094e2a7a037cb7515ae01bc1488be516ea2f845a18bc917ce03fc05441f19646307c6128b5918462bac550836909f1073e5d98c110bea2fa2076c0ed161e00dc59f41a7984a2e1c6118aeb026603620cacb1517a62f2412c8194832f34944b34043832e010c591825b174d065e021825904ae2c320b6c0b101da07c45d2416b91ae23ac47183c511c1010e5d18b1f04be2fca01ec043008200f456940b3804202ca08cc37b19b1042e085811918820d9461c40b18162264c4cb40138462004a013c023004d026e1e683730135036606c885f0992216a08cc36704f9042e26784d5099627ea000c5950001036626684aa8167009408c40b1899a3982050cbdf17c62c6c5f5867116f1026e2b183d1079a0e3c1ae408b8786301a028c1b500a1021e0cd825b0165019e43a88ca809b01240d38064802b0fac6da4013808a0192007ca750ade29e2002c10b002a364417d800501c2035c203844100263674141806700ca011c022801d14b616946c082c504fe003c047811d0c42073c2e880868027110408580151b220bec25b80e1011601340328271002604a400e809b05522c7204dc2fb01c2035c1688d81023216946bd8a5a809b0bec070808d03da0132033c2fb096e03840b5809b0116085c2cf82aa809b035c13d85a50067107c62d821100c9007e6d382c48037029c00d8b74802b0054022801f0882019200fc033002a0114085800501c2063c033808f009a007c094809b02ea09241228401023101360708005021600cc1418431087a035c12a840705ea047c31080b101b219b40778d6b1b4e14f42ce841f0e9e1a3432b801b0e320134043cd39168d013601780fb006e0f5c043401b80d601340538be516862f8400d8be68067005407085690472082c107808b044e0bf42cf862f01dd006e09780a8802b038400d816d025215a4019823902160014203843d1b860a0c04780a1058a09fc007c1cf001e2d0c5f3813900290286070843101ae00041688d810b3e169405040c7813e029c56b400f818e1954335800f0ade2d1a0b6c569006608e400d810b01c2001412a811f080e110413380650c420a0c0478047009202c406c81cf0cda027c15c816d17d2065c5de42b980d219b432b80830cce196c05f83d5168a39e45bb41db82562d0a019c0d701c20004019809b0b3e1694122843101430284077408b835a06cc1394033823e0bd417e818f0036042c06b80e10002001412a8407087a022c3108283016203643368657011e00cc0be841701de35ac243874f039e1a340b641cf95ae15bc56c416d8cae00bc04f80c7168603ec04340c78ade02fc5f540a1890e14f2047ca950ade2a42045c2270b3e090c0ed4033806613d456b401b824e0384033801b1c2e031c047827b002e1694050401b80ce049c085844100ca006c2cf8245048614f40e7401b80ca004c00d808f19c63782033c1270216038406b806300b6026c2cf85a50116107c161806702da128428282ab8c4e03ba0b0c16104f1021e5f4808717c10aa66d380ee85232c0c58b8b15157611e458c4283963615bc58a4269903a0c1c41d4227835a06cc13c409b81c2026c6c04225906e133441841dd92462464254891c83b714f407741cf8ad217240d2c6350f89042e070856906f6042c2d2859d0c3a076a085c56906f6035c0708001034a06dc2768371058a121c08541a58ad203840d240ef8ad2042a074c0d71b02) (ReplayFast.packedGroup 6 0x185c2c885c28017002c009c1230001002e000841b07620004070841d083635ac2b48679024a046c22082a70016130c08c87410c8e004c02985050a1a189c2cf85e705ca12ac07c801b02fa0d5c039401b81f2014c14384c904b634241ab83a88017000408d8a390836101c6b581f306be023c310801b0016042c058806b09960e8c74186550cb21b54367832f08c60c642238c468017000408d8621011e0d7c1538441024a107433c80e1083635ac2b482d515aa141428686270b3e0b9401984cb07460a1c0058d09007a3092019c4ab0ae2009e5e9817d10ea002a009c37b15aa1392007c3c3187d000604a800080130dec3aa4001800218042b48009011a003c11c8cd51b4e34142b2820305e60aac29e400f801235ac3008569001e1d0402a8013000a0b0470185e70532189c6fe8c8480270bcc22182c506ee179c6428626801f0024000811d024e35ac2b480bb002607cc6f3800e802735ac3a880670519002600480130366007a009c001024e00240098de71ad615a43a0811d03b603e465e8e7b05e60b1a009c7510286167c1ad82c08013000408e81271ad6186c2b48013054609cc01381f31c1200cc1798e8b088608e41bb834b07ee03e40588079066a12f4004816d0c1a235a019c5690002004c0138e091ad6049c08e82a304e6101c65e82a7088203e4028804d07f20fcc0218036804f35ac0134013800204740938d6b0ad2004c3a8810d0ac636c404d85910b3e16741098d07042a01c46ed86150196019c1e5821f09f637fc1af815f010a00cc1b840678e9e0a947234013800204740938d6b0ad207cc6f3800f1d1604640748407197a0a9c009804301f20fe41f9803782d618dc3068086801f35ac30d862106be076c03380f900de32f43b6834b1cf615c417981a702f2073a000c6010002003c07b80f50bce030c313803708860ddc20b40378a1e37f420b400f8ad235ac00080bb1c0a189c31683b11c1a16442ce830306ee1d3c6558d6d088634c467180370416001466a80f90162003c09480b30e2e164c0398069083e34240f84069816215a42c98073083e342431b833312c9003e08f830104620194007879d04b204143da4037800215a46b580bb07620ddc2218ce31c0a1d3c69886270b2232ac2cd8601000a00dc6a18d2f19aa1b5c094403781f202c42588c4d16da04e41b3400781f2001c31b8320800f25d448289ab131a0ff449340019ad615a400082f31d16110c723836306ee001c11c8cd51b4e3414105834b01ee14f410385911c9602c407c803715f22db409c8c4c806f0a4422c8153189e2dc455c8b3309f22bf2003c00108863a2c1af80070ea2158c2cc85910a160e443088370800f35ac0008e8b06be0a0c047844306ee0d8c72382f3000e350c04e8da7004203dc162818d032601a433e801b006e1034265857117b5006e052801a80ef04bc6264069850615bc2ba8365014203fc5e5400780023a2c1af8283011e110c1bb83631c8e001c0948dc300d2034c1d1840d129101a62b784b10aea2fb4265865f15b1001e6b580011d16110c1bb811f012a001a033c56f0aea2fb423c8ad8800f0d7c141808f03b603e43b680d909960e8c206883c800335ac0038001004f0434105809a800300140038cdf1ad615a42208755000204a46e18cbd080e07cc6a1804d03e233546d380270a7a16442ce8a5b00ce08e443a81ad00861284201816a80cf110411880650f9a18dc3e2404d99be12f42b7829107b20f5c007818f035a03b445e400f8f520192003c0010252370c0028cbd0882101c6b58569001e1d44086856318da026c0a182a5008a0854160874f00ca33541e5818f02820ae4056804d0232001c2ba8357008621aa003c2c104ae019c003404d8582023c141835f007a06542b88bc5184a2db42a88c10807b12241d0860d12ad003e6b581f30002101c2b48cbd000a04a46e18d43001e04643a0805301f2004c021803d06ae21aa01ecb4317ce04e456b4013897a15d412b88bc801f023c14180c701f212c40f8836700d2003c0ef857101022db2007cbe905a20da45f040019ad615a40008005023e01dc11184410eaa003c3b686e50b820bfc17c85cb0a0a0af4152862d04161d3c181809b0162004c6258af916da31346208ab5165e2e5403c806901f602a2009c49d07aa25840578919033222f2007c077088201346b585690eaa001466f811f0002101c1e881eb002609c404d81f3007a003c02380f5057a01940568419031e042c07c80b101d62be46268133172903ae148845907b230543418b32801f35ac07c80b100f20a44004820f001e0e840cd407995f22db40958b94801f0a4400483a107b20f5c0078037150101de08f82a7000a00046b5856900ee1db437285c105fe0be427285050a160af41af86210c4e18b42ce82a50606316c3a7833d0796008c04e81db01b203ac2238bed189901de08f8005000235ac300856903720dec27584e50356171415e80770ea2158c2cf859d054a032c3a78499079601e428d821e80ef18040f4809d1a5e01dc66a8565078907a666a8e1d043506e608f80011ad606e43a88563013616442cf859d054a011415e80cb18b61d3c03283cb0a163a0427d8163094106e608f80050002180466a8da71a0a159429e830101ee0b042c8859d0386316c6838065099e085469781e90371)) (q (ReplayFast.packedGroup 6 0xa8219ac135025e2d5a199cb7b025e2d22057c6110a861db474c88c7124a2224057873e857f20d41828924818b16f41f385db047a0312129c3031ad1078e29684b68183030407941d184fe039c18a82bf0f61059e05981e2808301046a9408d82d6264423289848117022c5728c0f077a3022045c08b15be0eec570408b8782022a013c2f7038e1c8c013808d03a2059c188828b0696031a046c2f7038e1c8c66181ad011a019419b83b0821f094c0878d5a804f0bdc0138d66865f156c02a857c865711846cb43218a5a0254307426984d20c2c182892a84470dec03281b71d6508665ac835d16b5083608889a4802b178400a40c5841a0312015c651009600aa0d1c2f91d11067e2e086110a1633b42e0861505f239046bb80c9087a101c0cf8001034610f420380c90b8235dc720861505f2067c00086110a3e10c466785fd043226b444588c912aa26044c689970a9606f411f83810bb20fac23d8320843310f420380c90b8235dc720861505f2067c0008431043218d44664219887a101c06485c11aee390430a82f9033e000466782190c6a266a10cc43d080e03242e08d771c82185417c819f0002086431a888e8433101c21e80c90b8235dc720861505f2067c26680010c2214342828ccf08820e5c0ac81990606088c1ff82190632191c5db419f8c22147c30a82e9134a3a9c4a989251d3222244c5897f0f7e08fc2d885fd08f606f40ac83eb0ba6024c047864f06561a7436086a71a5a06fc16b826104ca067c0838682864b09c416043218b76199218fc10509650c66167867685bf0c6416f892a863318c407482ef11150c1e318897485ff0dec059859885ab181c11842d193ba251415588ec859f0b3c4c8847512f50b3e237846913090b2e06b886681cb03944cf403d807a15f215ec533015215da15dcc6f1bb90ac6158884708ca2132128c5810576041449c421384260c2412888248573045448f42b5874e355466b42b188d211b44e342ab820a16d411f82ed0c1e09b43af85011af90a9617888ae8547245c0788954853f08f434a42978c6a20da07cc0f910690a560828582852711bc148c46b1095026604c831e810b026404240818132020201ec09900790a3604c8292850f02642bc41f5813207d2141c0990cc509f604c898884eb026439b414981320522102c099040909c604c829e84df026421b425b8132121a0edc1db11ed03160628c7084b3143428a857684af08b43a242379356241c0b78928846320ec116c295106d087e37c8a2084370c2c483421588ee272a109c825060e206a103c36b040d024e2dd8092806f167401b420f8bc20ad2106c4f70811062e2dc818a8133166c28785070132189c3578577018d081e1cf80a710ca080e68083e08133143c2418507090a1cb404c41f185de08b20f5c79d0f220bb43e641e9836209d20efc1ab0561076e4b281111231073e4078837056e205a0dcc6291cad069e6f78610832b06543a2418d831a22ea0cdc9ab11960adc48340c78b921204063402d805e00b453941958b9e176c482400f801e0eec1e08af48327249c15b88f0831b255415b88f480cf019c4b2418982b214ac0f3417d8c6a25520bcc8bf12ea0adc47c416d8dc60f820b5c16b08d6119c4ae416b9d56257a07fc99101fe262a0b0c8c311fa0adc4c640618bc20182015c5eb0ca239f41aa802a82bf262c31b898c82af14dc1d9411992d60d0c4c0411591fa25b4088898c821718d44ba40ff8c6a263207ac63512c903c64a4811111e903be5f884c4816b137405a40ed8c622632075c321135503a6318892681b318c44aa40d392d2032e3188964818f03bc4d340c58ee21dbc71083ee8177133440140b586a21942059c50b0a2615da058c4bb184902460ab874f012102be0588995069a2692056c26f058d02a627184e100c9029618489168147203c41c82ed1039028601280e2813f21340788850812b16d42d985b711b1024e23d85fd047e322462c408f8bfa0b2a043c2cf0e9102163018cca810314e4659407180e2269203cc24702c101de4d28903056e231a039c745123e23f405a898c80e30d044b9406f96de37ac5cb406986f615fa033c8f7056e22f2015c1890055015611a806480a708dc03240518a16144c2be404d9a1e3162021c1150c2100f6101820d0a3900de2d280c480670e3c19240278a360e32004c00918922adc1cf8c3a80372a5c1d083a3180100260048aad073a2aca004c3a1074630da003c0a3013e2aca000cd6b0002001c3a8810d0ac616440048e8b0886391c04d83770b3234c4285820b093e18441af8123011e02c400d83a30995002e40e8807101e1cfc4184009800e0004636841b0ea2179c2c8810d147235ac2b4809b042a3354105811b02460ec407081250cf2002408c80530016006c0be83570125006e4ab80138c6e2552005c2c107620d942ba84c91a6621d44ab400987620d7c0478621001603e401e80130ae20022009c3b1004d002e047835f076230ac07c80b1007a002603b8b6c800f002400585690002046c179823919aa369c1a5853d0b3a173422a80068013004c000841d083615a46b5800b00120ec408d86791472382407c801b016201e4148845915fa2dc40958b98803730ac5e6829680170004091801b0016129200dc00100163a2c08d81250036393413e401b8c2a) (q (ReplayFast.packedGroup 6 0x1c4438786431a1e1bfc3b489470826097c190401d80d6056c03685bb088a020c246801d0ebe00c44da834b138a26ec176860e8063007437e815b0106123c03685bb028a25e200ec97900da056c035808301a20e04385848f02aa1234018823f03aa16ec245847b0bf60f9c22d8721191a193c08381090296060c212831b003a103c38086ff0dce1d946c780cf014e399440282dc8307052c036815b00d6020c068870b191a0424083823f0b7611ec2fd83e70c9e1c8422d8381091e0554246803103aa122c00e840f06de1c0437f86e70eca363c06780a71cca201432a86d10c760c6c1dd84ad069d052e1a5806a81a30d2c2dd89b507ce123c2468445138a26ec176860f06a61d92041c08307ce25e2067c45f05da0c82041c06d00d6020c4bc845b0315020e22289b50696271429389bb05562112035c15b00da16ec23d85fb035225e41f381e10fba1f6444d89310a56056411f82eb037a0a740a58d2d037e079c0d080cf00d6020c068865504ca0fa434986ad0d4e041c6878c6b0c9e125436683290c76135c147818282970bac11f815907ce16ec34e86ab011e09842f889c2819f06f4175823f02b214ac1f385bb0c9618f432a86890542033c15a81e70d3a1a6c37d86ab011e31ac13082d70d9a04241428183092a052c1948638830712bc0c142b580d6020a150c1bd05d608fc0ac852b0b760fa42c2810901050a7626889c280d70bac0358385048d07864bc83e700da116c0f0827982b2062a0f0c1a910f6056c4bc88af0986131c08888ab1c0221ca0d4c95912f2056c036848b111e00ec4d782f91d1218fa0a8c46902a1056e4bc815b12b106761f18d8c82b7116c1f381a880db233c46e845b07ce06a446e88cf00da1c04245864104f105161f3845b081d01b626188dd0a52116c19683811a1e1b9c4a383a51b1e0674053836f02b601b424d8df30289056e46e832d0a521b9c6c7838108b60e940538d0f128e056c245864108f616841e78547077e23b41ef85a30dea23bc32982790dfa1bfc3858765080a183c0f08e6484f30f9c22d8e8c82b708bc46e4145828a126c0ad424787ce06f411f83e905ae1b0c3628d0f0c863164206844e83cb18d441a417d82fa25620d1c2f9197a07940d1897283cb042c4bc81dd85f21d0a062c46f0189053e2d785b10b5a236207ec1b7007902be07e8929029e369c68283030a7a16446b584211cf6395c00080ae82d339ec46440fd924e181c07e816907e224620b4c14f02d211cc40e4169877210846d385650c4e178c491881d0b2623c41a380e702d21cd40ee81e509862484299857682d3174c384842c81fb249c49480fd029e369c40e82b511e103f60a78da701fa0ae20a7cd23123903f607e8929087a369c07b891f103a23c422f84691b7903f60b48411029e03f20b4c607080611040c88592829f0fd412d80e101ae012414e8ced0396091c0b4850b029e09e438982c4853b038406b844105850a1e29a8ea91a2206d43b681ab1cb909f641b8309124d09366d0844d07022522111c98b08de20d20e8c8f9123605bc4ba4117822e372a0d2c2f500ad005e00b8222804f005c0134191802e0cba0bac017057902a600b80a880ab005c02a4053802e014a05bc01702e9022600b8378806b005c01a4065802e0a1a02ec0170ae5016e00b8088809f005c027404b802e0932024c0170a75011e00b8518808b005c28b403d802e019200ec5290541005e00b801d0f8206943ea401d802e1f043e28001195a14142aa86370c221f3200bc017003a1f341ca855b0aee156c024401d802e32e402d40178096011402e80b70322155c00b8ccd03fe393413e800f0bce045c08f811d0c1a011c3d2877b0f32074410c40178aba38c43da80171c46130c3dd87b107921dea00bc3110aba38c43da8017003a0ee41cc85570c02369c01e853305760b4c3e2877b0f3a0a743cc429588be0a52169c7f512961dfc3f8831118de369c2d9845f0f421e3474e879a857711ec23e8800832302dc02dc05b0fa902de18187cd0a6a1f1425c876d0f221ee4670834b0f3a3a4c3c4405d83221ea202dc6310f890126025804900b601743b684e9016e1302007c00f0b4d036606c895883ef18c44cb41eb860e25e20e2c47708da27e20d5cdbb06f632bc0d585e90abe37440324197918223ec15b8980829b16f427f40fd810a180c20083f11ad638fc1b08e4d0202232c49489671306065c11f85fd0002269c6668cb9135616442ce85e70606370c192819b05a61b046048b4d08e6108c4318d510b622052042c0fd1c7e07dc04289a7000203f2042cddd03d614ec0e2808506a103f60fb81eb1bba0ba40e180fd134e02140a640fd83ee03f42f741f79bba07ac15d82ed069a249419e82bb05da0d340fb892486a33774174814c869b0aec1768586868715341bf83d5078d07de1748ddd03d6053629d8147838a051c2ad8de70a7208cc6cc814d03ed0cf604281c50a750aee15d84a7118d0cde45a88cb01460cdc4638633067a233469188c08683369c1ac4337916a232c1a088cb068622f430680a308da22d4718833711810d0e45a88cb1bba1cf4051857b08be0d0c4608cc906810d0e4658469002a22cc0a18341812e2a3219ec4690c6623343068337802a369c45940038bfe000a150c3e70702358a00ac10507d6090418280150c16) (ReplayFast.packedGroup 6 0xc026898d01ea0e0c055895508da048449382f918e632f44cb81d712e9048605b8003009a263407a8383015625542fd854d020a06f4175823f027e0cc44cb8ccf12e902ae6558e411976385c63185bf12ea249c46482e9132e0414123404d81ea153405b8e3d124e39ec3b685fd037a02ac4648997047e04fc1be837f12aa150463181a70202048416b83b50d860c9c026413f88f614940fc85030ae21bec40140f5800603d44c680b7021b34fc08f86d281eb03d4237846912ca26b46648980821702bc49640f581ea02dc4b28927029625541c0810d135a152c13e813f13020544708819f02150546321847f0eea241420a8143997e267a09fc15118d210a2086c14b12aa0e0408281431992043448289810606039c09f815081eb03d405b8965133e35ac4d6814b0a9605f403a89ad032a068c48240f5816e36ac0e480f519aa274a0e4c549016e33540a5874502fa24142ef81a386160fb40d1401588d217842fb80150c12071a05bc569018e348c2b48001018d00e60e480391c7e36cc18a40398072000a03dcd43061900e601c807b1b660aa203dcde90e8900e63ae8c91080201ec08d80b7007201e621f803c8073324462f811b1a861d742858db30092047c03c80390c2e021205bc2c5058206bc08f80b68397076c4ad41c9818232420e3c241060a0fac27e815107d6353a01ac40708e611b408c82b90bca37a4648875d0e3e0fec1818101054600d4057820906b106fe17a811b037d04be0978133158906fe122835a82572e04572812b16a506e65718c1302722d420dac1bd047e11ec2fc812d0a05064611f80bb037a0bac743418788f60cb41c08529037a0f9c2fe822b02b2024c39281c90c461912017c0fb005d05ce13882c4822705cc165403f836e07a2017c03f005e1f4a001c003030e044c0648834830f20e408988350006110441b82310aae061c6668d6b0b3e20cc01e81751062131c0298807033a203c07082270c3a15fa029c0531479061e08988350aae000c2208839011e20bc22f882700aa33ca089c837063a067c001408f8016104407c8003010f33b4220850b0321002e089800305aa032441c40038006002c118403788fa153c2eb80870e39000e3b680028033012401081cb1ce2061c289875d006e114a001c003104e20ac418834b100e006441d8411105e39ec22d83e704f2203a00cc003104e20ac418832d0696201c00c882d07ca176473d880f0456024c392881d0e1638f4339882e8033000c413882b106211ec1a588071cf6203c11586fb00320a5c41a40198bf20d2c40385310a6a0a1c6708829103a154c1bf81bd0a05000e001883b001720ac0058da7102d002e66a881d022220da001c22d105620dc3b68831003220d47448cab07120ba406b807f0006203c414800b107606d4417808f05f22072047c46b07060f9c2e7808f0d3a1c3c3b8834b08a23a9440382cd0311002e65580d71d12155c0dc8cf31c460c0c0f784c305f2002a00cc76d106220ac41b8225052e20ec2088cab18c620bc2c880d707ce1d444148d23105a119400c883319de0d2c17c8303001506d6116883703ca15041c58e891bf604840d341b1836220dc237898c836318d411140cb92d2032c4b340ed81da26420d4cacb02722cea045c161079a022c4af41a1856225b20c5c46108be25b20c2cbf7169204e456d418386662fda0b5c27304f6090c16240d981b2255a018c0311695056e134881682ab14e40fe414f8afe031a0a5ce410eda10d205ac0b5030a00f20a2c2f5048a1b7a011c023013904b637d86ab100617cc10e4113906e079441d410f8a5a0e0414a401d880e0072076c0ed131d04260a78618820f17ec10740d181a22d745c4812d1831034619a8b8502762cda067c37b036215aa046c37b0c8d020e0b5896880db0ee4046403998322d5c09c8ae880632ff409c8adc805700ac00880310a6e0ebc02880b3036a0172018c02b12f200e403683270062049c6314031806211744d7406d805600442458388806300c4466403980560044245828a806326bc01c888e802300440188cbb005500c6018892a802300c4495802b004e0044293806d119a25e40838101021222b445080cf0706020c06841098202149c178826d070625a2083cdcb0e89033e1c182a504d9020e6e5805702020ba4136401180da23344bc802b1412275400880271162372c080886900ea323c50387111a1e0882008c9150022282a036c60500560a0c466848b12f219040368107055e020c31b89ae810722bc5058083019d041e1f3847b0bf603444578a0b12260564178845d047a34840ce8e370986020c6dd89f081a30f9c23d85fb099a03441ee87250c6e200c45840d190e62454067c45d033901b61f3847b0bf622b450489a508ba36340ce84c70eca280c1ed82af122100c646689a9047e00c444789ad05d606f405d872518d6369441d403190760d2c16489790062148446689af00d71174155403192f22824293845d05a100ae4bc801d80d601b41f389590702116c1a5801d038e0bdc0158031191a04046ad824b0e8900c6196871100621b9c36383ad0a722822015c06b003a043c17b81c70696256422d838107ce056c261806d09161d141258d5b0202044c646871100621b1c4ea853900561ba450440838f5a281200ec01d125500c619685bb0916)))) (q (q (ReplayFast.packedGroup 6 0x2bc0d0809f03be03ac01a81ca813f002410c80b10be6028421389e1013e071408281e28143054c60f407781ae38646ab82450f0a0c3c286849f0225010e6d3804280e3393428d81070646355c12d8042804b000414d811b01c2110c723837b0192031c08384568003049408d829b0172028401280e3088200f4000807102363312038c3b101a100061d880a303ca177400081ef0176002406c400183ca0ec40008071017a006c6d38076817b15ec0a540718aae014a012c29b004a037c05e82f30886391c1bd8d6f03ca070c06480011b4e14f42c8817102aa01c205cc0b902360a6c1d880a11b4e034600580d9059e0022064c3b10016031c06c8167009a0022050c2a70142012205cc01102360a6c05c80c901a2011c726831481a30b040688183032e05842348c1b17122a8c6118103040d034616083b1039e006c5bd8bf517ee111c41f40c981a20b04008800b039e0b8465c80c917dd07e60e38211116507d6008897e809b00ac026846d01a5039620380e483e30dec01e40ed851a0c52015c02b01d90136015804c819700ac06540d9805603620a7c02b029d07be01585ee810b00ac04241eb80560cda0cdc02b033507a6015821a81f300ac07c41e780560852075c02b01d5028e01580a283cb00ac6ee41e180560dc20efc02b0565025e015809683bb00ac13141db805634aa0ecc02b1331075e015888c839300ac4ab41c78056241a0e2c02b13dd06d6015893e836300ac4f141a7805626820d1c02b1251067e0158966833300ac4f941918056260a0c3c02b135d05f601589d482d300ac4d3415b8056263a0a8c02b0601053601588e0829700ac4e041478056229209fc02b13d104d60158976824300ac4eb41158056112a088c02b1355042e08a8e5302223354085411584fe16d42038121026a000c25a8114826b04842ab860119aa35ac65c8825128602bc491892d0a6e07d4668858f126d04867188980822338c44c085b519720c0c1208e311ca633342ce85e3022207c4171888b05d235240a38048822309fc2308c5d1c9a10044a58841137a26c465b8361092103c62da80f10056095c48284b501d903c648282410056108412b80b7062a24140738111120a02dc090860d01e21d12090c2df05c504460158d7b01b203dc2308b6081e300ac10985d9002226942da83e509de0b9c22e876f01e2352407640f1842625440ed40e58c621d1409083e50ba604d41ac8d6b022216d400885f700e203946668e53197211f42cf80f106061a1c230843b09de07c438188ff05d20f4c43841218222174c1f280110242240c09f82ef18de21c209ac6310e8a04d417685d307ca04fe2da8011022a01c422e855709de0c0c316413585da00442fb81211ad601c40728e53029a03c43b2832a824318c43a240c78056031a086c5e71999027e6d38cd5013d02ae01580aa821300ac11b40f58ab633cc11a805c81930afc48140b784d2056c1548908812711f42a785a08057024c449802a812700ac2b28093005632b40088e7b0eda269405b834b0822369c48185d5057e032449285d5016e17f407a898b038e204c215885c81eb237c21589e6819322a44068879114617ec0e340a59cfe077c274409383ba00ae0cf802b1cf604343b6834b01920ba417c8093014a22044b788bf12ea252436d891b07023a4c30f81b4814b1db41a5810d1cf600ac064809305f2000c174846f014a1c8438a8ceb0b1208bc49040a5922e253c4aa88bb10fa029474940938eda043473d802b033e032404981270711024e17c8011069604242fd89a5118e26544448973124a173c23d852b07ce08fc7498187037a024c30f89530cca0c9c2a0837d075d0326008819f00560434222876d18c63a240d8812112e500ae73d810d0eda00ac06480f4824300444a9822f132900ae015899a82330414237858919e20932086c10d131a0d2c3b68119060639ec4618991130e221431a898b0a6a338448f873f0ab6329a08cc119069604343b689910006263448f83091cf622144c38e931185046617c8c50820f014404480b28037006c54d8c0281eb00444d440bb88ea11bc4bd40b78b5a16c447240ab83d625da047c1b70589013602681c5139a0a4c4ea404d90b20a44434404380e2004605b808f03ba02dc02680110086023c07a876d015617ec1a580bb020e22d445980031cce17540e388c0820f17ec0578d230006041408c819110e2041c44141198bf623fc4be81078baa071a07acda7011d02ee2d685b1118902ae1a58411110a230c3b681d9130e077448f82eb047e102c6d38160811f013431a80b7011e0d2c447408f8086013431a88cd002202dc2b4876d133633dc05d87250dd602ac4c88e3d011e24ac0c88e93020204d40988db1068625a2055c47b119a148c2fd8381005632f417c892b037a06642b68644808739ec05b4011816e39ec05b834b009a18d42b4876d008605f4466888f133632ac7208cbb0022165c49589911ae204040c8404383ba02ac021800081570d2c3b680f5099a041c05582e918c61b8418183aa820f17041a040f58b8224844b781111b4e23fa055c5910ea217042d48411069611ec6918da70c56000c08c82b9060602ac4ad8881123615341c18248815711a40ed80ab047a041a055c3830a9a21c412488f0809b02dc026834b1115013605b8169016e) (q (ReplayFast.packedGroup 6 0x1a44b4409980d22792048c069030d023603488cc811701a4453408780d2223a042c06913d501e6034899a803f01a44bc4017802e007c17882ef117101ae008814a80cb0bcc008806b007901262848511015d008e06883b68027072406c8013004500e66f380e31bb500861bb803c8033087c21c400f850204ba004c603009210040108011001e002401c83fb087a01943ae81150a1602a417e84a302c601e2004c401001e006419d801100d2020c0248021013a000c18b810708ae047406580d9001202aa00cc0110031003e0088147023a38ea004c00f0011020e00880fe80d3004401140438e8a241431881c68047335407c8001004603e46828069019203746b5810d011216442cf859d163a03a4082820b00aa026c62d8107025e391c6948043023e0d6c01381e501162fd419f82b117ed010e682820b01ee000c0f0804280f7035c06a803c8047032408180f9020e02c4056812f01ba35ac745808d0b2216740488a5b02fe008c33d406d841602b201dc03b119101a606486270b3a167c2c8810d01f203dc726811b023e0d6c0018cd51a0a18040138085064a2d2462e8bf7027201ec56d4067966a2b22030c06d010501765728bfd02622e02018c031027a04ec561404799aa01c201dc99702b2222a013c02702c2004400c803a804f009c21e803a804f00440cd80a1032e009c023874505b203d406c4047802201a407a818c807700ec66a8087002200ec064817903360b241ac823f195a065c072810b120900ee0e7817903361d14318803b00ba027c07881610072065a01dc19b0e8a06543188905012e073c0088179008e11240b08039032e073404c847501b2018403380eb014600ea023c19b0e8a18c44828097039e05e4174860d018a011c0b0408783260d6202ec17903360d6402e819280c308f40cd80a10bee0c2c24b87710ede1ac43828ca91b92058401c819701a60f9407380611aa233942178997133e05ec1a280db097d0066043801881db03b400c414b83820062086c10d0031042e085801881eb03d400c4107820e006205ac0b50031014e02980188293096400c41479bf600620a2c167003104be0ba8018824b1e0c00c406b80d60062091c157003102ce0598018815302a400c409981320062028c05100310206040801880ab015400c4113947a0062087c349003104165c68018820733cc00c40ff9a92006207ecc6f0031013e027801881f338c400c40ef98ca0062075c275003103a6668801881c7052400c40e19ce6006206fcd1b00310376666801881b7136400c40d789be006206ac4dd0031034e2ad801881a3156400c40c98aae0062063c533003102f61198018817308d400c40b18afa0062057c577003102b62bf80188147159c1c88603018e07ec29982050af902862d580a0804f028c0cb81cf004e025c66a8744804f11a40cd860b01460fac0568027031a0e9c03487450c620a7c48240ad83360bc444582b703f101a666a8068814316dc4644069814601a471880a1032d028e0cd81eb05da064a050cd050606066c0e78469021e02ba047c9810e8a01de318819080d3004400cc0c71a4607d4034801901f205a406380151b5101ae2ac82fe8053017c12840198032057c0b44019818e0064636807700d609fc01485e301ee07cc07c897f12c612444ce407780ee023c69189f6811f186c07f807780d609fc01c406b80d6243c6d380fe80d7006448180c70bce00a62c58626803325cc063801902d201ac66a808f00ee25042a28049005235ac20183f103fe0d844918935068e310c23089170716035203bc0771a09023e66a8d05003224ec03bc31300ed01ae00c806b12fd01de106890280d705a407c85b500d212d46d4406999aa249202ec10500d60bb411f84f309e20b5c6788404803b27644f2801d13d501166ec8110807707dc318803b111500be22f819c803f051c43b82ed10dd005e0da814705d60532005c6611809001600b800b000a007c017803d09b6031a017c069018d007e00b800b000a022402281b3087e0ddc1b9800119be05ac0b281ed0145005e002801705f6337a00bc0170016053a00bc1b703e1002e0058d051a4600043008005003e06cc0d782170c4e16442cf859d04f60c92005c00505f6036a002c005035e01dc16380d704d6005c017803d06ee110421f82670156031c005814f00ba39dc0b3868501b20a240108009013a003c06981e702f9003e007847708e611840cc402f800a06bc00f4005800a10fc022803d036e15fc00ccd23018d001605682c104aa0b140c78e0b08862c74050808f003200040a2800501ee0c5429e859f0b3a10cc1c9845501f224944c58105005e11a44bf402f97262e6c59e8b07150a029c1b7802e815b369c0638019053202b40a7806901f902b604480450366337c133837713ea10cc051c0490191006668280ad0146022402281b304720a0466f826706ee0bfc121843300320322051cd05014606dc0a740a3814601a401e40ad963a0284051cd05018d0286047857e813f068c074892a80ef06bc056407198de031a037c1bf1b2500ce0778032808701bc09781a8806b1624184831e804b19641b7816c8003048c092811b004a28e4000829b01ba03842218e4705e60dec03b8e4d0c02035c1d8807102fe010c6668557197215dc2ce85e70a7205cc15180090036) (ReplayFast.packedGroup 5 0xc200ccae517fa04dc0608b52802f095401382c10016004406880e9029202cc02480e1028a004c092808102ee00e400d400d8012013402e400b802202a4008800b00e2005c31884c300122634445802303ed002e03880170016130c12a819f03ae00bc00681910012044401585cf0052076440187250ed63a94181800303d217b403a801d0032069a006c011005e005c005819f0aa601c40eb84c30bb211c4019815b0ec20c0c31287731a1e1ccc40184a9001900ce00880170016067c017807103ae130c08885b1006602a40ec403387d60e0c23885d90aa617e423d88030a561c94385876b0c8a193c71c8951037608ec129402f8016005c12a807103ca068c0cf85530012044401585cf0b1a000a00bc01700e2021a00bc017014208fc12a80e30122130c0ea852f037a0544051802900f20564096805909261a740668d790312040403f8128805300440544017802e039c08b80ca802f028c0088091088a011c04382f10016026c2db84c30052018404e8581002d00a600880c90122011c04382f10a5e000c0e980ab0b8e01e4011c19d08be005e07a80128017002c0098011070e0344027400b8022095400584210736020c068837b030200040018053019e008c3248469005500360ec80db034d002e008800304aa005c01780330026020c04880d10582009c014800d0086002c035802280870244237815a805f005c12a802f002600ce160802700220e1c39e80eb021e079405b815117dd00be00b8011010600ac22f80fd011e06ac021823d010600ac2db80b101aa032c01486310156267c44583e708fa362c6c640178112005a014c43d00ee260200bc01101a2130c07780170206037c21e80c7032210f44c08013010600a43188099005e022a014c13f0c62021200ec24b03020ab200bc0170022037c0288011018e092c06880b5079604540528064802f004407780d10206037c0288011018e004c04184c304aa000c0198017003a02ec0258095005225b419c89de8097048409f836d036100ce00880c7010603440d58033022a008c12e83cb014a093c025814100f9029600883750bda031c284826f014903be00880d1022500660bd801881db004407740698056116c055404380d2010a030c06900c1023e034808e803b01a400e407180d201c204fc069013d0136034804c81d701a407640e780d2264205bc069016d00ae034802a815701a405540e580d20742071c06903dd0376034831881b301a408440d780d20b6a06ac069032901ce0348072819701a43a240c980d20802062c06902dd02c603481da815f01a418a40a380d226b2050c0691255027603489848137))) (q (ReplayFast.packedGroup 4 0x24740628980801f001c004806f00e6032c0058631120a249c00a8002801b0024003806f00e6032c005843d01ca1124001400b800e0444005843d026a003403781dc801b001c005843d00120784048815b000604640d2809e8017064400180910012056c0038035013e06940374007800e025c04640078022002c056805500120044003800b01a603a4009844100d1001e008800d000e003c3988056801f00440058019002e09540a881e5184e2fd42f980d3001e04bc01d8ba88033095466f4017802202f2007c011035a00f40078c52801b002c05640078022001c006800b00d9001e0068255004e0b0400580170006002405781cd000e2b945718ac9088e00aa003c011003203cc06182e5024e006c0998c0f1826305c54e800706de19a4101871a803700445bf8a8316fa2e0c05383a1004a02fa00cc12b0266019a00bc011001a095401382c10016000c06b80af008e047408d80c10372061400c8017181e305c54e800706de19a410180be80330044016800b04aa2b845738a7115862af41b780a7074203ec12f83e1159e1bdc721804115a1005e0608139169e0f0408e80c1037229ec11480be801b004400580ad04aa005c0068027058200446f38d2f024602e400980210035003601382c1003200340014019804e0b0400180190182) (q (ReplayFast.packedGroup 3 0x4bc21f8005000209da004c011000e000c1748009048602b4054807b007e3972004c00700de032c06c8011000618c407e80448007004407a8007001a0694004802b0016003c2d580030842004c00480dd0b01003e001800d0026002c29680070012028c4c6892708ce0b6402f8ca10b66265c055871100b603b44458015133d000e0068013001614b400480b10006028c4c0898d124e10f41c089750b6a0cac0ae81e307ce1d9c3b28965006e050a001c09f0012003c015800b0b56004c2968009087a062c307875f0e16005c00f8e110005005e318800a802b06f4049400f801618c404e400d800e01bc006800f11f6) (ReplayFast.packedGroup 0 0x8800900aa0044038800900060ba400380630502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21016 : (runProg 6 (evenMask 217) (s21016,get4 s21016 0) p21016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h87 h96 h104 h110 h111 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u108 := (R (R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112) u128 128)
  have u76 := (R u108 (R u80 (R u68 Z590 68) 80) 108)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u78 Z788 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z799 78) 80) 112)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s21016 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4676,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1156 87),Z5862,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u121 Z2126 121),(R Z7706 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z249 u14 14),(R (R Z5117 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1346,Z6762,Z1346,Z1346⟩,(R u57 (R u53 Z2525 53) 57),Z3443⟩,⟨⟨Z599,(R (R Z5438 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1548 u96 96),Z7051,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2735 53),Z3712⟩,⟨⟨Z941,(R (R (R Z5622 u32 32) u96 96) u124 124),Z941,Z941⟩,⟨(R u53 Z1879 53),(R Z7350 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z2911 u104 104) u128 128),(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4971 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1181 87),Z6189,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2189,Z7752,Z2189,Z2189⟩,(R u64 Z3221 64)⟩,⟨⟨(R u4 Z340 4),Z5147,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1375,(R Z6842 u104 104),Z1375,Z1375⟩,Z2608,Z3547⟩,⟨⟨(R u78 Z686 78),(R (R Z5515 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1700 65),Z7126,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2754 53),Z3756⟩,⟨⟨(R u4 Z989 4),(R (R Z5645 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,Z7514,Z1939,Z1939⟩,(R u121 Z2942 121),Z4388⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4999 u79 79) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1248 57),(R Z6470 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z7821 u104 104),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3331⟩,⟨⟨(R u65 Z424 65),(R (R Z5343 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6899,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,Z2665,Z3593⟩,⟨⟨Z731,Z5562,Z731,Z731⟩,⟨Z1763,Z7228,Z1763,Z1763⟩,(R u117 Z2787 117),Z3823⟩,⟨⟨(R u53 Z1043 53),Z5703,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1986,Z7586,Z1986,Z1986⟩,(R u121 Z2978 121),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5048 u79 79) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1310,(R Z6614 u110 110),Z1310,Z1310⟩,Z2365,Z3386⟩,⟨⟨(R u78 Z485 78),Z5388,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1496,(R Z6986 u104 104),Z1496,Z1496⟩,Z2704,Z3649⟩,⟨⟨Z892,(R (R Z5602 u32 32) u96 96),Z892,Z892⟩,⟨Z1817,(R Z7261 u110 110),Z1817,Z1817⟩,(R u117 (R u87 Z2845 87) 117),Z3874⟩,⟨⟨Z1093,(R Z5793 u124 124),Z1093,Z1093⟩,⟨(R Z2056 u48 48),(R Z7667 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z3015 57),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4909 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1161 87),Z5871,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2143,(R Z7715 u111 111),Z2143,Z2143⟩,(R u64 Z3170 64)⟩,⟨⟨(R u78 Z262 78),(R (R Z5123 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1350,(R Z6803 u111 111),Z1350,Z1350⟩,(R u121 (R u117 Z2551 117) 121),Z3481⟩,⟨⟨Z619,(R (R Z5442 u32 32) u96 96),Z619,Z619⟩,⟨Z1569,Z7066,Z1569,Z1569⟩,(R u117 Z2739 117),Z3722⟩,⟨⟨Z958,(R (R Z5627 u32 32) u96 96),Z958,Z958⟩,⟨(R u117 Z1903 117),(R Z7359 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57),(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6262,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R Z2210 u44 44),(R Z7766 u111 111),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z353 4),Z5168,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1386,Z6854,Z1386,Z1386⟩,Z2613,Z3564⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5519 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1720,Z7143,Z1720,Z1720⟩,(R u53 Z2759 53),Z3778⟩,⟨⟨(R u68 Z1004 68),(R (R Z5649 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1949,(R Z7527 u110 110),Z1949,Z1949⟩,Z2946,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5008 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1271 121),Z6526,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2316,(R (R (R Z7837 u104 104) u110 110) u111 111),Z2316,Z2316⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6921,Z1447,Z1447⟩,Z2671,Z3601⟩,⟨⟨(R u1 Z825 1),(R (R Z5588 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z7238,Z1787,Z1787⟩,(R u53 Z2807 53),Z3837⟩,⟨⟨(R u117 Z1059 117),Z5721,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2003,(R Z7637 u104 104),Z2003,Z2003⟩,(R u121 Z2982 121),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5056 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1319,(R Z6642 u111 111),Z1319,Z1319⟩,Z2414,Z3413⟩,⟨⟨Z514,Z5407,Z514,Z514⟩,⟨Z1500,Z6992,Z1500,Z1500⟩,(R Z2716 u124 124),Z3677⟩,⟨⟨Z899,(R (R Z5607 u32 32) u96 96),Z899,Z899⟩,⟨(R u4 Z1828 4),(R Z7275 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2859,Z3878⟩,⟨⟨Z1107,Z5805,Z1107,Z1107⟩,⟨(R u57 Z2093 57),(R Z7676 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3039 121),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4944 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1167 87),Z6070,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2159 u44 44),(R Z7721 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z281,Z5127,Z281,Z281⟩,⟨Z1363,(R Z6823 u104 104),Z1363,Z1363⟩,Z2581,Z3498⟩,⟨⟨(R u78 Z632 78),Z5505,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u87 Z1594 87),Z7107,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u117 Z2743 117),Z3738⟩,⟨⟨(R u4 Z973 4),(R (R Z5631 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),Z7381,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2930 121),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1209 87),(R Z6378 u104 104),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u108 Z2223 108),(R Z7799 u110 110),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u1 Z392 1),Z5192,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z6865 u110 110),Z1391,Z1391⟩,Z2623,Z3575⟩,⟨⟨Z719,Z5531,Z719,Z719⟩,⟨Z1735,(R (R Z7167 u110 110) u111 111),Z1735,Z1735⟩,(R u53 Z2763 53),Z3787⟩,⟨⟨(R u68 Z1012 68),(R Z5660 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7554 u104 104) u111 111),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z2950 57),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5026 u79 79) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1279 121),(R Z6546 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2321,Z3372⟩,⟨⟨Z456,Z5367,Z456,Z456⟩,⟨Z1469,Z6960,Z1469,Z1469⟩,Z2680,Z3620⟩,⟨⟨Z864,(R (R Z5593 u32 32) u96 96),Z864,Z864⟩,⟨Z1797,(R Z7244 u110 110),Z1797,Z1797⟩,(R u53 Z2818 53),Z3854⟩,⟨⟨(R u117 Z1067 117),Z5745,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7645,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u57 Z3001 57),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5089 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1329,Z6720,Z1329,Z1329⟩,Z2418,Z3420⟩,⟨⟨Z535,(R (R Z5418 u32 32) u96 96),Z535,Z535⟩,⟨Z1518,(R Z7010 u104 104),Z1518,Z1518⟩,(R u53 Z2724 53),Z3686⟩,⟨⟨Z911,(R (R Z5612 u32 32) u96 96),Z911,Z911⟩,⟨(R u68 Z1848 68),(R Z7288 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u64 Z2877 64),Z3883⟩,⟨⟨Z1119,(R Z5815 u124 124),Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z7689,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3061,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4957 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1177 87),Z6142,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u108 Z2176 108),(R Z7738 u111 111),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z306 u23 23),Z5133,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1368,(R Z6833 u104 104),Z1368,Z1368⟩,Z2598,Z3506⟩,⟨⟨(R Z651 u79 79),(R (R Z5510 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R Z7115 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2748 117),Z3745⟩,⟨⟨(R u4 Z982 4),(R (R Z5641 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1919,(R Z7393 u110 110),Z1919,Z1919⟩,(R u121 Z2934 121),(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1234 u72 72) u96 96),Z6454,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2235,(R Z7806 u104 104),Z2235,Z2235⟩,Z3317⟩,⟨⟨(R u65 Z415 65),Z5331,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),(R Z6879 u110 110),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2649,Z3585⟩,⟨⟨Z723,Z5542,Z723,Z723⟩,⟨Z1755,(R Z7182 u104 104),Z1755,Z1755⟩,(R u117 Z2783 117),Z3801⟩,⟨⟨Z1018,Z5685,Z1018,Z1018⟩,⟨Z1977,Z7567,Z1977,Z1977⟩,(R u57 Z2954 57),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5034 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1300,(R Z6590 u111 111),Z1300,Z1300⟩,(R Z2346 u110 110),Z3380⟩,⟨⟨(R Z465 u14 14),Z5376,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1473,Z6980,Z1473,Z1473⟩,Z2693,Z3642⟩,⟨⟨Z882,(R (R Z5597 u32 32) u96 96),Z882,Z882⟩,⟨Z1813,(R Z7251 u104 104),Z1813,Z1813⟩,(R u117 Z2835 117),Z3862⟩,⟨⟨Z1084,Z5760,Z1084,Z1084⟩,⟨Z2046,Z7650,Z2046,Z2046⟩,(R u57 Z3011 57),Z4509⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5111,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1338,Z6746,Z1338,Z1338⟩,(R Z2425 u48 48),Z3427⟩,⟨⟨(R Z545 u79 79),(R (R Z5433 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u78 Z1536 78),(R Z7025 u104 104),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2728 53),Z3692⟩,⟨⟨Z916,(R (R Z5616 u32 32) u96 96),Z916,Z916⟩,⟨(R u68 Z1860 68),Z7341,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2907 u128 128),(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨Z1125,Z5837,Z1125,Z1125⟩,⟨(R u121 Z2119 121),Z7695,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 (R u53 Z3116 53) 57),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4704,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1157 87),Z5865,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u121 Z2128 121),(R Z7708 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z250 u14 14),(R (R Z5118 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1347,Z6768,Z1347,Z1347⟩,(R u121 (R u117 Z2538 117) 121),Z3445⟩,⟨⟨Z614,(R (R Z5439 u32 32) u96 96),Z614,Z614⟩,⟨Z1553,Z7056,Z1553,Z1553⟩,(R u53 Z2736 53),Z3713⟩,⟨⟨(R Z942 u23 23),(R (R Z5623 u32 32) u96 96),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u53 Z1885 53),Z7351,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2917 57),(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4975 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z6202,Z1182,Z1182⟩,⟨Z2202,(R (R Z7756 u104 104) u111 111),Z2202,Z2202⟩,Z3228⟩,⟨⟨(R u4 Z341 4),Z5161,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1376,(R Z6845 u111 111),Z1376,Z1376⟩,Z2609,Z3548⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z5516 u32 32) u96 96),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u65 Z1703 65),(R Z7131 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2756 53),Z3763⟩,⟨⟨(R u4 Z990 4),(R (R Z5646 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z7516 u104 104),Z1942,Z1942⟩,(R u121 Z2943 121),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5000 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1265 121),Z6486,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R Z7827 u110 110) u111 111),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R (R Z5344 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u76 76) u124 124),Z6906,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,Z2666,Z3594⟩,⟨⟨(R u1 Z814 1),(R Z5563 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R Z7232 u104 104),Z1764,Z1764⟩,(R u117 Z2788 117),Z3830⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5706 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1995,(R Z7608 u110 110),Z1995,Z1995⟩,(R u121 Z2979 121),(R (R (R Z4458 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5049 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1311,(R Z6618 u111 111),Z1311,Z1311⟩,(R (R Z2370 u14 14) u48 48),Z3390⟩,⟨⟨(R Z490 u76 76),Z5395,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1497,(R Z6988 u110 110),Z1497,Z1497⟩,Z2705,Z3651⟩,⟨⟨Z894,(R (R Z5604 u32 32) u96 96),Z894,Z894⟩,⟨Z1818,(R Z7266 u104 104),Z1818,Z1818⟩,(R u117 Z2846 117),Z3875⟩,⟨⟨Z1098,Z5794,Z1098,Z1098⟩,⟨Z2083,Z7671,Z2083,Z2083⟩,(R u121 Z3036 121),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4913 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1163 87),(R Z5872 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2145,Z7716,Z2145,Z2145⟩,(R u64 Z3171 64)⟩,⟨⟨(R u78 Z263 78),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1355,Z6804,Z1355,Z1355⟩,Z2560,Z3489⟩,⟨⟨(R Z621 u14 14),(R Z5451 u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1572,Z7083,Z1572,Z1572⟩,(R u117 Z2740 117),Z3733⟩,⟨⟨(R u87 Z961 87),(R (R Z5628 u32 32) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1905 117),Z7360,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2927 57),Z4154⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1206 u23 23) u32 32),Z6266,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R Z2212 u44 44),(R (R Z7784 u104 104) u111 111),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z358 u16 16),Z5186,(R Z358 u16 16),(R Z358 u16 16)⟩,⟨Z1387,Z6856,Z1387,Z1387⟩,Z2620,Z3566⟩,⟨⟨Z716,(R (R Z5520 u32 32) u96 96),Z716,Z716⟩,⟨Z1724,(R Z7149 u111 111),Z1724,Z1724⟩,(R u53 Z2760 53),Z3780⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,Z7537,Z1957,Z1957⟩,(R u57 Z2947 57),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5010 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1274 121),Z6528,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2318,(R (R Z7838 u104 104) u110 110),Z2318,Z2318⟩,Z3353⟩,⟨⟨Z436,(R (R Z5350 u32 32) u96 96),Z436,Z436⟩,⟨Z1448,(R Z6928 u110 110),Z1448,Z1448⟩,Z2672,Z3602⟩,⟨⟨Z833,(R (R Z5589 u32 32) u96 96),Z833,Z833⟩,⟨Z1788,Z7239,Z1788,Z1788⟩,(R u53 Z2808 53),Z3839⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5723,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7641,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R Z2998 u124 124),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5075 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1325,Z6646,Z1325,Z1325⟩,Z2415,Z3415⟩,⟨⟨Z515,Z5410,Z515,Z515⟩,⟨Z1505,(R Z6995 u104 104),Z1505,Z1505⟩,(R Z2717 u124 124),Z3680⟩,⟨⟨Z901,(R (R Z5608 u32 32) u96 96),Z901,Z901⟩,⟨(R u4 Z1831 4),(R (R Z7279 u104 104) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2865,Z3880⟩,⟨⟨Z1113,Z5806,Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R Z7683 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3040 121),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4948 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1169 87),(R Z6090 u111 111),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2161,(R (R Z7727 u110 110) u111 111),Z2161,Z2161⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z302 u23 23),Z5128,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1364,(R Z6825 u110 110),Z1364,Z1364⟩,Z2582,Z3501⟩,⟨⟨(R u78 Z633 78),(R Z5507 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u87 Z1597 87),Z7108,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u117 Z2744 117),Z3739⟩,⟨⟨(R u4 Z976 4),(R (R Z5638 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R (R Z7385 u104 104) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2931 121),Z4278⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1212 87),Z6418,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u108 Z2224 108),(R Z7800 u111 111),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5314 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z6871 u104 104) u111 111),Z1393,Z1393⟩,Z2634,Z3579⟩,⟨⟨Z720,Z5536,Z720,Z720⟩,⟨Z1743,(R Z7168 u110 110),Z1743,Z1743⟩,(R u117 Z2780 117),Z3789⟩,⟨⟨(R u68 Z1013 68),Z5661,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7555 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2951 57),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5027 u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1280 121),Z6562,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2342 u110 110) u111 111),Z3373⟩,⟨⟨(R Z461 u14 14),Z5368,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1470,Z6964,Z1470,Z1470⟩,Z2681,Z3621⟩,⟨⟨Z869,(R (R Z5594 u32 32) u96 96),Z869,Z869⟩,⟨Z1802,(R Z7245 u111 111),Z1802,Z1802⟩,(R u53 Z2820 53),Z3859⟩,⟨⟨(R u117 Z1069 117),(R Z5751 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7646 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u57 Z3002 57),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5101,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1335,Z6737,Z1335,Z1335⟩,Z2419,Z3422⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5428 u124 124),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z7013 u111 111),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u53 Z2725 53),Z3689⟩,⟨⟨Z913,(R (R Z5613 u32 32) u96 96),Z913,Z913⟩,⟨(R u108 (R u68 Z1853 68) 108),Z7333,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2878,Z3884⟩,⟨⟨Z1120,Z5816,Z1120,Z1120⟩,⟨(R u121 Z2112 121),(R Z7691 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3070 64),Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4963 u79 79) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1178 87),(R Z6146 u104 104),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u108 Z2177 108),(R Z7745 u111 111),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3211⟩,⟨⟨(R u87 Z323 87),Z5137,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1372,(R Z6835 u110 110),Z1372,Z1372⟩,Z2600,Z3527⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z5511 u32 32) u96 96),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1680,Z7116,Z1680,Z1680⟩,(R u117 Z2751 117),Z3746⟩,⟨⟨(R u4 Z984 4),(R (R Z5642 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z7395 u111 111),Z1924,Z1924⟩,(R u121 Z2936 121),Z4336⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,Z6455,Z1235,Z1235⟩,⟨(R Z2241 u111 111),(R (R Z7812 u110 110) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),(R (R Z5340 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1418,Z6889,Z1418,Z1418⟩,Z2660,Z3586⟩,⟨⟨Z724,Z5555,Z724,Z724⟩,⟨Z1760,(R Z7184 u110 110),Z1760,Z1760⟩,(R u117 Z2784 117),Z3803⟩,⟨⟨Z1023,Z5686,Z1023,Z1023⟩,⟨Z1982,Z7568,Z1982,Z1982⟩,(R u57 Z2955 57),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5042 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1302,(R Z6592 u111 111),Z1302,Z1302⟩,Z2353,Z3382⟩,⟨⟨(R Z466 u14 14),(R Z5379 u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1476,Z6982,Z1476,Z1476⟩,Z2696,Z3644⟩,⟨⟨Z885,(R (R Z5598 u32 32) u96 96),Z885,Z885⟩,⟨Z1814,(R Z7253 u110 110),Z1814,Z1814⟩,(R u117 (R u87 Z2836 87) 117),Z3866⟩,⟨⟨Z1087,(R Z5776 u124 124),Z1087,Z1087⟩,⟨(R Z2052 u48 48),(R Z7661 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3012 57),Z4510⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5114,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1339,Z6753,Z1339,Z1339⟩,(R u57 (R u53 Z2512 53) 57),Z3428⟩,⟨⟨(R u4 Z548 4),(R (R Z5434 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1543 78),(R (R Z7031 u110 110) u111 111),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2729 53),Z3696⟩,⟨⟨Z917,(R (R Z5617 u32 32) u96 96),Z917,Z917⟩,⟨(R u108 (R u68 Z1864 68) 108),Z7343,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,(R Z2908 u104 104),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨Z1126,(R Z5854 u124 124),Z1126,Z1126⟩,⟨(R u121 Z2121 121),(R Z7701 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3122 53) 57),Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4731,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1158 87),(R Z5867 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2131,(R Z7709 u111 111),Z2131,Z2131⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z253 u14 14),(R (R Z5119 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1348,(R Z6776 u111 111),Z1348,Z1348⟩,(R u121 (R u117 Z2544 117) 121),Z3467⟩,⟨⟨Z615,(R (R (R Z5440 u32 32) u96 96) u124 124),Z615,Z615⟩,⟨Z1565,(R Z7062 u104 104),Z1565,Z1565⟩,(R u117 Z2737 117),Z3719⟩,⟨⟨Z952,(R (R Z5624 u32 32) u96 96),Z952,Z952⟩,⟨(R u53 Z1891 53),Z7353,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2918 57),(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4976 u79 79) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,Z6238,Z1195,Z1195⟩,⟨Z2206,(R Z7757 u104 104),Z2206,Z2206⟩,Z3237⟩,⟨⟨(R u4 Z346 4),Z5163,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1377,Z6846,Z1377,Z1377⟩,Z2610,Z3550⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z5517 u32 32) u96 96),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1706,Z7135,Z1706,Z1706⟩,(R u53 Z2757 53),Z3775⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,Z7520,Z1945,Z1945⟩,(R u121 Z2944 121),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5001 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1268 121),Z6502,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z7828 u110 110),Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u65 Z428 65),(R (R Z5346 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6913 u110 110),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,Z2667,Z3595⟩,⟨⟨(R u1 Z817 1),Z5583,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z7234 u110 110),Z1765,Z1765⟩,(R u117 Z2789 117),Z3833⟩,⟨⟨(R u117 Z1056 117),Z5707,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1998,(R Z7621 u104 104),Z1998,Z1998⟩,(R u121 Z2980 121),(R (R (R Z4460 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),(R (R Z5051 u79 79) u124 124),(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1313,Z6622,Z1313,Z1313⟩,Z2412,Z3393⟩,⟨⟨Z493,Z5404,Z493,Z493⟩,⟨Z1498,(R Z6989 u111 111),Z1498,Z1498⟩,(R Z2713 u124 124),Z3671⟩,⟨⟨Z895,(R (R (R Z5605 u32 32) u96 96) u124 124),Z895,Z895⟩,⟨(R u4 Z1822 4),(R Z7268 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u87 Z2847 87) 117),Z3876⟩,⟨⟨Z1100,Z5795,Z1100,Z1100⟩,⟨(R u57 Z2086 57),(R (R Z7674 u104 104) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3037 121),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4917 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1164 87),Z5998,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2154,(R (R Z7719 u104 104) u110 110),Z2154,Z2154⟩,(R u64 Z3174 64)⟩,⟨⟨(R u78 Z274 78),(R (R Z5125 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1358,Z6819,Z1358,Z1358⟩,Z2573,Z3491⟩,⟨⟨(R Z624 u14 14),Z5452,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u87 Z1590 87),(R Z7089 u104 104),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u117 Z2741 117),Z3735⟩,⟨⟨Z967,(R (R (R Z5629 u32 32) u96 96) u124 124),Z967,Z967⟩,⟨(R u117 Z1907 117),(R Z7367 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2928 57),Z4156⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1207 u23 23) u32 32),Z6370,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z2214 u44 44),(R (R Z7791 u110 110) u111 111),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z387,Z5189,Z387,Z387⟩,⟨Z1389,(R Z6860 u111 111),Z1389,Z1389⟩,Z2621,Z3568⟩,⟨⟨Z717,(R Z5529 u124 124),Z717,Z717⟩,⟨Z1729,(R (R Z7160 u104 104) u111 111),Z1729,Z1729⟩,(R u53 Z2761 53),Z3782⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R Z7543 u111 111),Z1969,Z1969⟩,(R u57 Z2948 57),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5012 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1276 121),Z6538,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,(R (R Z7840 u104 104) u111 111),Z2319,Z2319⟩,Z3355⟩,⟨⟨Z440,(R (R Z5351 u32 32) u96 96),Z440,Z440⟩,⟨Z1461,Z6930,Z1461,Z1461⟩,Z2677,Z3603⟩,⟨⟨(R u65 Z840 65),(R (R Z5590 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z7241,Z1789,Z1789⟩,(R u53 Z2809 53),Z3840⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5730,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7643,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z2999,(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5077,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1327,(R (R Z6662 u104 104) u111 111),Z1327,Z1327⟩,Z2416,Z3417⟩,⟨⟨Z517,Z5414,Z517,Z517⟩,⟨Z1507,Z6999,Z1507,Z1507⟩,(R Z2718 u124 124),Z3683⟩,⟨⟨Z905,(R (R Z5609 u32 32) u96 96),Z905,Z905⟩,⟨(R u4 Z1834 4),(R Z7281 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u64 Z2868 64),Z3881⟩,⟨⟨Z1114,(R Z5811 u124 124),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z7685 u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3041 121),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4950 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1172 87),Z6106,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2162 u44 44),(R Z7728 u110 110),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z303,Z5129,Z303,Z303⟩,⟨Z1365,Z6827,Z1365,Z1365⟩,Z2585,Z3503⟩,⟨⟨(R u78 Z634 78),Z5508,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7112 u104 104),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2745 117),Z3741⟩,⟨⟨(R u4 Z978 4),(R (R Z5639 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z7386 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2932 121),Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1215 87),(R Z6426 u104 104),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u108 Z2225 108),Z7801,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u1 Z402 1),(R (R Z5327 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1394,(R Z6872 u104 104),Z1394,Z1394⟩,Z2635,Z3581⟩,⟨⟨Z721,Z5538,Z721,Z721⟩,⟨Z1746,Z7177,Z1746,Z1746⟩,(R u117 Z2781 117),Z3791⟩,⟨⟨(R u68 Z1015 68),Z5671,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),(R (R Z7561 u110 110) u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2952 57),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5030 u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1288,Z6570,Z1288,Z1288⟩,(R (R Z2344 u110 110) u111 111),Z3375⟩,⟨⟨(R Z462 u14 14),(R Z5370 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1471,Z6972,Z1471,Z1471⟩,Z2683,Z3635⟩,⟨⟨Z873,(R (R (R Z5595 u32 32) u96 96) u124 124),Z873,Z873⟩,⟨Z1803,Z7246,Z1803,Z1803⟩,(R u117 Z2833 117),Z3860⟩,⟨⟨Z1076,Z5752,Z1076,Z1076⟩,⟨Z2033,(R Z7648 u110 110),Z2033,Z2033⟩,(R u57 Z3003 57),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5102 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1336,(R Z6742 u104 104),Z1336,Z1336⟩,Z2420,Z3424⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5431 u32 32) u96 96),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u78 Z1532 78),(R Z7018 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2726 53),Z3690⟩,⟨⟨Z914,(R (R (R Z5614 u32 32) u96 96) u124 124),Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z7337 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u64 Z2879 64),Z3885⟩,⟨⟨Z1123,(R Z5832 u124 124),Z1123,Z1123⟩,⟨(R u121 Z2115 121),(R Z7693 u110 110),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3076 u44 44),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1179 87),Z6162,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u108 Z2178 108),Z7746,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u64 Z3218 64)⟩,⟨⟨(R (R Z329 u72 72) u79 79),Z5142,(R (R Z329 u72 72) u79 79),(R (R Z329 u72 72) u79 79)⟩,⟨Z1373,(R Z6836 u111 111),Z1373,Z1373⟩,Z2602,Z3530⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5512 u32 32) u96 96),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u65 Z1689 65),Z7118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2752 117),Z3749⟩,⟨⟨(R u4 Z986 4),(R (R Z5643 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,Z7501,Z1935,Z1935⟩,(R u121 Z2937 121),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4992 u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1239 57),Z6456,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7813 u110 110),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3323⟩,⟨⟨(R u65 Z421 65),(R (R Z5341 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),Z6890,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2661,Z3589⟩,⟨⟨Z725,(R Z5556 u124 124),Z725,Z725⟩,⟨Z1761,(R Z7185 u111 111),Z1761,Z1761⟩,(R u117 Z2785 117),Z3805⟩,⟨⟨(R u53 Z1032 53),(R Z5699 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,(R Z7572 u104 104),Z1984,Z1984⟩,(R u57 Z2956 57),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5043 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1304,Z6602,Z1304,Z1304⟩,Z2354,Z3384⟩,⟨⟨(R u78 Z472 78),Z5381,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1479,Z6983,Z1479,Z1479⟩,Z2698,Z3645⟩,⟨⟨Z888,(R (R Z5599 u32 32) u96 96),Z888,Z888⟩,⟨Z1815,(R Z7254 u111 111),Z1815,Z1815⟩,(R u117 Z2843 117),Z3868⟩,⟨⟨Z1088,Z5785,Z1088,Z1088⟩,⟨Z2053,(R Z7663 u110 110),Z2053,Z2053⟩,(R u57 Z3013 57),Z4511⟩⟩,⟨⟨⟨Z225,(R (R Z5115 u32 32) u96 96),Z225,Z225⟩,⟨Z1340,Z6754,Z1340,Z1340⟩,(R u57 (R u53 Z2518 53) 57),Z3430⟩,⟨⟨(R u4 Z554 4),(R (R Z5435 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1545 78),(R Z7032 u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2731 53),Z3707⟩,⟨⟨(R Z938 u23 23),(R (R Z5619 u32 32) u96 96),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1871,(R Z7347 u104 104),Z1871,Z1871⟩,(R (R Z2909 u104 104) u128 128),(R Z4080 u79 79)⟩,⟨⟨Z1127,Z5855,Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z7702 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3123 53) 57),Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1160 87),Z5868,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2136,(R Z7712 u104 104),Z2136,Z2136⟩,Z3158⟩,⟨⟨(R Z254 u14 14),(R (R Z5122 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1349,(R Z6800 u104 104),Z1349,Z1349⟩,(R u121 (R u117 Z2550 117) 121),Z3477⟩,⟨⟨Z618,(R (R Z5441 u32 32) u96 96),Z618,Z618⟩,⟨Z1566,(R Z7065 u111 111),Z1566,Z1566⟩,(R u117 Z2738 117),Z3721⟩,⟨⟨(R u87 Z954 87),(R (R Z5626 u32 32) u96 96),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1900 117),(R Z7356 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2921 57),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,Z6254,Z1198,Z1198⟩,⟨Z2207,(R Z7764 u110 110),Z2207,Z2207⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u4 Z347 4),Z5164,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1384,(R Z6853 u111 111),Z1384,Z1384⟩,Z2611,Z3563⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1712,(R Z7142 u111 111),Z1712,Z1712⟩,(R u53 Z2758 53),Z3776⟩,⟨⟨(R u68 Z1002 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,(R Z7525 u104 104),Z1948,Z1948⟩,(R u121 Z2945 121),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5002 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1270 121),(R Z6510 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2299,(R Z7830 u111 111),Z2299,Z2299⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R Z5348 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z6915,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,Z2668,Z3596⟩,⟨⟨(R u1 Z819 1),(R (R Z5587 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1782,Z7236,Z1782,Z1782⟩,Z2806,Z3835⟩,⟨⟨(R u117 Z1058 117),Z5708,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2001,Z7633,Z2001,Z2001⟩,(R u121 Z2981 121),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z5053 u79 79),Z175,Z175⟩,⟨Z1316,(R Z6630 u104 104),Z1316,Z1316⟩,Z2413,Z3412⟩,⟨⟨Z512,(R Z5405 u124 124),Z512,Z512⟩,⟨Z1499,Z6990,Z1499,Z1499⟩,(R Z2714 u124 124),Z3675⟩,⟨⟨Z897,(R (R Z5606 u32 32) u96 96),Z897,Z897⟩,⟨(R u4 Z1825 4),(R Z7272 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 (R u87 Z2848 87) 117),Z3877⟩,⟨⟨Z1101,Z5803,Z1101,Z1101⟩,⟨(R u57 Z2089 57),(R (R Z7675 u104 104) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3038 121),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1165 87),(R Z6006 u104 104),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2157 u44 44),(R (R Z7720 u104 104) u111 111),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3183⟩,⟨⟨(R Z277 u72 72),(R (R Z5126 u32 32) u96 96),(R Z277 u72 72),(R Z277 u72 72)⟩,⟨Z1359,Z6821,Z1359,Z1359⟩,Z2576,Z3493⟩,⟨⟨(R u78 Z631 78),Z5484,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1592,Z7093,Z1592,Z1592⟩,(R u117 Z2742 117),Z3737⟩,⟨⟨Z970,(R (R Z5630 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 Z1909 117),Z7368,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2929 57),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1208 u32 32),Z6374,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2215,(R Z7797 u104 104),Z2215,Z2215⟩,(R Z3263 u111 111)⟩,⟨⟨(R u1 Z389 1),(R Z5191 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z6861,Z1390,Z1390⟩,Z2622,Z3574⟩,⟨⟨Z718,Z5530,Z718,Z718⟩,⟨Z1734,(R Z7161 u104 104),Z1734,Z1734⟩,(R u53 Z2762 53),Z3786⟩,⟨⟨(R u68 Z1010 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7553 u104 104) u110 110),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u57 Z2949 57),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5025 u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1277 121),Z6542,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,(R (R Z7849 u110 110) u111 111),Z2320,Z2320⟩,Z3357⟩,⟨⟨Z450,Z5362,Z450,Z450⟩,⟨Z1464,Z6948,Z1464,Z1464⟩,Z2678,Z3613⟩,⟨⟨Z859,(R (R Z5592 u32 32) u96 96),Z859,Z859⟩,⟨Z1790,(R Z7242 u104 104),Z1790,Z1790⟩,(R u53 Z2817 53),Z3841⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5741,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2026 u104 104),Z7644,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z3000 57),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5079,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1328,(R Z6666 u104 104),Z1328,Z1328⟩,Z2417,Z3418⟩,⟨⟨Z519,Z5417,Z519,Z519⟩,⟨Z1509,Z7009,Z1509,Z1509⟩,(R u53 Z2722 53),Z3684⟩,⟨⟨Z908,(R (R Z5611 u32 32) u96 96),Z908,Z908⟩,⟨(R u4 Z1837 4),(R (R Z7287 u110 110) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u64 Z2876 64),Z3882⟩,⟨⟨Z1116,(R Z5814 u124 124),Z1116,Z1116⟩,⟨(R u57 Z2100 57),Z7688,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z3057 64),Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1176 87),Z6138,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u108 Z2164 108),(R Z7730 u111 111),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z304 u23 23),Z5130,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1367,Z6831,Z1367,Z1367⟩,Z2597,Z3505⟩,⟨⟨(R u78 Z635 78),(R (R Z5509 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1659,(R Z7114 u110 110),Z1659,Z1659⟩,(R u117 Z2747 117),Z3742⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R (R Z7392 u110 110) u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2933 121),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1221,Z6453,Z1221,Z1221⟩,⟨Z2230,(R (R Z7805 u104 104) u111 111),Z2230,Z2230⟩,(R u64 Z3275 64)⟩,⟨⟨(R u1 Z405 1),Z5329,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1398,(R (R Z6878 u110 110) u111 111),Z1398,Z1398⟩,Z2647,Z3582⟩,⟨⟨Z722,(R Z5539 u124 124),Z722,Z722⟩,⟨Z1749,Z7178,Z1749,Z1749⟩,(R u117 Z2782 117),Z3799⟩,⟨⟨(R u68 Z1016 68),Z5678,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7564 u111 111),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2953 57),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5031 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1299,(R Z6589 u111 111),Z1299,Z1299⟩,(R (R Z2345 u110 110) u111 111),Z3376⟩,⟨⟨Z464,Z5371,Z464,Z464⟩,⟨Z1472,(R Z6976 u104 104),Z1472,Z1472⟩,Z2690,Z3641⟩,⟨⟨Z875,(R (R Z5596 u32 32) u96 96),Z875,Z875⟩,⟨Z1808,Z7248,Z1808,Z1808⟩,(R u117 Z2834 117),Z3861⟩,⟨⟨Z1082,Z5759,Z1082,Z1082⟩,⟨Z2042,(R Z7649 u111 111),Z2042,Z2042⟩,(R u57 Z3010 57),Z4478⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5106,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1337,(R Z6745 u111 111),Z1337,Z1337⟩,Z2421,Z3425⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5432 u32 32) u96 96),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u78 Z1534 78),(R (R Z7023 u104 104) u110 110),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2727 53),Z3691⟩,⟨⟨Z915,(R (R Z5615 u32 32) u96 96),Z915,Z915⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z7339 u110 110),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R (R Z2906 u104 104) u128 128),Z3886⟩,⟨⟨Z1124,Z5834,Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z7694 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 (R u53 Z3110 53) 57),Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4970 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1180 87),Z6164,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2187 u110 110),(R Z7748 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u4 Z335 4),Z5143,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1374,Z6837,Z1374,Z1374⟩,Z2607,Z3531⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z5513 u32 32) u96 96),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u65 Z1692 65),(R Z7122 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2753,Z3754⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,Z7502,Z1937,Z1937⟩,(R u121 Z2938 121),Z4386⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4994 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1242 57),Z6462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R (R Z7819 u104 104) u110 110),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3325⟩,⟨⟨(R u65 Z422 65),(R (R Z5342 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z6895 u104 104),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,Z2662,Z3591⟩,⟨⟨(R Z728 u16 16),Z5557,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1762,Z7213,Z1762,Z1762⟩,(R u117 Z2786 117),Z3806⟩,⟨⟨(R u53 Z1041 53),Z5700,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1985,Z7576,Z1985,Z1985⟩,(R u121 Z2977 121),(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5044 u79 79) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1305,(R Z6606 u104 104),Z1305,Z1305⟩,Z2356,Z3385⟩,⟨⟨(R u78 Z473 78),Z5386,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1495,Z6985,Z1495,Z1495⟩,Z2699,Z3647⟩,⟨⟨Z891,(R (R Z5600 u32 32) u96 96),Z891,Z891⟩,⟨Z1816,Z7255,Z1816,Z1816⟩,(R u117 Z2844 117),Z3873⟩,⟨⟨Z1090,Z5790,Z1090,Z1090⟩,⟨(R Z2055 u48 48),Z7665,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3014 57),Z4514⟩⟩,⟨⟨⟨Z228,(R (R Z5116 u32 32) u96 96),Z228,Z228⟩,⟨Z1341,(R Z6758 u104 104),Z1341,Z1341⟩,(R u57 (R u53 Z2524 53) 57),Z3441⟩,⟨⟨(R u4 Z560 4),(R (R Z5437 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1546 78),(R Z7047 u104 104),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2732 53),Z3710⟩,⟨⟨(R Z940 u23 23),(R (R Z5621 u32 32) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1874 53),(R Z7349 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z2910 u104 104) u128 128),(R Z4088 u79 79)⟩,⟨⟨Z1128,(R Z5861 u124 124),Z1128,Z1128⟩,⟨(R u121 Z2125 121),Z7703,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3136 117) 121),Z4648⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21016 ok21016)
