import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s32468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 990879889018322966) (lf 90117)) (node (lf 56628540203047) (lf 126450682740764) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 112158508449868) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 1130517868430622782) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 94566456066053) (lf 990900780007997466) (lf 1646761)) (node (lf 103915460010125) (lf 783720901618548780) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 124805710831654) (lf 5839167571) (lf 5839167571)) (node (lf 2023657) (lf 7969669056758351577100) (lf 2023657) (lf 2023657))) (node (node (lf 7674638256168252850316) (lf 1026922978548154426) (lf 990896382632509476) (lf 7674638256168252850316)) (node (lf 31339772698647) (lf 7527109347266800336942) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 124809468690452) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244321) (lf 5903633721598635327502) (lf 3244321) (lf 3244321))) (node (node (lf 10478020867438799962132) (lf 125353386082400) (lf 999913472794427448) (lf 10478020867438799962132)) (node (lf 97926090784102505085681668) (lf 125351037239350) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 1044959918857977888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 747685501624123412) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 116557158711324) (lf 7674692293861860409366) (lf 1204363)) (node (lf 3288670245) (lf 112156629106716) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 8412697199984778100822) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 1044959921273897028) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 981880385338818606) (lf 7010555469509138186272) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 8412553061706957799468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623812) (lf 1022420478901846028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436585663037500) (lf 720652909951582220) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447000599) (lf 963882479369502796) (lf 7010609516003201613862) (lf 47832447000599)) (node (lf 94905178115550791936065562) (lf 954858784957300782) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 1130517865746268182) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3506477) (lf 7010483402019495477262) (lf 3506477) (lf 3506477))) (node (node (lf 12819062927) (lf 125353252061284) (lf 990910677894496316) (lf 12819062927)) (node (lf 56630687899719) (lf 8043699252721969889338) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 1022425978204897318) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473761) (lf 855775192826560532) (lf 3473761) (lf 3473761)))) (node (node (node (lf 122887) (lf 8926494748) (lf 6493974574551758274586) (lf 122887)) (node (lf 3959808043) (lf 117655261069340) (lf 3959808043) (lf 3959808043)) (node (lf 14027382927) (lf 1026940568519573594) (lf 14027382927) (lf 14027382927)) (node (lf 974947) (lf 1022439175700070488) (lf 974947) (lf 974947))) (node (node (lf 918828891648401540) (lf 102263641554998) (lf 7969840204539308245024) (lf 918828891648401540)) (node (lf 1450033) (lf 963864884700430380) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1022408384407977998) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7010555458514021908492) (lf 3211529) (lf 3211529))) (node (node (lf 3825475609) (lf 1035944469373550597) (lf 7305757426680649449520) (lf 3825475609)) (node (lf 12685107373) (lf 1035923579323858990) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1022424877887946778) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 7010609502809062080526) (lf 3277113) (lf 3277113))) (node (node (lf 1297054836503805968) (lf 9060728956) (lf 999920076709412932) (lf 1297054836503805968)) (node (lf 4899528773) (lf 963872583160873018) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 1022439173015715888) (lf 128108608659625) (lf 128108608659625)) (node (lf 3539307) (lf 855787287454646292) (lf 3539307) (lf 3539307)))) (node (node (node (lf 598041) (lf 963864887183458348) (lf 6936768489915630878746) (lf 598041)) (node (lf 33538393350157) (lf 125352647884828) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071978770662473870) (lf 126451354222688) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1728691) (lf 738667307118788620) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 8456159239) (lf 7969885240535582031904) (lf 2214731789)) (node (lf 3959873587) (lf 1026915281496997932) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 96763667415060) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195157) (lf 7674701295563557027852) (lf 3195157) (lf 3195157))) (node (node (lf 12550627467) (lf 117656804884566) (lf 8191327243009885143088) (lf 12550627467)) (node (lf 1564833) (lf 112157702848566) (lf 1564833) (lf 1564833)) (node (lf 1859683) (lf 1130506871300915232) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 855766396733407252) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 954858784151683100) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1035930177198932026) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 1022424880169648188) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3449251) (lf 120960775290900) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 94567060045852) (lf 6936723451720333836310) (lf 548871)) (node (lf 127005338443943) (lf 918836583665713180) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 981901274516242516) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 138003474792510) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 95661135872007) (lf 1044956070164627482) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 963864884029079596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 76972457885708) (lf 14698586323) (lf 14698586323)) (node (lf 16510681304) (lf 6125012663782550487052) (lf 16510681304) (lf 16510681304))) (node (node (lf 1812127763) (lf 1035930175722176519) (lf 1044956070835716132) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 837765194645454894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 1130488178931875862) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 7674521152677973508110) (lf 3195173) (lf 3195173))) (node (node (lf 10805797007) (lf 7516979207) (lf 122060555403320) (lf 10805797007)) (node (lf 117111747289283) (lf 8456503350) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 1022421580024102948) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211609) (lf 855771894291628052) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 117656804573212) (lf 8191210135125922136086) (lf 1597587)) (node (lf 7046832169) (lf 112158642372636) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 981902374967394390) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 1022439174492110918) (lf 8523735087) (lf 8523735087))) (node (node (lf 42333143965709) (lf 95666438012974) (lf 8191147090228696973344) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 837764097147093036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510599237843) (lf 1022425976460066828) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544902529086) (lf 7969714092754625363980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777044238889312262) (lf 1035940071326973957) (lf 8191210143922015158310) (lf 10256777044238889312262)) (node (lf 9224227824150620029098) (lf 8043744282121173909550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 1130525562327777302) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457327) (lf 6936723447322287325198) (lf 3457327) (lf 3457327))) (node (node (lf 14966513807) (lf 126452763590758) (lf 8560289152679581302844) (lf 14966513807)) (node (lf 12027736550504451858438) (lf 918836586081779770) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394278) (lf 1044959919260631078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424613) (lf 855780690384781332) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1171591) (lf 8926511132) (lf 7674566195271317061658) (lf 1171591)) (node (lf 11611234443) (lf 1026940568519524380) (lf 11611234443) (lf 11611234443)) (node (lf 14966939847) (lf 8486529214475047567450) (lf 14966939847) (lf 14966939847)) (node (lf 811059) (lf 127558584336488) (lf 811059) (lf 811059))) (node (node (lf 1215997189231337478) (lf 119855693643830) (lf 7231979448788838760480) (lf 1215997189231337478)) (node (lf 62125695672361) (lf 963864886713696300) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 1022424877082640398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 8191147079233580695564) (lf 3326217) (lf 3326217))) (node (node (lf 14563877015) (lf 116556554731525) (lf 8560136023695180660784) (lf 14563877015)) (node (lf 34638576148527) (lf 95665968349230) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070935) (lf 138003474497562) (lf 14967070935) (lf 14967070935)) (node (lf 3440955) (lf 7674701296663068655630) (lf 3440955) (lf 3440955))) (node (node (lf 1297089471455625232) (lf 918828887084204060) (lf 999920077514719312) (lf 1297089471455625232)) (node (lf 5436416069) (lf 981886980865081402) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 138001326243896) (lf 15638241449) (lf 15638241449)) (node (lf 3441009) (lf 999902477677985812) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1253511) (lf 1026915281966759980) (lf 990888685379911706) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 126452293746716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 8456634464) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564565) (lf 846753699786293260) (lf 7852564565) (lf 7852564565))) (node (node (lf 5436088337) (lf 918836587625283642) (lf 8191291205416773091360) (lf 5436088337)) (node (lf 1466531) (lf 94566456721452) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 103360737280020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326229) (lf 990900779068473356) (lf 3326229) (lf 3326229))) (node (node (lf 120409073868939) (lf 119855827910746) (lf 120958896013368) (lf 120409073868939)) (node (lf 1450145) (lf 116555749425206) (lf 1450145) (lf 1450145)) (node (lf 811043) (lf 1130511269347491872) (lf 811043) (lf 811043)) (node (lf 3260743) (lf 738675003700232212) (lf 3260743) (lf 3260743))) (node (node (lf 10773348921001831055364) (lf 1026916379263352860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 102263038115898) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 972880880249536572) (lf 1941707) (lf 1941707)) (node (lf 3391869) (lf 1044957166320730132) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 95666571690012) (lf 8191102048734865047574) (lf 286739)) (node (lf 1035920284480454790) (lf 102261024309276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531337228) (lf 116555749523540) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 1130531062570352702) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 837765192095219719) (lf 990882088712699936) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1035922479140749356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 1022401787203895308) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 7010456379322219577356) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 102263641997370) (lf 7674638259462424887334) (lf 12013756563)) (node (lf 171527639466008) (lf 837765196524503086) (lf 171527639466008) (lf 171527639466008)) (node (lf 1794139) (lf 1130494776001740822) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 6493947546356924235790) (lf 3162407) (lf 3162407))) (node (node (lf 12819112087) (lf 9060712544) (lf 990896384243122236) (lf 12819112087)) (node (lf 125907840344261) (lf 125352782102582) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062975421309026468) (lf 1022439172210409508) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359067) (lf 999887084514967572) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106501) (lf 125353251864604) (lf 990900779739562006) (lf 106501)) (node (lf 15637749927) (lf 1026937269984591900) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 117656066457686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 124809335406672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 95666572329006) (lf 936836688792453152) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 918828890305691692) (lf 96218744414351) (lf 96218744414351)) (node (lf 990910679573217476) (lf 124809334849548) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 112158508154885) (lf 8191291208715307974694) (lf 1253401)) (node (lf 9224227823600260169882) (lf 981880383795314734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1022407285701640218) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260721) (lf 990883187016384526) (lf 3260721) (lf 3260721))) (node (node (lf 999887088542466190) (lf 8322416645) (lf 990906279982137406) (lf 999887088542466190)) (node (lf 15503794375) (lf 954865382027067450) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1022424879364341808) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 999895880608120852) (lf 3457383) (lf 3457383)))) (node (node (node (lf 57349) (lf 94566925910060) (lf 8560009910810986151962) (lf 57349)) (node (lf 12550758563) (lf 119855223881756) (lf 12550758563) (lf 12550758563)) (node (lf 14966907023) (lf 1035947769384976474) (lf 14966907023) (lf 14966907023)) (node (lf 2023651) (lf 5903597691702104670220) (lf 2023651) (lf 2023651))) (node (node (lf 1171595) (lf 8926396470) (lf 990896382364074016) (lf 1171595)) (node (lf 11216124826914660876304) (lf 981879285088993324) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038389123694614) (lf 138003474399246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260685) (lf 120955674755084) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 116557293273172) (lf 8191210149419573297200) (lf 50031738724379)) (node (lf 1432179320012849198) (lf 102261024309302) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690018385) (lf 1022407286104293408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244349) (lf 990906276760911886) (lf 3244349) (lf 3244349))) (node (node (lf 2617548835) (lf 94564442800156) (lf 8560289168072744091736) (lf 2617548835)) (node (lf 7047094345) (lf 102262098362426) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 15235514424) (lf 893003) (lf 893003)) (node (lf 3359091) (lf 999903577189629972) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253509) (lf 1035922481221517356) (lf 120956614279194) (lf 1253509)) (node (lf 95119232770189) (lf 783720896786710572) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 1035953267077333092) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800663) (lf 972854491231715340) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456911) (lf 963872583899070522) (lf 8560262115688654241824) (lf 11879456911)) (node (lf 12685041829) (lf 963865983540707374) (lf 12685041829) (lf 12685041829)) (node (lf 9076798001593970114710) (lf 124807723646996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 999920072951316492) (lf 3277079) (lf 3277079))) (node (node (lf 33537319477275) (lf 1035947770123173978) (lf 120959030247480) (lf 33537319477275)) (node (lf 5033746499) (lf 117655261069366) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 1130517866417356832) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 846761396367736852) (lf 3457357) (lf 3457357))) (node (node (lf 15369281699) (lf 95665967710236) (lf 15369281699) (lf 15369281699)) (node (lf 6107521035) (lf 954875279510765644) (lf 6107521035) (lf 6107521035)) (node (lf 1958091) (lf 138003474776124) (lf 1958091) (lf 1958091)) (node (lf 3506557) (lf 990876590483390486) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 102263507337244) (lf 846759197344727062) (lf 1335429)) (node (lf 2751782949) (lf 102262903357468) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 1035944470044786772) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1022435875822960708) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403045515) (lf 954858787574546478) (lf 7010510433512864399392) (lf 10403045515)) (node (lf 26941189316623) (lf 7527109346167288709164) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043744303020015894674) (lf 1022408384273760268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020088513050675347516) (lf 8191048000041778364428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980732527781374738436) (lf 102263037575173) (lf 846767993437749286) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 918829989817319470) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 1130506870629826582) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309863) (lf 6125039686479826386958) (lf 3309863) (lf 3309863))) (node (node (lf 14966841505) (lf 1035953265466703877) (lf 8191246184813662093372) (lf 14966841505)) (node (lf 8412670170696942895236) (lf 8456634422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 846767996055027750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539291) (lf 120957285203988) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155205) (lf 8926396444) (lf 990910675344359446) (lf 1155205)) (node (lf 1044931881915957412) (lf 981902372551442460) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966989003) (lf 1035945569556414550) (lf 14966989003) (lf 14966989003)) (node (lf 974965) (lf 1044959922079203408) (lf 974965) (lf 974965))) (node (node (lf 112711552868493) (lf 95666572345390) (lf 1044923081459957792) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 954857686519414828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120960776315076) (lf 1022399588314824718) (lf 120960776315076) (lf 120960776315076)) (node (lf 3514795) (lf 7010510422517748121612) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 981901275925528660) (lf 936845484885475376) (lf 5972893719)) (node (lf 68723570860061) (lf 95665028595758) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832845012) (lf 1022420479841370138) (lf 14832845012) (lf 14832845012)) (node (lf 3522871) (lf 990888684574605326) (lf 3522871) (lf 3522871))) (node (node (lf 999903581216882830) (lf 8926511216) (lf 999920076306759742) (lf 999903581216882830)) (node (lf 127008023044291) (lf 8043744288718243676218) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 1022435874480783408) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309929) (lf 118753161838612) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598023) (lf 918828887084204037) (lf 7010510430214329516058) (lf 598023)) (node (lf 26941055131685) (lf 8322285596) (lf 26941055131685) (lf 26941055131685)) (node (lf 999913480043151502) (lf 119855224160346) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056403) (lf 7674485122781442850828) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 8926494774) (lf 7969876233336327274528) (lf 1140973581)) (node (lf 11879686313) (lf 94566322274348) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 124805307432980) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260687) (lf 7969840193544191967244) (lf 3260687) (lf 3260687))) (node (node (lf 10404369013426366930962) (lf 117656670568534) (lf 990906279042613296) (lf 10404369013426366930962)) (node (lf 12819325103) (lf 102262903357494) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457315920) (lf 124805307629600) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 720658405899026452) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 94566456066076) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1026922977138868282) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 855787289937690684) (lf 909355) (lf 909355)) (node (lf 3539315) (lf 120959567183892) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1384593) (lf 94565516541959) (lf 990895282449776666) (lf 1384593)) (node (lf 130304007577765) (lf 783720899605282860) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 126452159610982) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 6051207673089068548108) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 102261024309253) (lf 7010555471708161441828) (lf 14026940557)) (node (lf 12617924772) (lf 1035923578652377134) (lf 12617924772) (lf 12617924772)) (node (lf 53332287348761) (lf 124808529051668) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 846754799297921038) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 119855693922394) (lf 1044942872669356088) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1026940568519524406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 124809335013408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 120956614033428) (lf 3244369) (lf 3244369))) (node (node (lf 15369347237) (lf 117653515976732) (lf 15369347237) (lf 15369347237)) (node (lf 13758980235) (lf 981896876469731404) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 1044959920737026108) (lf 2056395) (lf 2056395)) (node (lf 3408255) (lf 7010483406417541988374) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 8926396423) (lf 8191075027137100775446) (lf 90119)) (node (lf 88858040197222780681601030) (lf 7516635164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 112158642667596) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 1022435875420307518) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 94566926499884) (lf 990906277566218266) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 837764092583657516) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 138001326563388) (lf 6107603027) (lf 6107603027)) (node (lf 2023641) (lf 990874390789013516) (lf 2023641) (lf 2023641))) (node (node (lf 1204243) (lf 1026922978682372154) (lf 990906278237306916) (lf 1204243)) (node (lf 34638307680279) (lf 7822257252446690033710) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691792317210438467608) (lf 138003608223764) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277089) (lf 6124994650483552600078) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962124) (lf 126450683084805) (lf 1044949469739221048) (lf 10478020867438799962124)) (node (lf 97926681079912863791333380) (lf 126450683084854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 1130531060557086752) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359063) (lf 792721498568917012) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 116557292929052) (lf 990895282181341206) (lf 1335435)) (node (lf 3825541157) (lf 1026932871938015260) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629957) (lf 8486484176279750525014) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 1130517868967493702) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 95666437881902) (lf 7674638256163890004000) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 8486340038001930223660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12544182333624451366932) (lf 1022421578413490188) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975096895) (lf 6936696424625011425292) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256632912558071889926) (lf 981896877879017548) (lf 7674692302657953431590) (lf 10256632912558071889926)) (node (lf 94905178124557991190806554) (lf 8412670156396781273134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350227) (lf 124809334931478) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522861) (lf 7674566188674247294990) (lf 3522861) (lf 3522861))) (node (node (lf 14966546575) (lf 125353252077668) (lf 8191327249606954909756) (lf 14966546575)) (node (lf 12027664485213765386246) (lf 918836585008037946) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608413863) (lf 1130517866820010022) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490145) (lf 936839987327189012) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 8321728519) (lf 720660606532976666) (lf 188423)) (node (lf 11745468587) (lf 117656066375708) (lf 11745468587) (lf 11745468587)) (node (lf 16040845521) (lf 119854284406874) (lf 16040845521) (lf 16040845521)) (node (lf 974931) (lf 1130525566756962392) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 112159112134710) (lf 990895282852429856) (lf 1171471)) (node (lf 62125695688749) (lf 8412679162496524402732) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641470535) (lf 1022413881966198798) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 7674638245168773726220) (lf 3227913) (lf 3227913))) (node (node (lf 5972959257) (lf 1035944471454072916) (lf 7674692308155511570480) (lf 5972959257)) (node (lf 12685107373) (lf 1035923580263383086) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1022425977399590938) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309881) (lf 7674692289463813898254) (lf 3309881) (lf 3309881))) (node (node (lf 10625756950164750401552) (lf 783720896249823260) (lf 990906280519008326) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 963872583295090746) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 1130525564072607792) (lf 15638257865) (lf 15638257865)) (node (lf 3285391) (lf 936852081955274772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598057) (lf 981879285692973100) (lf 7010555466210603302938) (lf 598057)) (node (lf 90673421238059478307651620) (lf 125352782102556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 126452159529056) (lf 1712209) (lf 1712209)) (node (lf 1126035161941164210) (lf 747674506507747340) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473613) (lf 9060728886) (lf 990900780410650656) (lf 3288473613)) (node (lf 3959840803) (lf 1035922479812231212) (lf 3959840803) (lf 3959840803)) (node (lf 122609976533143) (lf 124806381305876) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 990896381021896716) (lf 3227925) (lf 3227925))) (node (node (lf 14698111115) (lf 117656670683222) (lf 999920075367235632) (lf 14698111115)) (node (lf 12685025441) (lf 112158642372662) (lf 12685025441) (lf 12685025441)) (node (lf 827491) (lf 1022421579755667488) (lf 827491) (lf 827491)) (node (lf 3162439) (lf 972859988789870612) (lf 3162439) (lf 3162439))) (node (node (lf 55528357404707) (lf 963865983540641820) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335817) (lf 1035930177333149754) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 891816086956720188) (lf 1958125) (lf 1958125)) (node (lf 3187075) (lf 999917870841004052) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 95660598853637) (lf 7305658333195195957270) (lf 155659)) (node (lf 127005338427555) (lf 954865381221548060) (lf 127005338427555) (lf 127005338427555)) (node (lf 12248998395249496195084) (lf 981901275321548884) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 1022439173955239998) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 95666571755566) (lf 6493992592248802672672) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 981879282806997036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 124803965157388) (lf 14295916739) (lf 14295916739)) (node (lf 1024123) (lf 6493947545257412608012) (lf 1024123) (lf 1024123))) (node (node (lf 10403111059) (lf 1035930177937129530) (lf 792724797640802342) (lf 10403111059)) (node (lf 1405154423445192728) (lf 8412553062806469427246) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14564368585) (lf 1022405086409916438) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 990874390923231246) (lf 3227941) (lf 3227941))) (node (node (lf 12819112091) (lf 9060614240) (lf 127558113624120) (lf 12819112091)) (node (lf 125907840311491) (lf 1035953265466703926) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040516) (lf 1022424878559035428) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227993) (lf 936836688792256532) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 119855827861532) (lf 8191237156723686408214) (lf 1597603)) (node (lf 7046897705) (lf 963886874261880860) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 1026938369496318038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958119) (lf 1044959921408114758) (lf 1958119) (lf 1958119))) (node (node (lf 42334217805837) (lf 95665028186119) (lf 8560081971703559094304) (lf 42334217805837)) (node (lf 97318524510375) (lf 7822338316140471222316) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311307530437) (lf 1130512367516958732) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902398014) (lf 990879888347234316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14429659287) (lf 1035940073407561804) (lf 7674728331454972461094) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 963865984212058158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1044959918186889238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522863) (lf 7305658328797149446158) (lf 3522863) (lf 3522863))) (node (node (lf 14966841495) (lf 126452897808486) (lf 990899682912272446) (lf 14966841495)) (node (lf 12027736550504384708614) (lf 918836586887086138) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8781695141208057757862) (lf 124806381371440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457381) (lf 882802288551657492) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 9060728860) (lf 7969714100451206758426) (lf 1237127)) (node (lf 11745452195) (lf 1035947767908483100) (lf 11745452195) (lf 11745452195)) (node (lf 13624729743) (lf 1026940569324912730) (lf 13624729743) (lf 13624729743)) (node (lf 679987) (lf 138004280344680) (lf 679987) (lf 679987))) (node (node (lf 11745239183) (lf 8926265398) (lf 7305766425083811184672) (lf 11745239183)) (node (lf 62125695672337) (lf 981879283209945132) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 1022425976594284558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 846753699786588172) (lf 3178765) (lf 3178765))) (node (node (lf 14563942553) (lf 116557159039060) (lf 7674701315354766327856) (lf 14563942553)) (node (lf 69823216705591) (lf 918836583665713206) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 1022439171539320858) (lf 14967070935) (lf 14967070935)) (node (lf 3473723) (lf 990896381156114446) (lf 3473723) (lf 3473723))) (node (node (lf 10625756950164750401552) (lf 954857684640038940) (lf 1044956073788506192) (lf 10625756950164750401552)) (node (lf 5973286981) (lf 981886981804605498) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 138001460478008) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457393) (lf 1044938474622779412) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1384583) (lf 1026915279751708679) (lf 8191147086930162090010) (lf 1384583)) (node (lf 97318390292645) (lf 8322416668) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 8456732768) (lf 62127843418129) (lf 62127843418129)) (node (lf 1675407238955302996) (lf 855760899175251980) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 5436219409) (lf 954865384510095418) (lf 8560226086891635212320) (lf 5436219409)) (node (lf 1466515) (lf 837765192095285294) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 124807186710548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 990906276626694156) (lf 3162391) (lf 3162391))) (node (node (lf 981886983751221386) (lf 1026940570734198874) (lf 999902477677985848) (lf 981886983751221386)) (node (lf 104466222547104) (lf 117654187327542) (lf 104466222547104) (lf 104466222547104)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195)) (node (lf 3293511) (lf 747682203089190932) (lf 3293511) (lf 3293511))) (node (node (lf 11342749859) (lf 1035923578652311580) (lf 11342749859) (lf 11342749859)) (node (lf 5167996995) (lf 8412670172889455689804) (lf 5167996995) (lf 5167996995)) (node (lf 1941675) (lf 1130522266342981692) (lf 1941675) (lf 1941675)) (node (lf 3416479) (lf 6125012669280108625942) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8925921308) (lf 6936768487716607623190) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1026922976333217820) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082829) (lf 116556554829908) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 1022425980218163268) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403029131) (lf 837765197262700590) (lf 6494001599448057430048) (lf 10403029131)) (node (lf 1433647) (lf 94565516623916) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1022405085738827788) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 7674539165976971395084) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 102262903357445) (lf 990888686185218086) (lf 14161240211)) (node (lf 1531963) (lf 837765196658720814) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1022413882503069718) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211559) (lf 7010456380421731205134) (lf 3211559) (lf 3211559))) (node (node (lf 14966595735) (lf 8926511200) (lf 8191210156016643063868) (lf 14966595735)) (node (lf 125908377247941) (lf 126451354222646) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1044959919126413348) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 1044923081459761172) (lf 3391835) (lf 3391835)))) (node (node (node (lf 172037) (lf 125353386082332) (lf 8191246163922941165590) (lf 172037)) (node (lf 11879653541) (lf 116555749425180) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 117656200675414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 138003474939984) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95117487743115) (lf 95665967710213) (lf 972865486348288032) (lf 95117487743115)) (node (lf 105015105872015) (lf 8043735273822407524396) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960776315090) (lf 138003474382860) (lf 120960776315090) (lf 120960776315090)) (node (lf 3195139) (lf 7305649320498383061004) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 112159112544332) (lf 999920074696146982) (lf 1677910037)) (node (lf 1548349) (lf 981880384600621102) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1022408385213284378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 8191102044336818536462) (lf 3309873) (lf 3309873))) (node (node (lf 999903581619568790) (lf 8926494832) (lf 8191291221909447508030) (lf 999903581619568790)) (node (lf 127008023060679) (lf 8486457139288823463994) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 1022425978875985968) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539303) (lf 103358120001556) (lf 3539303) (lf 3539303)))) (node (node (node (lf 139271) (lf 837764092583575557) (lf 6494001596149522546714) (lf 139271)) (node (lf 12550758539) (lf 125351037239324) (lf 12550758539) (lf 12550758539)) (node (lf 16040648847) (lf 1035947769519194202) (lf 16040648847) (lf 16040648847)) (node (lf 2023635) (lf 6124958620587021942796) (lf 2023635) (lf 2023635))) (node (node (lf 11745222795) (lf 7516635143) (lf 8191210140623480274976) (lf 11745222795)) (node (lf 11879702701) (lf 981879285223211052) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1130525561790906382) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 999876089398886412) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707979) (lf 981902375437156438) (lf 7674728336952530599984) (lf 50031738707979)) (node (lf 12819325103) (lf 1026922976333217846) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 1130493677161185312) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 990910674807488526) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 1026915279751708700) (lf 1044957174105440350) (lf 11208532131)) (node (lf 7047159881) (lf 102262903668794) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 16846127160) (lf 892971) (lf 892971)) (node (lf 3391859) (lf 1044939574134423572) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384581) (lf 1035922479140667399) (lf 999883785980280858) (lf 1384581)) (node (lf 103915460059277) (lf 6862972516317008347180) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716465226405969936) (lf 125352647983204) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 120955674460172) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 981886979388424197) (lf 999920074293493792) (lf 14026940559)) (node (lf 12617924772) (lf 981880382318624814) (lf 12617924772) (lf 12617924772)) (node (lf 1777753) (lf 138001863180308) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 1044956069225103372) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 119855693824090) (lf 999903577189630008) (lf 15944730714125)) (node (lf 13356277955) (lf 117656066375734) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 972865487086747680) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 855768595756695572) (lf 3490125) (lf 3490125))) (node (node (lf 11611218085) (lf 102258474139676) (lf 11611218085) (lf 11611218085)) (node (lf 1679563) (lf 954875279644983372) (lf 1679563) (lf 1679563)) (node (lf 1958059) (lf 999902478013808700) (lf 1958059) (lf 1958059)) (node (lf 3539325) (lf 6125039690877872898070) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 102258473926663) (lf 972859988790149142) (lf 1597573)) (node (lf 3288670247) (lf 102263037575196) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 116556554960980) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307430383788) (lf 124809335308356) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11476787339) (lf 963865986695086126) (lf 990883188224344096) (lf 11476787339)) (node (lf 34637904994319) (lf 7822257251347178405932) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 1022413881831981068) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756220) (lf 8559982881516640485388) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10182981044251920580612) (lf 102263507894330) (lf 936839987327336486) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 918829989951537198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002650) (lf 1022424877619511318) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375405) (lf 6493974567954688507918) (lf 3375405) (lf 3375405))) (node (node (lf 10403111055) (lf 1035953267547095140) (lf 7969930291925018607676) (lf 10403111055)) (node (lf 8412670172895966150788) (lf 8456732726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563297027211302) (lf 1022420480646676518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3318163) (lf 792724797103849492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1351813) (lf 7516422151) (lf 999920073622405142) (lf 1351813)) (node (lf 1400875) (lf 117654187327516) (lf 1400875) (lf 1400875)) (node (lf 14027415695) (lf 117656066588758) (lf 14027415695) (lf 14027415695)) (node (lf 958563) (lf 1130531063778312272) (lf 958563) (lf 958563))) (node (node (lf 774698310208405636) (lf 102258474139653) (lf 7010609512704666730528) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 954857687324721196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7969741114352389636108) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 116557158809684) (lf 120958090674224) (lf 2214797333)) (node (lf 68723570745373) (lf 95665833902126) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832845004) (lf 1130506870898262042) (lf 14832845004) (lf 14832845004)) (node (lf 3178809) (lf 8191147080333092323342) (lf 3178809) (lf 3178809))) (node (node (lf 1318945) (lf 8456634375) (lf 1044956072580546622) (lf 1318945)) (node (lf 15503909063) (lf 963872581281824826) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227529) (lf 1130522265537675312) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342697) (lf 14764408852) (lf 3342697) (lf 3342697)))) (node (node (node (lf 204817) (lf 918828890909671468) (lf 7674593216869081333786) (lf 204817)) (node (lf 24741897609229) (lf 8456503324) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074081079438) (lf 125351842578528) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056371) (lf 990869992742436876) (lf 2056371) (lf 2056371))) (node (node (lf 2214731791) (lf 8321941511) (lf 990899680899006496) (lf 2214731791)) (node (lf 11879686289) (lf 94566456492076) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 137999446966292) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 990895281510252556) (lf 3293455) (lf 3293455))) (node (node (lf 10404369013426366930954) (lf 117655261069319) (lf 8191291214212866113584) (lf 10404369013426366930954)) (node (lf 12819341473) (lf 102263037575222) (lf 12819341473) (lf 12819341473)) (node (lf 1585320401457315872) (lf 137999447162912) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195205) (lf 747680004065902612) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 95661135872028) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 1026922977944174650) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 1022421581634715708) (lf 811083) (lf 811083)) (node (lf 3195253) (lf 972891874627551252) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1646737) (lf 94566321848325) (lf 8191201130125690634266) (lf 1646737)) (node (lf 103915728511117) (lf 8412499018511429255212) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432081) (lf 126452293828710) (lf 14027432081) (lf 14027432081)) (node (lf 2023655) (lf 6124994649384040972300) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 102263507648570) (lf 120957285367844) (lf 11879587985)) (node (lf 1540260) (lf 95665028251694) (lf 1540260) (lf 1540260)) (node (lf 12691792317210438565960) (lf 138002668584980) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490077) (lf 855761998686879758) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477269) (lf 119855828140122) (lf 999907975236206648) (lf 33537319477269)) (node (lf 1613893) (lf 119854284357686) (lf 1613893) (lf 1613893)) (node (lf 64328208785445) (lf 138003474546720) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260753) (lf 999883785980035092) (lf 3260753) (lf 3260753))) (node (node (lf 8412490009117514285188) (lf 119852807667740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 112157703012428) (lf 1663171) (lf 1663171)) (node (lf 2056363) (lf 1130531062436134972) (lf 2056363) (lf 2056363)) (node (lf 3441023) (lf 7305631311597431685142) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155655) (lf 94560953008133) (lf 8191093041535610290198) (lf 155655)) (node (lf 88859811084653856798556166) (lf 8321941532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 963886874932985940) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 1130522266477199422) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 94566456066055) (lf 990910675612794906) (lf 1138699)) (node (lf 130304812884109) (lf 918828887084285996) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 127558583541864) (lf 6107619411) (lf 6107619411)) (node (lf 16577798361) (lf 8191029985643268849676) (lf 16577798361) (lf 16577798361))) (node (node (lf 1543675923) (lf 1035930175722176517) (lf 990910676283883556) (lf 1543675923)) (node (lf 34638307581975) (lf 7896044228741662457902) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 127558583386132) (lf 14564384981) (lf 14564384981)) (node (lf 3326241) (lf 6936651389728249266190) (lf 3326241) (lf 3326241))) (node (node (lf 10478020865789331144716) (lf 7516979205) (lf 120960775290936) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 7516979254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132901) (lf 1022408385884373028) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424599) (lf 87964688580628) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 117653515763717) (lf 8191201127926667378710) (lf 1597579)) (node (lf 7046766629) (lf 112157702848540) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 981902374027870294) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 124809335324742) (lf 8523735143) (lf 8523735143))) (node (node (lf 42332338626571) (lf 1026916381478387758) (lf 7969786161343779700768) (lf 42332338626571)) (node (lf 91277957943850287122169870) (lf 837764096207568940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 1022424876948422668) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438225983) (lf 7010483400919983849484) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777027746147745798) (lf 112159112298572) (lf 7674701309857208188966) (lf 10256777027746147745798)) (node (lf 103916399648923) (lf 954858786031042606) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350171) (lf 138003474464790) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359023) (lf 990879888481452046) (lf 3359023) (lf 3359023))) (node (node (lf 14966841499) (lf 125353386295396) (lf 999920076172542012) (lf 14966841499)) (node (lf 12027736542807803314182) (lf 8412634134196832010298) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 124809335062566) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 96760781733908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 9060712476) (lf 6936696432321592819738) (lf 319495)) (node (lf 11611234467) (lf 117656200593436) (lf 11611234467) (lf 11611234467)) (node (lf 14966988943) (lf 119855089713242) (lf 14966988943) (lf 14966988943)) (node (lf 974899) (lf 124809469722718) (lf 974899) (lf 974899))) (node (node (lf 1215980696489771014) (lf 116557158711350) (lf 8191201133424225517600) (lf 1215980696489771014)) (node (lf 62125695688745) (lf 963864885774172204) (lf 62125695688745) (lf 62125695688745)) (node (lf 47834326425623) (lf 124804099670030) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 7969786150348663422988) (lf 3260681) (lf 3260681))) (node (node (lf 5973155865) (lf 116557158940756) (lf 990895283926171696) (lf 5973155865)) (node (lf 1548461) (lf 95665834033198) (lf 1548461) (lf 1548461)) (node (lf 69825498701911) (lf 1130517866014703642) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 990895281644470286) (lf 3359035) (lf 3359035))) (node (node (lf 1297089471455658008) (lf 94561624227868) (lf 999920076843630662) (lf 1297089471455658008)) (node (lf 5973286983) (lf 981886979791339578) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 103360737280056) (lf 15638257833) (lf 15638257833)) (node (lf 3375473) (lf 972880879511109652) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760605869320014184452) (lf 94564442800133) (lf 7674638252865355120666) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 126451354222620) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750395977) (lf 126452293746784) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566565) (lf 792710503452540940) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 918836583665713157) (lf 7969930276531855818784) (lf 5435957261)) (node (lf 3959840787) (lf 94566322405420) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 138000520839188) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 8191210129628363997196) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 117656804900950) (lf 855787287454646328) (lf 14698373275)) (node (lf 1548465) (lf 981901273039798326) (lf 1548465) (lf 1548465)) (node (lf 843875) (lf 1130507970812559392) (lf 843875) (lf 843875)) (node (lf 3211591) (lf 120956345565204) (lf 3211591) (lf 3211591))) (node (node (lf 10773096719422698307588) (lf 981880382318559260) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638077641) (lf 102262903799866) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 936852083230507068) (lf 1941731) (lf 1941731)) (node (lf 3219847) (lf 122060555403284) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 95666437472284) (lf 7674593214670058078230) (lf 286731)) (node (lf 783718705347707014) (lf 963872580610506780) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386380) (lf 981901275455766612) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 1130525565012131902) (lf 7315693613) (lf 7315693613))) (node (node (lf 2885902347) (lf 837765192095219717) (lf 738678303577374752) (lf 2885902347)) (node (lf 8707709976289488486540) (lf 94564442882092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 137998104690700) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 693631312187310092) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 102263507779642) (lf 6936768496512700645414) (lf 12013723795)) (node (lf 171527639580696) (lf 8486340039101441851438) (lf 171527639580696) (lf 171527639580696)) (node (lf 14564368537) (lf 1130491477466808342) (lf 14564368537) (lf 14564368537)) (node (lf 3260709) (lf 8191029986742780477454) (lf 3260709) (lf 3260709))) (node (node (lf 14966595739) (lf 8322285573) (lf 7231979464182001549372) (lf 14966595739)) (node (lf 125908377182403) (lf 125351842578486) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062977070778040484) (lf 1022425978070679588) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293529) (lf 972865486348091412) (lf 3293529) (lf 3293529)))) (node (node (node (lf 7158066364012550996100) (lf 8926265372) (lf 7674737329858134196246) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 981901273039798300) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 1035945568885276758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1022435876628267088) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 95666572230702) (lf 846764694902865952) (lf 80999653353768227677749252)) (node (lf 105015240155303) (lf 8412634126500250615852) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510330785989) (lf 1022431474018287628) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544365527102) (lf 8191075021639542636556) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14429642899) (lf 112159112429644) (lf 7674737338654227218470) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 963865986225324078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1022405086678351898) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178801) (lf 7674593210272011567118) (lf 3178801) (lf 3178801))) (node (node (lf 14966841487) (lf 126452159528965) (lf 990900782423916606) (lf 14966841487)) (node (lf 118210990497987) (lf 918836587021303866) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 846773493613166640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408231) (lf 972874282441244692) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 783720902088310828) (lf 990879889286758426) (lf 1368199)) (node (lf 12550791339) (lf 119854284357660) (lf 12550791339) (lf 12550791339)) (node (lf 14966939791) (lf 1026940570264436826) (lf 14966939791) (lf 14966939791)) (node (lf 111830139851395718072385586) (lf 1044959923018727518) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187983) (lf 125353251864630) (lf 7674701306558673305632) (lf 1187983)) (node (lf 11215841098488869093392) (lf 8412697176895033917484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 1022431474152505358) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 855760899175546892) (lf 3195149) (lf 3195149))) (node (node (lf 118757994471574) (lf 116557293256788) (lf 7969849220534656024624) (lf 118757994471574)) (node (lf 69823216705583) (lf 963872580610506806) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827035) (lf 1130525562596212762) (lf 1827035) (lf 1827035)) (node (lf 3506491) (lf 8191210130727875624974) (lf 3506491) (lf 3506491))) (node (node (lf 1319065) (lf 963864884028997660) (lf 999920078051590232) (lf 1319065)) (node (lf 7047028805) (lf 1026922976333529146) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 124807723647032) (lf 909421) (lf 909421)) (node (lf 3482023) (lf 936853181466918932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646727) (lf 1026915282100977708) (lf 846761396367982618) (lf 1646727)) (node (lf 97318390292621) (lf 8456634396) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 1035953266137808996) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 882782497342128140) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 954865384644313146) (lf 990910676015448096) (lf 9731956877)) (node (lf 12550824099) (lf 918829986595913774) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 138001326243860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 990910674673270796) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 1026940570868416602) (lf 1044938474622779448) (lf 18143888236565)) (node (lf 4765294659) (lf 1026938369496236086) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 1130512368859136032) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 792718200033984532) (lf 3342663) (lf 3342663))) (node (node (lf 11611185315) (lf 95665028186140) (lf 11611185315) (lf 11611185315)) (node (lf 6107537483) (lf 8486457149184428113996) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 120958896332860) (lf 1958115) (lf 1958115)) (node (lf 3441021) (lf 693636809745448982) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 9060139036) (lf 7010555464011580047382) (lf 1138821)) (node (lf 1035923583015338118) (lf 1035930175722176540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 116556689047636) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 1022431477776384068) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 918829990421299246) (lf 747685502832132128) (lf 11476770955)) (node (lf 34637904994347) (lf 94566321930284) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698569923) (lf 1130491476795719692) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 7969687071156861091852) (lf 2056379) (lf 2056379))) (node (node (lf 945853788618670227) (lf 102263507877946) (lf 8191147093527231856678) (lf 945853788618670227)) (node (lf 34638710399003) (lf 7822338317239982850094) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 124804636540950) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 990876589946519566) (lf 3227943) (lf 3227943))) (node (node (lf 12819112079) (lf 8456503303) (lf 8560145037491505184828) (lf 12819112079)) (node (lf 7822338331541218279556) (lf 126452293746742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 846766893925957652) (lf 3440987) (lf 3440987)))) (node (node (node (lf 303109) (lf 126450682527749) (lf 990906277297782806) (lf 303109)) (node (lf 15637749925) (lf 116556554731548) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 8486529212276024311894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 1022439175163199568) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112709673787531) (lf 95666438127662) (lf 120957016932384) (lf 112709673787531)) (node (lf 7010555477762724118670) (lf 954857685445673004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118761551708356) (lf 1022439170599796748) (lf 118761551708356) (lf 118761551708356)) (node (lf 3326211) (lf 6494001588452941152268) (lf 3326211) (lf 3326211))) (node (node (lf 2214797335) (lf 963886877416013908) (lf 846773490995888176) (lf 2214797335)) (node (lf 33539064438813) (lf 981880384734838830) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733455565) (lf 137999044509722) (lf 121510733455565) (lf 121510733455565)) (node (lf 3408183) (lf 6936768483318561112078) (lf 3408183) (lf 3408183))) (node (node (lf 999903581619568782) (lf 8322416647) (lf 990910678028714046) (lf 999903581619568782)) (node (lf 14430036163) (lf 954865383100809274) (lf 14430036163) (lf 14430036163)) (node (lf 57731273498697) (lf 1022431476434206768) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178857) (lf 104457765847060) (lf 3178857) (lf 3178857)))) (node (node (node (lf 204807) (lf 837764097616855084) (lf 747682204297248794) (lf 204807)) (node (lf 6862972516324592599178) (lf 126450683084828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845455) (lf 119855089844314) (lf 16040845455) (lf 16040845455)) (node (lf 2023603) (lf 6493893502061884063756) (lf 2023603) (lf 2023603))) (node (node (lf 1433743) (lf 9060614198) (lf 8560145022098342395936) (lf 1433743)) (node (lf 11879702697) (lf 1026915279752134700) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 1044959917650018318) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 7010609501709550452748) (lf 3211535) (lf 3211535))) (node (node (lf 10404224881745549475850) (lf 117656670437462) (lf 8560172052492199690288) (lf 10404224881745549475850)) (node (lf 1564859) (lf 1035930175722176566) (lf 1564859) (lf 1564859)) (node (lf 53332689952801) (lf 1022408385615937568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 999920073085534222) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 94565516541980) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 102263037886522) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 138003608223800) (lf 909411) (lf 909411)) (node (lf 3424627) (lf 936856480001851412) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646725) (lf 94565516541957) (lf 7010609509406131847194) (lf 1646725)) (node (lf 103915728511141) (lf 7527055302971760164908) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716473473078722576) (lf 125352782200932) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986798679) (lf 999876089398591500) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 981886982274367546) (lf 1044956070567280672) (lf 10805715085)) (node (lf 1540274) (lf 95663954509870) (lf 1540274) (lf 1540274)) (node (lf 53332287348821) (lf 124807857881108) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 747675606019375118) (lf 3326231) (lf 3326231))) (node (node (lf 33537051025429) (lf 119855828041818) (lf 936856480001851448) (lf 33537051025429)) (node (lf 14161584323) (lf 117656200593462) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971973) (lf 1022435873407041568) (lf 59930430971973) (lf 59930430971973)) (node (lf 3539277) (lf 936833390257324052) (lf 3539277) (lf 3539277))) (node (node (lf 125905692598437) (lf 112155286749212) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980291) (lf 963882478765523020) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1130525564877914172) (lf 1859787) (lf 1859787)) (node (lf 3359103) (lf 720658407509721110) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 102263641554972) (lf 120956345843734) (lf 1138823)) (node (lf 3825541159) (lf 954875276826345500) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 116556689178708) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 1022439174357893188) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 963865986829303854) (lf 792721499105919008) (lf 11476885643)) (node (lf 61027123601455) (lf 7896044227642150830124) (lf 61027123601455) (lf 61027123601455)) (node (lf 46734814781461) (lf 124803965452300) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711436586065690684) (lf 6125039685380314759180) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10182981046451145187332) (lf 102263037575175) (lf 120957419585574) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 7896161322331974303790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 1022425977131155478) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3440941) (lf 720654009463209998) (lf 3440941) (lf 3440941))) (node (node (lf 12819062935) (lf 125353251962980) (lf 990906279847919676) (lf 12819062935)) (node (lf 8412670172896167501956) (lf 7822338323837052616762) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777095) (lf 1022421580158320678) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 91263223513108) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1613957) (lf 9060614172) (lf 8560289131788860375062) (lf 1613957)) (node (lf 3154485291) (lf 1026938369496236060) (lf 3154485291) (lf 3154485291)) (node (lf 14966988999) (lf 117656200806486) (lf 14966988999) (lf 14966988999)) (node (lf 958547) (lf 124809335472216) (lf 958547) (lf 958547))) (node (node (lf 918813498284261508) (lf 102263507337270) (lf 7231970441589584003104) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 954857687458938924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775721031) (lf 1130491476929937422) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 792710503989641228) (lf 3383707) (lf 3383707))) (node (node (lf 3825410069) (lf 116557293027412) (lf 1044931877552980016) (lf 3825410069)) (node (lf 1423205656064000028) (lf 95665968119854) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 14832795852) (lf 1022421579353014298) (lf 14832795852) (lf 14832795852)) (node (lf 3211577) (lf 936826793187803150) (lf 3211577) (lf 3211577))) (node (node (lf 53328528777241) (lf 9060728944) (lf 8560289153779092930622) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 8486466146488078221370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 124809335144496) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359083) (lf 122052099375124) (lf 3359083) (lf 3359083)))) (node (node (node (lf 335889) (lf 918828887084204039) (lf 990883187821690906) (lf 335889)) (node (lf 33538393350181) (lf 1035953265466703900) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065159822) (lf 125352647884896) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1859795) (lf 693631310173995020) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 9060712502) (lf 8560172043696106668064) (lf 3288473615)) (node (lf 797232803100295312) (lf 1026915280557473836) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415255) (lf 124805575901204) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326223) (lf 8191201122429109239820) (lf 3326223) (lf 3326223))) (node (node (lf 12550627475) (lf 117656066375685) (lf 8560226095687728234544) (lf 12550627475)) (node (lf 1564861) (lf 954875276826345526) (lf 1564861) (lf 1564861)) (node (lf 1585320401457250336) (lf 846764697520144416) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260741) (lf 82467130359828) (lf 3260741) (lf 3260741))) (node (node (lf 12013887651) (lf 837765192095219740) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 1026922978078392378) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 1130507972691607612) (lf 811051) (lf 811051)) (node (lf 3277173) (lf 120960238354452) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1384601) (lf 94566926483500) (lf 990896381961420826) (lf 1384601)) (node (lf 130304812916909) (lf 783720900679024684) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912656949392) (lf 126452293927014) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023639) (lf 6936651388628737638412) (lf 2023639) (lf 2023639))) (node (node (lf 14027071633) (lf 102263641866298) (lf 7010609514903689986084) (lf 14027071633)) (node (lf 34638441930791) (lf 95665833558062) (lf 34638441930791) (lf 34638441930791)) (node (lf 103971162662587912732344344) (lf 15235514388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178785) (lf 936826793187508238) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477261) (lf 119855693938778) (lf 972891874627551288) (lf 33537319477261)) (node (lf 46734412161093) (lf 119855089664054) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 1022439171941974048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342673) (lf 1044919782924828692) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 6442893340) (lf 1368103) (lf 1368103)) (node (lf 1794251) (lf 112158642536524) (lf 1794251) (lf 1794251)) (node (lf 1663147) (lf 1022424880303865918) (lf 1663147) (lf 1663147)) (node (lf 3473791) (lf 7674566193072293806102) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286727) (lf 94560953008135) (lf 747680005273993238) (lf 286727)) (node (lf 88859811120682653817520134) (lf 8456159260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 963886876006727764) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 124809335259198) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 95666437537838) (lf 999920073890840602) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 954857684640120876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 1022395190134030348) (lf 14430150867) (lf 14430150867)) (node (lf 1908953) (lf 5903651734897633214476) (lf 1908953) (lf 1908953))) (node (node (lf 1812111379) (lf 1035930177802911802) (lf 999920074561929252) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 8043618181331607306286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 1022401787874983958) (lf 14564384969) (lf 14564384969)) (node (lf 3178789) (lf 7305586271203111387150) (lf 3178789) (lf 3178789))) (node (node (lf 10805797015) (lf 8926396512) (lf 999917870841004088) (lf 10805797015)) (node (lf 97926681115943859833552900) (lf 8322285622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474179749) (lf 846766896543399972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178841) (lf 846764694902669332) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 117656670355484) (lf 990896381692985366) (lf 1335443)) (node (lf 3825606697) (lf 112158508154908) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 981902374833176662) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 138003474858054) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 1035923578652311557) (lf 990888685782564896) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 837764097012875308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308436063486509076) (lf 1130511268005314572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529118) (lf 7674566187574735667212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517546404981246148614) (lf 1026932874152804428) (lf 990896382766727206) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 954858786970566702) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 1022439171270885398) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440943) (lf 8560009904213916385294) (lf 3440943) (lf 3440943))) (node (node (lf 12819030159) (lf 126451354222597) (lf 1044956072446328892) (lf 12819030159)) (node (lf 98531217821732469624815622) (lf 8486421110491804434490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1022439172344627238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391845) (lf 846773490995822612) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 8455946245) (lf 7010483408616565243930) (lf 581639)) (node (lf 12550774955) (lf 119853210615836) (lf 12550774955) (lf 12550774955)) (node (lf 16040730767) (lf 119855223930970) (lf 16040730767) (lf 16040730767)) (node (lf 811091) (lf 138003609256030) (lf 811091) (lf 811091))) (node (node (lf 9961448974183116652550) (lf 117656670355510) (lf 8560136014899087638560) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 963864886579478572) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232641372183) (lf 846754801915494414) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 990888684440387596) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 116557293158484) (lf 8191201142220318539824) (lf 10805780631)) (node (lf 1564735) (lf 95665968250926) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 124809334964250) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 8191201123528620867598) (lf 3391803) (lf 3391803))) (node (node (lf 1297089471455658000) (lf 837764092583575580) (lf 990910679236673616) (lf 1297089471455658000)) (node (lf 7047028807) (lf 8486484160886587736122) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 124807186710584) (lf 15638241481) (lf 15638241481)) (node (lf 3408241) (lf 120958896013332) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1187975) (lf 94566926254124) (lf 7969786158045244817434) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 126452159528988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 8322416736) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566549) (lf 76969572204556) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288604689) (lf 918836587491065914) (lf 990906277968871456) (lf 3288604689)) (node (lf 1532083) (lf 94566456623148) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 15234170900) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293461) (lf 8560145011103226118156) (lf 3293461) (lf 3293461))) (node (node (lf 120409073868947) (lf 119855693693018) (lf 936852081955274808) (lf 120409073868947)) (node (lf 1548449) (lf 116554675683382) (lf 1548449) (lf 1548449)) (node (lf 811075) (lf 1022424878290599968) (lf 811075) (lf 811075)) (node (lf 3227975) (lf 720660604922314772) (lf 3227975) (lf 3227975))) (node (node (lf 88255274378863047984037892) (lf 95663954444316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 102263038017594) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 1130517868296405052) (lf 2056429) (lf 2056429)) (node (lf 3375485) (lf 127558113624084) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 95660598853639) (lf 990883187553255446) (lf 548875)) (node (lf 8486285992611741450374) (lf 981886979388424220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 1026937269984690260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 1044959920871243838) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033385995) (lf 837765197128482862) (lf 7010501426313609642016) (lf 5033385995)) (node (lf 8707709974640019669132) (lf 1026915279751790636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 1022399588180606988) (lf 14698602707) (lf 14698602707)) (node (lf 1007707) (lf 6936669403027247153164) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 102262098051079) (lf 7010555472807673069606) (lf 14161207443)) (node (lf 1405154423445192728) (lf 837765195719196718) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 977398781112287384) (lf 1022408384944848918) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3309861) (lf 6125012664882062114830) (lf 3309861) (lf 3309861))) (node (node (lf 10805764239) (lf 8926494816) (lf 7674701321951836094524) (lf 10805764239)) (node (lf 117111747322053) (lf 125352647884854) (lf 117111747322053) (lf 117111747322053)) (node (lf 1044961022799544484) (lf 124809335046180) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342681) (lf 120957016735764) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1089541) (lf 9060483100) (lf 7969885235038023893014) (lf 1089541)) (node (lf 11879653543) (lf 116554675683356) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 117655261151318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958063) (lf 1130522267685158992) (lf 1958063) (lf 1958063))) (node (node (lf 81000833945388945089052676) (lf 95666438111278) (lf 855771894291824672) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 918828889500385324) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510599237829) (lf 1022435872064864268) (lf 121510599237829) (lf 121510599237829)) (node (lf 115457101795695841518534718) (lf 8560009903114404757516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 963853893275631750) (lf 112157702848519) (lf 990906278371524646) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 981880382721572910) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 1130491477735243802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244337) (lf 7969741115451901263886) (lf 3244337) (lf 3244337))) (node (node (lf 855771900466610318) (lf 126452293746693) (lf 7969930293024530235454) (lf 855771900466610318)) (node (lf 14430052551) (lf 8043735281518988918842) (lf 14430052551) (lf 14430052551)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 120958090608660) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 94561624227845) (lf 8191075029336124031002) (lf 1630343)) (node (lf 11745452171) (lf 119855089664028) (lf 11745452171) (lf 11745452171)) (node (lf 16040845511) (lf 1035947768579670106) (lf 16040845511) (lf 16040845511)) (node (lf 2056439) (lf 1130531064717836382) (lf 2056439) (lf 2056439))) (node (node (lf 11745222795) (lf 126450682740741) (lf 7969849211738563002400) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 981879284283686956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215052822) (lf 124809334865934) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244301) (lf 972854491232010252) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 116557159055444) (lf 990896383437815856) (lf 1269787)) (node (lf 69823216672815) (lf 981886979388424246) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827031) (lf 1044959918455324698) (lf 1827031) (lf 1827031)) (node (lf 3522875) (lf 990900779202691086) (lf 3522875) (lf 3522875))) (node (node (lf 1319057) (lf 981879282806915100) (lf 1044956074325377112) (lf 1319057)) (node (lf 5973352521) (lf 1035930175722487866) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 138002668585016) (lf 893027) (lf 893027)) (node (lf 3539313) (lf 120959030247444) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1187973) (lf 1035922479140667397) (lf 855768595756941338) (lf 1187973)) (node (lf 103915460059301) (lf 8456732700) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192721) (lf 1035953266943115364) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800679) (lf 936825693675880460) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715087) (lf 963872583764852794) (lf 8191327234213792120864) (lf 10805715087)) (node (lf 12550824083) (lf 954858784151748654) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 138001460477972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 8191327223218675843084) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 1035947767908483077) (lf 936853181466918968) (lf 18143888236557)) (node (lf 5033730115) (lf 1035945568885194806) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779)) (node (lf 3375437) (lf 84666153648148) (lf 3375437) (lf 3375437))) (node (node (lf 125905692565667) (lf 95665833492508) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521091) (lf 954875278705459276) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 124809335242812) (lf 2056431) (lf 2056431)) (node (lf 3473789) (lf 7010456384819777716246) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 102258473926661) (lf 8191147084731138834454) (lf 1204357)) (node (lf 1384489) (lf 102262098051100) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1026937270790029396) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1130517868833275972) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 954858787440328750) (lf 6936723457217891975200) (lf 13624254603)) (node (lf 34637904994343) (lf 94566456148012) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569875) (lf 1022407284762116108) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756268) (lf 990876589812301836) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10182728842672787832836) (lf 102263642095674) (lf 8560081975002093977638) (lf 10182728842672787832836)) (node (lf 34638576115739) (lf 8412634127599762243630) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 846759199962005526) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 8191048001141289992206) (lf 3260711) (lf 3260711))) (node (node (lf 14966595727) (lf 9060728928) (lf 990899682778054716) (lf 14966595727)) (node (lf 8412634141899923931268) (lf 8322416694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 124805710282790) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490139) (lf 972867685371379732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 565253) (lf 126452897726492) (lf 8191291199919214952470) (lf 565253)) (node (lf 15637815465) (lf 116556688949276) (lf 15637815465) (lf 15637815465)) (node (lf 14027415751) (lf 1026938371241181270) (lf 14027415751) (lf 14027415751)) (node (lf 13577312605488510795824) (lf 1130525566220091472) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552835723) (lf 95665967710215) (lf 999887084515164192) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 8412670155297269645356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960574963908) (lf 1044959917515800588) (lf 120960574963908) (lf 120960574963908)) (node (lf 3416479) (lf 6936723446222775697420) (lf 3416479) (lf 3416479))) (node (node (lf 3825410071) (lf 963886877550231636) (lf 855780690384846896) (lf 3825410071)) (node (lf 68723570860077) (lf 1026916379263762478) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510666338508) (lf 846761398985261082) (lf 121510666338508) (lf 121510666338508)) (node (lf 3424567) (lf 7674638246268285353998) (lf 3424567) (lf 3424567))) (node (node (lf 999903581619536014) (lf 9060712560) (lf 8191327250706466537534) (lf 999903581619536014)) (node (lf 15503777987) (lf 954865383906115642) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243913) (lf 1130517867491098672) (lf 62129454243913) (lf 62129454243913)) (node (lf 3228009) (lf 114354578456596) (lf 3228009) (lf 3228009)))) (node (node (node (lf 335879) (lf 837764097751072812) (lf 6936723453919357091866) (lf 335879)) (node (lf 1417261) (lf 7516979228) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159878) (lf 119855224062042) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056419) (lf 7010402336126691033100) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 8321941509) (lf 7674728328156437577760) (lf 1187857)) (node (lf 11879702673) (lf 94565516967980) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 124804904730644) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 7674692288364302270476) (lf 3244303) (lf 3244303))) (node (node (lf 10404368996933625331722) (lf 117656804655190) (lf 7969930285327948841008) (lf 10404368996933625331722)) (node (lf 1564847) (lf 102262098051126) (lf 1564847) (lf 1564847)) (node (lf 53332287299617) (lf 1022413883174158368) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 1044956069359321102) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 94566321848348) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 8486529196882861523002) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 127558583386168) (lf 909387) (lf 909387)) (node (lf 3473779) (lf 120959432949780) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1253521) (lf 94566926385196) (lf 7674692296060883664922) (lf 1253521)) (node (lf 97318390243469) (lf 7822203208151649861676) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461164236816) (lf 125352782299236) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798647) (lf 1044912086343385100) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 981886982408585274) (lf 8560289137286418513952) (lf 11879456909)) (node (lf 1458340) (lf 1026916379263418414) (lf 1458340) (lf 1458340)) (node (lf 53332287348809) (lf 138001997414420) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 792711602964168718) (lf 3162395) (lf 3162395))) (node (node (lf 33537051025421) (lf 119855089664005) (lf 120959432949816) (lf 33537051025421)) (node (lf 14161600707) (lf 119853210615862) (lf 14161600707) (lf 14161600707)) (node (lf 64328477483045) (lf 1130522264463933472) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178833) (lf 972862187813158932) (lf 3178833) (lf 3178833))) (node (node (lf 15369314469) (lf 116553870131228) (lf 15369314469) (lf 15369314469)) (node (lf 14698520779) (lf 963882478899740748) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 1044938474623098940) (lf 1859755) (lf 1859755)) (node (lf 3383707) (lf 6936696430122569564182) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 112159246352412) (lf 7010609507207108591638) (lf 1204359)) (node (lf 7046766631) (lf 963882476215304220) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 981902372954128470) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 1130525565414785092) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 981880385204600878) (lf 6936768493214165762080) (lf 13624369291)) (node (lf 34637770711055) (lf 837764095133827116) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 846753702403866636) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088513050675347516) (lf 6493974566855176880140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1237015) (lf 102263642112058) (lf 1044926379994841126) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8043735274921919152174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 1022431474689376278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457325) (lf 6936696425724523053070) (lf 3457325) (lf 3457325))) (node (node (lf 14966546583) (lf 125351842578439) (lf 8191291220809935880252) (lf 14966546583)) (node (lf 1630279) (lf 7896125300132025040954) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 1022424878693253158) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 846767993437601812) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 8321728517) (lf 6125039693076896153626) (lf 1105927)) (node (lf 3959791659) (lf 1035945568885194780) (lf 3959791659) (lf 3959791659)) (node (lf 16040730823) (lf 117656200904790) (lf 16040730823) (lf 16040730823)) (node (lf 958515) (lf 138003475005528) (lf 958515) (lf 958515))) (node (node (lf 918828891447050372) (lf 102258474139655) (lf 7674692299359418548256) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 8043744281021662281772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775720983) (lf 1022407284896333838) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 6936768482219049484300) (lf 3178761) (lf 3178761))) (node (node (lf 5972893717) (lf 1026937272199315540) (lf 7010609521500759752752) (lf 5972893717)) (node (lf 1548475) (lf 1026916381008625710) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 1130507970409906202) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 120955808972814) (lf 3227961) (lf 3227961))) (node (node (lf 53328528777233) (lf 8926511228) (lf 7969885260326791331908) (lf 53328528777233)) (node (lf 1646665) (lf 963872582355566650) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 138003474677808) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 127550328602644) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598033) (lf 954857687928700972) (lf 8191102050933888303130) (lf 598033)) (node (lf 26941055082509) (lf 125351842578460) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065127054) (lf 125352782102624) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1859763) (lf 720652908340871180) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 8926511158) (lf 7674737335355692335136) (lf 5435957263)) (node (lf 1466419) (lf 1026915281362780204) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 124805710135316) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178773) (lf 8560136003903971360780) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 117656670666838) (lf 990910677089189936) (lf 14698111123)) (node (lf 1564849) (lf 963882476215304246) (lf 1564849) (lf 1564849)) (node (lf 1585320401054597152) (lf 1022420480244023328) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293509) (lf 846759197344448532) (lf 3293509) (lf 3293509))) (node (node (lf 8338730055520019054755) (lf 918829986595848220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1035930176393625658) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 882808887701962812) (lf 614443) (lf 614443)) (node (lf 3252619) (lf 999913472794427412) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646745) (lf 94567060701228) (lf 8191210137324945391642) (lf 1646745)) (node (lf 130304007577741) (lf 783720901484331052) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 8456732784) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7010438364923710062604) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027202705) (lf 1026922976333217797) (lf 7674701308757696561188) (lf 14027202705)) (node (lf 34638441930775) (lf 95665967775790) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438565912) (lf 16846127124) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211553) (lf 120955808677902) (lf 3211553) (lf 3211553))) (node (node (lf 33537050976269) (lf 125353251864672) (lf 120960238354488) (lf 33537050976269)) (node (lf 55531042086981) (lf 119855223881782) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 1130525562998865952) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375445) (lf 738678302235164692) (lf 3375445) (lf 3375445))) (node (node (lf 56628540153895) (lf 125351036895260) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663115) (lf 1035940071998275660) (lf 1663115) (lf 1663115)) (node (lf 9224444023323630321834) (lf 1022431477373730878) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506559) (lf 7969714098252183502870) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p32468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc3f3879324b2174434e526b8d1e0fb4307926aa54f035422e52a5872610aa3c8c68f0f461e4493d524b8cc212ca3c8c7910d4e1af431c924aa5471fdc3c8527b8d1e147428d85d724f51ab634686aca5431a541298169065d4a7e33986aa8f471a2c3fa87f90d7a1adc3f38793253d1ae635c87a2a477019491d8310a53f147428d85d10c7a1a5a94ec6210ce61a9a94dc4f509954a660bb8ee4a517184494586a6a52f122c246802ca4ef1a5493b44ef8d2a059493a44e989de194c27452958c521a34339834f0d514a4e1ff83fb00594a4634686970e564a3e346866f0c4a1aa22cdc5650b354a362b6862b077619fc2d746a18cce1a82945c72b0d394a26118822d0b19083e2b68571041d1ef635e87bd0bc14a1e2f087e70fee1ef23b9c7730f4a1c823cbc6b90f2d4a163f58792a507100c940c401005949fe1fc83f50059306660c8792a4fb1ebc3fd527b8c861a9a93cc56f0ae200b293bc355066149d6247854b0a651dc63e68770a4e718d4938c7e90fd61f1a937d1e10f891c96304925f0c6a1c943fb87c4a4db0fb4346926b8ff21adc3c987f50d7a1f9c34b863d0a3149a631092678d1a1aa2932c1db0429498e06a824d06b20aea930c0c308b51cae92287f48d771aec39547278b321c9c3d7c7e10f5d497e11e82c305414976357925ba4860a828ffc68f04820d340a891ff0d5d496634785190c7a1a6a92bc2e10635495612082e10645494e24084c8a4a31814927c68b0d2d1a9e34686a6a49b118c319524b8fce1a5a924c519081a1e443fb876ea48f1e44922c7f70fcd1ca63e68728a4871ca43e687fca48308343168210a47f0134106862d23d148f6187806524771d04362c7c30d890ab6026822f055a083205dc03904f602ea91cc13b020e045c0e292378dc21f9437f415b891e14b20acc15b0016056291ac0e103810556001800502a948c632a866109cd438691890e107864392855d235213a08ac8555235844e08a485c5233a1d643c41e890e4a1d70f4c1e790eaa4630f141e790dea433168c1ed9218a45f074c0fd5229a1960f1c86a50dda45243741e490eaa45b18542e5522b9ad60f0c6b7522987a20f3486b52278d2a091c2ff52258c56488e1f985fea433013490c522184520894845521b844e0c2a90cc21100560ef28fec04f07b6020a8fac28123d700e405d47098fca1c2263dc04d18f547a611691e88c1b003400081e50c1a07a28f4c04d03a6084263dc2110032020a636c04d045e084a3b1c7e30ec51a7e35e87e70d3d313e34587450e9a1af435c87e70f2e146c28e863d0ba21a7a61cc3e501051d263a4869f0fce1af43a287d10636177432647498b9e174c326831b0faa1f843a44bff86aa48625c9c0770a1d2b8e24084f509911e0e5328c7b0d1a1e0c1a38b930ce62ffc61c85450d561fd435e87e706aa2b8c5ef4bff98f631b46278bff0f054766317846097ff152c5c983470d260d541ab8bdf168218a412091ef029e47a24d5c15f02c600b24d4c7f70e891e0e6368c4f0d26299463d89ab13521e0c0a7815f02c605945ef83fd0a9a47645ff8545187247ac5a0834d0c5209045c991ef8d1a0b84339832323f61aa28f5c0d50c5e117423083d7076a00b42b8824b0bfe0aec20e82d708f92ffe532878302ca2f7c3468b930ce60d2c35587f50d7a2ffa8ecc54d0d2647648fe91b8a3bb48342ac4c198d6e1fe23c1c69323ba1af43c187f50a9a47d42a691ef0d1a11fc244848f183230e433884f50d4e132c314811f168203540dc51dd8d1a47745ff8bdea3bf1a4c2a6852e97ff1f9c571cc7906721a7434d91df0c02182c307866717fe2b8a8eec68d23d647743fa86bd0fce486a8eec6930d1a26ac4d4854d23ba0cc42fe825104a647568ea8532a43f0ed401651ef8d2615148f48c3898db299463d868d23de1af43f38c6d029e05445ef83552437486c90cc695048e0d041964c6d98f629946368bdf24320ce463c521d81aa0aea90dcae323be31e290cc54318f247f48fc52178d1a0d3431482410d5a47fe8fd831e98db31ec53291ef0d7a1f9c3468c7923fe31b28fec34b172547be2a187f50f221a348fe86ab0d4e0d1c2eb91ef0a3a05445ef521585ce0be2909c4f50ab1162e2b5858aa4231a4c1fb8530a41f1a4c8f4520da3c21e72905c38b005948260f98082a40f1a4c247854907fa14aa902c693091e15248fac3fd0a6531b634682e723be2b8c8fa869b0d3a199433386010c1e2ffe6368c1917fe480e0fc92018ad60e4c2c851f58d1a480c8ef8ae3240219948fa52038d2a0cbc12391df15c5480634691df0d2e2b8c30591f5a3ea31b28ffc3330d3a18441a18ae2a3fb19cc5c951f98d1a47e435e87e70d3618e431f86ab063a47ee3fc87478fd61d1a8fcc68d0e8a1fd418e86450d5547d612391f506660c9c8fbc1f905e547d634a833323e70b9c19451f18d1a1e443c986bd0d6e1f9c3fc86970b9a1a9a8f7c6950d1a1a9c8ee85d70c5214745a0814f049a0cc28f6c6d30fc61dda8f5c6950a7e150c2a28c4f187205948f4c3fd091e14ca8f3c2e1064147961768210a3c71a3c2418518a3c31fdc3fa51df8c221a7419d8a64a3bb2e4c33982ed13561aac3538347069e18745a0824d01aa0afc15d822f0421476e2988661065d476629f85450a56123c61c51d78a62475624a84970059) (ReplayFast.packedGroup 6 0x15942cc47dd8d264c923edc17b1d1d1f6602192f68faf159498347d18d1a4c5a3e6c68f25851f2e01a92cc8f87188c92f47bf869249523dbc68d253d0c7e348831e8afb158c2be41178066045a2cbc5650b2d079e01a81e683d300d40f441e5806a07921c3c037070d0e0e01b8382870300dc1c04385806e0e12058c031016102b601880ac815f00c405741278086049a092c043024904a602181288247010c091411b8066046a063c041018d032602080c8840b01141024207808a081a101c04504050476019811c823300cc08c47a78d22479a1d2c04707490e9e02383a68747011c1d143ab808e0eaa1d4c04707511aae34686aa8f4b1fac3d346c78fee1b1a3aec7c30eb91c5e3e187168e1b1f0c38646d18f861b42398c7c30e611b663e186d88ef71f0c3bd47698f861da23b3c7df0f6d1c563ef87148ddf1f7c37746e38fbe1b8a3abc7df0ecd1ce63ab87388e471d5c39146fb8f4a1bea3ddc7cd0f7d1ea63e687ca8f031f843c047618fc21ea23aac7550ec11ee63aa87ba8f1f1d543c7477d8eaa1df23b6c7550ed91e6e3cd87b88ea71e6c3a947338f361cca38cc79b0e311c3e3cd870e8f831f943e046b38fca1aca3adc7e50eb51ac63f186b08e231f8c388466b8fba19aa3e0c7db0cd519363ec864c8d931f5c32646c78fa219322f0c7c10bc1019636480648d831b1c03246bf8d82019235ac6bf00c9004e35a80128d671acc009474f8e9e1d5c40086ae86371a4418d43238d220c8a18ec69106390c8634883208d3b1a2c34e46af8d1a1aba28ec68f0a39148634785208a331a3c28c451b8d1e146a28fc68f0a3d15fe2b1857e8b03158c2c053298ade4ca2932c04d24c948fe116923ea483013492040bb81ee02ea944c56b2511498e3179262a4eb1a4c93a415b8d26056a8f9c69523e548be116922ea43308c490c533d812647d2106c04d041908460268210842b013410a43bd809e0ef2109c04d042507ee01d81faa3cb01348f2452f8d2614ba296c6930a590cc634a83308a671a4c299452b8d2614aa298c6930a6102fe01c80be817b00e405e41df8ae2077a1bcc56f06f116be2b685ae825f012c09740c1807203022c6c56b0b19163e2b5858e8b5b15b42d645ab8ada16aa2d4c56d0b51169e2b685a6872f00f41cb4395807a0e521cdc03d07350e6601e8398873b00f41ce43298d2a0ca2195c69506550cb634a832c865f1a5419745918ad61642997c68b265d476e34991da841f013410746b18d62004a99dc13724794ce61de856f06ee198a99bc663022a4cc299ac5f704a6094433193338922124c01653318bee17d405092788933008424c45998c4a1662997c68f0d1a3162996d0db0af24242978c02507fe4bc2995cee31f9e05e4868532987b20f7c1bc532782da05e474b53258912198a991cfe502f23bc234fc68b0d3d4c861a6834911bd4b8e428884d06922152960c5650c4e19dc990487190e2214442688550aca189c33b820104824b8a922c34d24891fa696087e8a64308042cc52458c521d1634592448d7b1af43a2531f8cca182c34cc68b0d311c7e3e6871ea63b05cc696531b8076485298cd0411f0605cc74f469b8d161a6a81fd03f1d3a05cc7c05055a0aa3e740b69094a62f12142a3851aa48b1a643fad2450fe946368ca857923194c562a386a6a6273f4c773817921a941167478ea302e64112747c16d02f23a3a34fc69f0e894c4601d82f6a61f1a44120834906354b8e2cc92e306351c9e394874a854f189c33b82010e4e0a9a986c03d096a13cc2ac530b8a0a139a3d5c7cd0f551b4e2a1928a818b01043f186d301894c2602080c4a60f18942cb46c38fbe1b0c03247058efa070c3aa8704a60b11d43bcc77900c94b5603292d503c94c0e332860b0ac60bdc17a81e1066615fc34c93018f521f843f652ff89ae136c0db52fd8f0e1bae3f186ea8fa71fac3e9864ca5cf4b9c37746e18fca1b8297dc70103954be6399879b0db54bde0828124a5eb1a4c979cc6b188a151c61852f1877a1182977c34f16214b5e5ac92d717351cde3f087368fab1f843ea864c8f171f7c3c552ed8dfa4bae3f186d2a5d3070c3c592e78fbe1c02972c66f0c4a117422d853f073e1abc93e8596a5c71ec43a552e186922e6a366c7e50d994b7e0d6845aa5bb0c0491e52db829603ec04152d986964b5e1a68afc984303f4041496d8a8630824b5c96d12d6020a4c0c97f1302020a96ac7090d811cd63a387348ef31b0c3ef8778a5a7012415f470b8fbe1c2a4d2c9a3134a020a968c0f3010547fe314867123fd4b3e09b814509951a5e8f186670ba21a5a966c22103c94b2e348834b253d1e163f08784a59303fc04152c78eae1d3a3d8c7cd0f61495e348834b24ad1fd63fa87450d531a34354864506354b164d487e6a58712142a08518a5831fac3cf52bf8cde18943535291868e4a4295ec3fd0bfd49ee3d1927aa57718bc2ff52b98676464295bc3f308554ad61f08082a3b70fdc24485350a61475e34a91d7065e476c17682ef25051bde3f186f6a5671c0c362c6c500c9475e34a85fd04a2094c8eb52b18e021cfe3ef873e8f1b1e343a1c79b0e851af635e871aa55f18843c852ad8f261a9a955c16f04cd4aa631086a68f7f1efc2f052818d2a198417682ef250214ca92cc3cf24791ade35b87e88f271a3c3fa87f90d7a)) (q (ReplayFast.packedGroup 6 0x75c86583c12861075e2e090cf0d0a51248478235285600ec8fe849b0b82433c1df8d631aca506c86483c9219a03cc79081d728a2134c331942705260a64106909889a7013c33084d30b7e4ce2a28d449211e08d4a15803b23fa0f2486680f31e42126c2e090cf077e358c6b294450b46426414c9451284f3e24a24908f00c20bc485d817f284e0474371872e83af512484785c1219e358c6b281d728a3198c25490d0a89f08b4106544d882e11f2a25c4db025d51260f083bf2882435491483cd21920dcca0d944787320e5430a858ca88b01e42e554438b46172aa20c5c10d0e433aa0dc5c10d52433a2e0c5c1078a432c1e790cd087a11040db45c1878a432c1e790cd0b82110479045c1879643241e790cd21a2105c2e08085010e506c75245c18b821b5c02f93088b830f4c86a83cb21920f148658373077e0f3c86690d1082e0e5c2c3908f0ae600f4027942b00c61b8c38594410b46170484c808303a203e407f81e71d4a097c8505441a1a20f2c86483bf078a432c1b983cf219a105c1ca8f8907a643541cb8583095a126c01e804f00c2358c6b29249086e139421f85ff0cc604340ee802d012a027475290472873041c0b98118a85750e486783cb21920f3c86683bf00ee50ac23e543b812602f2a1cd439219a0f4486a83c921920f0c8658509077e1434a1d543f8e1e1b9aa1cc50d0d0e50e2a1ec30103a2081aa1dc373249216fc1cc5439877e435491483cd286f43241b9942b072950d60439309015e1b3436a5433a1aa0f34a18c6a9219150be30b85ff04e21632a16c11727de0492a15c41721a150a604380c6a84f017c03182610599508e20f84171d4a43241e090cb08823c84043942702923fe48578f890a12508aa13cf21010e0efc6b18d652842143c34284a90cc642bc7c494231ff25096086812ea847018402f810526121b5c37781230602486484c5421810e018402f84bb09b63fe498486d70dde1f647c446a9895e4342324d1e113521aa2320c6410c92507e933941da3f60c6aa0dc0f9017950161fe854d0a65487e999940509ce04b490f5419a4e6493aa0bd29327d950562a193b0a56b00f495a4d11808a010c6884c8d806600c464651a38a862ca2590c6710d56499c2a286291641466e8d1919b0aaa4302a09c5450a8e3102a08c5cd24cd503e980857ca81b037406d90a2a817022c984540981d2037c78d5407a14e457c2ab9158a80b4ccc27554038cde4a3c93e87d6a4930f54924540183a2079261bc27703f525b661b896d18550e462c5839124914ffe01291eaa7fb19cc9e153fba41a15729fcc33b27ef184434e53f5848e0cb29f9c72b0d394fc624084a4a7df1b8437653ed8c5617fa9f5c6290d5d4fa611286c4a7cf0cec9f2c66726991b4636886e4a7c718a459c53e18c1e1a729efc64327bb175c28c53db8ffe1fc435686ab0b9a18e492751d58c5247529ecc62b0cfe0eec2d353d78bbe0c8a9c7c341271d4f56333869aa7a7090c14653d184860aea9e7c1bb06d54f3612185fe955f183c55753cb8c16184456e53c98906146a99ac2e7266a47ca9e3c3250cc54f16397873f06214f0e927872b0d554f0633f86628bb7176c28c53bf8c1e2fea9dec09100592d063148b40a7530d4c9d4534f8c1e4d3a9ddc1f90b192abe3088aaea77349f496053b78ce64dc29dac5650cee1f529d9c2e706554ec63d186aaa75f094c19653ad8b6216a29d5c1f90b214ea6126937aa74f173c92753a58d8e1f9a959d2b303814a6e240929aa7470b8418e53a1989e0c729cfc0f5085d4e762ea86a6a72f12249cb539b80ee11f29ccc2e705e94e5e1fe852aa72b07e430b8590a473199c992924724714e4e11f831ea72319c427a86ab241a156a9c7c24706514e36173866288e71de4239538b8c164e26332924ea70f091c9bd538584a2094c94b5383812a47aa9c0c1ed05114dc62419370a6df19ec9b7537f8df6060a9bec6670ce213d49bb855aa6f70cfc8f953798b7e4c5a9b5c37507294d461a99350a3e347c428c85d10bae4daa9b8c6670d2e47c428c87f926e14dde3cf879d0d6e47849bad24f0b9a1a9a9b9d1e10a324dc62eb86a6a6df16fc2d6536d8f2e146a9b5c6a726cb1fe435b924e8b5b169c2d685e30c5a4a249b2820ca6d31cac34c53678c5a169a9b2c1d30b194b8e97187f0a6c71d6c1c15361846208329afd2850a314d763339324a6b70e043aa8064872318541c8858aa6b31f4c3fc5357849a0afa9aac2bb057a092c10853538e661b029a8c24d06510b3e07386c10e660b3a9a7d2470d314d363088698a69708ac10e8598a693122429a839309611a5e94286b70d2d4d1e35986d4a54b1854952534585ae0b54041534387da1f329a0c535267f122429553258c1e493a98bc6150726162a983d2470d354bc612092f0a607183c96692f7a48e493a978c3390d324b96962831ea5c71ae42ac52cd890a4b0e1f68518a53f089c91e528b846e172a936c2db05b2020a168c6c10e660b4292fc48f0a5549761208322a4ab1e1426444598be21162924c373077948e61f691e290e34b8c43851ef8d1a4b928f3c68b26054756346925c9d1f1a3c92447f78d164a2a3a4c68b0e911fae00e92f08da71a2c36946978d161a5a392c2c30e491f960b692388fc71a4c8ea42a78aca0a9a3f0c60524d91f7e1a591ee8b33) (ReplayFast.packedGroup 6 0xbac17c520fa4ce176418d4a778f7a1c6a4f5c5bf0d1120364f3880d13e127a63cb89e18fe21a72406c80d13dd277e310860708d218ca406c80d0ff21adc9dd480d93be18e440689e50fc227b2406c66513d215ac33389e10c72203495489ec901b2034408853f0a8a278c33e8505241e058c3ee82e9243d277e4ef94770ff227bc333866513c227a49bc89eb257e15142a189e30a0a29daa3dc543257d270e11f89c2a8f316c41608634a8ef1adc4f793bb8b3227b29d9c1f927130a2414782db01792c06302938916014ec61c4837896032c042cc8b2306722c22904c65505e52c8e302869c9603181459185990c0a1a7419d8a7905ce2c02590c1f90c2e0a22580c2f303f22cda407c7a50f8d202e8f092668b332c0499286390fc2181434e83330cca11a42cc880b241a0cec9048b0b25be29ca405d3b10c0a1884199947d24ce1ff43d486330b6218dc11487ff0d720b9c4f482f30d1207e433e89c313c62c84165854509ee15740a1880b101e4aca3f0c6210a861f8435353b1866627a496f93b096470ccc34e4b01a8f21814a398b0116451f3e39187ce963b185421584330b1603e42e485c701052c06a3c85990c0a2c7458093b3241a493c583866526922c2a9d9c9e50a6a122425953ab85d20bca9cbc291051a07b4124802c96032c044ef920d86721a7258ed4790c0a18842a187910d3a493c3328b1d160205444ef4b1d963a48341c9947706720cec539520d96160cdc53d4b1da41a0e4c58e520d8c324eac58ecb0b02a227a258bc5b30af929de4f4934913c929d633989da9133194c34445998c0a51cc310889914ea166458e86710a8a1a9c3fc928514ee2c0c34e93b305ce1f449dd8b1e8b3329d444c84f30c0a1884a3c8b17241a494434e863d0c7219942cc8315067252049cb879128f5520625794768b3313cc5828b0b0a8a4de498b86a7161a16c43fe87fb0f621e142cc84cb060a2baaa3dc333068e4ec44f2850b0a1a12248ed83f70a562044406926d031a0daa906cb0106962bb258bc605264a1a7431c8b170c4251ec90686a6a8ff49bc353547d85ce0d1c199832b02ca2792a3dc4690ab129d653a94798c0a482434e547583f2163a904c33327312c862ac854513c529d6590889909e61814310869d249e18f431c866524ce1ffc35c9209095e29d42348559162f1514582833913c529d653a853528ee0ce4a3a8b070a86156a53aca75272a2c5aa3bc9e9276218549d5547582e20ce4a0a8b070a6a2c02904c62124ce1ffc35c84f3272e1564234920906720cec5808b0b14e6480e30c9202a72f14fc2a28543272e2ca2904c62124ce1ffc35c87f9250a13cc90485430a3215641f4846313be4ec430c842b072627a2904c9dd2762279490489dea763277419b89c294eb29d419b8b00a41318848ed814f0666142c286920904761f7c4ed52098c322044406926d051a0a2405c920896432264279860528e62c745908b23960629dea39869d249e0ccc19b866514ee2c8c96fc1f905f52c86302947316421ffc35c87fb0f0a1514338869d249e1564199863d08c611a42648b15073e0b9c1f993bb163e4ec40a7832b065e17cc96f8456a7770594199832f048e278419d8a7691331814282889928e92bbe30b93ba913351cc1a38897113219f434e8333266a2c0c1a58aeea66b1a5499a53b386660d1c0a7831527662c0aa3ac60528e6141433e84f30c421a7492786390cca499c59187ff0ad61ae4a3a8b1f0a864ec42ad817113c151d6349848f0cc60b9c4f08339160551ce333924ea8e31e0c630546fa58208043d98739061151b623e80f308c11a16086810f0d0a198aa35c0db038151a60979467821e0434331546587e618bc9e654638eda1b72a30c24b041618b415b545f820a046a21ac5e30be210ba216c4350bd210b2382c0e90e0a11c2a2ec7430dcd516e1e0836d0232508c1c054598b2a0812911c399072a185491154578dd6048aa2ac03101ca1ad2a29c58308320e5aa28c0e10062010c08286bf0dc25122a26c5eb0bfa10c2a24c179023140ce083816d0231117e3b686f488b3116422f4891808e010c8194889916e22441a58888a45348a4383544181fe11f2a1bc41f08f950ce86a847ca863048c0088202a6830fdc9a0542b8bc617c421853cd8c324f32a11c7550dd150663029418a8430f1c361522d8bd217f414450d5882610842ff4f21844600d402181370d891aa633d86628b83509c98441d7877e170486781d7214248b407f90cd07860f2486590c906e63c8435483949e43075c850922d01fe43341e490c90786432c2e090cf28560efc79084d70d52143a790c1d7214248b407f90cd0792432407b8ea501e23c841e890d50786432c2e090cf07e611742ce9421249148b60eb90a10b82433ca1583bf286243241e683c10792435486590cd046e47f401c9433087e110421b9423086617ac91686190b460afc16e5433a86243241e490cd077e11f2a18c1d7214250ac01e9431219a0f0c1e890cb21aa08dc8fe5431a1a20efca26542f81f2106c23e52298e2208120ebc1d71d4a51041df8d631aca435491483d1079a433486480f908360dcc1cb843f086e50bc06054278dc61b5a0ebc3bf03ae510486a922907a20f34a1b90cca837161c1cc508f8222198a0ebc5c1219e075ca1944d3820a04620ebc5c1219e))) (q (q (ReplayFast.packedGroup 6 0x364a144c37846630daa06c0df281950260759408a69719bc9a54aaf8c0a2aba9e5c60527951f6609987d88faf19bc3eb47bf8d221efa4eec59913b9547e048951ea9530f54a5454c787be531a91fc1d3247d48be01d922eabaf18bc06a82bea9070d2ca419256abab08fc1a5831aa6cb4d94a4a55a585d656927d9c1791f650a3e0fc9395084a0a3aae9c1510a39574619c8a2eab9f306435744ff8b9a174ca0f44fb972e2f941a48b4480c313ec03084feab9b0f3c07586b4ab9703e406055c9897a0e8aae3c04302721b0aae2c58b03f5570e2a784e8ab8317a422e55bf8c5e116aadec22b2b77051436155b980120e02adbc0f72b1547b68f68470ab6b17cc2fe8460ab6703e420f943aab63178c2f98288ab5f19f42784c39846e30e204ec09f013a17faad6c417095e554aad5c0ff046e0b72ad4c0fd08f955ce07c9572ab4f4a2410855a585d200b2ad1c02b03f5513e0e9944e9843051c610473585c20c2439a831aa71b1a549c655a185d20bac949559fa4e218daa52c0db29490af697586eb2612002c09142b5857a17cc15a42a58c460a92acec5650c3e1ef2acdc24305a652ac146559990021ab29d1c7f90e8e4e8aacbc36705e95656173833f05e95616ac2842aab2707bc0ef5591866e2842ac7c7ef0f561602ac6c56f0ad60e6258bc603162d03d607a958b812647aaac4c0b704920282ac3c2410fbd561630c91eb0859497e2a5925ea9e70414a7944d38266134aac1d4570e755316a6285bcaa5b03a4a96558185d60452abfd52f077955f6043957ca4031854900557d81b202baabdc2710bfd55e61ec8082aaef1db40325575a27e0bfc89a5573883602f2a73c0f929cd55c63419466a11f1b9408b42918e860c42143c2870bd60a42089c113211d0df6043817900be1b3437080af06fa5122ab7c6f10ed20e8aab6c45f074d55ae0a5951caad30bac17a54f9a9f21bf2ab3c5a3042155962928538aac70db41d1556182e65542aafc3e10731557607a955b884a02f2a6cd4d90381556607a80bcaaaf03d48f55555822e53b637094ecaaa70dcc1ea8394aaa30224057554f87860e8aaa6c4890a61552e09b822b2a93048caa3c30f2a071d0c37954f38266540ca7955458bd21182aa1c0872a830364984553f83824ac418741cb8dfe072aa9ec10b025d54ee04880ed017954e626383a2aa6f08d48fe5421808e5082a9ac017003e020a00ac015003a020aa2ed45d023954ce33e867b07794d6e023836d26b554c61f2847caa5f18ac2d4552d808e00dc1e08a74a06704ec819552b822612240b54095812a025c2ff552987c6052426c850e800b00cc0e586ff0e021b84361800502311e363c68310aa4f161c1cb541b87c2506aa92c29f018d53be01994eeaa470db42ca83a4aa431074a8b551f81da47aaa8ec03901ea020aa8dc26d2a3310ec22385feaa2f0f8c23e551587820db41d183810eb61d92a89c54d0a55112e22584530bfd54462608124aa1f041c08b550d84be02c2a72c21d29c9542e3a1830aaa13088c17f830a972701ec5c95507843207440f45505890e141425a5503a7de0462a5bc0e7296d54060e19237023130e607f8c389cbb022c06347db8fb639740b88e688f4b15fc3d287ac9c0705041864dff9c06155c6ff54ff813249e2a5cd4b914a5500e52d8a5314aa52e4a0154fd82824b72666c0db199953ee3188d6ea9f31d8c1d254f7827a045aa7ac13329e7041409154e585fa0c2a71cd4e51c420f2471c54f180220792a77c6c50dca0462a76c6ff038153ae32f82f4a9d31d0418854e7883e02f2a72c3d1079a385296ac1d125a934e669c817b02e2335a69ccceb02da34e2a71c0e101d232b2720ce41194205e46754e4182f63902a61c01d00ce02f2720c17d191538d61ec94c29c5b38b46ba8d7d0aa235ba716ce411c5a154c71a4e418aae155472054e18de20492a6fcd6702da3502a6ece3129b718c46de54d9a8ae1bf2a6bc5791acd535609a81249a3b011c0218d1ca9a7194432e84ed087a13aaa68c0cd08b9533e6bc8e310aae38f2a66c5df0a3d532e2a094c9890a146aa63c56b0ade12bc1cc54c58f361b02a61c56d0ade135c1de54c1882e0f741cb54bf87ba50baa5ec56b0ada01b403585caa97732c40bc8cfca97329542d98a56a86f03e4a1b54b78d865292a5ac16302be49e2a59c5ed0bea01240278460a8a304ec10f9450a96301fc03e85ca8f331e64963831ca95f151c2a18bbaa95b2ee42a28bc4a957178c2f582baa8970524a2554a986e60e62a53c3fd08b9138627084e50cc5529638081c8a94703dc8f5510d853e4432a50c2ed04a20ca2a4fc5af26c2169aa4ec591046a162aa4dc61507161642147c619051d4e7e07e939ea933012c02481b88b3316644f6549782ca4a040b2825306614a06330928084a717f412882530fc552563399266a92712d421284b28df31b6437c5491890e198aa47c671090a47c29a7d34f259952369b486a68b3316644f852818a66100c94045998b32279aa45c48f09cd4c561dd867f09cd4bee338931494eb1b0c97d49e588c616c431944ef89de05942fe83308b3329d44f286210d4e1fe435b859913dd27962a289e513c552260b2832a93cb150c4f29487891e51da912c56d244952168f092bea9074b1c4009266a903053ca3ec3f724e951de0b29404a777) (ReplayFast.packedGroup 6 0x5ba68ef9405091214f2b73c4690c0e18dab6cc4892db15b9631086328773152c1dc52bd8d264af29e1c54327855b8e1a5969aadc30b4ca3cc35706d52c86577947916414f5eb6989e68a434f5c29056dfada62b62b6ec6910c5209043dd46478a9e4c5228bc6470a2e5b6e348823f0c121eeab61c28f03f20924a4d96c2a8230b84348854309065042b38c0d52ce15b660a79404adaf039c95956d584860a22b69c0d52da30d5cb67c2d30c5e4f42b66d2c710021d343cb84850a8e1abc2eb8520ad97150c961522983a248a40f445db86ae176ab64c3bb09e15b1e9ec8782ad7f08fcb63525785c20d2c27f869924ae5afab63c62129054dfe9bf874c876719fc1d984e6ad8b09ac13c85fe8d7b1af413345d589021752b61d5a523ed561e3149586ad8317ec15d53c18c2a49fcb60802c8773123c349867f27820ee427356c1871610aab5fc4ff26d15af624185d4a4af1f9c2ec89a924ad1c961008724ad7708f41618264a78315b49e056b983f24e54212828690171fe43e9c6b727151a7e34f831a8bab1f4c2e785d51016493ab5bc4832d655ad603b82dcad67158c9d2938aad630ed41bc52b9869e4ae2b57c04b009206bab56c03d007210cab34c2d32cd15aae2c595530b590ee6174852d077226aa9e0c48f27815aa619a95d4ad4f08fca4145db8a9e0354b5141c78fda1f9c3ea92a30bb507160e2805b038d5a960f08268ad4718bc9ec83bb23b256d422c83f305765a7e1f2944082b7123c299969f02b5579e12595e6ad431d3c191569f87ee14f2b4ec2b504624d52b4dc62126c959a61218b20a8234b2cb3487fb0baa1f52940d61b258113be0b2854b250213ba3e9c68b0fa61f543fc87ed28215a663148c198fa2306497d5697813a05aab34c68f0d4e1fecb3487f8aab3024caac541f869a18a4120941ead2b0b0c31a569381aa18bc95396918bfa0aeab47c54d2bdd495692a87faad1b17cc1465411a822493ab45c38b06f15a263f391e11352483ab43c6250b35491619b823f0c224912972d2e50d355a1619c869aad070cdc9f2568181960ad2b3fc22f05b959f62b5922f05e559ee05e8286acf302fcaf580970a61477e1fe91deacef28841bf8a52aceb0bc433156738a7a481ab38c3bb23b159562a5848f0d2613ac0ce965524e959be01d82f88e0f0eec33f862b293d0b9606a82b485c70b9417186b10e0e0792b36c2010b3559ae23192a6acd31f5494285da82d31a340b456678a8e4dc2b32c62924cd202e40587e68c9b2964320d38b14a5177606a81b682d305a432687d5258e1fec90741698bba1902058c08701b202c20b3c16902ce49e2b31c3f3085d59869c58bccac470274b114e8782fe3a1ab2fceed286a3d4a1cec3df073959763d487a0acb700f401d8590acb309dc17d565784be4242b2ac52d2ca717d4331474985c2199c3a4452d85d214b2b28d5a50cc5587e333868b0902587a297c3fd0a5d1d26240874888cf119c53a564f8c6246eab26c6312379579e10595e6ac97185421756498af20e0ab23c1731d555916317845cac870f4423845a78cf6169ab20c6550d111d2633c87488e2f1c5c381563f809a013c2d7563d8bfa0a2ab1dc5b115de2f62206c3ed081958e610087c2ac6f4bb40e156358c2a162ab0fc5652c3d58ce1fe92a6ac63100c20095a5005a07b60f682f2ac5f123c331562d829e0c82b15d2850e8e147c2ef831ea57b18bc95e5629812605aab06c1512c19589e2048fdcac4b03a4070915908363b1ab11c11302d558868a296091db5587e33a87d4ac3b047c27853ad8e521ea4150863503fa4eb2b0dc5b115dd577e17482452bbd586601d8039050d585e1f984308c2702ac3098266ac2b3f1c76d81792185584e0bf90c2ac2307cc17d425384a64a04197560d89065832b07c17b02fa39dab06c3ed0a3d582e0bd817d1ccd203e4078634ac1303dc06056078bc617c4215560587be0e62b01c6230c6958062df95ff8cf616a2905c6150b16482c2c655fd86b247ca1cac5bf26de16342c783d506e618541ca55fba14e3ebc0b69068abf3013c1dc802cabef03e4ac555f58b6631f2af9c28d2a760ad2af8c04b009206daaf7c0d50369482e0f8920aa54f18bc95355ed849a0d64198535fa5f612142a3935f0ff157ae04980bea70309149c055e98f561ea42bf825d0c69579e31682b728f216a2af2c5b10c6947ce12691f2abc7182c332857ea5070fdc297452d8cc20bac9418532892f14b42978497080600b2af0c495080214aaaefc1ed03bd29de161823d14ee099a9c4c023048a4e223d2c6030b661e94ade5369a6d2499aadec5b32581001609d8004a86703e4a1954178ada505a90fc54f243d47be2b291eea6cb18149b2550b8446542a1bec13b06f9540609d9500a6b70f049ad5549826e5522354c56d0d514e462a29390a673013c99c4e8f87da3a3aa41c673290554261e995bca95f04d4a8454ada95e52b2a35c14128d551be33b946e872318541c846418baa1902392c6230e491f9601987e4abab0b84aea54958c425252ae4c3c52b91577609e811c9843012c610550f827a543aaedc0df28155436071950cab13037c9845523879a548aa88c1392a21512609d9448a86b0364a1a5459843e5162a29c3e528a50fe61fc9588aa4f0f84a9355678462559aa89c3fd2a25500610c9400abb3)) (q (ReplayFast.packedGroup 6 0x2442bc8c5b302015e3e1ec83e308ad5e3695396512df5125eaf089ab092d54de01d95369fdb3fb4821819120dd4bde17392f6a7134e242a2854718854e266178543184907be30b81ef27112f3e025804f09e126e65e7853f2f1a0d544dc578d979e059429f978d2932525cbc7920512b15e3e29f81652932525c2a28986af1b0d545e7563ba52a2e129a3d34726112f3e29f8be717ca2f442a28bbf091e0ff49029457142e0404b1d978d179e2d5abc6d3d50d3a2ed4307934117512f3e24783fd240a515c0808911121a1fbc3f387b123c24a3c94a8347161e2f3c125970eac772f9419d8aa52da62d5c58792950ffa1fe43d886b725824e2cb1d578b85a60a2ab0ec66f04024a541a787fd0ff61ec439b961d2c655e262a890cc93732f9c4de89b9292d55e60279578ad5b17f42f596acaf0f0fcc1c496b097bf0b9c5ef537f866a02ac9bf9392af0b123c1fe9456a7270cd49c95197a32e3f1c24f91a08543189c1505783866e08fc1a697818c521d12bbfc14f18315df61a58748aef752143f35779867247e2b66c1791da914862a384852d9a148419187f92eef1764357565187ae0ef2201c6930bea100cb2856538d26594c2994169890219c40b457758cde1ababb9c3ff01a21182943c5630c164a1c98f57718fce1a72208c0f92a61102e20885d108151036307840ca83b4b1c3f9869c8e8b1d14bb8863f28395dc693386390e892f3eb7d8bcf2bad5dbe19b95d4aedb0d2ca4a49e18c0a2782bb5c6050d31483e339920eaed30cdc308823f0e9a1fc40a897678d3218fc19047278e3e1fbc34e42a186924c3c100872705415d9611a81faaec70bb41288330aec33b340b790aeaebf10041bc490b890a151c485575d86860b9c8fb575b86aa4e1abacc093005958be349962eaeaf053c962d2c50d315d560d98099036d534623d94d0a58b4b1419051af8aaa46baba9c45f02455d4611082cd0e5e1c2c361800703c95d3e19c869eae9b192c28d574ba58a4c7aba4c1e12e0d5d1e19c8698ae8b097c16657438bc6115a12ac1d504a94c0630593010af95b260a88a6ca8af18ac1dd96c90336118290dd4570e76486aba0c26901c6098ab9fc3f7135649d29b9d2a326e55cf61f6935eae770ed422b5739866a2a52b9bc33b066e282a93dc1510a8649eab9ac72b0d594fc627a93f0ae6708fc3d35731866e495ab97c34d0d595cb607b943a89431204250518da31a43f2250c4f509415876184839f2c3911ae235841101c618dab95c5b30fad50463399410accf19c4b3357298ac60cdcb6d87ef263d5c9e31086ac854b0b0c15242a78b660a9ab92c5b32ded5c8e083955582765552a4fc3b7293d5c763399256ae270d3cb4d52f7867e4bdab65c3fd0a65573e3029472a98b0fdc29954898fd21a6a9edc42f0a791fd63148241069a0ce43fa9684a607011c0229632a5ef0d54a444be3876a13c25f0c7b10b2d2f7e19f832a979f0e7c0fe9632978f151cae787d0977b49bc9334bb388d247725d3c45716ab0f641de4b0d8cfa1a22551c60f0c8618e497b92c2942b49ac9ed86ab0f2e190cb65490987fa5bea482c5450f9b19c4954410197c22f3c5f18101177a19c42a28909120a2a8c27b84f509f22ecc3e68bdf25521ff43fc87ff0f521adc35c938b0aba188430286370c6608a407394c48f9b2f845e784630f9a1f9c9c58bd717be18142348a150d392a8e5f08bcf17c604045de86710a8a2f7c30292a90ff21ffc35b86b9271651cc34e855917ae2ecc2348a15974e480c551833b14291f365e78be302022ef433885452546478435385d70c521f345869323178d242e33891f0875f151c9814101920e242c2a78b552e3a121c5f08bdf17c62f3c339867d0a0a13ac27383b502022e9c3f08bc7240a058c4d583af296a1f740ce87e703ba076c8f095d7252a2c321d7c90712164e2c5eb856b2b4a1f72080c54f2e265c745f08bdf17c62f3c33e84870a0a139c1d784eb02562d543398605120e242c9a08bc70a864aa43fe87f90f521adc9c58bd7262e48042d885c903e218d43198083243e0b0423180cd039e02d4080571f87ba51b2b8ec90712165c745e39205296a0ff49038bb316aa153c5f0853d17c65c7c58692a72e1e1074b90c24b25795c7e50a890712164a543fc86b727164f9c5eb96c315455c765d98bcf17c62d543398be12e37150c9b857198d5a1a5c3fc57178296020c1ec83e308b15c56243850509d55c4e5ef862117c55c46011802702d55c3e06a854f07fa26ac1da91d8ae1b08bc0ec82ab04194b5610c92d4a8631bbc38a9430ae1709ecadb57098cc6044c293816aa577093495d5707abc64c06980938aae0b1224a895237a46e0472b6ac10529dd5a1e1f687baa4530864914567d8cbe59f2b42c6672d0959261e69648ac2705e4b09548f8a86523aa35c17128d559a61a29668ac6719bcb4353238a9a58ca8f1c2d32da91e5699190f28b9f120c0e386990b9e17443ea879523c5270e12089c2ae070d1483a5701846a0beab61c3452d855bfe0ec8214adfb14f4a8952818f624a02144c1f305115bee06a91d8adf34b1498756f78c3e18ca987c2e1261d50b6082942cadeb090418d56c98cfe5b22604cc090a863042b79cc670a863152b78c373072d14863a392850a415bbe37184d2addb03540d755ef8a9e57bab75c4892809) (ReplayFast.packedGroup 6 0x371c6e6813d1bae33240c58dfd0b6a081a6ebcd9b0312359a6e3c0e306d236c26cdcdcd027a366c07080db194a332401c8049088a53fc70e8d1b190250b26cdcdcd027a07046e68d971b161ccc6d882270e021cfc09e83109b2f1c0439f813d04460c426cac0e70381358ead98e1a9a1f571c36b43a19c2a15ac2b880eb01be03946d88cc9194a30dc1d08d8b04ae5002640c4bb0ada15bc25f84c71c322d547094c77808a087c35f42079992081ca149427022d31c632f873305ed2f761b48d66967f0324a1886d6901f57d470947338cbe09d417a46ef8502547a1d0c091294502ee04880ba840f332406c80410ada15c4008880f167e06740c58d1b1ace04d4aa186d70e2a081c6cf821505261cca103c0311b9a1bbc328865f0cae15b410e8301040e1b0c09483bf09760e8499c8e128e67332406c94290db61ccc2b68571042247a4af682171b165d146d8480f8bda17dc40788b7857e57b415d480f999237f42da808701b2203c36b8715002215b42b882151b3e22dc68d8305040608746e648b7999237f404380d9101e4bac37e88b7167f35040838cf0916f061c6b393dd19e116d62b6857105260a7c2da480f8ada15c40639525052616d610a8d9e859f036c0738cc2853b17b42fb8049009a0afa14ac56d0ae237e410a8d6318e20d1c2fb856b26f649346cb82ff05fa343c4078d95052a2d0c4598b3f116e2d24a7582270cbe0d9c66f91e71aaa04f42da85b3059d0a566ca8c811ac631c41a386510cba197c2b58349052a0a7414d8be917ba33040cd81a9031e34ccb298da706d62f2c1998c76901f07846b18c710ad615b4bd5880f06922fa40808bdd17ce19943d24d979bf215b42fb8c71068e4dec6b18571042a365cbdf8d9b2f76375a6cdc56d1bf215c410a8d970bee31c41a3937b1ac65efc926856b2eca0d146cd8dc6a49b197c17b4df998e20d1c2f685f70cbe15b46fc82b71bff47a417b4df998e20d1c16983650bda17dc32f967d05e65eac15b4dd79bae0bf46d44d6397322e6c2b68b950ad62e442d9856b1722197c8f34c718ada31c45ca856b17222e642d98d631c1e0d741b08df91b025e745034d638ada31c45ca8b990c3e15ac5c885b317122e6c3438d632e924ac26b1c60b06660d741b3931f1ac637fc92687eeae9315acba48b9098e353ac1b28c70abdb15b42b8822f04214b4eaf6804d0bda17dc1ac92d32bdb197caf64c7198e217b42fb835724395e86302860b18e931c6a75834518e22a045a4856b167e182c33294eb06660cfc589979f85c208fc34f574f8ada15c4ba5c231042151ae37e81c09b3b16ccb834d9b96922c4c19c89f0901f15ac2b682c105a62cfc5a48b472f76182cbd0880f2bc531de28a928698e331c42b68571052608542b58c77040236741ae835517ba2fa4958866503c21e945f34c7798e215b408083550bee4dea638cc7118ee0904170856d0ae20a4c10a862704024b046cb8d9d0f5a1ecc1af836106ba1d1c35d8d951aaa366c19182a901ce51ac062c08b018a1bf2638c2e10ada15ac6388c7d2e9e5d2cb7a574f8ada0ce453452b18cbe0bca63bc24105c20a4c2b5856d18ee4ac41008c710c161994ba7979ea56315b42b882151b2e3674115835f06c20d746ca8d551b36039c0a0833906224ac40e057bf869204041008b12af7b5ebc4ec4c7798ee31fabddc56b0ada2d0c5a385b3167d5ee662f85b318d15edebdb8d6aa98315ac2b794c0af6f35542ca8d80ab1f182c332958f27155ed670985791b1957b6bd995ecaf3f5e7c5364c778ad615b463b57b382ba058493c5797af2e36e2bd8d7af15d2276419c8aa8af5f5ebc5f4833b14355ebe19b833514dd5eb600a91eaa63b4c7466bc17902de335abd5c56b0ae256babd4d493072d5e9e6498d5704be354298ed31d19b15e961bd84b4af47106c1cb55f58ada15bc26d83bc9b0b36142bc8d9ea9af535c6a84c77abea31da926c7a924995e86311861f16855e7e2b5856d14d216cc531579d82f63412bcdc34503f55e660768082af2f338c24f8db0a9b7536c72457958462083abc9c56b0ada511603d9444acdf0f7cac655c18a82313213ac56b0ae209d4ad7c23303f55376a6e8e48a9f73604a7d8d56a893002ca2454ff821653faaa2c4db08ad521666a8e0f053e36a299ad66f26694f76070813b02f20702968c3e325a149f695f927d2c6523de2f195c08fa7185c2df858c8f43178caa245ab91fa16ac027804b0f4223dc3e992c3891e56ba3e9c7a111ee247c2d5806900da13cc478850f0ce215149a083fd2f251e863d08543123d1e863d088e90b56013c02484f308b20fcc23184610ab218ac3ce9485123d1e862d5804f00921164202869780ce01b423e45ab89e623f448b87d311ee16ac474853f0d2e1e7c2ac846912211a5e94286b7258618f499245ab8a7e013c02483f312221814bca845b08c615643d0879f0f524a1435b8697249e23b431e93dd0b555e5648886050a7e1874315891f02021e4495f87f90ffe1adc35c869d0ab605c440e47d3922e14fc034806d09e615241fe88f10a1e247c33897930a6a244430292a90c421ff43fc87a90b56178c221842b07261f4c48145ab9222013c026804908b6118c31985b1262e16acbc88902af2723f4033804f009201b4474979308fa116aa42d48502015e4e30e86a71766)))) (q (q (q (ReplayFast.packedGroup 6 0x446d894c7033252ec6e3970b19fa00446d894c7033205ec6f74dc7802236c4a638cc9033136c6008830b07c2197c6388d9f846a0bda67cccad02f233e26cac6bf0d9a35d60b7955099d705b408394ee840700341014cdd84563742666c0e91c6133266a3816d19f931c62b5856d0b952f7607380e1193525ae02380451b41203e0748ccc874300cc01a8cdc83330e840cc439785fe53ca0ccc01112d60f846408c710022066465d856b12d60f842b685cb1ab2355c1138d6f01d6336409e80330ade15acaaf849b07c20e5c024803d0bea17942b88231046a35546a88045101e35d4a638431012200b4081811b0dca1b9c362950b24560c04afa8d0a901f01146ab80eb19b200cc27983cf17ba203c96a4c9d8cba197c08a970b05f125ae4b58d7892e313cc344496b8ca2531c344480f8ad615c412b97652f4d1b8e1a582948333066400886e3101e35ac4b5856b0ade0f541cb94a90ada492406185ed0bea11742718d0b12e210946bc4971880a126c649957d0d9e5bbc66c496b8ad615bc6b583d512e1203e008856b0ade203c1ee8d1b072e10144b59435195125ae1ee856d2492563468d80c31b8e061c28294d2901f004406185ed0bea116c2f685f50ada36c2371c1990022203c6758cc90dc617d41cf8d948dc71b8c2b5856f07ba25ac1cb46e39a36030c65b8369193632743714d9b82665b5264ec39f0bda17d40c684608dc703741ee958d0936346c01e8c91193a323ca0586d70dc6367a64ec22901ba0f1c02080c300964cc40818c8b29de04f464e4cc9873e0f846cd80d901ba332468d8c811935366e2b5856f07c20e5c202839f1b361b3c36b957d1992346c6408c9b01920a4c14c97951931366e2b5856f07c20e5c202839f018617b42fa94351b36116a6cfc4d31915366e68d86e30ade15acaaf849b193a57746454d0f878a56ea675c56b0ade35bc1ee89719a360e5c649896b880a50d2407c39f018617b42fa846308b50e6e19b8698853b19742b5856f07360e5c1ef84b28333004440781991a5a0a746bc8d1b1ade037c020856b0ade531c2128d7517ba33641cb90eb027e3604019817500f6357c0608257050209ec6ab922129f60b4214ec0c30bda17d414e8d788333203c06180110bda17d46cd8199053b530414e845a914322840ba817319412286645817719d50a76a60803d0bda17d432e865f0ada013c924933108ba138c08a41998332052c6cf41999a8e030c2fa85ed1b8e116c1ee80fd08c2064c0cc896b052a17dc32f83310a9e1974298803d01160a7404182171c4a32c471e8d2300620364aa083c51a1d0a762b5829d02a223c447e891712061994a47429d853a52f4026806b0ad615b4450496b8bee197c198865d0bea14c401e86510cae15ac2b6933700d60134a5e829d0b56351c0a888a192ea22844b589710b6652126e3c03d0ca2197432f86570ada013c9249331025a4cda6cdc0c3002217b42fa856d1a36366c6d8d2490a9e11726cfc65d00fe12ccac64d9b8bea004468d8d958bda49826b1c2ff2a95346e2b5856f07ba5e8a407c0c3002217b42fa880f1a36358c049957308b9362e7228e25098e348a6b1c0c3002217b42fa856d1ac6061c2309249097633f46588d231acf1f6404380d90de21b649844d63818600442f685f5298211726a0c6652601346e40780c3002217b42fa8c7108b933c6025810b1b3531c6a608d78901f004463894c1101d33260618ca58bda17d422d4c818ad615b49454c71818600442f685f50ada116c2a7924897bb19742b5856f07c25ea4aaf480f831a35e239fc5ed08b916d602493bc86b7107c29e430b8ca21a22103c1a909d9062e20f95ca8023004467841278ada15bcb2840119b9a04f40c5801106b636c41038ca500720e846b394df01ce024c70d95b31c2a049c70e85550b6a37f40e494b30e0249e439f810b06160bfc68d4127831600441d094df040e32946b38e1b2b660d6c6d880e71b9a04f4292819f1a360414093811b093614e22dac35b1b620e846b380e71b9a062c00894df027a06740d281c91a36387437e810519021baca6a43a18cbe565a103c18b002205e46b3817f040d0d6e0c5801106b632940bc8bdc86b70da40c580111ace537c0bd970b1bc1062e6e68227044636c43998d8a8023062c70a8dcd027a004468d8105022e1b94093870d0741049e08280431c2a373409e80330ada15bc36f86e50dd61b141df8e390786384c1de84bb024e0c04ba78d9e8023062c70a8dcd027a00cc025835b0b6a1b944078d631992010435f87091b2a362ca8781171a82040c00881e51b36329412f8c711b61366e2b8856f00725d626cac18b1c2a203c019835b1b9a04f46b18cc900821afc36685b50dca012c2f685f70ad615c42b7803b0e6636c408b81030016041c0168d410126329405682572eca48bc7108d9f057218c414c89ec9ac716d43728dcd2a1e066c6a0480f81d603a45ee8db08b6b062c70a870d0b6a0e8607580df074236c46648d9f041f08bc157820e8b6b00cc0c58e1506b6373409e86c5008a367c32f856d1bfd0d6e1df83cf0786203c70c418b831635040838dcd027a045c37387430cbe0bdc17a856d23d2367ca728dfd0b6a0d6c6b345b5831635040838dcd0cbe0bdc09e81170dc21bfc3998d951b61081e1b38de08317366c6b38d63194a) (ReplayFast.packedGroup 6 0x16e02d80e3011a083ca698127038a36cc68980e31b721304071800506f6197425a9797145602a4a8a41c5838a083e107805a811b016c046820f81ca00446b780e306d236d2046c005038a016c07180d9198611046d9836d1a2602340a583e300be194432e844509e2370428784c709360e8ca8a876501521b842698ce2838b0da4046c05b01c603640088cbb1aae111422080110396083cbdb8d811ad6342c002837b0ca219742b5856d1afa13c42638c350e66535a02dc05b1952004464981c5190e037404641c58022324c22081c480b7323c645810500b6131c002819986da066202dc011192632d402d8197190d016e65a8c8f059e004464980dd1936322c02d818d06c63244450942c859f037c65680dd1936072c65b8cb50022324c6458105000a0db402d805f097613042628caf02960f8c287849b031a0d8c64888a10116134ca2d86df0dca1bdc3ae8157070a15d474741c5995a03ac046c3691935004602f80e101b6004404694e3190e072c1078cb7193211046548595038a323c002844119520db42228c8b196a131c13ad56d0fb10716070808d0022538c0e58cb701b6321c1078c99088232a42ca8275009253fc0e24275800a15ac2b6803b133615e464b41c581c2023400880db190e083c64c94e3039632dc2208ca90b2a00142fb865f0ad615b40e28275192e15e40d38ca3066204043718b8a853b004c3b69522838b3244645816d0bee197c650832f01a2083c64c81cb196e01242b681a719460c5440c810124f216540968127195102360468011101e02ec2b8856b186e4ac208ec05f00ba1e6c2de408d800a036c046811d19960db400881cb19aa15c42b58c37197e15e401c805f01ae17b42fa8461038a012c14e83e32a52052424d8083070a08bc3ac8cc10ec6548a14ec01103960c2a0e2c0db1996036c00881cb19aa036c65c800500220174af68cc12a4616543b58719287a33120ccc05b00be066208ec0db011a0f5ca1b8cce811b0234ad9804919e200e404892790206047469141598ce60b84290408d838a012401c809124f2040c008820f039615c42b58c3700a6016c02f805d000a00dc2b0844508820a741678e2b1a5636a46a78d93190a0db40d381d11a0a383c0b682950d461a9408b86df0dca1d8c37b86b10e1a0e8c047808d0c1a541c26185470f7615ec0ac83170d910b3e2b880110ad630dc0e28441059e083c00285f70cbe15b46998d311a0e350ca9181d1034e16543b583311a7a040438c8295069a5162167c091038a0e840d382ce8743539c69142cf81aa15c4008856b186e072c0488049007249e408181c5088a110414e865f0ca21974b29820f00b600141bd85f706620a541678cf51b423634bda816d2a0e1c3484742cf809200e404892790206004410785710ad630dc029805b00be00141bd836d059e337c6c2816d07421b7c3b1941307450e860248039012249e40818116859f00141b6856d0b2a548c0808765059e36241a6834b15f10b3e00280370ad615b40e885790d66054c624429d8cbe194432e96530022083c0298005006e17dc2b5856d1b4e36446a58d271c5239340e8836d0af21654a918c490eca069c359833102a62f5a0e5c3e5190107160488049007249e408194e702390666ab78124823b047c02d805f000a11142208d8b1c4a04941b6956e8023039c07482cf17ba36d404894e71b7900160088199038a00146668bdc800b06646eb813b002236c4a6383a1000a52ec0e04005802236c4b37849b1bae066468d800519e2072c81986e51b8e047436a94c707be57d471280470292012c09d8033007a38c41e195db0d8a333c10b9798800b004468d80050332375c09d8033038a36c4a63829d0dca38c46de8d230aaa010c7228e351c4a0f0c36282271ba10a760cc8dd7027600446d8966f0936531c14e43a18332375c09d80111b6259bc24d94c70dfe1b8408e94bb1b8e33c414ed45f1a4504760088db12cde126c6eb81990dc240cca63829d080a0e84269811d039633c469141cb802236c4a638d46823b00446d894c7196100160cc80111b62531c0028d1b297607145ee8dd70276072c0cc80111b62531ca5d8dd7027659bc24d86e102390e8636686e1289202ba002ccdd1aea07141d08005045608a46d543a187a20e82002c4770da200446d88dd72cde126c002819888ef337436885e5002236c4a63829d0bea10c40cc8dd7027600cc0e284051b8e38c467883d11b7a536c691822908ee010c3bc4d75802236c4a638e4899bb1a1c6d846d1838a066407480e71b6907160e280111b62531c14e84052cde126c0cc8dd7196203846ba8e2519ba1b446a34d75802236c4a6381c51962179414e85f5086237342028441286a333a66ec199002236c4a6381c5196203841ef829d190239246eb813b0066373420283c71aea333cabe86cf19ba50826bac0111b62531c1ef81c5190239246588dd72cde126c0cc803d0092083ca7f8da528a2348a368d0330da235d21d0c0111bf236c20e2c1991bae04ec0088db10ae215ac61b83a11b9a59bc24d94c7023a1b940e28de11bfa15546c78dd11c8a088c71a8e25008e0f0c3624dfd802236c468d8df9a98e38c26f0c011199b346c6d894c7199a06620e2c0111b6259bc24d8dd71b9a066409d811d0dc21bfc0e24dd7802236c4a638cfc9b9b)) (q (ReplayFast.packedGroup 6 0x6e0388017007a0d8ca82812f015a0e84037801b007601cc03a80551342163c2c885b10b7e26cc2f185eb0c02185c63d83bd0c4221f412e891506a60adc160884084bb1884bb696a70ffa0cd43d4825d0c6901561b180ad0ed6217402a886910770d1402940558742188401e95050076163c90085910b7e185c430885b2e7a218c244883b00aa219c3ff84690d724c3242ec03b007a26742c8861710ed1dae1b180ad0ed621743fc803d2a0a00ec41d899d0b7e163a42ec3a10e8e5dbc424476b8c2201c400b803d06c6541409780ad0742006c01d80750c421dac19d83370da2163c2df85b1077a0974420c6350f8a478441d425d807200ec01e82c9059609741308eb11cf2398475983c10086366a3b5c3a10c421844038806f007600f403980752d4e1b442c792010b7e16442d88c7b0bc617ac2d186330c6a0b0415b835311ce11a447d45a38f8e1adc34e4363815a0e8401d803d118a24fc4a589450b22188430b885f07424ea447597372d4d02b605685a306c64e2c46c436386c64e2c4c74363874201c400b803d2a0a04bc435885d0ff21ffc35c938b06c61dac4bc4363807a54144af9285090a146c420814f02a22454126835924c60cb406a8363035d21761d0803d2a0a2174435c5452716257a42ec3a10ce64b2c95488488e1b199499245a3815a4e2c4a540ad87421f9c8f085a3118a19cc05692a9128902b649d853f015a151449a83fd091e48140b2945711d6250c1a5928e8b470e843868673007a54143f391e100de01d442e86210d4e14fc3bc93410b4521761d087e723c225644c38545259621269d4890c90770e84038806f003601cc03a8c7b077a20ec29f89090ef31de44aa854312a520ee1d0867325961aac95f8347120e0934aeb480f91f61224a3b4799829e5bb23bcc5450a8e259a386c03d2a0a1f9c8f0870d07411dae244859526191c3646388d10dc7241446546d1a7522402364c039007a39ccb138fd68d5f0aec92082b48d4b12d4244853a8d471524bc292048c1b153c0da459588c64c8a1d0c3a10b2a00f424484b70a6a17c603780750b4711f4991459592fa237c2ca85a3126516d61f984328b470e8401d9201134600f4a8289630cf2264c2a084850d1e26fc332860b10924c449d482df1236071cba34595874200f4202857b0a7612da2bdc661262115d6300860b0c0a596c4ce45619f1a3aa40b9904a898b198425a44c38f32146a23bcf8f2c8e41321d0c94f0076237c9d4931105f6246c3308333068a21244df888327ce08fc3f389a90f4e053c0a8940512f90c5e99690f4859f39a47c3816f1ee10ac60a08fb8853b0354ada95d684fb182c308886883cb0d5c29f85db18f6575c2fe96ad08fa4a9a02ac05510c102b649c85431275015e492854312450156441854510cd014e169961880a3013402485fd0be20afa003c045008222448088f0d00ae014402a8e85015a014c30a922f00b2401481e81e5202e097c43c886b000e15e481b841920550796078967e80a70104786889103ca014c81e800704f9014e02980ad00aa3a14028805700823c3402290110462160c2c2902b200a102442e825f202e03c416e427d815a01547428879125e02ac41d4053815a01547428045202222449178059200a40f4003899f125e15e402996f1205502b602a8e8500ae011480888910c32185c02c903d015a0f5c0299037000e24ba056c0570c2e18640208f0d11225bc481581e51122011480880570c2e016481e861900aa3a140038409125d015602b80411e1a01148088891088240dc02a86190506185c8028059207a001c13e899e80b308c41ed944280ab0104a8f8f0c80a70f5c1ea9037081240aa028c29d04ae011480880ad23d240140208f0d055e405c149805100a6015402c9750853b011480880ad23d240140208f0d055e405c14e825f2a3e3a1214ec0ad10e62214022804724f909f62bc902b041f0f54b7840ad9122011480885a3207a010478682b320520abc80b80ad0c6207962209036815b234c4dd834b24c6243a02bc0411e1a011480888911a52349c02b844b03b202b41064007800e18c480b40ad9122011480880ad0b4640f469480411e1a015c1dd8d27089608ec2209037045e405c31888ab12b6234c33c89bb008201141a786290552490c35740ad9122011480880571a5201047868d272dfe112a02bc0411e1a011480888911a52349c158844a800f011480880411e1a349c6948891000e5c342254007808a40440208f0d055e08bc07882dd04fe3a1413e902500823c3412b800300a6015c003870b0d9e02b40be83692005001e44880071a52349c12b820f089609ac0f2420f84ae09e40f2c1e52009074614c82cc839749049e8820c838b04d4a6c40bb8ce627ca046c53d298a14e202dc011011a342c02d8d1f01d60da4689405b80b6194432e865f017656cc20f853b0a9a594a05dc08d1a4502a6180954a811b53ac1b3805b002215ac2b880a90022083c696810900b602ec0088d2d00b615ac2b8808d197603740458d57186e072c6a895ed038a00140088d6b06da360402980371aaa074414e420f8022016c167820f1add0b3e02d80110ad615c406f80eb1976355c0468c371939083ead98d78838b10f40d840bb8042539c6bc40a99ade037c0758cbb1aae30dc05d92b0811b00e42b8856f0b69) (ReplayFast.packedGroup 6 0x15ec345801700ae16fc438427d84fa16442bd83370dc6188c16185a3005e01c4037807300ea14dc4d246e38af60cdc2c888d1283a4c3a2c8c017005e22d213ec57b007600f4300859104f91b4685086c99e360a7c84945f19dee3e6c14f8fa88af700bc4df4575890a147a24ec17902da3a2a150c2410541096e00b8241047e213202acfa91d8205e4850402f84b600bc01d8053122a090402a849d04b514de01d803d2cb6163c30095e4893b18a4017805311b2520c48a436f8a5205aa12dc02f002e22ba017c05304b60dbc29b802f002e127444796e3110d1276029849c8a6f199c3328353127d0dbe029825b005e005c24e8895112e223c9ae87e723c20dba24ec25b005e127447588bd0cce5c4a24ec02f0c0a0d341d0833904b6208401786210cce4d9440944658cce5a6a1d0c34d07410dbebb6888684b7005c12d85370fce47841b78895252a230a1b7c5370fce478400b836f08ca228a1b7c36f0a6a15d429b87e723c200bc00b849d113e150c95445758a6e1f9c8f0802f120a4a54463803d2a0914de12d802f0c0a188401d938b0d3a0ccc29b87fd0f5215d49008831263648344804575802e00ec01e8895124e163c9ca85b12d2a216a29bc03d04b600bc92895050c724aa429f8779268214dc482892084b715d401786210af6241400b803d2a0a096a2bdc4690c0a005c01d803d0ffa1fe43d486b70c6618dc386869d0b620b04199858f2c32229416188688aeb00bc3028621007a54144aa973d12ce20b429b87f90d6e4e2c34e897f06764e54433453792aa19c400b88a3005e49a41a6880e88cb4a54465436f807a15ec25b425b91364a54463402f802e22a4314880304b625141b7860f007200bc00c803b007a01cca82820d11a2256494a973d0ff21ffc4b986b70d72122425a8987107213cc2a2855b0d3a4c340bd817d037e06f419d84651cc24b54731449d802e00f4338950511350e86120978086df0dbc01d8877068a0bea1b7c25b002e00ec4a288a9125a48044ce8665248a014c486425d866e1d1212dc8d1002e22a494a87f90d6e4d749c586c880af00ec02ac33305f5014e01d801b867e485200bc05300aa232c01d82fb0666006c2ba866707425dac3f389a904b64c4416f805706a64ea400b868d0ce6575447a96b70da1096e01d82fb068a4ea400d85750cce0e841b7885480af15d400d83a100ae096c9db825b00ae15d400d92391185096e00b88c90aea006c00b80570cce0e84339897304b34aa40f2c72b24a1015e00b801b09360e84038806f00e601d429b81e480ab01541d08575002e006c4b9971b0ce6234202ac3a10aea006cae787e723c21fbc3d486050c42005c12c825b0b6218cc2348057253a015212dc575002e006c24d82590a6e0e84ae787e723c2241412d92bf04ba254c91c892084bb01bc03a847d0a9e4f648e484691255096e00b83a100e201bc039807503cb07943bc4259874215d400d95cf0fde1ea43028621002e126c01c803d07e60d5c06a825908c618dc16094ab0a7210ca12cc3f3074215d400d95cf0fce4784953853f0a9e4a7437140178aea006c33383a100a649443f389a923c200ec2f883f726224ea417d82df06660d1400b88510dc622f411f883a802f4c4433082df06a64ea41fb85750036199c1d0805324a21f9c8f087ed002e1a34339976d25521b4429f85632d6614cc12e849d1a82515cbc84055919611a4461405391a200ec17d834506664ea400d85750cce0e84339805324ae2152029c01b0aea199c1d083631091005e00d85750cce0e84029876b002e0d8c468401780aa014c2ba876b066e08fc00d83a10c425a0c12d87e704b226a400b972907d24c4416f883bac5a49d202ac0530aea1dac19b801b0742015431096a72d061f9c8f086e38dc6231a02ac5750c22006c33383a100aa23423b5c83b0ed5217624785490a7a14aa3b5c053003615d433383a106df21dc92887e723c25db4428405386de014c9d4885480a700e401d824300a60d04bc5861904b2239a1b7c36f10911b264ce835312590dbe00d85750cce126c1d0807304b2096c00b85630ed60ccc1ae83652ed61fb43f391e126224ea445e866111ce19cc94e83f704ba14fc0ad862f01aa515c9aa425b86ce1daa12cc01b093601bc03a84050a7a11f436440178ed6005c01c836506de096412d8e6486df0e842ba801b0cce0cccbb587ef0f521c7c00b836510ba1884308868d007200f43dd88611cda397c1338e6706de08840a083110e7a1d6c1c1964907925b92430c3a10aea006c33383332ed61fbc3d487b106ca1844017803d04be3eac7d28f83015a0dbc111814101c20f34b24875f0eb61e6c35f93030b79217601c8c8904be3382413cf911fbe155c7f140178036126c038803b00ea217400b854b0a1e3e5c41384f51059217601d8f9910ba3da429280178ed60d5c0398071002e0d9c1b2862f01aa4d54b51885f825e06da42ec03b007239840bb816f1f2a0d9c7bf4575a75224542ba88d890831ff43d496e48aeb26cc2ba876b80760bea2bac3330742188441d96a710f90d8e339973086a700ec01e86150b21097600d83a10d1a0b7c17387d5090223ba056c6210c6901561a583372f3d006e0568363003600f4a8283a10076233446c88c70b1e48042d888c311a215d431086e30ffa1ea431984691195))) (q (q (ReplayFast.packedGroup 6 0x1c2c97587cb001a031a440c2f305d2083243dc10529ed21d609c83c50982140a437c2ff03924b9c45148658272140c97e807290b3284c19b8a6090a704240ab484f8e36150c9b648358c72190c4554775867e226a3b9c5430e361aac356879727bd1dbe0a787d08e9b185c2c64727806604ec07386b48e47086c59f4721869a4faa38ec23305e51c6e2a187ff0d56150c3ff86ad0e42150c3ff871b2e4e51c433d861d2c7e19c4339871c8e43150c3ff97270c5219cc57d432385c2054419144c38ffe1d3418e864b09851c762bd8b708e371894bba44c389860c7c32297768da703340e781b68d1f1564b2e86328b03073c0e6808288170b0cb0143e98d1e5a1a18cc3f506f108ee18081c4830b0cfc126840b068a0ccc2b28031006a00dc019823b131a20fc489887b0d2208fc4d8861f0c1209a438e871b0e421e043de86fb07d206140a7815112ee476c93a894912ba13d4037423b84762014429888106321894a41884e881f18149f98904863300c401985d30d3a1f9c3f891e10df622049478319030908ee01b8005006a103c11d85d9047e08f447c888d123219bc369958f11e623fc30a92bc881f184401880350e4d102e1998345006200d42c0840f131a244c4d8887b047e181c205877304d1103e0188035006e183c34e87ef0ee21c7c20785df04d2219420588748b0300c401a893110b223945578944881700c401b840a8a3f03dc16e440b88d2102a197c64b064109364d689a70a3e0934197451f8a3e24a43028031006e1a743f78771081611a44c1424d8a3e24a4126896f006a00dc19988350202091cac782e713324a8430b93b28a3f147c4a181008a3f147c9d488a68a3f147c3fe89af252a233a28fc3f3006e00143d485810cca266430a851f111e229a2c0c71f0f560fcc3028037000a00d42c089990c2a223c45387232eba21ba391c031006a5aea28fc6230c0a199c4a093172eba16c4b4a886e865f24fc437424d928604043028031006a00dc1f6840f0ede1dd43b892a30e461fbc34e9325066618f428f814f05ce2ffc197886f0476093413282c3114d250e4d38605106a50744a14835867220d24a1c9a70c0a00c401a8943114e5b4c4378945847e1c9e393826892874c3c467493f867620d249dc13705fe486a43cc29b10f1005e00b92d09273005c9694935802e5eca201c017080524ce00b9578892f005c24b492f802e5cfa496c0172e1d24ae00b97168773005c1dc4927802e4f02492c017292d094e00b82529247005cb614921802e26aa277c01709dd246e00b9654922b005cb18490f802e57e2486c017241514b600b852c9213005c6104907802e5682480c0172b4923ee00b8c3891eb005ca5a48ef802e4e5a475c0172709239e00b8b1c91bf005ca0b48d9802e487a469c0172665234600b9344919b005c93648cb802e4b6a464c01723ad231e00b9292918b005c93f48c3802e4a5a45ec01724f11f8e00b87e2916b005c8fe402d802e00b2041c017010522563148894915f04ac0db48aba60e146a454d7352ed5229600b83e32591228e09b812291430d9417a45cf8d16173a171c03505c521ae311886a8ed718443b5425f8442097a0e8c0dd03a1071608481c4913f011c687489b85ce4cd244bc68b250d14863388520912b19c45e348918a862852433c66510cd15ee2a7857a911f1a5495d488787ca31c21cdc611073522161f994d0910715149be41178266045a3b4c1070ed10ffe1e0956284b70b9c12d407187fe01c201dc3d9007521f62a6890890f3036c72e487789225ac2439c4912f0d001e021800690e3090caf9486b8c1229da434c6032bd1219e34596b290c7199cb5e41c78d1e071a430d58d2445216e073962490ab00dc9ad48518a8647c2426c01707ce08dc96d4849ab121554b1b483b844e52da08bc105022d20e62c38375095a557a418c2772b6d003e0998105098e003ca70482d86724b92410c4870a0a12ca40cc5e30bd2116a409c21b26a60742407c3f72549200e027804b25851de6ae7872b12091dae11f83372ecd1da60ba94f68e8b05b4a8746e3a5d2140a12fc25f2a1a00340f346d987be52a4aa983732a66136c2e48615251255fa35ec0311b290e8e09e81791b2e48d2007c6d90ed24c2400783a28d3f180c3028b8e8b5f0db41e083848b4700c406c86b48b23121c33e930a86b30354317835926ad15ee00b862f0cfe0eec2d796fb2ee6082c9499333025a13c229bc3e32881059e00b81672c5d04a618795030251129e14d8299224d128e79c8f31052e3d2a204c2d327a20ad491f95b086a7182411e82c304c509f6012802902d5096e1a182f2824b04e409b918481a702640b581a32681028600b86550cc22f3cb58802c80eb00d49f4407382720492038c24f01a60282037c4a70c7a128a02bc74d258e1e5c3f9851f0ba21a72029cf1d212a0a6484e403d81be032201dc4db289600a41de403985fe53d2017d1b11dc610248d54019847e1af49874017807215ec00c86650c1600bc00b803b26220bec16f8333068a096c45a93210d3d00e6029802f12350066029801700de00e400c803b007a01cc02b888f12020d4c2c79395041a22f4473885505ba243416185bf1032040405582011d69015e017807100de00f4039807500ae4e544d2405784fa21a442882e1007600f42c785b100a6) (ReplayFast.packedGroup 6 0x3542bd969c8593171c2df85c92e965a0404140cf84c61a3c1a58347069227c4537836505e2212c16486670cca28dc531858f0b1a0e34a5580cf12010b262ae868f06960d1c1a489f104c60ccc1a289d914de1844164823f05d60b7c962814f2bde04bcb76455d8d1e0d2c1a3834913e2098c199834513b229bc30882c9047e195416f855d0d1214340a48a370cce1e64962455d80fa098c347834b068e0d244f88a6f05920d94343814d02562914289866514c616fc4c945138d1e19e41a58347069227c41318333068a27645378611059229b411f82e70cc20b7cbb592c5029e0354a0281b512fe14fc61042c986ce098e347834b069227c413196d313b1098e3fb83690d1e0d2c5368609047e1fdc0e781bb14b6212c173865505be29bcbd7826312861fa434e853f0fce1fc44d486b90642157c0a784f30a5a1a2429d95312339098e347834b14da296c53782e72f5e182411f82570fee073c0e6834913e2212c348834705d20bac16f8405118a1a743f389a90642098c4bb855c84c7182434e87f10d721fbc38f87ed0376211c4f88a370cce0bec0f0826304d25d041648089015e1b3c36592eb1cba144c29f819703261fa42ad8f0508da571a289c14f10960b9c16f852d0a2625fa2aec2e705d6212c17488c50d3a1f9c0dd890f0aba1fa429f934112fe150428a8a452b3a15ec534455d8cbe196c231842f2aae18bc04a4513acd615742898541276a2914b388a68921f212c1a3837b07120e4c1c7890114c6020c0678665263e0ad43f782090f562c5c534480f825e06ba3fbc68f06960b9c1a489f1068e0dac16989d92f5e08fc5378a6d0c0a0b0434e87ef0e3e098c0f082fa8d1f280c50389fd140a1814310834d13b620541a382e90d1e27d423487f712b627ec4fc854b184d1a3e4fe86050c420d344ed8815068e19543fb89fb121e1a3c2798689186a27e445584f512b619944fb846313fe14d44074c3585d2198432a854b28fa24bc91884eb075a559c095819b11a20ad23fbc9fd069a276c2a18791062a5b4c4e287f70cde19c450085db13f1243e2a685b1102a0ba417586550a5a4d040b189f7121a199c4ff88ab0b6627e4500890f26cd1a3e175881505d223141a689db0d1e27ec2a6852d268227dc33388ab125a27e2347c6050c420d344ed85430f221a3c18a84632da64a9c4e2854f0fee19c44fc4c27925a14b2610c485038d2f760b5975f00592f5e9e4924727c9097611f825c978f26a48f082e10696483a5d9c62116812d8e3089782968308fc19b9482967f4ee494a4b1d87ba5102570c3c32a712b7e08483cf10c92b761158033027a508209fc13f028605147c24ad58bde17e422d4ad3abb6518c1d24acd8b0e568ca934ac98b86020a561c42528752afe08294d4956f052c2874881a89e08c44404aaf8c5a5802556c07d2d692a8627a89050a8a4772547c4f5120a15145d9452182a2148253dc525035d264e317899294ef3dcc82381791d21257e8688fcf02da41f24aec95d12bd08460ed821094e727d4514834b141128ae1a48a06942b04f40a08f5893d30f0491d49419376250456549d39476151c52349bf9656151c59749bb9376150c2a28abe93772b4c2a08ac8936719cc337867116dd26be33989c4935b0d241a68b6292bf257c55449ab978615045e549a782e605bc7c449a5839a05324d1c0f10105268607180e701ba3a9c0cb8e58933f5d540b5499d87e618ac22d499b8482520a4ccc04d0462020a4c9c0d526a920ee0a0883a931f4774b93498d82fe05f47c849418a8e2b02436c86d1d4a42ec0bf8f8890db21b40bd89408aff19a42bf4987869e27724c1cedd1f9205e4862497f94a2283c1a589fa92fb01ec04082dc92f319f4b8a497781aa52aa4afca73069e2a0a4aec95d12bd25ce4b98bd517120d2459e497392e62c241a78b5092e70d341a58af492df054460c49678ce60c1a1cec4af0739213e0a8884e802b0054a9a816a92c7020403e850e92bf2a5c1a48a8092bb0d341a58a70865f1d1c94281512ba6146c2ef832e8a33174431e851884a70594129495588d24fea261c95515420d54261495595be274c57084c3151e0d5c53d82410c520ce4a41486dad9a3f02277c5df0a31130e56f8ad513a62b8454784ef159a130c5508955029e2f7a277c4ef15ba2adc244886d08d22ab429a951290db13bc55b93cb15ba274c570886d12b62b0c33e85050d1216c4b7287c70d6e1a74906833311362a824adc6210a8a24143fe87f90ffe1ea435b86b90c6e1a742ae82c106664f3a277c66715c22a3c339886d15aa2b74b8d88ab159a5a6c561834b09de2a824acc2e903f525565708673282a0d3c9d48a7a8987130c2a18ad4863f09041a6831e8987054419c84c306962a3a261cc4f09864e8418f87970c9653324a9c62f2439100e20084028fd315743f4869c929f198c258837b0009252e9d1976c86570bbc0ae832a8c4f189cb364949973225165b184691711250e52d8a6d08d228a24a0cf8902fa39aa49fcf8102fa398a498c161005924a60bf8ea08f7b188c3de491382ca232247fcfa106c23e022cdc735098e166a47cc07f273523ce0f082f691cb181c23496f6919f183c4f493429157079448248a7a6e61f9a447c5450a86309a446c6250c422d023e5c2452b251cbe1f083750731003606e872f0e5a)) (q (ReplayFast.packedGroup 6 0x325e9e282cc991f03747914c89809e0f54041467f8cfe47a2642c13b038132068e58557239d31360208f06987303740718e5098534c24975946a977304d40a18f62957f0634ada495b806e0c4439e87410eb656e4362493b87a648ea45dc29705363bd2372c0f908f90986a1b94bf07c612d20ccc6890a1a1414097411b821224ea004c6e504c200246bd86930a72336c0cc8d0d020a04cc24d87d90dda1b8408d488585fe2dfa372c00904c21a4c6bf8d711af614ec2fc85e7187214e4257842f0bde1a5425d85450a820e044d58c5908ba0ce4a8f83451ac1066613080091afe35c46bd8c390d2614e42578d690a7617e42f3842f0bde1a540cc86e5097615142a089ab18b2115c22e88850672024458b8d610d0e52748fa8d83189a15e46a946e5833209840048d7f1ae235ec61c86930a7212bc6b4853b080a126c2fc85ef0d2a1b942a195151ada136c4d5845d02a2066c69746e584c200246b88c390d2617e42f786e52a8a30a2372c261001235c46bd8c390d2614e42578d690a76101424d85f90bde1a54a8a8d6d09b62ee422e92a7034e2ca41a68d64833309840048d71187235fc34985f90bde0e040cc9545147106663498261001235fc1c08d71187217e42f785432a8a2912004c693190a04ec00485530aaa320471785390a76126c25784051c2e06646a2816d020e40cca2d86df1c461bac1c08abf1a42136c51c854314890e062a2854114a1066600485551902154c71786930a7212bc70b853b0bf2179c21784050936321434a809302d6009c081810b1a42373c45d819902f6379c1ae890f1c010666021813b0066516c26994f31c461b940cc83010d8a368c1e695671c75002664286930bf2179c71b85571c86391c29c853b095e387c2178e370792101424d80e90d261a544ad86871c9e375411580091a9a042cb144009827640cc67586e500121d741c0495b9a52041471b849b01d232246a68d290bf217bc22e81a112b63832644c13b02da53b48194c859a06155467d4c818aaa38ca45dc22b0d0e38ea130c261117617e42f78c7b07b6115a63dc64f0d1122ee6408c7b04c2390c1b4836106ce37d46ea8dc3044e03ac1e785f90bde11746ea81451c1a1a540c4818f1a9a001c694831505fe22ec91e4c8186ce0d841308c7b0bf217bc2a88e051bd607340e7845708ba4a9c0278189031e320404142618bf217bc130818f08b909861308d2906c238344ad81051a05256e6ea86871ac6393a130c5f90bde115c22e92a72f1e013c0778189032a063c343814b01060da41b3826112b633b46fd8dc91a320414aa54261829613cc6408dcb1a7e09846774c8198e23202130c769027a1b9c3a18311042e089c0418261190a36ea130cdbf1c120ccc2fd85ef0bce1a54041951d01de0a3415d8cb304c22572643c4050936554a642c6930bf2179c29c853b095e4e7a4adc36712b63722640cc81062a34246428b9b0672281a642c2ff1a693206199865b0d2a5ebc55481f305e531ee62481891a8a063c69081951c0238dc34985f9254e31c46408c7b16fe05445034c819c6e31c4690869516b631ee17f8dce98e31a4c34a854318e22d3c1a78b0698e30d2c1a68af2989317e42f7845c987335fc2a88d76986f4bacaa14c35808a010478c4c27844243ea10fcc27043e08a410d911e843f309c885821f2279309e10e822b044e445a156c1d3055930860e092ed018d16bea1185ae962f0524499495b9bba0bfc68c494392660f9c9b34415883a23e21d4c19f09cd0abe260951108be0ea20ccc0d7017a0c0417f80db01d2039c20f8199224a452c7a482af056708bc106419981ae02f420f830101b603a407382b303323cdc1568f2c856736dc1568da28333012406b80bd082a109420f91eb0c320c0407480e7002206840d6819922220acc10a944f244a18ac1398457076e4eec016419984da0ab482d913122560424225912d098e0662091c22305fe52bc39d873d0dd61c24a788122921f04cc17f95470071211e9d7802c901726e49c447db859e05f43ed47f7970a0d3c59c47bd86aa52822bdd26326a215ec1ac82d523c91e660ba81771cbd0b3e82282ce8e470a6439146cf8a8628e2347c2410f790b5e0fc8a3085930b9c50c82e714220b9c50d89f3019e0ba4330865505921ff43fc87a90d6e285cae78a0b05ae28244ef84690b621a242798505131e151450642d785ce0b5c509866105d2033c4f98a1b05921fe435b8a172b9e282c98b83930b1b1a1c25a455d871200b216bc2e70cc20ba406789f31436202c164c6732cca1edc4ee854505ae2832067c2e7019e27cc16489dd069e286a289c7ed24a10b5e50d881d0a86283c496940485930b9c0678a1713e620741a38a1b1432284416482d71416144c2ae858d1419163e09589a48abb286450d88ab0cca284c2df85c91325144e17380cf142e286430283470caa1a242828a0d115619945099317141211a44ad42d785ce033c4f98673142e2074174971b0cce283c4558259141a14fc61342c99432286c40e865505820b5c16a82c90d121574468850b0a0e144a2aec50d0a12144e505877914190b2630286210b6218d43e387c50d6e4784a39929d120a282c29f8a0d0b225c54131c12b1169033e347834b04c629bc1a489f110960d1c17483650aba033c1648a630cca144c522858d8c5e) (q (ReplayFast.packedGroup 6 0x39be56d82c3167939b631796912b7d351606d80e71e7125064a089bb15b515e687d91772312462c2bc896c862f43cc18b896c9a1334246a24d0f9a1e422c111909c9b27364c7ec4e67850247d403c81fa9c6338c46cb496d92da504cae08c5e9ccb49a493780ac8517353414585f308ad2e9e2b7856d0bea17b45d34e61a36659348a84e2f9c5e420a72fc5e30bd60ada683d0f7215218c487449d382da3522367cd0721610e063678a5b07022912367c9d307021b3a72cd1a5210e05c48794dcb9cb2372c7c781711ef1372e72c817b1b9539667e390c302da41e272acfb11fd218c47ef4e51a28e46a4318919e9c9b050409a901c801b3c9485a90910536089c00682cc9c87421c7f2816d21e538ee09a8d1e9c6f37c40b88d489c6b513c9d582149c6338c48ce8171210538c67178171234e18c48a24e2fa0d218c48444e29846625626e9d5b71b0534967a594351dc532f665e943519291d366928e4b1c12358c6e9446788da119a0fac1f50e993466027952f076e3462711c0fd2a2d388631089b31bf351fc31b4deb8c0618242614cad9bf243d261ccc39195936ae6d5816f02da399a6bfcd7f1eea37ac8244d7f9afe37ac0b78e6e9aff35fc7c542f992020be270bce172029387e0b082ed0059383e70790cc9c3b186413985fe893b127498c45cf8cce173a6e0c3451b8130e60738c389c3718646b884af085d38660b981751db532de30c828c991f32dc6474e1786020c1489b4285a2b20a1406e8f509bff530c4669608850b37fc8ac40bd817a0a1404a4dcf844e4aca6dac087185111de6da8476894f171404144a3894e128c6e7914e9c2b3d140b88f149c270fcc9524e0f9dc205e47e64dfb9fa605e4773446788ce2882430c8611bf639940be8fa690c3427c74f817f1f0510b6216944d07e60f7c430837308ad37fe81a917f225e3d446fec1370e4537ee0bc817b1d7d368e09e88549b4336846d18edb02de41e26d1c1711b451e6667387991a1908468f4821105ed37e67f381791de535de6f390a699eb33d46bb4db1808640c2648cc911bf23df224ecdb1093a05bc7324df982f23a6a6f5c16d02f23a4a6b2cd651dfd379e76381791f5d10ae2f285f5085537862f285f5086525664ac82f49b133624863455d918a15746a54dd785ea0bac0cc4847a9420cac423495992b20bea45bc5f7116d373e14f91129b9b149429d4dcb82ea41326e4c90105e9371e03680690a1d370617a82fb0cbe353a391c3010e45355632f96c496df15b46be8d591ad6342c6aa97b7098e0c045b74c4d808631326dfc2e905ed36ee02380431ff536e610f8d050d850dd61ef8375288d36de1e691749b6b4c9c7bc816f1ce536ce91396228fb73e2c3ccc17f1d4d0b3e3ed82cf0f323a1c7b34db1893a3db26d5ce8d02f23dba67ad60f1dbe05e47e54ce782f605f47374cd7800a33d4673814110a932460b6816f1ced322e98e8c9319ae322c0b68c909b5308dc4d14da7837a21526d1c17d1d2d36868618eab02ee41326cdce8302f23d926cbd0f5214e18c487344a7894e128a652ce351949365614b829b1e31364e0bc8ee89b2302dc05c95849b1f050491d427f84da09fc2ff4d8dab0a02f26c5cfc302da41da6c4d09f0c6242fa6c2c5e32d19360e6c28d831f1d3616b0a817d02f639ca6c1d6131d5535de8638f9302fe3aba66ed0e71aee420a65dccbb19b936067c98eaf02e641426bfc1731d4d35de0b68fdc9aeb024ca954d718c3210c26b2c1791cb52bd6a9e81b695db2bb42348af49aa755d48094d51a032459418291189a9f0a0cabd4d4d8bd258f26a5c02d11860de2684c13b028234226a2c13b02823eda6a1c1492a7934fe0a0953e9a7b011c02280411e5534be0198037006239b2662ccc51a5d31360238c4c99bb33747ac81371f0934d60238043205934ce10b8213043d34c602280431fe533160738cc49a5f331407580e31d4d34ae019803500623982677d1cb0aaa474a676cced19dd34a617f83052239349e17f83052129071617f81c49a4300cc01b8fd49a3f022c6144d1b844e086c84a490f80ba03a406d8f3d1e923c244878efc99f7010c67d4d1983b600b2682c0431a0932de0738cb69a1b34347c54d1385fa3fca647cc8f196d32ee09d8cba9a1f0884113908c991f03ac6474ccd9a1e3332054c1090151343e1e483d122a934367c186311f2534267d286311f7d341e84e86312171168e2d192eb2bb134160238045201533ee02280411e0533be87d8225231533b6111822b221133ae23686c499c3010c6704ce3809a08bc04144ed8aaa155c8b043a9875213b2670c0411e0124ee115893a856304fc1584907920e4ca266fc0872b11337609e813b02663fd266ac3c90709268e02489a2999f01340414ccda2ba0f348a94ccb84660bea662ccc501c203a47614cc59d3e03948514cc3918e4762656ccad1e36036474f4cc19982330c07280df1ca1330e75380d91e45330607080e901b6396265fc1eb05ed32661158c989977050409a8f5c997301240768082996f5034a048f36996304ec91b81c0995f08cc17b4cad81c2036c72a44c9890a19e42644ca391622374ac389c0977b1884b7289b3177916d62da847c99434c7c332940e942b04dc50a4c9d844e326264dc62d2c7d160e2c1861a8137012404d81d51185326609e945d0621) (ReplayFast.packedGroup 6 0x3c926d2c0b70ab935966b28f2481572ff40558ada9a3b34747c88ead02e6413a6a3cd47052e0a6c7294d479d0e395a58dcb1b052e0a6c7874b1b9e260a6482c48bb91763e8414c8efa935b2c6c4d68bac9a3b34747bd816f1ce934760bc816d1d31309e5c38c63167e2cea604c35503652fee1138c26934331ac4d08c5e93d308fc9624397a16a3e3c1cb90009273039c0708ec8925f319c56b8bd116c62ce22a4c5f511ea49d21bfc9731c15059e2a492070a920dfc74d85f70cbe19f41ae833102ce149440145499d3600341bf850506ca14e46de85f70cbe15b42b8893906aa08541988e071b4a24d414b88ac89af0b845c2437f86fe481c282853d06fe152474d837f0ae215bc401892e86ff141c2828e9b2b1a003426b8bd11822310c2b58c5b000a0dfc5fd853914ae10ac6f081511a8e0d14afb44d7868a0d9474d8005006e141400682950a7236f46e882271812391426c84d700b6348c68e8e25026e27a2604cc091d5e150cb798acf16f6199c1b14ee1a58e5662763ce0d0cc53ad6024804f08b1146634e85190d353ace346866f26b24afa758cbd31676561c5c34eaf97a23ad45f34e9b867e3ac477386870a0a19f4006833309e60d1476386671d663abc77093d50fe21ae43f391e125463a6c93d86672e3a59cc5bd4ec794662ae47638bb49d5f199c9ea87e70fe24a8c8f086b91d663abc770cbd11d875c745c24eaf9d365c7493d8a9316f6184411f962f1d5e51f274dcec31d36155495f96c69d67199c50b89d506c6280a758cee70a0a00341998c1d1dc24f543f389a9067e29b41998be71d620d14573823f1d653b9e19f800d0d0e319c7738c7f17ca0ccc1a28ae52d4e2e5a773cc7f0c4a5b1a770c5050a7a00341998c7f183a300c53686670c1e1a643f392a3240e315cb06833f17cd3b7e339971b14993b1e308920d0fce2f1c5b44ec3976a2f449ea87f10d72156c4dc8eb58a862f22759c7a717313ac60a8948118ad3abe16f97569d373a6c4dc85589d372f245e885431d363abc3ce863d0c724dca757d4891d353a9e5e4834b16f53a6e2a185589c370fcc70d45f98bf2588a749c60507413a3617f82bc9c9718149398b22979f18149574bb99eae50d477944198c0a567c591400d86ca003420c8bb90ca219742b8856f0a0a14e4ab28bcf124138767d4913721f2443c80a830104463872717c3c304e92b4e1e18ad29c4f179c2fc842e9093022c42440f381e6545a70fc36d07820e9a70ec1052a9136c62aa81c288331a1c20c4d67aa3e562c0dc4d638dfe4f72650c135038110661b3800d0a0a14f429c867d2c5e1a4c650835d240a044c1748549100648141fb85050cfa058c6b1890d0142066c20c4d63a5fe116269fcf210e0533be1618aa8994b2bcc2a18afe994319f400685050a72123c5dc9565179e58bc29e841702c60fec4804bb9801a141456ed2050a712b3606d81c2909303a442448a98c4222a2496c92d240912ae0ae8e1e86eb12ac1ba42b182760ac24d0c60b19410dbe07589a0813f027c1b7440b8c12102a0e8c21b03a1086610c943c826704cca2f473f994a1cfa45bc5ed116d274e1a29610917b04ec5dc4877846a2b3242dc3f52d1507d62e481f487f70fec43b48138c464eb235ec045102511ae303846a8b6b33fc4e98d7a8923025470e4017836e57c4085802c801b005c006836706ba0d1424844d581ce03a48ac4491aa3e359a233c0471b6110ee2f785f908c1005e2828016885b04246b1401786ce005a20cd6052952055624884f0802f003423b8e9b0a9e0d740d9812b09ba135426d812d0d0e035406880cd27b234cc00b842d198a38bc6cb8ea91a121bf438081851d1a1bdc20c83132ec616640aa8215256634fc2338297225d1066539897308d233bc7ee91c315ba45fa00bc687009222f41f1843b2a2e005c2da85e70832198c1bc89008b6b34cc2da8e93080a352467f8e271af632cc725813b008e0f1c42d86bc9d3f47248b1863123a50e8e1d190cc9d3700341ae8d67835e13640da42cd81ba032497c82cc8e9b3c947c790011ace3aaa249c2c312b9003600686870d06481c0d0819b0132124ca6e8e9b02061d32249c19b0132068c22084f109263a6e19f816a801b0d9c00643a39f9a3b848b783a321fd0036903800d06ba4bfc747473f8bea1cfa747c54f08b10c9634a93c6801b0d7474f854f07c657c40db92ff0256137426a868727b23a6c23e86e500f2035c0068695064900364c982130d0e34cc0db810b09463a9c0b597730bde17b4b3a8eaf26563a3c00696571d553abe0c28ea91f1e3aac79290b521ea438caec813d28421b5a754cc85038205047dd4ea78dfa1c0497580c91e7e3bfc7ab8add1e9d3a7e1ae854f07c657c40db92ff0256137426a868727b23a6c23e8079132634cc10986e5187235dc69f4325864a24d43314d3fa14e44ec8a7911305fa34fa74dc47b07e6020c23091d90bde17b4749c66324ca0bc411c4e918dfa32122d1c29b078e168a747d32b1aee32b46b28d930452010414d83c701924bac3938e731f7605042d148538116214a746d1bb284246b2745c2ff05fa403a216d6172856179c2164e8785323ae2742c3f32c0e115a741cf8f200242d40828d272a951d363a681129cf33c94a1a8eaa9c3b38748f54e77911e31626a6c3f32b090a2e1458d4d2e85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e402e40739a9e03e403995ca80bb05147fa4017828204d480d400b857e005c0058ef71b960e0484390f323123f9415881070ed25554373805d0521002e0058017035207040e28ef51b96091c82690e7216a3e3c04580df0b821da2123c0db048e347c04590848477509c3b441c1801606a40d5823b0872110c00b8329080a372c20981c11a4a113606782f4838303fc0e044139b9633446bd8d4919fe0ffe06d972286533bec11d424781b630a468f8141230908ee00581ab06d5071639e8f528017005c00581c506be06ca0e2c00b002e08ec0d7844508aa113412383291b42002c00b823b035e11542268445048e0ca407896ed038a35c44be8aad05ba36a4754432984fe547a123cd7b082638ca0e2c017047606bc2228f052a7607145ef8a7308d2278a0e2ceeb22fe420c873903501c2071211dc35f0015070613f8073a7064352005c017001606cc0058ef7002e0afc7468c0906ae01cc72c874d111d01ce0928381210e43cc8e6903b2312039c084823b038244cc37e8703289e1bac88394d509ee3c82005c36b002e06b41ab800b1dea501c6478329024a01cca278bfb048e413487390ed1e4a4244a05803525d63384ae6424782e242142ab908280e701cc8008dbd216901ce70a81710af1002e0d68017087a01cc6d0800a80e7110c21e81ad002e13ec20d8073048e002a039d04d21da400477f90e321b604241ff845f00e5091e210841b01f238dc86a8095270609c41234579a0e23fc4834872320b9002e092800b209a43b485a8f25214e3bfc871822701ba502c412889f0dad13ee221843901f2572ca98964118f6353c17944d39c6e35ea209c5571c7d0ca60928e3b209a439c8769001216a3c941e782270e46502c84d86d7289e571c01a9090824718c4640400b9a8a070437e92eb0dd6048c614940b0016421484095111fe1091e179866106322402091cf151ea63c2c7a781092a21005e15f8123033e3b9c00b819b033e34fc6c1838121e647347aa814301c236d200bc10b012657dc767816b2ae6091c34a87bd033a066c86a8329002e198421f8318861f13ec19c8b57161e0d3c5f340af9cf23cdc0e086ff0d9a30a40578e5a82470afc091830f1b0634fc1c0903b21e647347f28135246a1bf437f86eb0dc21f6427a84d2861f048c7738ef7057e3b3c20995f7083603e42108579061e1f2c3978553036e0dac6bd951a8af33bdc1af85790f96223c1aa874d86720c5a2bcc38119390e5e6c28db2824706940d18397080a048c6c18e792cbe155c2bc873d286a3baa2bccd83080a39e479b88bd03821c04b2f843d08f611e41b58c4d029a23ec0418bb9042e08cc1e98d2b0d85048e1cb83f3034606943a68ef51e0a3bc4adb827701ee095cb698d9105b204940a6857919124ad409183bf133a32041098e830aae1cbc487474dabee11e42bc43978346069443d8d831e623c14660874d21da13d41cb4f319de23bee07f95312c820bd2778c1a506d521ee0d295eb287601ec2bc473d9ea2155c792472f9e6243b22bcc36b029a233218bd4ad13550c3e3978ee708f20dac092814d0106338c47d88e7042e08cc2bc83171d160c3c39e86e11e72154c7f2887b20753bb617a97012c813aa61198efa9d1b458c8af8553214d34fe7788eed0aa63aaa660c1251982070437e92eb1a7e155c81a8f511d1a45fa69fceed2a863d4a487c90f0aae3aa48c290391a7e441279cd1851fc221ec81c4f3781c2036c72d4c9da2c647348c48fe52382127c64e4f2b869a49725deca1714d60cdc4ea42bf857e477a3e5d0f302f63f92397cf3723710afe795872f07fa1f2c1b5854d2bc2125c29588992b56035431782bf2f19278e5018a17069629b23e5c72f2bee0ff4231814f068e0d540d283571dee14ac44c85b11b065ef44f187cb0b7e2ef4636c6050c12275a4f1d7bd0f9637ac4208545148628344f18b6313991f2e50189ed2b0e285a397c72f1e55048e87390352206048c8bf472f9e720dac169872f0a9a544c7ab84970cc216fc63687ca9eaf2264a3a852b07ee2c72397cf3906d61a4c7ab83f70c321534295934111321cbc1f2928b086609b49124f5786d60b6ca9888992a253d263868a249e7f1a043314f39834a57840b18dc890832104b934ecf81f250ea75dc9b30d4d0afe125820b057d320664090f4857b0af437e4e819d9e3a041808eba964f0b0c5934f37a36a154c868493b828a24ea5dbc1371ffd2aee55d8335176d3cc60bd8fe09e5715347734f1da3d6106c01195c483d707ac1794f0f85e6482433084030a613c362ff809504a93c1e8fc834b242e276a782d1b52362155c8684f038ce219cc5b54f01841e5c7a77fd00121c613048764e4da3b606949a041259c9a04948004efbac820bca77bd1a12186154c8d24ef5a342430c2ab919c9dcf3bd477385530aaa471a77ad0ed21e615448734ef384665712774c24500593b9e8e48557239938ee68f90851ea638ec81c4d1f8286155c8418d1f1ea139de5ff81a5270d30fe9a187970e35223e4478c3f0a8239da0b4c66905c205a2757d4ad17a9343e24e8d0f044e36aa74dc555237124d62fb865f126a49da74ccb4925c22fa2743d07f1fa205cc77247958f2a562c7214e539c4e10d4b114cb39a9235ec0b78cb2997f0ba465f4de19f6205e47644d9b9b3640026ded09b0e46) (ReplayFast.packedGroup 6 0xa6c12b82cc824f17b4093846086534d0475783810d0e4c5c4b683ff0c060af4311832906ff1a0ca34432984824bd419c8897074234ec28a8c4681530b948ec8209007501ce125868302961a1c07e836707c6072ca4c80832b520fcc55b9341031e035422084470b4e02a41bf807312e63832039d31700e625cc1488819253241fa054c5a7262e0f8c757838107fe0af44b68603065217e497a8339015217a2194c295065207122fcd31700e617a640c8339048d01ce03990d52dfe08e22d2d06b1d9205cc7d8424b8d0e092a248cbd1188647fc59c437797a62f542488bc484970d9c0e58eb504960caca508ba70d062f7c0c4816108b200b41bb938c84970d9c12542d19d263112125c5a503960da41258189030e0b42125c3691d6a073c0a585e90a165bac04188bd20f6394412545e986d23ad40e789631256244c06a8c6914ae319c5e88c110fea2ce22d2c1cb1d6a073c1b48683121e0624495896308ba529c9a09559125e361422f445d88b20f645d3827d2afe2d542d2845d0bd217e2497c1892e0a4c8ca539341095e25cc2f1862b2ab2162c8ca913f231e36144be8631125d243e341836903963ad45d381cf0296243c2858083042e22f44a781b9189251a24a7c18f01aa25cc8ca913f231e459480f83d10c6203ac0218137130a4c12487c36903963ad40e78963125603544a7872312e63abc1c0853906720564487494f913e25cc8ca913f0c62463a168c007129e117c12b840912e63d348d991bd22a2398481480df04520f444c28c2f170a0484168494fa32645ac728902505fe2e12493d469025e15c42fa80210fc5244e39185391d3d22f64e9845e904b058c0af8497095e2f72125cc4314ae05445e841cb8d0e06341b381cb07c62adc07e843d2b522f7c22181970326052c1b483e323b64c5c341824b104a253c22f48258b4e4c5c1f180a910330a444b989271bba376c83a8ed50cc605cc2548fc6815325cc6ee8ddb01525bfca19424b856a214c03882bb009a092cab4855c885b231c6a541cb831a2f7c2a6868706d2073c1b3818d032e064c29f8913117a2adc4b1853907b210b440c845f2702072c4b98285104a593c8a748bd8296142c45e845f15de253a39ecb510e7a2f324a7c9d3010626044b4899112ae265c332890a917b142c0a588bd010610b429d84af262e25cc4a7497daf7231924a7d13f015246548c7822d0c62463462d492792e64994054491382960da40e78367032e0ad47368933045a0bea054d07522ca407c8ca80a9224110b68d3919120f245a42169022921f21ec83e48c98cca310245ec9691322255c4c5899711471e4c3e6489f98d230bc6338c11170a5df45e84895a65e1b8452d488f8c0a4fca43dcc4702a22f52248c9b3255902f624880bd01811246214849090a75b4c3179383057520962518b388fcb1974bd280048f97197c32e894e8e9b089c114916c8df30dcca93452f83aa56ba227c3e1133109fe30293be83af34c475281d71ff242bc866909904fe00c407292dc84ff426410e90ae8193214c37c940a815f0bfc451400ba9d602bc005827f089e03240b083550702360c297938723d514be03b953d0da5113e464874c801702bc227800b0a5e1d366e583808017002c22780af210e43cc3f28fe48e4714b417a444f8016032413e827f1d5e4bcc1c083392342430c0a18dc9010a024c04c8f451e6e4c24224d2ed03910ffe9c48c68857b26fc59e427f815e469406480af001606b43e58a5914b628ec5239667145d06b692582f4819302bc24b82e905e9031617481ec815f002c06480af018a054e1aa8bde818b0314a8f8da114b628440d480d50e4606b2062c45f018902be064800b17fe02bc0d496d312e606b2057c0c9001602bc0d596d312e6372c7a590d120fa0ffc7e740af8192002c05780c5a0f246848618f450286036c06281c8815f153406481af06ae0d1c29f800b015e3684092833917762f545a88b09178a22540b88d7b20023bfc85a8bd1087a113c224830104fe426c4408e30824b056463540afa65e296c51d8a11148e279c3388721112a1fe40a992850dc20494966939523ee288405794bf05d60ba405b89268193068c3a6814f0016067c0d280c9122620948119191057a0bfc8b4482590f64ea4412833b15962b0456d8a8d0ed229e243dca5b1476291c4fe93a90ed2279a064c1a508be46848618f452322050c06d81c90dfa4bac4b982930191117e22f887590ea0cec19c8a9e90eb2b6419a8bd28e9b068c0cf8e770e9920966228c3118d62e1c59d8769869e22523a6c00b034a10244b991b521a2409c7a580db0286072437e870125d61e2c43a91ad034a38242a68449089e550c984971104fa3b8c042802d1a9e4eea39ec6652d350af68d090c30286430c8118f4501b60af40e4472f95b62a341a58a9e835b11140d68451236241f48da9027235a130456f4723869a279a373c3391d2505666228c3117a62e1c0a881588dc3296451d8a1113fa295c5238a53090a19c417087cd0ac619949ac45c186ae5bb22bcc2dd06d513ee52c8a5b13a2284452b8bb313f9117e52c959113a1115656c823f08272f4c6358c67170e18843ef432986720e8215fcbcd166e561c5c0429194b627f4a5c89e7167e2952123cc6b038b319c6318c270b6631720e0d6c51c5104e613b8e2880bb)) (q (ReplayFast.packedGroup 6 0x2349978dcb14b613ec1c08aef0dc1085610981df0a161434017835500521a0c6eb81b10092033404189d309f6547c167421386ba00ba0efc14f005e0d541ab81cb005e0d5c1aa814f04a2084c1ae8683068e00a417a82fb05be0784a27952f03be085419c8bd517a22d442328bb0842b094444f860503b9077e08882151b06027c123845f06722bbc0ef42478cbe0b7c32d814f068e077412386010c221814726839715ad09467588c6a848f09fc0ee42159d9e107ca5f8d75096d084e017835d0d0606840a7835506ae0d1c22c88f708ba0f6434994a70c564ce492482df0b16091c14882fb03c2077c19c81dd0c16181462d41df97a22f346ce810083bb1a743f391e113520c745ea8bd1292a2d42017c687005d02f657a81b4805f00bc01480bd07c651041f981dd029206dc2ee8447155a0d9417a82fb0cb635520eec0bd07c600bca2080ff005257c4452850f19c608cc9a081dd042606ccbaa81b702ba11042ae825105da077a109c0292be224d434a837e83bb57c40ee81b32eaa05ac0888cae83bb04bc08681dc817b00bc01480bd042605242ee93871559084e05e86950052084c0d9812f021e043419886a90be617f401d8456842700a4af880bd005e350c0ae81610bba1b4c10989630a1e24cc16e83df06824e3ca5086610956231c1bc4213974e0d9419440bd805e00a4af880bd029206cc2ee8973155a0d9417a82fb15de196c08882e904ee09e413588df10da0a4205ecba7005e00a4af880bd036606d409780f101aa043c086897303ba142c0468e092ae107766578082817b00bc01495f11a865d542ee86d312e602f44b1850f05ba0d1417a8dc90cc2241a05ec50b119a338c041845f042e08cc1b2918f2176448480f90fd232a45941e880e9008a00d4a7e40a98a1a142c468402f8d0e00a40178077019a1b4ca9e81b4805f00a4341836b2be200bc1f19517015202f40d981b50292110422380d501a2143c04185a7262e04bc1488027042a08e48fa849d1a3a0d142fc40bd80520dac341802f2a2e02a46a197550bba02f429c833f12e6381c10940bd8052350cbaa9317067e053c0b5952b12e6104c0888e0b1d8d02a61f180292be21a4c49293410a1e05240d99755036e17740a788f5088e02a44b980bd0a4e4cac0e5ca5b13ce27f4ac38a10817b110447a815f0d26544c3319521082e54640ee8bdc805f00a4341802f0a1a02f40e581b3174e5a4ca34869512e60a9a125ca57185e31a41ff8490839702f401780290d060dac5d396931a865d541ba8341064a562c25481cb04960e021bac97302d6044c153ce011c1a36bc708863107fd076e33892ac817b00bc28680292be2142c041868306d61a4c492848900e6198c05e815f02c64c8cb3a823903b6209468c821485173af40bc8fa483af22ec0bc8d46817b57c424480730d2651a40d9402f80521a0c1b595f112c600bc29c80bd03960ffc1c094dd1b2e5a4c26a8d0903920af438181d702925d5410983412b16092e2fc8d76842725cc0b58e090225075e0418933077e0f7c22c8e85033654ec2338d2f1aee0b1436241cba31247248e991631fca43cc1e886310066262441d40bd92c600a4af881b3036a052458b808307be02f41c080d11a9a54ec23b40bda31247248b191c52382390c8798141044e54b2017d32300520dac34181cb2be224944b98d43036e092c03f80bd0a7a5bf4a9d936b265600bc51040bd8052350c0db93232be223d40b1815f124a258c19981d7017a227a0ebc3fd02c6544c1ba9584817b25cc1fe814f0d260cccb84852705be59d405e8425288e00ac1b9820d05160bbc70e8b0905862a7a05ed7092cea32ec4b99635054e0e7c2298d19280602f410983a303ae37ec3188e1c854f0ba45ee424b80520dac19986830396350c0db80c319764c8caf8892512e60ff447a8163029e1a4c4b1808312660efc1ef978f0bc618ac2c582131a660a441238d05113e06141258b231d0a10d43f387f12e12028c4d486fb05be060c18e94b7179a2c245a882a702010dd61fb8527092a0dd41cc933d0b1210c2177c45516461f9c4d4831d064208fc397424b997614f4a9d849708ce34bc6628d9703921c046dc86c303a633b20e5c0292be21a4c0d98149124d01ce32f88f52ca500a61b0836904960f8cad483f3156e072c0398029031205740b0812705de013c1b383298d065284461938c85df0f8cad483f3029e2adc9a084610c3a0d9ca50855d12ae265c60c896880531a540a59499126a0bbc0dc9469025e195433d802906622d54ada42efaec60f8cad48ab7031e0344220855d11860bbc08a407384960f8c07e95a907e6072c55b9341029601cc0c4827d065210ea2f4cf4d22e6454481491290b4703746fe443b87c656a41f98127156e4d040c3814f06ce1a1c3419317087610fc4b984132326383422f86192c45104e4b98eaf07020af44b6824108261994416443b87e656d43d08461189a10ec91281131a6605ac0498d8508be17a42fc919322d63d1c8d490251dba466409b85a28bf30ffc15e82c3128117a6626901322923afc6a991351e6a45041e3803101b24cea194c2e523b25e34104893284e70a6c14f91148153547c13990d480e7092c1f1814b01fa072ca4c8083042e56a41f98ab706ce1a0c03981b90152049c19494691bea38346e18cd308be) (ReplayFast.packedGroup 6 0x19e41708866857b0af45dd971d16d50afe3338665181d0af63108f030c0a19ec64d976b03be52343f785b10a8e1ea49b388992bce0edc1258eaf2e3a2dda125c9212d95088601482e3024a19ec34485b1057a08841258c32857b31ac5e98b870c425a9cb6f424b805219ec34485b105c60494345822117aa26845c48c5f05c20dec33c85630cca4c7c3f687d508fe12d2110c60503be19945e68b81178e5dc20efc6210c0a5dac3f787a9015a18cc16084632d250496168897300520b8c092833303b631ac4c8815904a2053c39141db86722f4439e8bd4824b049444f81df18d62f4c59d8b870746266a092c02905c60afc0a789730cf61a242d896eb04960af40ed812510f637ac21882211d5d0afe4b98251057e2f546348c5f1712181433282e1258a090459e42bf9e060e8c15f860b08a90b466178c3118662eec3738b2a84430ffc1d092f283b7092c15e862304422f545e98bc51d5e076a15ecb3b167a0af42184221844221ec0a882d0844309043118257092226546358c5f188e181433288972e0e506496283ef07e20882248c34d2e050b8e33d89ea8443088417144558cca4da2123cdab048d0cc66c990e2864b06bc22281b284f709ec0b881751f2509ee7be817b20a109a69878b88805f0d5c2ee4029805200bc52c8269145e28ec52d96670a9a291a134c02f0a7e00a451d82690662295c52c8a5b0f9a1fe435b8b2302a6117a134c029066200bc5ff853f14b628ec52b86210a9a291cb9e80979442480c44a4029864a30cc198802f0a7e00a4635827b17263054248845515b60cec9f287ef0e3e11dc6e580a323d6025c19f8c6b15b6184419d8bd5095608fc29882690cc223ca22ac4550923153429c43ed8cf20b843ea427b892214341928c6b18660cc4017853f005231a413d8adb0676153462384ab08ee13542428adb0c0a265c05183ed07e60dfc62f931f0fde1f9c38f92a309de099a26ac2c124c639ba1f6c0a315b61a2c5fe9609269e0fb4931863b10d62cf2255cc6b188e121426b427b86622ffc248832518660cc4017802908ee142c2868c6b0a7e1354634850b0dca372c66e827b2bf61534318887b0d0e4222248c331064a12ac56d84a918d630cc017853f0922476c623848509ae0a54341938c89af311c5ea887b26da5da2255c33117fe0c946358331005e12ac2488bd50672142c2868c33132e14fc8ed887b188e386c242847b0a36020c3cb81f50fe24c7c62f44ab864a31ac285850d18660cc4017853f095613565ea8339132e476c05c887b188e020c24281f50a36317c3cb87f1263d12ae01784918a9a14ea233ccc91af1117669c8d5e88af30ac6078bcd2efa2e021a8c6710cde30b2192c3250662054a192c32506a20cc422b8029066214e45c984771b96547c1ae836512be214c4b944578a7200a422ac3451b95077e4b981de8877135ca0f4431849610c431c867111522eec1a68b2a8863092c1d18605255a2324a4643518662054c1a843a38c424f8a1a8c02f0a7e0c941a8834706ae04941d18bd1178a2eec5a886210ce21f34b4d926b255a19945d1845f24062f321d1c33907fd0d4601783250a161434198853f00525abc1a883a304960ffc5e28bbb11462f4a1ffc24b087605446228e93165d0e8eb57850d0b8218bc05480d505761a0c2fd85f728d10d4622f88cd06e90d061138c9686630cc451d8a57068205945238a5b0c425dfa1a0c33114b628ec338802f034a053c29f8029068228bc52d862114b21814333948d08be0dd416981ca86830cc451d802f034606940a7853f005214342858a11105e296c52c87cd0ff21d1c35b876b13a223341a2837508123c1a198c325066200bc0a7853f068231a460a8c4727921e5c3f8835117aa31ac9f383a286a331ac19c86050d410d061ff8313086200bc19283311726067c0d181a5029e14fc01484552b16360c9958d651b360ccc1a082931976115caec80d90db64bac3a986fd06a2072417f90b488af39cc7558ed1020a3cdc437434186821fda22ac3ff1cee00ba1ffc431005e0c9419881a50a7e00a40a783ff08be0d0444f43ffada610ec19983ff1b0510ee125834186520d02218c02f066255921ffc3332cb20dd21d1ce7715b50cc6192802f029e0cc46178c6918ce310c3e8879707460ce419d8bd11cee2b5a1d1c7ff0fe2319c6348c2f0ce200bc29f86a70733173434e4331805e0c940a7853f06620e646198bd518d6311c242851b0f2e1fc473b8adb06762c8a1ccc02f0a7e053c19283410c42143428583a3073219c40a786a707fe104e60c8c4487ff0cec3d18969119a2b2a1ccc02f0a7e0c941cc43a3805e14fc1928029034a0dd41ccc14f0682053c1944397867e1ef21bfc39311cd0cc61988c3318d6311c19c84850a361e5c4f043418c420d021bac33306d50cc631083310683307c61886050f210cc63108c1906520ce462243298ce2188460c86a7111e3112192c54d005d0c7e39091fb1e550a9e96387f316450a466be8d0102f232d213fca77134e3a940b68e6a80e719743288072848f3e1475081732085084e1098982811b59948fd831e805f00bc1af808c842b59641674213931a3ab40bd8e74811b1a1c04641df96461f9c8f081df18662f545c487491829077e93494950ce22daa046c02f06aa00a40ef82151b8e084c17a86610a5a))) (q (q (ReplayFast.packedGroup 6 0x7d40f78c89016600b23d0c76b21651dde78d86311e4d1dae09e81411f191d4e72a817b1a0d1b6e36d90c08b8714242838082894f170c25347499b1642fa39ecd131fe91cbe67387da8da7459c81091430da63d0a390c9291f091c067af81791cf91b9e7a0901f0b464482372c29b1e511b860ba8f828db73f140bc8ed88da7168c89146bd8d7a05c40bd8f748d7b41240ba8f8a8d4342dc0bc8ed28d33154c2a890be8ceb037435e460782664fbca7a45fda21a3cd22fcc1731f8d178e0a394688b8b3e9c75f817320c117061eb95a88b371adc906458b8ce62dc22c4c54512aa24122bfd19f0aae43122bac339081d14c61a68ee12de914b61618418838f12142a081c68a3b23e405e43998732121445344fb964e2af2277c54d2681135e9c584c289ab4c5c4f28e1287330e6495642cd85320b32255c1fd012d07761aa81dc892303441fc4471829e532a22bcb3518a608045bf445580fa04ba21dcfbb216a05e476844319d963ecc85644138cea19e45ca440d8c5a169a204c5b108150ffe31682ba84cf1824161823d04cd0ec62b28eb287470d5c05e4377a5b23a621bac62b0762170c2d3420984121714aff4329869a0ca2061c0c3023e06e2194c34b15f50bbe1a5867305dd0be60fc87d285df0b84168c33903bd0afe19c860524d20e84151c7f90d6e2c020efcbc709fe5dc20edd37b11d64e32055c6990fce4a8c0a8851d0a36177c32592c4812f18acaff4029805202ac523809714b628ec9d4815313ce053cb4c40aba5ee025e01484fb005202ac523838114b2296c51d8a570c42599cb9e8097145d02ae01480ab14224f5c0148a5714b628ec338834d2cca1fe435b96eb00522964ae78a2e83970d5c20440ab8052053cb6981ca811b0d3404640298052054c01481df186602ac0ed816102ba053c97b8c47090a31ac56d833b0c2210144cb8c6916461fbc3f383f309aa1c7c39487a9254615d428d85df0bae14fc13386370c6a029c23183d108e216c49538777121a2cf4975897d2a8618ac15181fd2bfd02ae0ef802918660afc623853b2eb60d546358adb067602ac5fe8c690c0e1a743f787e709aa1dc438f92a304ce588420692cd047a0d94231853f2d262cf215fc1652dd10af62a681dc84d3037c8f6940a8487053c0a941df8052076c0ef8c2f18622b0419d8b230fce478412193a91655090e94a8b6a83bf19c40ed80290626077c633880b15ae184419d92f7188612149b9977083bf00a49d4802903b6188497b81df02a6053c209833b18322b2a0efc35517be053c194833f05ce151c2fc89bf16ee0d3c450913e83bb0594a4c892483b75d6c01441c58ca21f2a0acd6d90f4d04962b689772e4221f42a683b7049500a6014812502b231ac5ea833903b631941ab8c6918d62cf40e28c5f17122cf498782a10e964a0473741db86ae31ac5ea8339167a07141718c5e838b4c7c3f389a904d10566092834702b22f445dd88fd17a61884302867124ce1ff43fc87a90d6e2c8c928938b066621d43338bcd16424e540fc8bb104920e3417c4159824a0d1c01481db18622644633867124d21ff43d581dd066621d41ab81c504a205640a7867b05c60af43448c5d0a5a16c4b75860305e6304c0f0857e83bb04941a381db18ce30c433892690ff21d1c1ab8b3b261e2e1a0edc339024a0d5c1214125824a076c5ea8c6b18d2181419c8b8905c2153443d81dd05de5b4c4b941db824a14fc15f81db17a22eec08087cd0ffa1fe43d886b716a2077c43a82d1179a59a45778b0906a316c459f42d1ab7a5b4c58441df96462f4a0edc2bf06a2049429f81db18ce51c419c8625255a153462141db857e04940ed835103bd0afe092853f00520af45e88bbb17a61f343fc86b705c6598215ec029057a319c5c283392e3a19941718c5a857b076c78181df8a7e188435387f90d6e0ce459141db970e0d2c2a68158824b04940ef81db17aa0ce463541db90ea076cb6981c5838a586c61341dbada60ce40808b5112e62c2459f961b03b5077e0ef8c3118d6319c5e98b870cf2188417096a7283e2b64b698b3a83bf049415e81df18662f546348b8918ca19e41708565057e3054b6982d110f60bba15fc68b0cce12049d2968483bf049415e81df17a22e14a38971d0c4a1994b538c5b2cd22b5a0efc125057a18841ba85b103be199c15f843117610afe09282bd03be18fc31082bf2da60b441d14375824a00a415e862111320ffc1ba8bb102020ddc33381df0b662f3443e83912df90dd631082bf03be5c741ba8b8310fa5bf42d9839108ad0afe33382bf16ce59a4b538ab487ff188415e83ff08630b441bbceaf06ed0ffe31082bd2da60b441ba863f07470e8c0a882ee87472ddcb538aca86eb18843028f032e3a52345b5854716ed0b4606a93412dd621f4991815f11f20f5cad4885e857b25cc1218c3317aa31a459e8b8918ca19e417082410c465bd410082a10e9639bc3d883450b36464a121cf0304862f4421d8b3884870e8c7818973111e499a110d4450b9622d41f2845882d31f9c5914125824a18b433d8c9b005205a443a82d304864f441ba82b701961a240e68209159105a601482e302d231a46338bd1170a316c332971c82d300a4171812504420af46188c6b17a62e1c6098c5d069605a215ec02905c60afc15e8c3317aa30545c48c5f0902) (ReplayFast.packedGroup 6 0x147294871800a25520e0c005038120660029468901f00146a747eb800a5b123f2c0052c5d1f760029708813b001404e4799800a519204ac00501291dae002951882270014089444b800a112a39fc0052ae1138600284e08e670014a4846e5800a519a342c0052799198e00286848cbf00143ee45ff800a17fa32ec0050cc5195e30296e48c9b0d2c50245f786da0e9a055c33901550fee1c583fa8beb18143078a248bdb0d2c4c345e58c7249422b8c38d03f515be012802b08021f8a2b6d4a10dc915ae3109735164514c6002938c8a5f0d7c1ae886119ea18c43cc88a688570b3c6bf889706ca10aa233c3fd2c8911764368e0f06ca23d2217c63100b910ae318849c882708c41084377a4ce4a3c3398a0086b722a4772432988c60ca2185c6290a610abe189837684971534125407380fe01ca14ac1450ed50a463388412841318b4104425d84d614ba0e2d26b15464aa209ac0db1841049e72f88708103374c6e540738102250a02dc3c5055d0046308825c800b53ac1b394eb00e615b42b7812702ce2d5402d8005006e35e47128011008e0f043438dd11c9208ac0a092b280e7049c2b6856f00e6059c5aa83e308c6016c2f685f5249a04d429f8381052251b429a8962826b13cc02d82950ad604d42b692bf14ba295451f8a670ab219c43329376826b1fe43ff86b70d721564326407386ca493403985ed026a049c0b385f70ada0a541ae8291042e08b415b888d174e15b42b7812702ce2d544b58295000a0dec71c84f300b600dc29f8ebb0ffe1ae40e280290352156c65d92b2852315ac2b8979a838b1cfc093418b820604ba09ac687024f0c2c0c581350cae071402d800506f6049a09ac65f05ea0c2c09a818b910e0c2c32f8d9e826b1f94002837b0bea17944ab93da824f10aca6780050ad659dc5174073802235bc0758d5680b7197c17a8367085e016c483845d2b6637bc6bc817b19f9016e217805b11ee03e432f8467267a0bda02dc18b00b60a441ad81670d0e01cc0148539093614ec202856d0ade2d54002856b052a25b42a285432a2a309461185b31c5501ce02d835b02ce10bc2fa80730092049a02dc18b191606941ad819f00b6149421784450ada15bc0b38b55000a197c6e68539080a126c3438135116e0bdc3998d331031062e2b6856f06b6059c5aa842f07c617b42b894e70316007401080910fd61534473442f86b6197c4be89690cba0d6c002837b0bea17942b6856f16aa00a440788f7052210bc29d8073009601345b7855519f125a61ad865f12d225f60b382f492d325a4407c65f0ad615c4407809305ea399c17b480f8cbe15ac2b8845d05ee0a04733951f03f6008403e880e92d300141bd85f50bca23dc645842f1b991976343835a8ca34b5c1bb92ee8823107c208435b8cbe565c3f280050ca219744be896906b623dc71e8cf109d633f47228d791a46127c2a984bf18090d6e328835b13021a221adc35b0fca00141bd85f50bca4f6a1adc96912fa1f94328865d06b633c471684eb005125f6185897d1303197c6cf888692fb25f447b8467000a0dec04985f51b1a1944bc9868892fb1f94ab2896988ba322c4abc65f0ad615c41858d9f05ee0a040fd445d88ba34e4696817519b125566a78f0c929f11ec23c801492932bb457d493f84ee582249ac34f116104d609a8d59026e342a09ac13502823452498d44f1b7e0832497c045008230d479685571e5d24a602380431a6a36ec2ab902e901f0d744074927a89e36fc9b04925918612ca489c65b02225a5a487c90f05fe0bf473d8feb02de3fca487c90f06023ae484c816f20b1160e2118582921f3fe473f816f1fdd2436bb0906e920f39046498d5f02fe336240cc81910aa35aa47bd4bb1af123d602a8631262523ce85783012131209616785251b051b8658d816d1175017602e86e102e205ec7b64329904a0ca202ed09f1f4e05b4830401780ba005c5db90b291d715b434983fd27d9239e29d8da50a71232646187ca8dcb24c442345fd8dca17f23e9c29b052e1f4a405c80b214922f649f817f1d3922a67e8817921a521d643a8d51203e0c0489048a79f863b5c0bc90be8f970e4c25a45618f961582451ccef1625227e78481d12019225e6488d80912b05e4777488f9cae3ae473f85a31d9921d66a882ff05fa4022437cd291d1640723e9c1d71e311c863e990708a931524b90892c886310c4b05872090d73d7c7cf8ef90b463e9a182cf5d1f3a0c147da46a18d423ef2390c72121591b9614b86e48dcf4594373913e90bf0f446db485385fa404234cd121227e0a647a0457fa3361a642bf4753844e1d4a41dc5550aa21582416ceb71f3e05e484b48258aae0f241e191be9033001466b885502f232a2094c1370251202e7d681791d891e863d0903e865b5264423832d076a56d23fbc02d11a62f8a2fccedb0bf241e23edd1691f7605d483847d39fe23c5483485a320b9081e10384e682530bfc09447d1882e0fea3e6c55121491f2e3e58e7102de3dda3e5c17902da3a523d0c7a11cc605bc7b547a182f205b4744475384364152370c6e120811d2635e874886530ac487283cb21ad0ac61e783c921b104fe158813f0f41050e5ab8329173101760a1805c8e031c047fb420f888213c20fac9ad12e625242348be706922d1a0f7c7531ca102ce1b9820f2986)) (q (ReplayFast.packedGroup 6 0x13b600a88c686b30054462429d802a230a0d8c0150fc500b600a802c81070054041418389da455a0c0c1811a4e23ca0c0c73d1ff101b61ad86a105fe214a035c4ed22b501a6321864b2301019e03391b70aae46ca033c553235d01468d88e9b21a1013e17082a6809b14ec32f853c809718242ef4049802a0fcc9128245293e25aa01fd0a90f9a428a00ac049009e00fc00a8458803f13044c74015809a00540258359003d012e00a8361031a2f7a00fc0151cee01ac03382dd06aa005400ec33f06d50056034806d002a06c4034834700a214fc0c189871161005600e836700290076034806b00ce014416e81b1003a47ac026801f0092012c2a6816b0dce222c4ae83350f22247a028c03f06ae0142034c0492da2060414e83470a9a01a4014853f0bad0a760c0835f068e06c41a280690052019c00e81830672244448f88f1118222ac232866511da240c90181f92cf5060e29f8183122215ac48f4183836214fc0c186050ad622e44f288e2830726f446a89851159060600a81b1068a01a4014804d009206ec1b083691052060419c8911123e23c444988ab0b12128c33288e92d72240a0c0c54d00d200a429f88dd0bae24d44e0406d836221fc42b833b122d01a601f8049009e3a3a00ac06900ce0124025806b00da06bcaf8854d002900fe0d8806900ce01ac03686970af200fc4de898b122226dc19c8181002a25d43f4854302a220d42e692ac830306c4027887d09de1fd4456403f8af200fc4e08621122e1a5c1f9881f009e01240c091d92932053c65141818362153c2a6896112de25ea01fc1b10af21a5c231804f009606042d5891f11fa570c478803f154222ac19d88ed0cca215c9018902830306c419c803f8af2181414e81b10d2e0fcc40f8463009e013401f801f003a01240258b230fde1fc43d486b90df61fa40a7816b0a9a13bc23095f1100618740dd80291066106431981810306157c2ba803301c624ec45c896512d20a5c80347e9903e118c3f49498853b019c036881f08c601a4027804d00d621f414e80150fd314fc2a796af005206ec3f44579867e019c40f806b10564e1c9d485789057013c024937b157e2f7a40fc46300d2019c035806d10561a5c40f81a507e6013cb7d814f068e05942778803106706c441989bd122222b44db87f58fea251a419c1b1005215d44e0891f11722544302866725e115d60d88833126e25342ba88ec906706c455088f1113a1fd44b0482b86c220aa2ebc1b11382245c2eb897a905f05444c8482b86ba06c41678dcb083e530a414c04b00920da43734823a1de22547f1481f86aa0052401c54b100520763108df8902b181431948118a8a24144c648098c065c923c8c893069e23022ccd1dd0d4d0146027804900a256fa0d8c845109620f431086050362053c40f8599103a05943c8882a8b3316640d8814f109620f43108049102a2d04ac388092d9e204240fc84b0a7e20bc2a185451056200c41445998362053c515884a8363054c40a881d036214fc425883d0c422d04bb688090ffa1fe43d886b72b9e208c51788370a9a5b4c4158599038a56f440f9203106528be027936f271620ca0d8c049009606c41b0949894570d541ab881d0b32561c40a4a218c220e842cc4a1fa5c61a72313c6770c4d27c634393d893df38d443a499f933e06ca309c6130f9e5b9a3e6c5550f9927b6b7c869a93d7240432e42458c3209142ff41eb804624040f549e787764dba4f2c3392df24832153c23f066e0a9c18d4725a62e4de42d887250201278e39496388e7309246e4463585921cca191ca6706463142061c2e10692090435d87390552030c18445af867614b2221d7912bc50c7e1708673063d10e6113822b0c6901c604a8070882b10e420a84430bfd04662d781188d830f3c0a286c093c3059c5c949dd897e154456f49db87ca2662424c13b02da21224dfc1132c5126cea9d86852a3d192e2ab91868c8715542a9917c8bbf08f416188128baf0544427871b0c86192c3cb95d30bbe175cb50474f869619cc38d87972ba6177c2eb874f0645269e33993c29343059c5864203a5d61c4410180c683a747a40e992410b4d04d614d8134927b06744bc439793422ec44d38161005224f41cb88f4934f26840a98bb0934330445b38c150c42304cbb68b410ff22ad435b89a12cd2303cae8931e934330546088b6718260d2c33982bf145d1f9633e87e4933b0ce43c94997891e100c93a4995829e5ba24c8c339189e08fcbb483210f2e5d32168c2d12b2a2e7a168cbf716be19cc1a582e117ea0b4450f498da57e51c2406c67d0e6516664f88599101a276c489969b13d926264f689f113ba20344f792510fce4784bb689da930704dcac1830c9303198417a488b9302260c0bb90631fde3c4c2d190588dcf0134373887511151b9e2fe86e6930f237448b89c110fe2616170830a93073b0473f8e570b463ae24c0cecd02ee41ba43fc339066a21fa4bec67125f6151c242925492d7092477446c99b2a1b224b4c4c1097e45ea4abd3a90bd9255651996671499250e48989f11456286a489c5ed13e60d344ed49078cce199460b48f7918e5cec01646178b7e185cb55452d8c4614b247ac67d11a614c2473c6212e3122de578870715f1001600289128bc700142f141db800a076a454c0052e41229e0028f3e910f) (q (ReplayFast.packedGroup 6 0xe746fb874d0b5a09341d341d9800237a40e4d5ad1bd9000633180011bee0f4c01a8dad0452113c6ae80e70abe378c21e8df30aa61a942208ce9198e08ac0208a748003113c6ae80351b5a320c0e480011b3207646f186630abe1ad61138dc48cc700cc674455f808e039c35286c50e060f16674822b190907661b9843f28a60762000c21b0001072601a8dad089e357407386a51906018c1e28de306e610f421f94531be6154c0ec8d99039208120ecd56703b210dc2ff42058ad215941028297053237640d38cc68003039c35285690aca000466381a9034e37cc6ec8553052e08140e4c7170391000602285690aca0a6410287110e2a1ad436b8001018d113e1ee890901fa061c69b8217028e00d46d685690aca06440c78dd9198e037414d8e5d0dae1c543b382051b32113c6e2889d1bed08be39f812e806b00d46f68417163908ae0bc816d193e34dcad98dec806b08bc6ae8035045612ec2af8ce902f205b464f8d371bda03dc561455f9aba37946f48557079e03a46f48d5d0d4a1b8a115c22f1aba379401a8de90aae00a20c5c5690ace04bc08186b10dfa070a01ac22f1aba37146f28c8302920f7c01a8df7046e36a43218cc701ee327c0c58663025d062e2b384bb09b6378c66f94632a9d00d60a480e90d4a15a42b3822b07a200d46c382330106268c07b8cc7193e01040189455010e0e9c0c586b0806b08ac01a83a71a8634dc67481e9287e1d12117c5650ac61ed46f483df0abe08bc1198d991b0e06440c78dd9198e0a7c91447b581f6051c6e28de50d4a0f3c3da8ce30106366410b8237046601146fb8d87113a00d43dc806501be063c66347b58ace0f841ea8df71bc622743da87632b92064c6f948a58796218a0f4c5690ac607a244ec5650ac608ac1e985bc90c7159c2b1849f07091f3e0748db08f570f8c287422f845e157a1d3c4db1bc6011c35283a7078e55da1d3c5670aca12ec26d8de3078e0e9a1c3c5670ac60e141c38cd5077e1014ad48de48d4b371409e8ce88c8327f4320898914ae296c31086a5142229645a089d10f5659a452947ab94ae296c3528a112eda1fe435b938b14b119063528a1114b2295c3028a5b0742117c199834d0c4200a44fe82e12eda19ccac3867d0ffa1fe40a788570f521adc5238863072e0e3432046a5805227f452b8a590c6a0e5c3338a5b12ae5a6a31ac67d090e14c22f2c3530f9e102a2b6c7ef0ffa179495445478d4a12e20acca1b047e4c7c3f389a90a8e29440ac8a068a8f286c98f87ed0cca158c345848507da281a221ca45148218845068443148627345a089f886570cac2b6444393f2110c51e82f915de59a451f85b1167e2622221d75b148628344fc86652dc50e369ca8b21071a1ce21f8c8a317cd0fbe1f783f10d610fee315804a8773283431a8a0a854727c4323415b961e0a8c5818b1302b62bac2328b1085470a8c582867d07722c1c282865f10ae0ba40b185cc87732c4c58482a3160a150c588854f0772121c2828989262a2c04bbd810087732c445848b130a862c0c473815b85462c14584815b16250a8e588898916262c245878221854624120adcb1116062bac339971b160e1a4c247854b02b6058cb7e867d04420fec00a422196222c0c5758b0f0ce62c2c110816712e65c6cae78b070fde1eac17d86a303c2110a110cb1116062bac339867d12e65c6c5838693091e152c275815b077204ac0cd81630b9a1974b208cbf04410ec624285470761192e05b864a8baf226c42985d6913718aca4f406980d242cc8588551216d22562e185cc91274e2462b85411879185e5f98bf10c2e2c545f793a9173a224c92887e723c25db45ae48938c2e2c549d48b9d17e22fbc310866517d659a45558b4116b9185e44a8bef17e2181430b85b10526226c5ce88930741226e00d944f012d185e5ae8617173a0d341498bef0ce62fc415f8a1c8c2f22545ae801b17e207845f786050cf619cc1a792951cca1ff416187ab1556578c30b8bea912b2fb444d8bed17de16cc5f58895173a1884bae8aab047a0b0c5ae8201069e496c94a489597de2fc45f68621069a0044555889d0b6216cc44a489d97da226e59f8b5c90bb123c201885c912b2bbc5f548938672287227fcc0d181614e451684ff175e2d941aa93a9270e0cfc58f92b9156513fe19c8b650ce60d2c1708bc709fe1f9c90640e3927242a40718eac9117155c2a88d0690ff0524414487d8c525cba18dc2e10635005600a89ea83d700540f54739802a1ce22bdc0150af51dd600a877490af00544cb4853802a25aa426c01511ed212e00a88f48adf00542b7456d802a15b2391c0150e45211e00a88c8908b00544924549802a1522253c015094d170e00a85c28fef00543fb4253802a094a2c0c0150b0102a600a80a883b700540ed424b802a092a216c01508590dfe00a837e824b0054092400b802a002a41ec0151e1d20de00a8dc8906b0054423455d802a1572419c015198520ae00a8bdc90530054452481f802a55aa401c0151099100e00a8402892f005424b47f5802a24b23f4c01512550ee600a83b88fc7005449147cd802a24823c8c01512351cf600a89148df7005448046e7802a23ea34bc0151135192e00a88ee8c87005495a45d7802a237a2e6c01511b116ae00a88d28af300544684575802a23322afc0151195) (ReplayFast.packedGroup 6 0x22435986b10dbe1b2c02f8cc701de020c10b86bf19d20f0cab09439190e378a02fc0011a2e042401b40478006377c0098de9007737b425784250a7900d60098de90006377c01a84af1bd900d60018ddf002637a41ef803509762ada01ac0011a2e000c6ef8ce9020a00cc6f280430ad2159c3ec86ed0de21acc01a80391bc652a4aa986150076585c0018ddf002637a4674803307be37940008d1700861a9440f8189042e331c06f86c48077000c6ef80011a2e37940098de919d200e46f19553080a0dcc3ec86ed0d9a1bcc38785690ac6018c1e88df71006506c6d68d8703ce097c12b80f5193d00e62b385651c5d00d601d8189198d004e01a8d5d1bca004c674403781be000468b80430079004e0008d17008600cc08280391be6004c01b8cc701be00f401d8dec807b15a42b393468077000c6ef8085010e557464f4013807237cc0008d17020a00cc1e780031bbe010c2b485670aca1f6413a86ed1bc61acc0428ded2aba327c04380128073000468b8105079e12fc2a88864806b37941e7855719d200d40008d170fb21bd4352878f0a0500de0008d17098211446f14003800600dc6f485630ace0f2c01c8384806f000c2b38563007a37941f180371aba00ec1c184052b5100ee01e8de507c600dc6ae814b01fa020c10b83cd078200ec6fb8de30e2654dc38481d8806f37146f685670ac6000c02f8c9f006e10141c183c11bc600f46f28ce90002345c0828064806f038401e8de50002345c6748105006e011c1e08de300cb1104663837d1ac5017e01e8de507c650da023c22b0002345c02186a51b9e14dc6d6403980720e0a01ec5670ac6000c1e4838319aa00e66f68405093614f2001c75b0dfe000c6ae803900be0f241e28de4807333a401b87550eb21bac0008d1700861a9401e80650d6a36b46e280011a2e088c10e80391b0e36641568dd8807b000c6ae87550dd2000468b80e91bca08ac08b401388a2331a001c003002637a424f8ce880271d7c38c803b0eaa00dc0008d1700861a9400980d701f6019435a8dac8027004c6f2814b0ebe1c6401d87590ec600dc2b38565007a0e946f1403d8eaa1d7c0008d1700861a942b2856307b224cc10b806501be03ac6638dad1b5204746fb401382961d7c38c803b0006126c3ac87630f36000468b85650ac603f41f18083156e085c25d85bd1c3e37dc6f18999002500ee0008d170aca0f2c1e483cd078237a46f28df71bc6052c07e89db002754dc6cc8dc50432361a001c7550dd2000468b813319d100066748003030e34dc0a380011bbe00dc2b48567020e063c663804101161ac435987590daa22946f483870936004c3d595db1bc9004e0008ddf0ace00dc00181871a6e041c0c78cc7008215a404586b10eb222946f480130eda159425d84db1c3e378a001c0011bbe00dc2b485671aba33a40018df30352067c6638d370082036c045810702da1ac474840038076000c6ae8c830aa637a40a4822e807733a40018d5d0002377c2b385650ac612ec096803b1be615542a98de51bd2512c6f18047078217dc3b287630eb60e0c20285370d0e36b46fb82290e4d00ee6748d5d0002377c352856309b2067c2718de91a6e378c24f810702da0462001cce90002377c0018de907961a9424f88630eb61e2427e8035897600a2001cd5d0002377c01b86a50292000ca9e8ce91a6e05b401a8df30352331c02080db0116062a01ac149000654f469b8d5d19d205b4097810d021e040c0008ddf190600d46f186a9007500d635285670aca158c1e0811909361eac6f294f90f9d000e6ae80011bbe00dc2b385650ac612ec26d8de3008e0f042fb87650ec61d6c37e8383006a34dc0018ce8806b00046ef83c10aca17dc3ab8d5d0d4a066ca528cc68007101435285690ace041c0b686b3159a070c0528cc72a76327a000c0351b5a00046f280eb0d4a000c0638187033606740cf8d5d198e37642bf829b089200f2063c0031bd200d46d680011bca03ac3528d37018e37cc0c981a9035635746638dd90aae112443c40c79a6e00046f280031bd20f3c01a8dad01d61a946418551018e378c1ea8373026a06440c78dd9198e0a6c01e82690dae1b74202878b0efa554c23a849b0c6213f46fb84bb077a16842f141359a6e031c6f180011bca000c6f485510a7e00d46ae8135034e331c4248ce8826b0dcc6ec88352d2625ca063c0011bca000c6f48551079e1a942b395c9097a1d8c3c385028007031c69b800319d1031e0008de5006a36b42b3810b033a350c0cd944b1bb212ec6638de30536553ca31803c800700cc0638d5d07be052401a8dad0002379407586a502da041c09a8003011602246638c9f035232e46f982170aaa4acca8083c309361b646f14135820e031c6ae816d00660f7c0a480351b5a00046f280eb0d4a15a42b38135198e06a46f985550f9e540437e849b0d62011c0228de31b321b640668cce826b05b40008de5006a36b43528849026a37cc0d58dd8818f00046f280351b5a15a42b38565030e06440c78d371bb2331c569829b0082022c6f1803d28961b5408186630d65000601a8dad07ba00046ae8909030e085c69b8191031e3764663829b01ba022c06386d70e161c541028d99045a07660f48d86800300046f48149190608bc0ec80351b5a039c0008de90aca13746f684170d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee894915105323d3207ac49506f103be3288e98814f025405340ed8d220fb2073c6910d1d039601581ea813b0d2c4a5405f80be2ef2038c09d00e103862a1874e81bf00ac44d40db845a074a066c3f5276101ce03d8072818f03e478e40b58a9e0cb2050c4ed014102be285850d0105029e4f98a05066e271204ac09506725ce204aca8306762d62048c9bb066a0c5a045c30501163e841808f6081170bfc17e8f5a810b21bc042408985f6332c09c81f905b9021e261833506762f6a02fc05f06720cd4572405f954a0cec5f240498c32012202dc05b2a3e0d14045805f00c741f48c881751f9d017e02d951f0116025404481b3039a029c9fa805f1fe2421c06a809101da54ec4b98063197211e46a6908307be15448424063810e41c42a085451109017e02d808b012a02240d980a7012203b4a9d805f204646940578581042e018c8b440af88f235348ce83df13ba4682053d53b250602260cb8dca80bf0c5402d808b012a547c9fa80891b96065c06a815b12e60d3c5a7854320760da402f4095831e372a044cdcb062a05d404a805b01160224014951f27ea065c04489ab1fc902260cb951f0122022433e8155014902260cb84412a3e54ec1f98453048a0222052c6fb002a07b42d5409580b6547c04593f52a761864076864f0cb21a4c6a48e0909a637c418a8197031e0734723809510f6002410789aa812b391c34986590c9e17eca5684f109d624cc1b482888117016ca8f8345032a372a044d53b07e6547c1a2809108a6203c9dd884c810f085c094907080c31e340304085a24e21bc813830122e101fe17f898280cb0f9c4cc406382120bfc09b9547015d017e8b1811b2311016e23b805b06ce17e470c81771ce5016e7bc8e97014605fc2fc836708ed014e136844a808f0d64b25403d84f21614bb24039806e193c01c8689288a52c432d8659096a367c32140398a0a101401e805f0cb212dc20f865b007211e417a803705ee48bc023849b0052014c03186930d0e0d941b3821f00b6019407181bf1282029c64a405b99ca33dc6798cdb01ce369a029c0290cb60bd417b922f093611142868053010656bc10b836706ba30e402d806519ee33cc6d38cda80cb01940bc81bd1956215465340659ad235b46d18d5a80bf00f420283f3006e00e423c80470836105c02f84450cb24ec4014978d00c61a4c32d868711420bd41b3835d0f2a32b46bb932b12da25044498c710b660b0c5a140638d26126c1c08d030d0e393c64c8dd480bf17bc2308c8d0cb6126c286808305ee0bd410b8d9f195e48bc69e836706ba30e402d83311aee11dc656843b078e067c50a929f1b1e060202dcc390bf617bc15c8cbd131232c445d8ce480a7143465f8082808f00f423c86930d2a110421e83bd04fa196c17a836706ba06d201ec0390bce00f41ec9249077a4ffcb31403d8bce2b54a8f9663095e585a01cc5ef006e141423d807900f6196c1f980cd08b60ef401581fb05ed00de98b8393006e19642c6403780724c5c30a8393293a14343e5898106ce053408f9505006e5654221835d06ca0ccc2d8920103c2264c148898900a600f4489895d0bca29b201ec989007a011a029ca6b0bca275a023ca17138e1c944f9403d9312270c01e873505c20804a0f8a68807b280450389c50c4a004201bc037072600e403b931700fe1854a4e850d0f9626041ae83652b2a0ccca8286610d024ce423f920103e2211c09885350b62101424d802901a226942c091e905ca011cb31846300a6056c01e815100b609fc427962b013a2d1c5a487c70c3a205202dc15112ba0abc11f882f00ae1e9c65240539872014c405849d00aa067c36485531bc1014e3e981d72192432c68d8854808f1014208958b012a1164647861d0a7e011c02d805f0ea61b8487080530d92256c864405f8be205b4368405b9636419483385572081011e0ad803d02a20cbc28d87f90f2e3aec3f88a8127f22d2201ecb3516522cc41108b3280730e4c30a9317293a00e401dc3e508f6020a01cd3170b8e0e4c30a9663240207c4a4e9317010602d43438846806f18541c9949d262e0fcc21992b701f20f94bd6850d097100d60ea826f2ec9004e20b9440800700ac2b840018002345c6748105006a37a40018ddf00260f742b2805b1bc600e4a178c9e806b004c01a8cc70076378c0008d1719d2159c2b284451be6131c1d5876d0dea1f6201ac035193e000468b8ce9020a198c02180368077000c6ef81c9002500e60008d1719d20414331801300861104663803781b2021c01e4035800600ec6ef40138cc6379401a8d5d01d2000c6ef80011a2e1a942b38039193e004c6f9855519d204140bc95010386126c37e86ff0e061d8c384877b15c200dc6f140138026068c0234039808e004c0018ddf01da2b0c6f6403786e6554c20287052c86018c6fb941b03b1004e0238de50002345c6638ce9020a00dc0438c9f1bda004c6f48de50006377c0008d17095e109456195531bc600e425d8b92808f37940008d171a6e04240238cc7011600da023cd37008e02140448c9f01da000c02f8dde808f00d46ae80011a2e04240018ddf00861a942b485670d661bfc0238c9f01da024402fd55b1bd9011e0b79234806b000c6ef80131bd20f7c6f280011a2e010c35285690ace052c01a8d370212011c64f803101ca) (ReplayFast.packedGroup 6 0x15e34d869d0c7a18fc2e98057064103f61f280fd010508864478ec08437153ca4583b5091e481410cc1630029085e2fe869883bf182c52f40fb83be03ea0c9c2771de506462ab85550c6247420c7c53b007214e2035c06b2151061e1c5804682b308fc28b832081cb062c28e40dd82b2272a061c2cf083e1d2205ac073039e0d9c33e854f12f2030c2e180dd01ca02d429c8add02be058c3fb40dd8186073c2e180dd045a046e1b382fa81bb19f41b083670d2e030c3438369039e170c11c807306c20d9c0f084bb02360b944a180ef01ca07cc0fb895d06764fe44f787ef03da050c38f970706a616cc45b40c38a9e19f41b38073039a073c27584e90cc22264a9b82f2816b0d8425d807306d245c4813914f026e089c188873b0dd61f647e7407386ce085c0c7819106d201cc15a80c3030e037405a894281bb061c0a980dd042e063c0c8836900e60ad4061897301de19f442b81930bfa128c19d8add0a76257428295df07f217320c9c15b194a0ce41a58b3502a241b417e905681bb085c0c7819106d201cc061818703260d9c15a815303be056c4c4920503be03741a58b3502a2417c17e907281bb2bcc0a880dd1e2d083e58d9053053e3c42101d40502d9037682f906b20f6086c06e41d18bde5b02096c12d0c5e20cc15d84db09ca093c2e640c386ce0734061821081bb037410183350e5a0742061c18f03220da40398367030e083c0c981bb0cfa215c15a8153023e086406190591fda418c58d8f13044e056c19a82cc8187054c42b8219056a05d411080fb0186088c9468101040223fa111cb4f16a2150c5ad40c382a60ad4110815106722df462c8629252a19cc40080c304024a34628422182b6054419c8b3284330ad483a8f4122ca44fc8908299044e056c0a8928d08ae2bcc166888d2d4d01ce1b3821700e619fc9044073842e0d9c0c982f505f61984116944f23d2160403983b2841f0d9c0c381930e46083c1b38191031e061c0c98369039a073c10b812d04320a4c11085391e9641f48b88fcf229e464406e823b1cb9088633e8591033208c445a4219a89e0bea10bc367039a0846a1282f4841f19041b38191031e061c0c98369056a262407d820f07024a3405a89890422150c4468377141e292c4fd88010cde08040614211a65e286c5378a6d14a229a450382410c0a188c2b286770402416406185150bc1083e0c3869302de501432985e280e318bc03841fb8fea25dc45441ed971a07ae5c881eb0fce07b44ff41eb93fe07ec95191e103d60d1c5c0867d171e1dd45a9927b069a2de457b82058fca0ba43fa41fb96da00a448287f90d6e07b65c7869f241a4fe45a9975b098507ae3109727251e499c5c5867116da1a8c5bc8543170107a60a8815a83cf118c41385550aa23e32001c0030059077e1398f33052e3cea001c0032b8905b60b6854523450766327880d0015075e2a7859083ab19bc42841d3868e5d8a0e4c7ed0ff64dd20e1c77f0f0247843f69374837b034412a876a834f1a2433d8210832b2c6c831418b8b821182063c421018d05be349854b091e19f442b865d02c6057c37d82e9076a1fdc2e68591033a04ac0c3816f10b905de2ba95ae82df059c28384db05f60dac42d85751c51019e03390cf2f12434a0b6cb350a822cb20acc9d9028e05642a1864082b3047426189d70cca27544d7825882ab29bc5318a071436199417089e8828f051c01c9704828f294408e8a4d007219040a38905104228e20a3ca49139e293c33286210ffa1fe435b931f066621a419b82c905e616c42d9922f012e292a01cd5950072012c5374139873e189a01cc04b13b2012c503811d0096298c02586652f62286c53682e113da0a9c4c480cf02b2291433e87330bb600e2025c641009604e40a3867302aa150c0b6811d1426199412c8a1682db05540a38641027205bc08e93cb02da130a0b7c11d0c8204e40a381550c2205b42a18635147a04c4199801b0f7a4ea4a279765131217b404b929514ba297c4f187fc82db150c33986652716242c4d382590fce17b48f092bf0f06176c5204155828e19cc09c804b0a6a283c4e781550c6a0e020aac53502aa1a9c3fe87f90f521adc9d4938b1312292498b8409149905563108a4c828f14d44fd86410272150c0a381550d2a04744ff86652716242c3f389f923c2203495f82ed0e0e28020aac04b13e5051e02593a913e504e60258a192752275c29a8a4f0c8204e43b987fd131218a40a38a4326be1744502872902aa299c33d862b0bbe29aa0aad63914d5051e0258635143104e60258a1912ae2812099c5ed1409012e32085350266293c4eb804b02721dcc3fc87472baa281209cc1330c99012e0998a050266275c11f834b0c8214d4527854325961fe43a387fd0f521ca418983f300960c8c01b885902722624b1c805e82730354317805f0b66202423191ee80970ccc315867b26f2017c025898904122562099c6410a6a04cc1a58135066e273c3b987f90d6e047426b413586960b8433981de82671904189853513f6150c4e280a714424fdc09887e7088647842ed92bf140104c63388398825318649c0812904922112094c61927020a3405b8844823b4de401b411b877627c4ae14119ada6262208bc2c5058e1b12087c3f706fe14349a4410d8ef21902083c09d15b5040eaa681a5267d)) (q (ReplayFast.packedGroup 6 0x12ec047818f00965ba2047c08504221a1c0d6406f821e0d2c0478641120a1fec3c287370ffa1ea41148c6d0c4215140fe922f12ce0c2421c92cf02120c4439d86f702ae14441f7818f03c6440201bc10f045208fc1648a6f14d618841668641059229bc535890518da043c348863b045208fc31087fd0f7624143fd87850ffa1ea43b88c6d0c421514421883f0ae618e431e806f2536132c2688a350f8219ac27984f909ee0dc43ae82e3070a299c01b8a2713be11ac2dc86be80df24143fe87b10a8a20fc2b984bb00de1f0437f82d109e613e427b84c105c6299cb1987d718ee0b2c2378e2085a324143ff86b90a8a156c2ac846f194101be08489050ffe1ae43fd87850f02151431c8a8f09ea2b8c550855b06e211bc2368ca12aaa1bfc9b1806e859b1f7c50242c98c7e043c1148641066e199c16485450472103c50142c9821e08a419b823f0c8228dc9fb822b0fce28a495189a926860c84b6c8a50845319044eb89d5100e20144ec87790c42181448286710a8a030c3fe84690f5216242cc881d0c6613e427b822880d7298c03581ec8577199c0e184a4857318ec9d342af95de29820efc60503bd043e3208a1b0177285c50c80bb14260aec080866f021e283c15c87e103c9043e157849b0d26043c50482c9088619f41dc42c9943211a431086051036205c2a285890ada166440e87a909f213dc32b822984525b5a15dc0bb1426188415793790cf616fc50493d908d2110c2a2867101cf25c42cc40bb9432199405d8a0f01ce040435188ab0885039e05d8a0f0d26286415780e70b6607940a3879913122cfc4f942b9855e283c50b80bb0456284a05dca190a86199405d8258855f282c15784431432199c4558a16855f02ec5058a192e3605bc50742ad8172020a154d6d312850a7e14d938b14bd0a6eb3482f915de26241a88a6485332794046429184820d343148648851b4a1435b851884b70bac17486fb06e615720bcc1791d0108ae9bc9203006d008e34a83430045047e5378a370cce120450380ed0ac6298c170961f14d24dbc1cf85bf04561e1433c84bb0c8213d457184cd0a7e047c3448375012e258c55b802f126108ae537867b14d2281c170961e81cf16cc073404994da190414485110d260ff402480c90455012653682890d261444320834507fa032453480490c5616c42d382f5076e198414840c994de16cc064862f0d0a28a4073c8e524e21c32064c5b30c3e281c1a28a6f0cca26243d292c1040207843d687b30f5e096c17987470d761f2450d894305be202412087bf28de0aa423780c8809329b453786650a2629b4144862b0d260d14537860b0cca1d84af1857d03c2096c9dd8a1b2da6262402480e7264a28a2073c7ef0f521f9c3158a6f0c16158c149862301ce0124319840714510a26503834514de182c2b18a5127161fbc3f687b10f0a0a24b8381e104b60bcc90493bb1436196c17496d31312090431192c107d229a451486190bad0a2652885b10b6629a433d862b27b21a242d38a45070213cc1cf84c883cb2d2c5d68bab0ce60a345d2866517522e8c14c8ba103ca1de4b4d82d1069e0a240ad861b0a9107965d58bad0ce60a345d2866517522e8c14c8ba10536040435182d103ca241214dcbab175a19cc1468ba50cca2ea45d186210b660a6c45582d0853712ec9c58d410fde54545f042998a860962146cbad17560a344f3867b26de0b441cf83b705c613cc5d48ba30c421de44be86171742122432f829185d2092a146cbad02020a1454c8101175a0a642d885c90b8e2cfc0ad8ba305220b441468bad02022cfc0ad836906be15e42a7812b0bb90a6614c82d105222e8a14ccbad0ce62eac5868ba30a0a185cb8d967317410a465d68bab10221fe435b93f914110a361ab899285132eb41a796d302b50a16b348aef06a2056a0f2cbab0cca0792108c2f504220524b204279850a0214251894884ef1a0c2984275811a2b4455380e115d1076632a868303b109ce2bc897284df2f941708b9684db14e4a49853a84d3152c005424d82fa093212fcd7f10763472129ca7b036d071677a85250afd060e7b281751fe101860a2822700c102365468a9703a62a240c18a8b04a6023454a86a31522029c0e292be811b094c54181d31512060c5458693152e14fc1fe92050d46053c54880a70cde023453887f52df602d41ab82e909c21772129c1d31512060ca438a8a838b1cac129418395262a5c2a18a9503a62a240e28bcf0ada2a140a787b104be2a1c3339371030619bc2ed8a9084bf121c08e81d7054607b41cf972b1521074e54b8a950ce215140e98a8b2e36242c54386651526130c0e2811d1509074e25d89c5152a15340e98a89152e00a42078a9284a74fdc5918a9283a70ccc1298094830729c43118a9524a222ac12c87e7151219bc8f08a9110fa1ab438381d3150503765ba854116fd01ae2a28238807f00fc03585530305030e06e89c8814b030c6e5402b97fe058442540238056008c0524255a516172c0f995b0849f195417a424d8aa605ec73842499db2154c75142458cfa086a110c149103105fe0bf8220841f120433480ec832b083c0ca40df8cf6037a11dd7a10c1e300c087c535021d08e61a595d523f61eda118c68d23c24e74363422f8aaa1b3a0d8c0270042044c0d8422b8cf629a2111c2770a3d) (ReplayFast.packedGroup 6 0x22241a783491239043619f8bd481b71814304834515d1034607f82dd10fe1772032c0650123565401b4065839e01cc1b0806501b65654014836905ca03440c681890fd2258c4e9810d023e05b40488146823f0da407d85e902b603bc0a58339026d0346014811f0272034402d41398052047c0cb83670e45034601480db06d2047c0688197039e0d84039806505ca565427981bb0a7202bc25484af197e274cac0842d1ace00b41cf84412cc6037c300813902ae16947438155052e040493e83f082af0da404889bb11260b0c1b385c482ab169474383490926050a09cc15b0406156c743879f0b3603ba08fc1cf06c201cc032836905ca565427981bb037214fc2a6811f0a7202bc4e9813902b6156c3ce91e102964b2c1b397b110e9052e5798afb15fe2bf40a88bce82730da409c80a7028f0d9c10b413986d206540458175026f0d9c43a411f810a1c8425181e915e5036e06d81cf06c20da4039806505ca545c08f805b04f1047e0e7951706c20da4039806505ca062413c40db839e0d841b4807300ca0b94aca81bb0a7a12a429d80af280a32fc4e9814f031250ec12580df1c460d9c06d8217014e5ec4045834f02fd036e0ad80db067227bc4a486d282372bfc2a28af081b7056c58c80ef26fe29fa032c14b00ca046c06d822d12650466012835901ea14e4ac2410da3b606349a0402b8d5a5c649358616804700ac33e802281cf054493d924700ad00de01b8442819f332c11182fa8193009424c406f98da275ca3980a90185012e3e287a923c25db450289fb0a8615b2024c037088605bc0878a0705c201244a1804b068a0a24037404b809629ba024c10f140e0b8401b844314de18140248a690aca187c33b80e70f5203244ec97bd047e0a9cb6d93f7019e1f9c3f289a914a2063c0ac87a707d214544338a290b9e298c26a8a368193190433e966914c60a242888693091e100c06440e78fde29bc9c58b2314c659a4bd8404b854e2762024c0370bb6110a01bc04b006e01241a2806fa5be298a025c037009628140738a612cd22bbc17c806f1311039e0258a05021e29acbb687fd0f6200dc0738a672b7a0462073c0370232012c0878a0514d65db43fd86410a8a18ac33d85930c06158c01b83450f0a1ff43d4834b05c2210c41f867104ae0a4c120941f2dba037c409833d0e720b0416282c70ea21d5c05b8a2713be0fac2d885bb0d121b0c1d284f30242133a05bccb7016e20da066c563041d01be1a88a668097012c01b806f1406033408689f6819b280c90181eb0cca22ac320406f806e0d14025867113ea183c5018621055249a43fe87f90f521adc9ae89f7071a1c340f5404b806e043c1a5806f019a17d4073804b144a0a6c5268a5f0cca0eba025c10f006e0d141a586710c4249a43fe87fb0ff21ea435b838d00964e2c524404b890a5cf40258a2281cf2554b4d86210cce13fcb9e8616819b01bc0878037068a0d2c33880cd12aa188493486050ffa1ea4093834b011e5a6a066c037021e01bc1a58671240603340ef8a4d14be190433293c2819b043c01b867106960d1493487f90d6e047c3a380e7019a1ff2094c6192702192c01640cd8f62480c4c0938b019a124441b40cd9312037c066813914b9047e30c834505a64f4c8f19381017202dc0f980af053a524a073c037021e053c3df811880df043c01b8345069619c4037861901ce188493486050ffa1fe43d48747024e047c8ed8535029e1efc4c482d327a6478c09480b903e602ba08fc11f0c81049e0fc8b2129361ce208fc5450ce2023c12c40e78c82043c1a586710a8a1aac3fc86b7053e00da037c10f069619c401b806f05f219ec32085450d561fe435b80e71e92297a073c34b0ce2151435587f90d6e1ff43d480a92716288a054c62113be11a42d880e680df01bc0548989021e5b64ac340a98d2600dc1a282d3015256c4143922d1366072a054c03705a60d148f48357024d01be087834b05c200dc03789892cd2023c054811f2d3628ca08fc2e10ce2120443340a9811e19c42ea8a30811f19943338a3080df043c01b8345252a561c2fa87f9029e1adc29e947327160b5c41e404b8ac6199407640378452190401b804b14d631b45028a6f021e08fc53586210fbe053c482834b2d7e0b843fd869100de299c9da83b108fe5014527406f920a1ff439487a900d626241ab83330ff61e1439b86210a8a19c4421883f0cf6082403781fd12ce0c2421c813706221d0404785b1081a1a241cf83d915c6160451a80a906d5023e0568841059633aa037c62d0cf62abc2d48a610b6221a2035c40b2c721f0c2d884ab14cd012e01b822900d6043c0258337269a1f9c4d487ed047e1904503811f05c219e418d87a70456071c4ca897e80d7043c11480370096184411f8337269a1f9c4d487ed0c82298c2b18a0702aa0b8433c80ed0636053c0e3847f280a25fa025c337269a1f9c8f086412e3a2414501403784521904087803700960cdc332806a809700dc0878229047e19045378a6b14c2188463689050cd21ff451a82cd029e28141a5804b00de293c0a396e880df1ea4394871f0c7608fc1f4835713120b0c152840b286a15dc132404b821e08a411f863f14de00dc5308669146a29ac63686910c76188432089050ffa1eec41f8843059a2814b5f8333029e18e431e806f140a))) (q (q (ReplayFast.packedGroup 6 0x8fcb678ae6812b0d5c06c83fd0a9a0252074c0d9019a00a424480e1004626e45df8be701d21f9c8f087b7252a20441a3815b06ea13bc9919441024903a6041931f27c203965ec822b1751038606680d90046020c01b805f067226e45f380d117b2182c33293fd2da60c3a068c28505f20402066c083019a0384041975b01a1033606695951791033606683131d4e315a066cc5700460b8406c8c250cf25a2406640e181c22f2206cc0d9000205bc31a84fe81c30ce452640d982de2f24011808318ae0bbc526402380462dec0008b690a964d040ee80831732280c5b08b570672183c1d0820515f5008e0118b7a819b000427f8083263e4f84625822b17f1008e5c292f716ae020c0008b69006e2dc401185352dd615341fe814f17321514bbc83470286025699180d50c5e0392011c0012e0a2da2000c0830046199c0008095090213d42a288830ce20aec0e19377039204ec25092130f0a0f24074925309960db408280cd2aaa05ec9ea87e723c21aac95f83032ea60e92066c1c90d1608c43ea87e705710256066816f019a0254041800101b2038419c80230106199c52694111405038601180830cce2f245ab84830ce6214206cc02301060d54bad87750cda5c6c068ca4d06762b3a066c0230106000433380cd012a020c97b8bbf0672290204ac0830002199c04a80d125ee2efcb8e8b7081a3025400080830046199c066cc250906162c4284095819a000404a8a0301063b7c01140958002020c01193d50fce478404a80d10ce64a54b8d8b3081a3020c01193d50fce4a8c5bd80e70a864f241218b56812b00049d480d1012a2dea068c023010619cc09a971b17910336000808327aa1f9c8f0854b03ba033409a92951372056c95f8088819b126c2a581dd0002020c9ea87e716ae0a4457d835701420d940fd40a1816a19f43f2836b0026217204ac02301060004333848303aa0222000c083012a5d6c5f38a6d00021fb4b424001814230f42408095068a5d6c5f3808314da0ce4000866701da2e62050c0952eb62f9c0418a6d06720d1433380b5173227b4b708b46812b020c3338ae7012a30f45cc80a117ce0cdc11f839b0fce26a43d3814f240a5b2462b40a1812a30f41aa80a0812b2b9c0118083097602545f392f702a6224c62b8a6d029e0cec5eb409595ce29b4041866700460e6c3f6878127e21f9c4d487ef0e3e08fc19b84810c22126c3458b9905c203349da87a718ea51c40b996a5072902262ed94708047020c3338641011200a4634802317a20ce47614089812a2ce40418ad70c22199c014867d18d2176c5c28c6106c602243ba8bd0812b020c3208ad727ce1f9c8f0963b18d102269488082808f48040f883930c2a221c0238e2705d612343728114810731fc04a8a6b010602245f280a18cfa1dd2044cc67011231540708b96812b29ac633808918aa2e5c1aa8be501c231fa044c16f01072e5c63f80831876022462a8c67012a2d141a7871b0f2e1dbc0a94095a752020a044d2f7010730ec5f28c7f0696020c6008c670a8a30fc62a854d2dd20ff40a7831f168a03543178467031623e41d14083805230ec5f2826f18fe10140418c1b011213bc62a408997ca0d2c137852114d5020e33c854506961aac3ff86b90ff61e1439b87fd0f6226c44da84f5019a4a6c57193910ab231cc090839f01d20f0c9b78c7908e64d2c0ff83068103004c1b540538be60a3c34483db04a9014601c836a804b209c0f38fdb0aa63e2a009c4ef0cc250141b2803906d2004c292805105a60202009c66107ee14ac1b2835f00720ba43e6816305d603641b48ccb05f620c4109886d0862020c02982d3004a0424ad7841d06323bcc2df95a701a2028401480890db6154c0094089812a093417e88bc810701ec03b80ff030e05da029c66106ca00e41af836905f620c44368ccb07ee14ac17487cd05d6195432d82dd0c321f8c135805303360224457808326520eb41d440898caa196c40c8365042223aca58405386ca00e417d83f719960b743f5835f0fc60acc0f080d906d2094c223805301de0decac781ed011606040bd887480a30d9401c83690a9614941348b930112360a012c039004a01441b482d329464c8c13e82ce82130b4c16a838b12b1014e30c811900a6598a028c35f23e65d6c173871d05b900e6028812b026e00dc24381090072141458684b1071e0e4c323928a821304dc01b805106d21904282816f161a14ecb4f8108826f014431a805106be0cac09b848b04ed04de06c812b06d2063c005412b80a20d7c1b482d905b602bc09594a1065603649c7848b0caa04dc005853b071212d209bc025112904ae02882d905b602bc01b84870cfa2c342a781d704c613aa06cc35f057901461af80510a7205bc15e803680a301449cc803680a31904665805106d20364084c54f1dcd03662c7867d01fe1b9c041889907ae153c27340518a120bec11988290a9e0d7c1b4844d00a101fe03f8109020a3de2058c853196d00c602280431a6205f473d401388820f5c21b843f087a3c7c009835f217606dc01483b502560cac1394013a18a03fc23e840509e601046b08ef7002650dc20e82490bfe00c406c95430dae1b5436680b104ae42b40a295090d86431c10e95ab0556425a009c3bf09e6154c1e58ef7002642f208fc889023e22fc1a688e0823f) (ReplayFast.packedGroup 6 0xdac034846d00de006c14a822706820c443a0808f0d02220402f81290ade06840ce8cfb022e00cc012408f8c620b04231888b032243c2028c051000101ae008819b04bd014601c8463005201240348365007e03ac1ae8067068a0ccc0ee853508da1654113895d01de047c161868b1646056c3f3804b09f62bfc4598b2d09ea1204333867905c2363c6b986c68097103cb5f8af08093118c99180290a6a000423686830d0e258c00880390d26118c024835d06be08844988723197606840f785551b1202a468640498a6a258c5c9802900720004237846d0d061a1c0ee80110d26118c1108931197606ccbaa80970fba004c1b5821f068a06146b3845d023e1b143a08311045e1a8201cc54d039e073405a806506ce00de97b82f51dda1c8c33082eb05d259043218163116a20aa015c42910e1004600080910cfa00e4024867d007202d40b78641006e00441a3891312fe150c5e7814f2bdd0046310867d0072043c05a816f0c8200dc008802b019a273c2a197191122030a015c16f0c8219f401c810f0096188401b860506ba0d5c1af801b018a00ac04a838d0b62277c02887730ff21adc9c58a2310e61ce405b4051931227ec59f8707149500ae3208037005627ec23284fe8057188401b86050a865c6401589f7024e023c4d3403986aa1dd201bca6f0c8201ac01b810f02de02d45278a050a864a743fe803906ae03344eb96bf06660142066c34502560daa01cc7b100d6043c01b8a0505c202d44c4830b066600e41b5801b018a03343838a66819b2cfcade85b1055d01ae53793a913125d6c06687fd0e521ea403540cda52a2812035c9d7131204cc0358a0481771a0c32e40a9843e323c019817b186a48ec36740a7807e1494a03405d8f8e1f143a386b723c249a431c86450ce25dac18e8bc0809f08d42e5401b80360d5402e834718d62e2456d804f17a901761aa8357068e188422f802900ba021c0468a9f133629e2043c6050c4200440ad8b51058619cc2328e65072e16c404a405d88be2b645e996a7170d006e1aa835706be0d1c1b0835d00360124bd8805d1146031c30280cc80bb44d484f801f0c0a01740468aa913ca2a0202ec6050d3a1f9c4d487ef0f521c7c0df805d02b6247448c86230b5e10e42368d8e80bb08fc9559392803f2ba45a48be917364c3c150874b014e31f200dc35506ae0d7c1a3801b003e01740438b5902b652543fe87292c720404053c67b07f5021e304801f0c4208fc0439135213e520c32481411c06235c46d8a050f8a1d040df8637087233aa043c0a7066a525401b898902de1ff4025872900d5017600f89d7011a2a9c53f9587029e017200fc6210c0a007c04694950ffa1fe43d486b72dce573c061920d0d3a4e2c0f28a9b023a021a00fc6210022043c19d84190ad6155484f401b8c420d541ab83470036023416180e502b5006e1aa8357068e52543fc87470d6e006c591801f01520b0cb54815a81530384553401b86aa0d5c1a3801b003e01bc553827514fe561c0a78171240a2b1c9c8858915763934558406f85860cd40ad401f93120b0c4eb401ba92a1fe435b87fd0f5219cc00f867d015202ec00d816f00de150c4e740a98cfa573c302833916024fe49278a9b0c7e121c2a782a32c3a040200fd4950ff21adcae786050ffa1ea4339803706722c049fc924f27162a7454d863f010e151400f81010cf64de405481e4803f1514a4a87fb0e6e1ff43d88673167e08043138631003e0c22068c33301a2188406c82c302b65afc072c01115f903660468673292a1fe43a380d9057e03869878a7e81b32a742078aa681a30ccc45180db018e033659187e71352033414c8a80819b0b0c11f831b15fd031e57482c3169102ae59a8b3309fe1de459440898d260912041c6930435017e34981b080af100407a402386c214ba00dc3371441000e06395ca8003000c01180010106006c1cb8c1d0a862da402b828d0ff24a5495f80891649015e0008057176a2da401185430666017c94a857b1649017e041802304861e8a02bc0010106015c19c8a3280af0004041813516d1006e00184870cfa14c402b801b012a16c4282802303ae191c1cf94710fae1ebc32087fb28f5006e282848700be006a04ac5051619017e041805f17a20bbc5c2405f8046020c2a192bf0ff2267493586b72716039202bc4870cfa14c4282802301062f9c0eb8647073e51c45cc867705c229b419c815100ae1fbc3f387b113522c3419085b10bb2165a00dc64728e1000e01480230a22224c0018a6d187a008c041801b012a233c19c833b17ce5d6c573401b8106008c3058665271602ac3f38be7254611c40a940038052008c2888893010600040018c071482006c3c980e70ee64afc5df834728e219ec0ed401b81060ce419d8bbf2eb62b12001c0230a22224c0418001291e04c4332833300be00dc5198a5f2eb6054c1aa937b0f7a006c0ed816102ba17ac0fb86810005017e0418023291e0ccc3328339067603345ec805f01a22d5a066c0232eb657f40a981d314fa053c3b4409580023074601822b18e9008e01192f70199008e06c80230002020c0708095180e2ed460e867905c20e5c2a2971d283e08e44838b252cd22ae204ac0e101b200dc074802305c2020c066813504761a744f287e7168e26a41ab809523b64d040a781a30642)) (q (ReplayFast.packedGroup 6 0x46a017c41326c2032c253402580160d9c19f8345004a1a2433d91e900160d141b3853f036e547c014802d005e00c65cd854516e500be005834506ce00a429f833f03c2053c19986050d3a1fbc3f3871f13521774011402d8302022c2a98178804725741a98022804b002c0f08029029e0ccc2d8802d12ba03bc304869d0fce26a4012402d8a7e1772012c95d0bca008e0ad804b047e1e9c57f401585960232009d1e1178e4a540ad400f82b6012c57f400b808e002c2a680b5039a073c03280368017011c031800f001614f46c1943b2bd601ec03b80c5092e09a42a5850e8017018c023802307ee003c349815f02c6004c01280c5005a002c05c95b3084a046417a8dc10caa59042ce80528017011c031815f02c6002c0b28025018a00b400a8013004600e429285270e5e105c9ca882b005e067417a814d05f6590411a803a805f110405e81b704220edca5840258036020417a401580260224023401380c6011c0b180230a4a149c349800b002a004c0128425009200bca8f801b036d00be05c96110b85009601c87d10e5d004e02380630046149c3498163002a059412787dd00721494007800b1a86258c65d80250e5e10c420b802f002634bc02b83b71262110434383911a6600c461c8cf5062201bc3a04025801e011c031802302c60bec5c98963007256cc56191eb1062095c1b581a1191e0142011c04707ee003c0318d830126497c0118b9323d6031424b81a505f620c41b5402384d2578441b400f80c6011c3498489001e14d46c184b701260e2400ac24f0029003e03180470016008c01e8525007e1cbca1d95eb2a7601dc06b80410a8e057c05985912a7a00a4012817b21d23c8c7fe90df21c2003a020c0630016008c01f872f2bd6095ca1d80d700f254ec01e80410a0a12bc028c0631a86002c02382531a420d5c3438cbb1262087c034911b1e7a44e4028867480d333ec69083110e821cc436290dd199a05ec44f8efd0b463e8a01fc00b00c6008c01e8041008e122434995b310c201a42828d432a2e03cc257807901ae34bc1b58cbb08621a0c34380bb044e33d41938357007e0c4400d893101be1d049ca8cfb00df1b142db85bb02020ce4637406980c6011c01e85252b66002c01180410a52151c03482f505f621dcb204069850e36140fc8f0080835cb43978b1d0a6e151a01ec047091200f40314023808e12240318023007b360cb3c943b01ee011c031869306d60764089873d0205008e23180470912018c34985250046229c3438547007a0dac17d86f90342116201ec3e1046e0bec1748587007a172c12e88ea8047011c031852500460d7c04a8211011d008e023806308c614941b581ef004650eca9d80d700d242ac68687770d9e00cc09e804106221d0436290dd095e48ca034c555127a00a2031cdcb008e018c29e80390149018e0058dcb059e011c24482610d7a476c17a865505f6018c77686890a8e161c43b83e1050609c447585ca80c70b3c285850d0d0e37fc217827a808f002c03180471b960b3c29c853b084a029421482f505d2131417d868704f6064c217404780c6565417a865b0caa01a429d804700360d7c037404785ea196caca80630caa01a429d853904fa1bec04c8111013e26fcb88836b00e6067c023850d1349011e66589bf05f65c444a78047038205dc1c7843480e7018c1b58ccb05ea196caca865500d214ec29c82fb0cc2267c0cc803d0d0e13143e5838f12b20244945406380c606340c482f5016a07340e780650caa1a2477680fd116a1162031c06300e614ec17a80b5039a073c03286550cc213143448eed0f960e3c25385ca80e7018c41082f500ca492a031c53906c2002c03180730fb601fc0c1400b80160bd417d8655012e02d403981cd039e019477686890c860d8425384c523d214e40428fc72046465c303409785ea195432d82eb2b2a002c03485390a76025c00d835f13a604a40378389059e131405c80ae812f025c00582f50cb6565432a82eb06d601a429d853901420b3cb7680ce814332ec24d89bf01a61c04218886d05fe0c34303873b1df230dc734409780160bd432d95950caa01a429d85390cc20ba417581990d0e5c0413684b50f960b3c211838f12b2172c069819d0123566c2eb400b85ea0bac17d86550016481405a854b012206741b580a1002654142c886f903310246005920502c60bd432a854b05d20bac3fb400b801607340e780650a9a00da005c02905f60bd4174800b012202a41b580971b96069424b40a9802624fa04bc2f50caa198420182e900360d7c1ab89d3041a153429995b3034215fc369868703de15546c4409185ea0ba46c18825059e1c04218808f00360d7c0d0835713a60834416886b060204144c1408f85ea0dac1298013199603c429e80af029a00da005c02905ea19543498221284a0844005808f104a0b3c2bf819d010223e2047c4110afe07140d5874906d600e410a960880df044c13e89bf016101a66e589bf1b05017e145909c80a3217c8c183c922f1012626e84db00ae00fa01cc54d007100fe3498527043100e601f80110072118c000867d0092006c3c886870a12141c4e982ad00450126024836b02ce0222024c0130fc900fe01c846300520124028805f007e004c17a405f81d60b042318039009200a4028857f03ba00441fb94790002) (q (ReplayFast.packedGroup 6 0x21dc1c98427006a4894027400d8036194c330865908ee0bdc37781af103201dc8fa91df0191002600580030ca6001c0148367068a006c002815306ca198432c804d0012226400682f7002614e429181b52a3e01ac20e968f0379004e00380030ca61964002800b068a006c01483670012198417b804d002606d4a8f809b04be10743b5401380060014003800b068a006c329802906ce002444c866106ca003417b8839027e196440c804d02a606a408e83f3296200d4917862b07fe10540158cc51afe24bc123849d04fe158469787a10aae0ac417e929e801b002401481b3035e005c291951f01aa14e41928451048e12741b78927095a35fc4948329121e34bc94f40098ca6196425482210a72148c0d9400780060014005848715ba016c1a280b5003606d426f81ae8007000c05a8003000a004c00583450036183400a800b000a000c00680070fca19f432e804d06ca0d1400d826d15ba025410384411c4e3314004839309c601642b0813f191a091c24e8d7f1a221d4c4879258802b002c0028003001a001c3f2867d0cba0d941a2801b04da2b7424d85fb0a6212ec00a895312e500564868e0500c236ba009c007000619f432e800b000a004c659835d068a547c3064013816a000e00380050016000c009847706ca0d7400e8345093a0bdc123827f044e006409f856106221d0c00a8d9f0d02229c0268693191a14e425a87cb071e105c2e59765198a35fca30811f0d8100562b08247112e1a2433d91e9030a1e8402282fd002a24ea00cc013000a000c014800b06ba09fc123800705ee0d9424e8345003a11dc05d86830d0e17bc2fd8693009a14e498b922f0f420adc14b82fd02b605b40a5401386ce002a001c00b06ce001c001800f85ee001400582810dde006c0d78149025e009c0108e6723d602fc08e89e08007001c007801301f2001400582f705021bbc8fa835d0006008422a81ae801f00a4002800b00260d9400795fb02463372009c007000a229c349826d0b69001e002800b068a006c1b38019000e547c0d78013001f50141364007800e002c1a2801b06ce195432d8005001e088434381b3035e1114215400f800a5014005800506ca0bc41a2801b06ce343c123813f06221d0c2b096411a5609fc00c82e70caa196c29c853b096a003c2c18417198a35fc3608071023d001e00c800b06ca0d9c17880050976003456e92052a0a04fc24d853b04da105c2b08d7f048e343c1e780068033002c1a2801b06ce001423b951f036a153c0058005068a006c1b2836708ee547c0d78013096659040da853f12be0ba417386550cb60ccc014881900fa01dc060938324221abc4ae89270946056c055814b02a2007a009c6550cb6059c110400f8cba096c25a40078f1a1402002c00b06ba002c1b2833f06ce001433e800d000e153c04180d50bba5c440964007801600140068367067e0d141b2814f0666001c4b982510c0a003c043810d167a39bc5c4801901460152007c08d020e2a7a003c9a10b620cfc1a28333001e0234003808d013a004c0b48aa6801f19f40078023004a056c57e80e701062bca012c60908161f1c3e286b705221a745ac402395fe2e6c31182c31c95003e304801f02b6102c3e387c50d6e004c34e8be8800b002c1b3833f068a0d940a78333005200142798d431976003c0118025005a007c0ad823d058600bc339834f1c2e4752017c2c30c4618245f4891d0d3a287c3f78e4b08de11b438f826706a6028c03a822529d2017a016c60900661a7401b8a1f0fde1fc457f8b5b128a1c7c35c82c3105e099c2ad8b7f014600e46f34025801600a40078023000a0d9c1b28d43067e0d14199853f036e547c0128031023600dc161852d01ba01546bb803903e90096005834506ce00146a1853f036e547c014800f00460cfc1b2814f0666007c0ad83170c4608f416180550c2635dc077834f135a00e4296401f8c120274b9992c70fe61a7407780c7003d008e1a280250119003e002800b06ce350c2ee800500160d94341833f034652ac0e881130a9a01c40b540058052002c1b3833f068a0d941998023000a042c0cf819b2a7a01f403b958b0f2a0d6c04f800f056a069c90c96fa801f24c44ae80ef01f600b40074005804600a40058367067e0d141b2814f06660014017808d006600dc57f8b5b058614b44178463014e2dfa01bc40f15e22d8c5a6403395fa2d6490b8b9a805f0cfc1a2814f06660094304802d01de03447d49137214240548a6801f006606fc021893b00ba02b2016c609029e1a743f392a31352004cb99815b11462f0c29694c908c6029c5e54025867e0d14199895d01b2001e5748a811552036c4f2400580160d941a283670046001c4d2833f05ca104c171820b0b3e48bc01782f7036e52ac2a68004800f04fc34496410cf60bdc8f482b5043e068ca8f88230d42001c071806d0622061439d893b0dd63fa4a7a903c804700a40058367067e0d141b2853f0046019cafb805501a200b42ee40238052002c19f8345029e0ccc012802d12ba03bc304869d0fde1f9c38f87a91352008c0f082f72c8216c4205811b2e66056a016c00b06ca066ca9e807d021614fc15a81a7082648641058832804b14fc014800b06ce0d1419989a5036e547c01282f705d259042d8802f005a023401886090d3a1fbc3d4840b0bba) (ReplayFast.packedGroup 1 0x44000800b000a000c330800706ce0024006800f08ed0036002800700160d1400183670012198432c8899001a11dc17b84b907c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32468 : (runProg 6 (evenMask 217) (s32468,get4 s32468 0) p32468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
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
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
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
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h74 h78 h79 h90 h91 h96 h103 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s32468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7198 u46 46),(R u1 Z4 1)⟩,⟨Z935,(R (R Z4808 u78 78) u91 91),Z935,Z935⟩,⟨(R u117 Z1914 117),(R (R Z5703 u120 120) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z6580,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),(R Z4185 u127 127),(R Z7379 u46 46),(R u68 Z173 68)⟩,⟨Z1119,(R Z5072 u127 127),Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z5903,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6759,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z384,Z4398,(R Z7535 u46 46),Z384⟩,⟨Z1349,Z5223,Z1349,Z1349⟩,⟨(R Z2266 u60 60),(R Z6158 u74 74),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3471,Z6902,Z3471,Z3471⟩⟩,⟨⟨(R Z675 u46 46),(R Z4652 u112 112),(R Z7720 u92 92),(R Z675 u46 46)⟩,⟨Z1734,(R (R Z5488 u91 91) u112 112),Z1734,Z1734⟩,⟨Z2585,Z6342,Z2585,Z2585⟩,⟨Z3710,(R Z7069 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u78 78),Z7251,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4842 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,Z5790,Z1966,Z1966⟩,⟨(R u53 Z2808 53),Z6622,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,Z4224,Z7425,Z225⟩,⟨Z1151,Z5109,Z1151,Z1151⟩,⟨(R Z2157 u46 46),Z5990,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6782 u92 92),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z503,Z4478,Z7588,Z503⟩,⟨Z1472,(R Z5270 u112 112),Z1472,Z1472⟩,⟨Z2321,Z6212,Z2321,Z2321⟩,⟨Z3533,Z6937,Z3533,Z3533⟩⟩,⟨⟨(R u79 Z745 79),(R Z4686 u126 126),(R Z7759 u46 46),(R u79 Z745 79)⟩,⟨Z1773,Z5524,Z1773,Z1773⟩,⟨Z2647,Z6422,Z2647,Z2647⟩,⟨Z3761,(R Z7098 u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4042 u78 78) u126 126),Z7295,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4872 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2010 103),(R Z5817 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2920 57),Z6678,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4316 u91 91),Z7448,(R Z280 u78 78)⟩,⟨Z1182,(R Z5158 u112 112),Z1182,Z1182⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨Z3352,Z6820,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z563 4),Z4569,Z7645,(R u4 Z563 4)⟩,⟨(R u96 Z1528 96),(R Z5303 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2402,Z6262,Z2402,Z2402⟩,⟨Z3585,Z6992,Z3585,Z3585⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4732 u126 126) u127 127),(R Z7812 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),(R Z5557 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2696,Z6482,Z2696,Z2696⟩,⟨Z3809,(R Z7128 u74 74),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4154,Z7333,(R u4 Z156 4)⟩,⟨Z1090,(R (R Z4892 u78 78) u126 126),Z1090,Z1090⟩,⟨(R u103 Z2029 103),(R (R Z5843 u112 112) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2944 121),(R Z6734 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4367 u91 91) u127 127),Z7469,(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R Z5182 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z6121 u74 74),Z2230,Z2230⟩,⟨Z3413,Z6850,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z639 79),(R Z4616 u126 126),Z7679,(R u79 Z639 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5450 u91 91) u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2507,Z6312,Z2507,Z2507⟩,⟨Z3641,(R Z7044 u74 74),Z3641,Z3641⟩⟩,⟨⟨Z864,(R Z4774 u78 78),Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z5579 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z6538,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3861,(R (R Z7163 u46 46) u74 74),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3980 u78 78),Z7217,(R u1 Z11 1)⟩,⟨Z950,(R Z4814 u78 78),Z950,Z950⟩,⟨Z1937,(R Z5764 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2757 53),(R Z6588 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4195 u91 91),(R Z7393 u46 46),(R u1 Z180 1)⟩,⟨Z1124,(R Z5093 u91 91),Z1124,Z1124⟩,⟨(R u121 Z2115 121),(R Z5957 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),Z6766,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4403,(R Z7562 u46 46),(R u1 Z398 1)⟩,⟨Z1367,(R Z5228 u112 112),Z1367,Z1367⟩,⟨(R u124 Z2278 124),Z6172,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3489,Z6911,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4659 u112 112) u120 120),(R (R Z7727 u46 46) u92 92),(R u79 Z733 79)⟩,⟨Z1743,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1743,Z1743⟩,⟨Z2605,Z6366,Z2605,Z2605⟩,⟨Z3726,(R Z7073 u74 74),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u78 78),Z7262,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z4848 u78 78) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,(R Z5795 u127 127),Z1970,Z1970⟩,⟨(R u53 Z2821 53),Z6642,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z243,(R Z4238 u120 120),Z7431,Z243⟩,⟨Z1155,(R Z5114 u127 127),Z1155,Z1155⟩,⟨Z2163,Z6002,Z2163,Z2163⟩,⟨(R Z3233 u64 64),Z6788,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4493,Z7602,(R Z518 u15 15)⟩,⟨Z1495,Z5277,Z1495,Z1495⟩,⟨Z2330,Z6224,Z2330,Z2330⟩,⟨Z3540,Z6961,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z749 79),(R Z4694 u120 120),Z7766,(R u79 Z749 79)⟩,⟨(R Z1790 u39 39),(R Z5528 u120 120),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2661,Z6442,Z2661,Z2661⟩,⟨Z3778,(R Z7109 u74 74),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4046 u78 78) u127 127),Z7301,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4877 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2014 103),Z5823,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2927 57),(R Z6694 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4338 u91 91),Z7453,(R (R Z306 u15 15) u39 39)⟩,⟨Z1195,(R Z5164 u127 127),Z1195,Z1195⟩,⟨Z2210,Z6070,Z2210,Z2210⟩,⟨Z3359,Z6826,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z581 68),(R Z4581 u126 126),Z7650,(R u68 Z581 68)⟩,⟨Z1564,(R (R Z5312 u126 126) u127 127),Z1564,Z1564⟩,⟨(R u103 Z2438 103),(R Z6280 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3593,Z7003,Z3593,Z3593⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4756 u78 78),(R Z7837 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1831 4),(R Z5562 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),(R Z6496 u92 92),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3828,(R Z7134 u74 74),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4166,(R Z7339 u46 46),(R u68 Z161 68)⟩,⟨Z1101,(R (R Z4897 u78 78) u127 127),Z1101,Z1101⟩,⟨Z2044,(R (R (R Z5849 u112 112) u120 120) u127 127),Z2044,Z2044⟩,⟨(R u57 Z2954 57),(R Z6738 u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4376,Z7476,(R u4 Z352 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5192 u126 126) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2237,(R Z6129 u74 74),Z2237,Z2237⟩,⟨Z3420,(R Z6865 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z645,(R Z4624 u112 112),(R (R Z7693 u46 46) u92 92),Z645⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5469 u91 91) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6320,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3647,(R Z7054 u74 74),Z3647,Z3647⟩⟩,⟨⟨(R Z888 u26 26),(R Z4778 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,(R (R Z5586 u126 126) u127 127),Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6549,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3874,(R Z7170 u74 74),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3984 u78 78),Z7224,(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R (R Z4819 u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1950 u46 46),(R (R Z5770 u112 112) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),Z6596,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4199,(R Z7407 u46 46),(R u65 Z202 65)⟩,⟨Z1128,(R Z5097 u91 91),Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z5966,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6770,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4408 u120 120),Z7572,(R u65 Z430 65)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5233 u126 126),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2295,Z6184,Z2295,Z2295⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4668 u112 112) u126 126),(R Z7737 u46 46),(R u79 Z737 79)⟩,⟨Z1750,(R (R Z5498 u91 91) u127 127),Z1750,Z1750⟩,⟨(R Z2611 u122 122),Z6390,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3733,(R Z7079 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4026 u78 78),(R Z7274 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4862 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,(R (R Z5800 u112 112) u126 126),Z1974,Z1974⟩,⟨Z2878,(R Z6658 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z251,(R Z4248 u126 126),(R Z7438 u92 92),Z251⟩,⟨Z1167,(R Z5136 u126 126),Z1167,Z1167⟩,⟨(R Z2183 u122 122),(R Z6014 u46 46),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨Z546,(R Z4505 u126 126),Z7620,Z546⟩,⟨Z1499,(R Z5288 u120 120),Z1499,Z1499⟩,⟨Z2346,Z6238,Z2346,Z2346⟩,⟨Z3548,(R Z6967 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4713 u120 120) u126 126),(R Z7783 u46 46),(R u79 Z753 79)⟩,⟨(R u103 Z1797 103),(R Z5544 u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,Z6462,Z2666,Z2666⟩,⟨Z3789,(R Z7115 u74 74),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4130 u91 91),Z7305,(R u4 Z143 4)⟩,⟨(R u117 Z1067 117),(R (R Z4882 u78 78) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2021 103),(R Z5830 u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2936 121),Z6716,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R (R Z4354 u91 91) u120 120),(R Z7457 u46 46),(R u103 (R u79 Z322 79) 103)⟩,⟨(R Z1208 u32 32),(R Z5170 u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2215,(R Z6088 u46 46),Z2215,Z2215⟩,⟨Z3376,(R (R Z6835 u46 46) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z609,(R Z4588 u127 127),Z7657,Z609⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5424 u91 91) u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2459,Z6294,Z2459,Z2459⟩,⟨Z3601,(R Z7023 u46 46),Z3601,Z3601⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4761 u78 78) u112 112),Z7846,(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R (R Z5568 u112 112) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),(R (R Z6518 u46 46) u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3833,(R Z7142 u74 74),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4170,(R (R Z7349 u46 46) u92 92),(R u68 Z165 68)⟩,⟨Z1108,(R Z5058 u91 91),Z1108,Z1108⟩,⟨(R Z2052 u39 39),(R Z5856 u127 127),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z3011 57),(R Z6743 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4388,Z7481,(R u68 Z366 68)⟩,⟨(R u90 Z1319 90),(R Z5213 u91 91),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2241,(R Z6138 u74 74),Z2241,Z2241⟩,⟨Z3427,(R Z6878 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z655,Z4632,(R (R Z7701 u46 46) u92 92),Z655⟩,⟨(R u1 Z1672 1),(R (R Z5477 u91 91) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6328,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,(R Z7058 u74 74),Z3675,Z3675⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4783 u78 78) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u53 Z1891 53),(R Z5670 u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2744 117),(R Z6556 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3878,(R Z7184 u46 46),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u78 78),(R Z7238 u92 92),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R Z4824 u78 78) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,(R Z5779 u120 120),Z1962,Z1962⟩,⟨(R u117 Z2789 117),Z6610,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4216,Z7414,(R u65 Z212 65)⟩,⟨Z1135,Z5103,Z1135,Z1135⟩,⟨Z2131,Z5978,Z2131,Z2131⟩,⟨(R Z3180 u64 64),Z6776,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z462,(R Z4417 u127 127),(R Z7578 u92 92),Z462⟩,⟨Z1461,(R Z5256 u126 126),Z1461,Z1461⟩,⟨(R Z2316 u46 46),Z6196,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3505,Z6933,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z741 79),Z4673,Z7751,(R u79 Z741 79)⟩,⟨Z1762,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1762,Z1762⟩,⟨Z2635,Z6409,Z2635,Z2635⟩,⟨Z3741,(R (R Z7091 u46 46) u74 74),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4034 u78 78) u120 120),(R Z7283 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1018 u92 92),(R Z4868 u78 78),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z2005 103),(R Z5807 u120 120),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2914 57),Z6666,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z270,(R Z4252 u127 127),(R Z7442 u92 92),Z270⟩,⟨Z1178,(R Z5153 u120 120),Z1178,Z1178⟩,⟨(R (R Z2188 u74 74) u122 122),Z6034,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3337,Z6809,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),Z4558,(R Z7637 u92 92),(R u4 Z555 4)⟩,⟨Z1510,(R (R Z5294 u112 112) u120 120),Z1510,Z1510⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6254,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3579,(R Z6978 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4718 u120 120) u127 127),(R Z7791 u46 46),(R u79 Z757 79)⟩,⟨Z1805,Z5551,Z1805,Z1805⟩,⟨Z2673,Z6474,Z2673,Z2673⟩,⟨Z3799,(R (R Z7123 u74 74) u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4141,Z7323,(R u4 Z147 4)⟩,⟨Z1077,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1077,Z1077⟩,⟨(R u103 Z2025 103),(R (R Z5837 u126 126) u127 127),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2940 121),Z6725,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4362 u91 91) u126 126),Z7463,(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R (R Z5176 u112 112) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2222,(R Z6110 u74 74),Z2222,Z2222⟩,⟨Z3386,Z6843,Z3386,Z3386⟩⟩,⟨⟨(R Z622 u15 15),(R Z4606 u120 120),(R Z7674 u46 46),(R Z622 u15 15)⟩,⟨(R u79 Z1593 79),(R (R Z5429 u91 91) u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6306 u92 92),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3632,(R Z7038 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4767 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z5573 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),Z6533,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3841,(R (R Z7154 u46 46) u74 74),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4175 u120 120),(R Z7358 u46 46),(R u68 Z169 68)⟩,⟨Z1115,(R Z5066 u112 112),Z1115,Z1115⟩,⟨(R u103 Z2057 103),(R (R Z5864 u120 120) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z3015 57),Z6750,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4393 u112 112),Z7503,(R u68 Z373 68)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z5217 u91 91),(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩,⟨Z2249,(R Z6146 u74 74),Z2249,Z2249⟩,⟨Z3446,(R Z6891 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z663,(R Z4642 u126 126),(R Z7710 u92 92),Z663⟩,⟨Z1706,(R Z5482 u91 91),Z1706,Z1706⟩,⟨Z2576,(R Z6334 u46 46),Z2576,Z2576⟩,⟨Z3691,(R (R Z7064 u46 46) u74 74),Z3691,Z3691⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4804 u78 78) u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1907 117),(R Z5683 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z6562,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3882,Z7193,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3959 u120 120),Z7199,(R u1 Z8 1)⟩,⟨Z938,(R (R (R Z4809 u78 78) u91 91) u120 120),Z938,Z938⟩,⟨(R u117 Z1917 117),(R (R Z5704 u120 120) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z6582,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4186 u127 127),(R Z7384 u46 46),(R u68 Z174 68)⟩,⟨Z1121,(R Z5088 u91 91),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5914,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6760 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z387,Z4400,(R Z7553 u46 46),Z387⟩,⟨Z1353,Z5225,Z1353,Z1353⟩,⟨(R Z2267 u60 60),(R Z6160 u74 74),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3472,Z6904,Z3472,Z3472⟩⟩,⟨⟨(R Z676 u46 46),(R Z4653 u112 112),(R Z7721 u92 92),(R Z676 u46 46)⟩,⟨Z1735,(R (R Z5489 u91 91) u112 112),Z1735,Z1735⟩,⟨Z2598,Z6344,Z2598,Z2598⟩,⟨Z3716,(R Z7070 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4012 u78 78),(R Z7253 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4843 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1967,Z5791,Z1967,Z1967⟩,⟨(R u53 Z2810 53),Z6632,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,(R Z4226 u112 112),Z7428,Z228⟩,⟨Z1152,Z5110,Z1152,Z1152⟩,⟨(R Z2158 u46 46),Z5994,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3230,Z6783,Z3230,Z3230⟩⟩,⟨⟨(R Z514 u15 15),Z4482,Z7591,(R Z514 u15 15)⟩,⟨Z1473,Z5271,Z1473,Z1473⟩,⟨Z2322,(R Z6218 u46 46),Z2322,Z2322⟩,⟨Z3534,Z6940,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z746 79),(R Z4690 u127 127),Z7760,(R u79 Z746 79)⟩,⟨(R Z1787 u39 39),(R Z5525 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,Z6428,Z2649,Z2649⟩,⟨Z3762,(R Z7101 u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4043 u78 78) u126 126),(R Z7296 u92 92),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4874 u78 78) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2011 103),(R (R Z5819 u112 112) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2921 57),Z6680,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,(R Z4322 u91 91),(R Z7449 u46 46),Z281⟩,⟨Z1186,Z5159,Z1186,Z1186⟩,⟨Z2200,Z6054,Z2200,Z2200⟩,⟨Z3353,Z6823,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z564 4),Z4570,Z7646,(R u4 Z564 4)⟩,⟨(R u90 Z1531 90),(R Z5306 u127 127),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2404,Z6266,Z2404,Z2404⟩,⟨Z3586,Z6995,Z3586,Z3586⟩⟩,⟨⟨(R Z780 u15 15),(R Z4751 u78 78),(R Z7819 u46 46),(R Z780 u15 15)⟩,⟨(R u4 Z1825 4),(R Z5558 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2700 124),Z6484,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3823,(R Z7131 u74 74),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4158,Z7334,(R u4 Z157 4)⟩,⟨Z1098,(R (R Z4893 u78 78) u127 127),Z1098,Z1098⟩,⟨Z2030,(R (R Z5845 u112 112) u126 126),Z2030,Z2030⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6735 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4368 u91 91) u127 127),(R Z7470 u46 46),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R Z5183 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2233,(R Z6122 u74 74),Z2233,Z2233⟩,⟨Z3415,(R Z6852 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z640 79),(R Z4618 u127 127),(R Z7682 u46 46),(R u79 Z640 79)⟩,⟨(R u96 Z1646 96),(R (R Z5453 u91 91) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6314,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3642,(R Z7048 u74 74),Z3642,Z3642⟩⟩,⟨⟨Z871,(R Z4775 u78 78),Z871,Z871⟩,⟨(R u68 Z1862 68),(R Z5580 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z6541,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3866,(R Z7164 u74 74),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3981 u78 78),Z7220,(R u1 Z12 1)⟩,⟨Z956,(R Z4816 u78 78),Z956,Z956⟩,⟨(R Z1946 u46 46),(R Z5766 u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),Z6590,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4196 u91 91),Z7399,(R u1 Z186 1)⟩,⟨Z1125,(R Z5094 u91 91),Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R Z5958 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6767,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4404,(R Z7567 u92 92),(R u65 Z424 65)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5229,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u124 Z2282 124),Z6174,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3491,(R Z6913 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4660 u112 112) u120 120),(R (R Z7728 u46 46) u92 92),(R u79 Z734 79)⟩,⟨Z1744,(R Z5494 u91 91),Z1744,Z1744⟩,⟨(R Z2607 u122 122),Z6370,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3727,(R Z7076 u74 74),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4020 u78 78),Z7269,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4859 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,(R Z5796 u112 112),Z1971,Z1971⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6646,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z248,(R Z4239 u120 120),Z7432,Z248⟩,⟨Z1156,Z5128,Z1156,Z1156⟩,⟨Z2164,Z6004,Z2164,Z2164⟩,⟨(R Z3234 u64 64),(R Z6789 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4494,Z7606,(R u79 Z526 79)⟩,⟨Z1496,(R Z5278 u112 112),Z1496,Z1496⟩,⟨Z2342,Z6226,Z2342,Z2342⟩,⟨Z3543,Z6964,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z750 79),(R Z4696 u120 120),(R Z7772 u46 46),(R u79 Z750 79)⟩,⟨(R Z1791 u39 39),(R Z5530 u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2662,(R Z6450 u92 92),Z2662,Z2662⟩,⟨Z3780,(R Z7110 u74 74),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4048 u78 78) u127 127),Z7302,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4878 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2016 103),(R Z5824 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2928 57),(R Z6696 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4342 u91 91) u112 112),Z7454,(R u79 Z315 79)⟩,⟨Z1198,(R Z5165 u112 112),Z1198,Z1198⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨Z3372,(R Z6829 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z590 68),(R Z4582 u126 126),Z7654,(R u68 Z590 68)⟩,⟨Z1566,(R Z5419 u91 91),Z1566,Z1566⟩,⟨(R u79 Z2440 79),Z6282,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3594,(R Z7005 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R Z784 u32 32),(R Z4758 u78 78),(R Z7838 u46 46),(R Z784 u32 32)⟩,⟨(R u4 Z1833 4),(R Z5565 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u120 120),(R Z6500 u92 92),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3829,(R Z7135 u74 74),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4167,Z7340,(R u68 Z162 68)⟩,⟨Z1103,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1103,Z1103⟩,⟨Z2046,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2046,Z2046⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z6739 u74 74),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u4 Z353 4),Z4382,Z7477,(R u4 Z353 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5208 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2238,(R Z6130 u74 74),Z2238,Z2238⟩,⟨Z3422,(R Z6870 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z650 u78 78),Z4626,(R Z7694 u92 92),(R Z650 u78 78)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z5474 u91 91) u112 112),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3649,(R Z7055 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R u90 Z892 90),(R Z4779 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u53 Z1877 53),Z5666,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2741 117),Z6552,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3875,Z7175,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3990 u78 78) u91 91),Z7228,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R Z4820 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1954,(R (R Z5772 u112 112) u126 126),Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z6602,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4200,Z7411,(R u65 Z206 65)⟩,⟨Z1129,(R (R Z5098 u91 91) u120 120),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6773,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4413 u126 126),(R Z7574 u46 46),(R u65 Z431 65)⟩,⟨Z1447,(R Z5234 u127 127),Z1447,Z1447⟩,⟨Z2308,Z6186,Z2308,Z2308⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4670 u112 112) u127 127),Z7738,(R u79 Z738 79)⟩,⟨Z1755,(R (R Z5499 u91 91) u120 120),Z1755,Z1755⟩,⟨Z2613,Z6394,Z2613,Z2613⟩,⟨Z3735,(R Z7080 u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4028 u78 78),Z7275,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4864 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,(R (R Z5801 u112 112) u127 127),Z1975,Z1975⟩,⟨(R Z2880 u64 64),(R Z6660 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z257,(R Z4249 u127 127),(R Z7439 u92 92),Z257⟩,⟨Z1172,Z5149,Z1172,Z1172⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6016 u46 46),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3319,Z6799,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z548 4),(R Z4510 u127 127),(R Z7627 u46 46),(R u4 Z548 4)⟩,⟨Z1500,(R Z5290 u126 126),Z1500,Z1500⟩,⟨Z2347,Z6242,Z2347,Z2347⟩,⟨Z3550,Z6968,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4714 u120 120) u126 126),Z7784,(R u79 Z754 79)⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨Z2667,Z6466,Z2667,Z2667⟩,⟨Z3792,(R (R Z7118 u74 74) u92 92),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4133,Z7320,(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2022 103),(R Z5831 u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2937 121),Z6718,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4355 u91 91) u120 120),Z7458,(R u103 Z323 103)⟩,⟨(R u96 Z1210 96),(R Z5171 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2217,Z6092,Z2217,Z2217⟩,⟨Z3382,(R Z6836 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z619,Z4590,Z7661,Z619⟩,⟨(R u96 Z1581 96),(R Z5425 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2461,Z6296,Z2461,Z2461⟩,⟨Z3611,(R Z7027 u46 46),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R Z4762 u78 78),(R Z7849 u46 46),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R (R Z5570 u112 112) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R (R Z6520 u46 46) u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3835,(R Z7143 u74 74),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4171,(R Z7350 u92 92),(R u68 Z166 68)⟩,⟨Z1110,Z5059,Z1110,Z1110⟩,⟨(R Z2053 u39 39),(R (R Z5858 u120 120) u126 126),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z3012 57),(R (R Z6744 u46 46) u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4389,(R Z7483 u46 46),(R u68 Z367 68)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z5214 u91 91),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2242,(R Z6140 u74 74),Z2242,Z2242⟩,⟨Z3428,(R Z6879 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4634 u120 120),(R Z7702 u92 92),Z657⟩,⟨(R u65 Z1689 65),(R (R Z5479 u91 91) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6329,Z2560,Z2560⟩,⟨Z3677,(R Z7059 u74 74),Z3677,Z3677⟩⟩,⟨⟨(R u90 Z901 90),(R (R Z4799 u78 78) u91 91),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5671 u127 127),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2745 117),Z6557,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3879,Z7189,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3995 u78 78),(R Z7243 u92 92),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R (R Z4825 u78 78) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R (R Z5784 u120 120) u126 126),Z1963,Z1963⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6614 u46 46),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z213 65),Z4218,(R Z7419 u46 46),(R u65 Z213 65)⟩,⟨Z1137,Z5105,Z1137,Z1137⟩,⟨Z2136,Z5982,Z2136,Z2136⟩,⟨(R (R Z3181 u46 46) u64 64),Z6777,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4418 u127 127),(R Z7582 u92 92),(R Z464 u26 26)⟩,⟨Z1469,(R Z5257 u127 127),Z1469,Z1469⟩,⟨(R Z2318 u46 46),Z6202,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3527,Z6934,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z742 79),Z4674,Z7754,(R u79 Z742 79)⟩,⟨Z1763,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1763,Z1763⟩,⟨Z2639,Z6410,Z2639,Z2639⟩,⟨Z3756,(R Z7095 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4035 u78 78) u120 120),(R Z7287 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z4869 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u103 Z2007 103),(R (R Z5812 u120 120) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2916 57),Z6668,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4313 u91 91),Z7444,(R Z275 u78 78)⟩,⟨Z1179,(R Z5155 u126 126),Z1179,Z1179⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z557 4),(R Z4562 u112 112),(R (R Z7639 u46 46) u92 92),(R u4 Z557 4)⟩,⟨Z1520,(R (R Z5296 u112 112) u126 126),Z1520,Z1520⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6256,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3581,Z6979,Z3581,Z3581⟩⟩,⟨⟨Z758,(R (R Z4719 u120 120) u127 127),(R Z7792 u46 46),Z758⟩,⟨(R u103 Z1808 103),(R Z5552 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2678,Z6476,Z2678,Z2678⟩,⟨Z3800,(R (R (R Z7124 u46 46) u74 74) u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4142,Z7326,(R u4 Z152 4)⟩,⟨Z1082,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1082,Z1082⟩,⟨(R u103 Z2026 103),(R (R Z5839 u112 112) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2941 121),(R Z6727 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4363 u91 91) u126 126),(R Z7464 u46 46),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R (R Z5177 u112 112) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,(R Z6112 u74 74),Z2224,Z2224⟩,⟨Z3388,(R Z6844 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R Z623 u15 15),(R Z4607 u120 120),Z7675,(R Z623 u15 15)⟩,⟨(R u96 Z1635 96),(R (R Z5430 u91 91) u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6308 u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3633,(R Z7040 u74 74),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4769 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z5575 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),Z6534,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3843,(R Z7158 u74 74),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4181 u126 126),Z7359,(R u68 Z170 68)⟩,⟨Z1116,Z5067,Z1116,Z1116⟩,⟨(R u103 Z2060 103),(R (R Z5865 u120 120) u127 127),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6751,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4394 u112 112),(R (R Z7518 u46 46) u92 92),(R u68 Z377 68)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122),(R (R Z5218 u91 91) u120 120),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122)⟩,⟨(R Z2263 u60 60),(R Z6148 u74 74),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3456,(R Z6892 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z664,(R Z4644 u126 126),(R Z7715 u92 92),Z664⟩,⟨Z1712,(R (R Z5484 u91 91) u120 120),Z1712,Z1712⟩,⟨Z2580,(R Z6336 u46 46),Z2580,Z2580⟩,⟨Z3692,(R Z7065 u74 74),Z3692,Z3692⟩⟩,⟨⟨Z913,(R (R Z4805 u78 78) u91 91),Z913,Z913⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5689 u112 112) u120 120),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2750 117),Z6564,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3883,Z7195,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3977 u78 78),Z7212,(R u1 Z9 1)⟩,⟨Z940,(R (R (R Z4811 u78 78) u91 91) u126 126),Z940,Z940⟩,⟨Z1924,(R Z5754 u112 112),Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6584,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,(R Z4187 u127 127),(R Z7388 u46 46),Z175⟩,⟨Z1122,(R Z5090 u91 91),Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z5947,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3086 124),Z6761,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4401,(R Z7557 u46 46),(R u1 Z389 1)⟩,⟨Z1358,Z5226,Z1358,Z1358⟩,⟨(R u124 Z2271 124),(R Z6162 u74 74),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3475,Z6907,Z3475,Z3475⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4657 u112 112) u120 120),(R (R Z7723 u46 46) u92 92),(R Z677 u46 46)⟩,⟨Z1736,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1736,Z1736⟩,⟨Z2599,Z6350,Z2599,Z2599⟩,⟨Z3719,(R (R Z7071 u74 74) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4013 u78 78),Z7254,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z4845 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,(R Z5792 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R Z6638 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z232,Z4230,Z7429,Z232⟩,⟨Z1153,(R Z5111 u120 120),Z1153,Z1153⟩,⟨(R Z2159 u46 46),Z5998,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3231,Z6784,Z3231,Z3231⟩⟩,⟨⟨(R Z515 u15 15),(R Z4486 u112 112),Z7599,(R Z515 u15 15)⟩,⟨Z1479,(R Z5273 u120 120),Z1479,Z1479⟩,⟨Z2325,(R Z6220 u46 46),Z2325,Z2325⟩,⟨Z3536,(R Z6942 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),(R Z4692 u127 127),(R Z7763 u46 46),(R u79 Z747 79)⟩,⟨(R Z1788 u39 39),Z5526,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2658,(R Z6434 u46 46),Z2658,Z2658⟩,⟨Z3763,(R (R Z7107 u74 74) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4044 u78 78) u126 126),Z7297,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4875 u78 78) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2012 103),(R (R Z5821 u112 112) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2922 57),(R Z6690 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4330 u91 91),Z7450,(R (R Z303 u15 15) u39 39)⟩,⟨Z1189,(R Z5161 u120 120),Z1189,Z1189⟩,⟨Z2204,(R Z6058 u92 92),Z2204,Z2204⟩,⟨Z3355,Z6824,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z566 4),(R Z4574 u120 120),(R Z7648 u46 46),(R u4 Z566 4)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R (R Z5308 u120 120) u126 126),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2407,Z6272,Z2407,Z2407⟩,⟨Z3589,(R Z6997 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4753 u78 78) u91 91),(R Z7827 u46 46),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1827 4),(R Z5559 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2701 124),(R Z6493 u92 92),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3826,(R Z7132 u74 74),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4161 u112 112),Z7337,(R u4 Z158 4)⟩,⟨Z1099,(R (R Z4894 u78 78) u120 120),Z1099,Z1099⟩,⟨Z2041,(R (R Z5846 u112 112) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2951 57),(R Z6736 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4373,Z7474,(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R (R Z5188 u120 120) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,(R Z6124 u74 74),Z2235,Z2235⟩,⟨Z3417,Z6853,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z641 79),(R Z4620 u127 127),(R Z7688 u92 92),(R u79 Z641 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5465 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6316,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3644,(R (R Z7049 u46 46) u74 74),Z3644,Z3644⟩⟩,⟨⟨(R Z885 u26 26),(R Z4776 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1863 68),(R (R Z5582 u120 120) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z6545,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3868,(R (R Z7167 u46 46) u74 74),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3982 u78 78),Z7221,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z4817 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1948 u46 46),(R Z5767 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z6592,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z192 1),Z4197,(R Z7400 u92 92),(R u1 Z192 1)⟩,⟨Z1126,(R (R Z5095 u91 91) u112 112),Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z5960 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6768 u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4406 u120 120),Z7568,(R u65 Z427 65)⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),Z5230,(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨(R u124 Z2284 124),Z6176,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3493,Z6914,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4665 u112 112) u126 126),Z7733,(R u79 Z735 79)⟩,⟨Z1746,(R (R Z5495 u91 91) u120 120),Z1746,Z1746⟩,⟨(R Z2608 u122 122),Z6374,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3730,(R Z7077 u74 74),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4022 u78 78) u112 112),Z7272,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4860 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,(R Z5797 u112 112),Z1972,Z1972⟩,⟨(R u117 Z2845 117),Z6654,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z249,(R Z4240 u120 120),(R Z7434 u92 92),Z249⟩,⟨Z1160,Z5132,Z1160,Z1160⟩,⟨Z2167,Z6006,Z2167,Z2167⟩,⟨(R Z3235 u64 64),Z6790,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4498 u120 120),Z7612,(R u79 Z532 79)⟩,⟨Z1497,(R Z5284 u127 127),Z1497,Z1497⟩,⟨Z2344,Z6234,Z2344,Z2344⟩,⟨Z3545,Z6965,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z751 79),(R Z4701 u126 126),(R Z7778 u46 46),(R u79 Z751 79)⟩,⟨Z1793,(R Z5531 u127 127),Z1793,Z1793⟩,⟨Z2663,Z6453,Z2663,Z2663⟩,⟨Z3786,(R Z7113 u74 74),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4122,(R Z7303 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4879 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2018 103),(R Z5827 u127 127),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2929 57),Z6702,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4346 u91 91),Z7455,(R u103 (R u79 Z316 79) 103)⟩,⟨(R Z1203 u32 32),Z5166,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,Z6078,Z2213,Z2213⟩,⟨Z3373,(R Z6830 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R Z4584 u126 126),Z7655,(R (R Z595 u74 74) u92 92)⟩,⟨Z1568,(R Z5422 u91 91),Z1568,Z1568⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6284,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3595,Z7006,Z3595,Z3595⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4759 u78 78),(R Z7843 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1834 4),(R Z5566 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6502 u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3830,(R Z7139 u74 74),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4168,(R Z7343 u92 92),(R u68 Z163 68)⟩,⟨Z1105,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1105,Z1105⟩,⟨Z2047,(R Z5853 u120 120),Z2047,Z2047⟩,⟨Z2999,(R Z6740 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z361 68),Z4384,(R Z7479 u46 46),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5210 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R Z6132 u74 74),Z2239,Z2239⟩,⟨Z3424,(R Z6874 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z653,Z4628,(R Z7695 u92 92),Z653⟩,⟨(R u1 Z1663 1),(R Z5475 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6324,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,(R Z7056 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4780 u78 78) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u53 Z1879 53),Z5667,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z6553 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3876,(R Z7177 u92 92),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3992 u78 78) u91 91),Z7229,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z4821 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1959,(R (R Z5773 u112 112) u127 127),Z1959,Z1959⟩,⟨(R u117 Z2785 117),Z6606,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4206,(R Z7412 u92 92),(R u65 Z207 65)⟩,⟨Z1131,(R (R Z5100 u91 91) u126 126),Z1131,Z1131⟩,⟨(R u121 Z2126 121),Z5972,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6774,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4414 u126 126),Z7575,(R Z436 u74 74)⟩,⟨Z1450,Z5248,Z1450,Z1450⟩,⟨Z2310,(R Z6190 u92 92),Z2310,Z2310⟩,⟨Z3501,(R Z6928 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4671 u112 112) u127 127),Z7739,(R u79 Z739 79)⟩,⟨Z1760,(R (R Z5502 u91 91) u127 127),Z1760,Z1760⟩,⟨Z2623,Z6402,Z2623,Z2623⟩,⟨Z3737,(R Z7085 u74 74),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4029 u78 78),(R Z7279 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4866 u78 78) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1976,Z5802,Z1976,Z1976⟩,⟨(R Z2881 u64 64),Z6662,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z258,(R Z4250 u127 127),(R (R Z7440 u46 46) u92 92),Z258⟩,⟨Z1176,(R Z5150 u112 112),Z1176,Z1176⟩,⟨(R (R Z2186 u74 74) u122 122),Z6018,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3327,Z6806,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z551 4),Z4554,(R Z7633 u92 92),(R u4 Z551 4)⟩,⟨Z1508,(R Z5291 u127 127),Z1508,Z1508⟩,⟨Z2379,(R Z6252 u92 92),Z2379,Z2379⟩,⟨Z3574,Z6972,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4715 u120 120) u126 126),(R Z7787 u46 46),(R u79 Z755 79)⟩,⟨(R u103 Z1802 103),(R Z5547 u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2669,Z6470,Z2669,Z2669⟩,⟨Z3793,(R (R Z7119 u74 74) u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4134,(R Z7321 u92 92),(R u4 Z145 4)⟩,⟨Z1070,(R (R Z4884 u78 78) u112 112),Z1070,Z1070⟩,⟨(R u103 Z2023 103),(R (R Z5833 u120 120) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2938 121),Z6719,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R (R Z4356 u91 91) u120 120),Z7459,(R u103 (R u79 Z327 79) 103)⟩,⟨(R u96 Z1213 96),(R Z5172 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨Z3384,Z6839,Z3384,Z3384⟩⟩,⟨⟨(R Z620 u15 15),(R Z4594 u112 112),Z7665,(R Z620 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5426 u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2463,Z6298,Z2463,Z2463⟩,⟨Z3613,(R Z7031 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4764 u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R (R Z5571 u112 112) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z6524 u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3837,(R Z7146 u74 74),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4173 u120 120),Z7353,(R u68 Z167 68)⟩,⟨Z1113,Z5061,Z1113,Z1113⟩,⟨(R Z2055 u39 39),(R (R Z5859 u120 120) u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z3013 57),(R Z6745 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4390,(R Z7484 u46 46),(R u68 Z371 68)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122),(R (R Z5215 u91 91) u112 112),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122)⟩,⟨Z2243,(R Z6142 u74 74),Z2243,Z2243⟩,⟨Z3430,(R Z6888 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z658,(R Z4636 u120 120),(R Z7706 u92 92),Z658⟩,⟨(R u65 Z1694 65),(R (R Z5480 u91 91) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2572,Z6330,Z2572,Z2572⟩,⟨Z3679,(R Z7062 u74 74),Z3679,Z3679⟩⟩,⟨⟨Z903,(R (R Z4801 u78 78) u91 91),Z903,Z903⟩,⟨(R u117 Z1903 117),(R Z5678 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z6560,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3880,(R Z7191 u92 92),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3996 u78 78),(R (R Z7244 u46 46) u92 92),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4839 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,(R (R Z5785 u120 120) u127 127),Z1964,Z1964⟩,⟨Z2806,Z6618,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),Z4220,(R Z7423 u92 92),(R u65 Z218 65)⟩,⟨Z1138,Z5106,Z1138,Z1138⟩,⟨Z2145,(R Z5986 u92 92),Z2145,Z2145⟩,⟨(R (R Z3182 u46 46) u64 64),Z6780,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4419 u127 127),(R (R Z7584 u46 46) u92 92),(R Z466 u26 26)⟩,⟨Z1470,Z5268,Z1470,Z1470⟩,⟨(R Z2319 u46 46),Z6206,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3530,(R Z6935 u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z743 79),(R Z4678 u120 120),(R Z7755 u46 46),(R u79 Z743 79)⟩,⟨Z1764,Z5522,Z1764,Z1764⟩,⟨Z2645,Z6414,Z2645,Z2645⟩,⟨Z3758,(R (R Z7096 u74 74) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4036 u78 78) u120 120),Z7290,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4870 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2008 103),(R (R Z5813 u120 120) u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2917 57),(R Z6674 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4314 u91 91),Z7445,(R Z276 u78 78)⟩,⟨Z1180,(R Z5156 u127 127),Z1180,Z1180⟩,⟨Z2194,Z6044,Z2194,Z2194⟩,⟨Z3341,(R Z6818 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z560 4),(R Z4564 u112 112),(R Z7641 u92 92),(R u4 Z560 4)⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5297 u112 112) u127 127),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6258,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3582,(R Z6986 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z771,(R (R Z4720 u120 120) u127 127),Z7794,Z771⟩,⟨Z1815,Z5554,Z1815,Z1815⟩,⟨(R Z2690 u60 60),(R Z6478 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3801,(R (R Z7125 u74 74) u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4143,(R Z7328 u46 46),(R u4 Z153 4)⟩,⟨Z1087,(R Z4889 u78 78),Z1087,Z1087⟩,⟨(R u103 Z2027 103),(R (R Z5841 u112 112) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2942 121),(R Z6732 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4364 u91 91) u126 126),Z7466,(R u4 Z340 4)⟩,⟨(R Z1231 u120 120),(R Z5179 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2225,(R Z6114 u74 74),Z2225,Z2225⟩,⟨Z3390,Z6845,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z637 79),(R Z4613 u126 126),Z7676,(R u79 Z637 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5444 u91 91),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6309,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3637,(R (R Z7042 u74 74) u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z854 65),(R Z4770 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z5576 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6536,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3847,(R (R Z7159 u46 46) u74 74),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4182 u126 126),(R Z7366 u46 46),(R u68 Z171 68)⟩,⟨Z1117,(R Z5069 u120 120),Z1117,Z1117⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5868 u126 126) u127 127),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6754,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4396 u112 112),Z7522,(R u68 Z378 68)⟩,⟨Z1346,(R (R Z5220 u91 91) u126 126),Z1346,Z1346⟩,⟨Z2264,(R (R Z6154 u46 46) u74 74),Z2264,Z2264⟩,⟨Z3469,(R Z6895 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z666,(R Z4646 u127 127),(R Z7718 u92 92),Z666⟩,⟨Z1723,(R (R Z5486 u91 91) u126 126),Z1723,Z1723⟩,⟨Z2581,Z6338,Z2581,Z2581⟩,⟨Z3696,(R Z7066 u74 74),Z3696,Z3696⟩⟩,⟨⟨Z917,(R (R (R Z4806 u78 78) u91 91) u112 112),Z917,Z917⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5692 u112 112) u127 127),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2751 117),Z6570,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3884,Z7196,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3979 u78 78),(R Z7216 u92 92),(R u1 Z10 1)⟩,⟨Z941,(R (R (R Z4812 u78 78) u91 91) u127 127),Z941,Z941⟩,⟨Z1925,(R Z5757 u120 120),Z1925,Z1925⟩,⟨(R u53 Z2756 53),(R Z6586 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4194 u91 91),(R Z7392 u46 46),(R u1 Z176 1)⟩,⟨Z1123,(R Z5092 u91 91),Z1123,Z1123⟩,⟨(R u121 Z2112 121),Z5954,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6764,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4402,(R Z7561 u46 46),(R u1 Z392 1)⟩,⟨Z1363,Z5227,Z1363,Z1363⟩,⟨(R u124 Z2276 124),Z6170,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3488,Z6910,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4658 u112 112) u120 120),(R Z7724 u92 92),(R u79 Z732 79)⟩,⟨Z1737,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1737,Z1737⟩,⟨Z2602,Z6361,Z2602,Z2602⟩,⟨Z3725,(R Z7072 u74 74),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u78 78),(R Z7261 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z4847 u78 78) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,(R Z5794 u126 126),Z1969,Z1969⟩,⟨(R u53 Z2819 53),(R Z6640 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z242,Z4233,(R Z7430 u46 46),Z242⟩,⟨Z1154,(R Z5113 u126 126),Z1154,Z1154⟩,⟨(R Z2162 u46 46),Z6000,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3232 u64 64),Z6787,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z517,Z4490,(R Z7601 u46 46),Z517⟩,⟨Z1485,(R Z5276 u127 127),Z1485,Z1485⟩,⟨Z2328,Z6222,Z2328,Z2328⟩,⟨Z3539,Z6944,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z748 79),(R Z4693 u120 120),(R Z7764 u46 46),(R u79 Z748 79)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨Z2660,Z6438,Z2660,Z2660⟩,⟨Z3776,(R Z7108 u74 74),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4045 u78 78) u127 127),Z7298,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4876 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2013 103),(R (R Z5822 u112 112) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2926 57),(R Z6692 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4334 u91 91),Z7451,(R Z304 u39 39)⟩,⟨Z1192,(R Z5163 u126 126),Z1192,Z1192⟩,⟨Z2207,Z6061,Z2207,Z2207⟩,⟨Z3357,(R Z6825 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z577 68),(R Z4576 u120 120),Z7649,(R u68 Z577 68)⟩,⟨Z1553,(R (R Z5309 u120 120) u127 127),Z1553,Z1553⟩,⟨Z2413,(R Z6278 u46 46),Z2413,Z2413⟩,⟨Z3591,Z6998,Z3591,Z3591⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4754 u78 78),(R Z7833 u46 46),(R (R Z782 u15 15) u32 32)⟩,⟨(R u4 Z1828 4),Z5561,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),(R Z6494 u92 92),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3827,(R (R Z7133 u46 46) u74 74),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4162 u112 112),Z7338,(R u68 Z160 68)⟩,⟨Z1100,(R (R Z4896 u78 78) u126 126),Z1100,Z1100⟩,⟨Z2042,(R (R (R Z5848 u112 112) u120 120) u126 126),Z2042,Z2042⟩,⟨(R u57 Z2952 57),(R (R Z6737 u74 74) u92 92),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4374,(R Z7475 u46 46),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5189 u120 120) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2236,(R (R Z6126 u74 74) u92 92),Z2236,Z2236⟩,⟨Z3418,Z6854,Z3418,Z3418⟩⟩,⟨⟨Z644,(R Z4622 u112 112),(R Z7691 u92 92),Z644⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5466 u91 91) u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6318,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3645,(R Z7053 u74 74),Z3645,Z3645⟩⟩,⟨⟨Z887,(R (R Z4777 u78 78) u112 112),Z887,Z887⟩,⟨(R u68 Z1864 68),(R (R Z5583 u120 120) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),Z6548,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3873,(R (R Z7168 u46 46) u74 74),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3983 u78 78),(R Z7223 u46 46),(R u1 Z14 1)⟩,⟨Z966,(R Z4818 u78 78),Z966,Z966⟩,⟨(R Z1949 u46 46),(R Z5768 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),Z6594,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z193 1),Z4198,Z7402,(R u1 Z193 1)⟩,⟨Z1127,(R Z5096 u91 91),Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z5962,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6769,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4407 u120 120),Z7569,(R u65 Z428 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5231 u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2290 u112 112),Z6182,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3495,Z6919,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4666 u112 112) u126 126),Z7735,(R u79 Z736 79)⟩,⟨Z1749,(R (R Z5497 u91 91) u126 126),Z1749,Z1749⟩,⟨(R Z2610 u122 122),(R Z6386 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3732,(R (R Z7078 u46 46) u74 74),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4024 u78 78) u112 112),Z7273,Z35⟩,⟨(R u68 Z1002 68),(R (R Z4861 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,(R (R Z5798 u112 112) u120 120),Z1973,Z1973⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6656,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z250,(R Z4246 u126 126),(R Z7435 u92 92),Z250⟩,⟨Z1161,(R Z5134 u120 120),Z1161,Z1161⟩,⟨Z2173,Z6010,Z2173,Z2173⟩,⟨Z3237,Z6791,Z3237,Z3237⟩⟩,⟨⟨(R Z543 u91 91),(R Z4499 u120 120),(R Z7619 u46 46),(R Z543 u91 91)⟩,⟨Z1498,(R Z5285 u112 112),Z1498,Z1498⟩,⟨Z2345,Z6236,Z2345,Z2345⟩,⟨Z3547,Z6966,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z752 79),(R Z4705 u127 127),Z7782,(R u79 Z752 79)⟩,⟨(R u103 Z1796 103),Z5543,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2665,Z6460,Z2665,Z2665⟩,⟨Z3787,(R (R Z7114 u46 46) u74 74),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4129 u91 91),Z7304,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4881 u78 78) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2020 103),(R Z5828 u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u121 Z2935 121),Z6704,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4349 u91 91),Z7456,(R u79 Z321 79)⟩,⟨(R Z1207 u32 32),(R Z5168 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2214,(R Z6086 u46 46),Z2214,Z2214⟩,⟨Z3375,(R Z6834 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4586 u127 127),(R Z7656 u46 46),Z599⟩,⟨Z1571,(R Z5423 u91 91),Z1571,Z1571⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6286,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3596,(R Z7018 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4760 u78 78),(R Z7844 u46 46),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1836 4),(R Z5567 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R Z6512 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3832,(R (R Z7141 u46 46) u74 74),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4169,(R Z7344 u92 92),(R u68 Z164 68)⟩,⟨Z1107,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1107,Z1107⟩,⟨Z2050,(R Z5855 u126 126),Z2050,Z2050⟩,⟨(R u57 Z3010 57),(R Z6742 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4386,Z7480,(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5212 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,(R Z6136 u74 74),Z2240,Z2240⟩,⟨Z3425,Z6875,Z3425,Z3425⟩⟩,⟨⟨Z654,Z4629,(R Z7699 u92 92),Z654⟩,⟨(R u1 Z1666 1),(R Z5476 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3671,(R (R Z7057 u74 74) u92 92),Z3671,Z3671⟩⟩,⟨⟨Z897,(R (R Z4782 u78 78) u126 126),Z897,Z897⟩,⟨(R u53 Z1888 53),(R Z5668 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),(R Z6554 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3877,Z7179,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3993 u78 78),Z7235,(R u65 Z21 65)⟩,⟨Z970,(R (R Z4822 u78 78) u120 120),Z970,Z970⟩,⟨Z1961,(R Z5775 u120 120),Z1961,Z1961⟩,⟨(R u117 Z2786 117),Z6608,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4214,Z7413,(R u65 Z208 65)⟩,⟨Z1134,(R (R Z5101 u91 91) u127 127),Z1134,Z1134⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6775 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4416 u126 126),Z7576,(R Z461 u26 26)⟩,⟨Z1459,Z5252,Z1459,Z1459⟩,⟨Z2313,Z6193,Z2313,Z2313⟩,⟨Z3503,Z6929,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4672 u112 112) u127 127),(R Z7744 u46 46),(R u79 Z740 79)⟩,⟨Z1761,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1761,Z1761⟩,⟨Z2634,(R Z6406 u92 92),Z2634,Z2634⟩,⟨Z3739,(R Z7090 u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4032 u78 78),Z7280,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4867 u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2004 103),(R Z5806 u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2883 u64 64),Z6664,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z264,(R Z4251 u127 127),(R Z7441 u92 92),Z264⟩,⟨Z1177,Z5151,Z1177,Z1177⟩,⟨(R (R Z2187 u74 74) u122 122),Z6022,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3331,Z6808,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z554 4),Z4556,(R Z7634 u92 92),(R u4 Z554 4)⟩,⟨Z1509,(R Z5292 u112 112),Z1509,Z1509⟩,⟨(R (R Z2395 u112 112) u126 126),Z6253,(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩,⟨Z3575,Z6976,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4716 u120 120) u126 126),Z7788,(R u79 Z756 79)⟩,⟨(R u103 Z1803 103),(R Z5549 u126 126),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2672,Z6472,Z2672,Z2672⟩,⟨Z3795,(R (R Z7122 u74 74) u92 92),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4136,Z7322,(R u4 Z146 4)⟩,⟨Z1076,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1076,Z1076⟩,⟨(R u103 Z2024 103),(R (R Z5834 u120 120) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2939 121),Z6722,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,(R (R Z4361 u91 91) u126 126),Z7462,Z334⟩,⟨(R u96 Z1216 96),(R (R Z5174 u112 112) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,(R Z6106 u74 74),Z2220,Z2220⟩,⟨Z3385,Z6842,Z3385,Z3385⟩⟩,⟨⟨(R Z621 u15 15),(R Z4596 u112 112),Z7673,(R Z621 u15 15)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5427 u91 91) u120 120),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2472,Z6302,Z2472,Z2472⟩,⟨Z3620,(R Z7032 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4766 u78 78) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z5572,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z6526 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3839,(R (R Z7148 u46 46) u74 74),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4174 u120 120),Z7356,(R u68 Z168 68)⟩,⟨Z1114,Z5063,Z1114,Z1114⟩,⟨Z2056,(R (R Z5862 u126 126) u127 127),Z2056,Z2056⟩,⟨(R u57 Z3014 57),(R Z6746 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4392,Z7486,(R u68 Z372 68)⟩,⟨(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122),(R Z5216 u91 91),(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122)⟩,⟨Z2247,(R Z6144 u74 74),Z2247,Z2247⟩,⟨Z3441,(R Z6889 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z660,(R Z4641 u126 126),(R (R Z7708 u46 46) u92 92),Z660⟩,⟨(R u65 Z1700 65),(R (R Z5481 u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2575,Z6332,Z2575,Z2575⟩,⟨Z3689,(R Z7063 u74 74),Z3689,Z3689⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4803 u78 78) u91 91),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1905 117),(R Z5679 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z6561,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3881,Z7192,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4004 u78 78),Z7248,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4840 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R Z5789 u112 112),Z1965,Z1965⟩,⟨(R u53 Z2807 53),Z6620,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4222,Z7424,(R u65 Z219 65)⟩,⟨Z1146,(R Z5108 u112 112),Z1146,Z1146⟩,⟨Z2151,Z5989,Z2151,Z2151⟩,⟨(R Z3183 u46 46),Z6781,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z493,(R Z4420 u127 127),(R Z7586 u92 92),Z493⟩,⟨Z1471,Z5269,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z6210,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3531,Z6936,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z744 79),(R Z4679 u120 120),Z7756,(R u79 Z744 79)⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨Z2646,Z6418,Z2646,Z2646⟩,⟨Z3759,(R Z7097 u74 74),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4041 u78 78) u126 126),Z7294,Z88⟩,⟨(R u53 Z1032 53),(R Z4871 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2009 103),(R (R Z5816 u126 126) u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2918 57),(R Z6676 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4315 u91 91),Z7447,(R Z279 u78 78)⟩,⟨Z1181,Z5157,Z1181,Z1181⟩,⟨Z2196,Z6046,Z2196,Z2196⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z561 4),Z4566,Z7643,(R u4 Z561 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5302 u127 127),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨Z3583,(R (R Z6988 u46 46) u92 92),Z3583,Z3583⟩⟩,⟨⟨Z773,(R (R Z4730 u126 126) u127 127),Z7798,Z773⟩,⟨Z1818,(R Z5555 u120 120),Z1818,Z1818⟩,⟨(R u124 Z2694 124),(R Z6480 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3806,(R (R Z7126 u74 74) u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4150,Z7329,(R u4 Z154 4)⟩,⟨Z1088,(R (R Z4890 u78 78) u120 120),Z1088,Z1088⟩,⟨(R u103 Z2028 103),(R (R Z5842 u112 112) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2943 121),(R Z6733 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4366 u91 91) u127 127),Z7468,(R u4 Z341 4)⟩,⟨Z1235,(R Z5181 u126 126),Z1235,Z1235⟩,⟨Z2228,(R Z6118 u74 74),Z2228,Z2228⟩,⟨Z3412,Z6846,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z638 79),(R Z4614 u126 126),(R Z7678 u46 46),(R u79 Z638 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5445 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6310,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3639,(R Z7043 u74 74),Z3639,Z3639⟩⟩,⟨⟨Z859,(R Z4772 u78 78),Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z5577 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6537,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3854,(R Z7160 u74 74),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4184 u126 126),Z7367,(R u68 Z172 68)⟩,⟨Z1118,(R Z5071 u126 126),Z1118,Z1118⟩,⟨Z2083,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2083,Z2083⟩,⟨(R u121 Z3039 121),Z6755,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4397,Z7533,(R u68 Z379 68)⟩,⟨Z1347,(R (R Z5221 u91 91) u127 127),Z1347,Z1347⟩,⟨(R Z2265 u60 60),(R (R Z6156 u46 46) u74 74),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3470,(R (R Z6897 u46 46) u74 74),Z3470,Z3470⟩⟩,⟨⟨Z669,(R Z4650 u112 112),(R (R Z7719 u46 46) u92 92),Z669⟩,⟨Z1729,(R (R Z5487 u91 91) u127 127),Z1729,Z1729⟩,⟨Z2582,Z6340,Z2582,Z2582⟩,⟨Z3707,(R Z7068 u74 74),Z3707,Z3707⟩⟩,⟨⟨Z926,(R (R Z4807 u78 78) u91 91),Z926,Z926⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5698 u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2752 117),Z6578,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3885,Z7197,Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32468 ok32468)
