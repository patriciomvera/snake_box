import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s29753 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348368306204) (lf 999906875724562494) (lf 155653)) (node (lf 8486285992611741450374) (lf 810743598760230958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 1022425979681292348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17248919729) (lf 7969822183543728963604) (lf 17248919729) (lf 17248919729))) (node (node (lf 1253521) (lf 102259682131975) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 9371873833230728282170) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 6789095450437302304780) (lf 1712209) (lf 1712209)) (node (lf 136905641238745) (lf 936831191234363414) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14027202705) (lf 1117019159478976517) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 9372063007504822370404) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338135) (lf 6051198666989325418510) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 6494001599448057430048) (lf 3391773) (lf 3391773))) (node (node (lf 10478020867438799962124) (lf 113258019799068) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064504349) (lf 1022435872735952918) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500738633) (lf 7305793436785970806798) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227993) (lf 140748494716964) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204359) (lf 927836090164428844) (lf 8560262136579375169606) (lf 1204359)) (node (lf 11879653541) (lf 9371873826633658515502) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1022431477910601798) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 7969885233938512265236) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 125351037075463) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 1144027563506122828) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007237) (lf 7674566187574735667212) (lf 2007237) (lf 2007237)) (node (lf 1711436586065756220) (lf 6936696432321592819738) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10182836931263069331460) (lf 963864884028997660) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416606359) (lf 1022424876948422668) (lf 12416606359) (lf 12416606359)) (node (lf 53332287299617) (lf 7674521152677973508110) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 846764695037116448) (lf 3309863) (lf 3309863))) (node (node (lf 6375563279) (lf 1144039658134208540) (lf 6375563279) (lf 6375563279)) (node (lf 8523341883) (lf 1022418281220735008) (lf 8523341883) (lf 8523341883)) (node (lf 614443) (lf 6936651393026784149524) (lf 614443) (lf 614443)) (node (lf 3408231) (lf 140748628934694) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1220741) (lf 95666437718062) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 963869282075770932) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 6124958620587021942796) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564533) (lf 1153006177068728342) (lf 7852564533) (lf 7852564533))) (node (node (lf 94567664820356) (lf 117656670437462) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879702701) (lf 8486466157483194499150) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 7674638245168773726220) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105599) (lf 828746997992718362) (lf 2105599) (lf 2105599))) (node (node (lf 3825410069) (lf 95665833492508) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 1022424877082640398) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 130307766132933) (lf 720654009865863182) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227961) (lf 8191237162221244547104) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 810742499248603180) (lf 2617548835) (lf 2617548835)) (node (lf 140750106263712) (lf 1022431475628900388) (lf 140750106263712) (lf 140750106263712)) (node (lf 8389501005) (lf 1153006176934510612) (lf 8389501005) (lf 8389501005)) (node (lf 3375485) (lf 8191291214212866113584) (lf 3375485) (lf 3375485)))) (node (node (node (lf 204817) (lf 98964972765236) (lf 204817) (lf 204817)) (node (lf 90673421238059478307602444) (lf 1035926878664048692) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609573945543) (lf 6936642381429482881036) (lf 122609573945543) (lf 122609573945543)) (node (lf 16712130775) (lf 1153011674626949142) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957263) (lf 136348368306272) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 9371972927815693402198) (lf 1482931) (lf 1482931)) (node (lf 103972048137830297584074776) (lf 936825693676224524) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 8560181047596826542106) (lf 3195149) (lf 3195149))) (node (node (lf 3959660571) (lf 1026922976333217820) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 1022424877485293588) (lf 1531963) (lf 1531963)) (node (lf 108203214755541699262988326) (lf 7674638246268285353998) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342661) (lf 6789194542823244169252) (lf 3342661) (lf 3342661))) (node (node (lf 125905692598437) (lf 9371909854331165917228) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 124806381420592) (lf 1630279) (lf 1630279)) (node (lf 17114718439) (lf 738671706910261268) (lf 17114718439) (lf 17114718439)) (node (lf 94566925828124) (lf 8560226100085774745656) (lf 94566925828124) (lf 94566925828124))))) (node (node (node (node (lf 286727) (lf 8926494748) (lf 999913472794427454) (lf 286727)) (node (lf 3825541159) (lf 7896044228741662457902) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1044959920737026108) (lf 5973286983) (lf 5973286983)) (node (lf 15638077617) (lf 7231970434992514236436) (lf 15638077617) (lf 15638077617))) (node (node (lf 1646745) (lf 1035930177802911802) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 963872583160873018) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 7674539165976971395084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835801273) (lf 8191237156723686408214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 1144040758115811430) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1144050653250683000) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364418639) (lf 666610814337318926) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359007) (lf 6936768493214165762080) (lf 3359007) (lf 3359007))) (node (node (lf 4228128795) (lf 1035945568885194780) (lf 4228128795) (lf 4228128795)) (node (lf 68723570860061) (lf 1022413882771505178) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016103) (lf 8560181040999756775438) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 8560226089090658467876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 1026915281966759980) (lf 8560262142076933308496) (lf 1335435)) (node (lf 15637815465) (lf 1116988373153349678) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1022435876628267088) (lf 15638077641) (lf 15638077641)) (node (lf 2007267) (lf 8560226080294565445652) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 8926494796) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866342) (lf 1144031961552699468) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 134154915709076) (lf 1153009474932572172) (lf 134154915709076) (lf 134154915709076)) (node (lf 14093884496544902529086) (lf 7969714100451206758426) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 1116987273641295900) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 1022439170599796748) (lf 12013854871) (lf 12013854871)) (node (lf 1585320401054597152) (lf 1153003977508569102) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457327) (lf 8191201133424225517600) (lf 3457327) (lf 3457327))) (node (node (lf 6375858199) (lf 136347764326428) (lf 6375858199) (lf 6375858199)) (node (lf 12685090977) (lf 1022431475360464928) (lf 12685090977) (lf 12685090977)) (node (lf 1941707) (lf 6051225691885624573972) (lf 1941707) (lf 1941707)) (node (lf 3309929) (lf 8191327237512327004198) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 95666437881902) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 9150512901047276126260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 639588117061419020) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007269) (lf 6789122477532624715798) (lf 2007269) (lf 2007269))) (node (node (lf 96216999387275) (lf 1035945568885194757) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686313) (lf 1035941170838765646) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 1153018271025725452) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 846761396502233114) (lf 3260675) (lf 3260675))) (node (node (lf 5973155865) (lf 927840484519739420) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 1022439170734014478) (lf 16711622837) (lf 16711622837)) (node (lf 128108474179749) (lf 8191075022739054264334) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 8560181050895361425440) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 8412553061706957799468) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 140752723410980) (lf 13356277955) (lf 13356277955)) (node (lf 1941677) (lf 6789122476433113088020) (lf 1941677) (lf 1941677)) (node (lf 3473789) (lf 846777889176649784) (lf 3473789) (lf 3473789)))) (node (node (node (lf 598041) (lf 1035926877187244037) (lf 598041) (lf 598041)) (node (lf 103915460059277) (lf 1144013269855338548) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 7969660049559096819724) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089207) (lf 1153018271696814102) (lf 2089207) (lf 2089207))) (node (node (lf 3288604689) (lf 139646903238752) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 1144031961553010774) (lf 1532083) (lf 1532083)) (node (lf 14564384921) (lf 7969876222341210996748) (lf 14564384921) (lf 14564384921)) (node (lf 3326221) (lf 1153035864151556122) (lf 3326221) (lf 3326221))) (node (node (lf 102264984453258) (lf 1144016568389681180) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 1022439171136667668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135805324288167) (lf 7305739393590442262542) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293511) (lf 8191147092427720228900) (lf 3293511) (lf 3293511))) (node (node (lf 8412526037914533249156) (lf 1144008871808598060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 113812943986883) (lf 1044959919931719728) (lf 113812943986883) (lf 113812943986883)) (node (lf 17114718383) (lf 8191102047635353419796) (lf 17114718383) (lf 17114718383)) (node (lf 98964972404764) (lf 1044938474622795836) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 548875) (lf 139646903238684) (lf 1044957166320730174) (lf 548875)) (node (lf 7046766629) (lf 9150422825756193669166) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 124809065988158) (lf 7047028805) (lf 7047028805)) (node (lf 1071986469257216176) (lf 8560136008302017871892) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1006739467) (lf 1144016568860000314) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 1144016568389992506) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 1153006176397639692) (lf 14027448465) (lf 14027448465)) (node (lf 9187586568371679461560) (lf 8191327228716233981974) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 139646433460229) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1022401787203895308) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038159) (lf 8191020979543525720078) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 8191147090228696973344) (lf 3178789) (lf 3178789))) (node (node (lf 6375612439) (lf 125351037239324) (lf 6375612439) (lf 6375612439)) (node (lf 68723570745373) (lf 1022425977399590938) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241449) (lf 1153035863346249742) (lf 15638241449) (lf 15638241449)) (node (lf 3473761) (lf 6936768496512700645414) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597603) (lf 1116987274514333740) (lf 1153043564893814872) (lf 1597603)) (node (lf 3154485291) (lf 1144009971320455214) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1022439175700070488) (lf 5302231115) (lf 5302231115)) (node (lf 1859763) (lf 1153043560330412052) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 113258623926350) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071952929991475342) (lf 1144039658134208588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 7674584201973245181964) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358953183) (lf 6936714446720102334490) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14429642899) (lf 837765192095219740) (lf 14429642899) (lf 14429642899)) (node (lf 135252279705750) (lf 1022399588314824718) (lf 135252279705750) (lf 135252279705750)) (node (lf 1892579) (lf 693632412101591054) (lf 1892579) (lf 1892579)) (node (lf 3260721) (lf 891800691847708704) (lf 3260721) (lf 3260721))) (node (node (lf 1318945) (lf 6862972516317008347180) (lf 1318945) (lf 1318945)) (node (lf 17248526497) (lf 140752723378208) (lf 17248526497) (lf 17248526497)) (node (lf 1958059) (lf 6936669407425293664276) (lf 1958059) (lf 1958059)) (node (lf 3482023) (lf 846773491130138672) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 95666438111278) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 9371909858729212428340) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 8190993956846249820172) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523817079) (lf 7674566193072293806102) (lf 8523817079) (lf 8523817079))) (node (node (lf 927820697673220230) (lf 1117010364392734806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686289) (lf 9371972923417646891086) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270018969750) (lf 1153022669072302092) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3514795) (lf 8191201130125690634266) (lf 3514795) (lf 3514795))) (node (node (lf 14563877015) (lf 1035926877187244060) (lf 14563877015) (lf 14563877015)) (node (lf 16711622825) (lf 1022401787740766228) (lf 16711622825) (lf 16711622825)) (node (lf 9003074085041039229124) (lf 1153011674090078222) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522875) (lf 1153035864554209312) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 963864884029259820) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 1022424878693253158) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449927759) (lf 7305631310497920057364) (lf 7449927759) (lf 7449927759)) (node (lf 3383707) (lf 8560136028093227171896) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 1116991672560844852) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 1026922976333365306) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532684431) (lf 5682272791614206427148) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 846759197478977558) (lf 2039929) (lf 2039929))) (node (node (lf 10805715087) (lf 1035953267547095140) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1117019159478976608) (lf 12550824083) (lf 12550824083)) (node (lf 1827019) (lf 8560226075896518934540) (lf 1827019) (lf 1827019)) (node (lf 3227925) (lf 6125057710773940551712) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 126450682920988) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 1022405086409916438) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076870068535266394310) (lf 8191201123528620867598) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457357) (lf 8560118002699601379364) (lf 3457357) (lf 3457357))) (node (node (lf 10846892702916925472774) (lf 9371972904725949218860) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 1022424879901212728) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040927409) (lf 7674638249566820237332) (lf 16040927409) (lf 16040927409)) (node (lf 117653515763719) (lf 1153030368875036732) (lf 117653515763719) (lf 117653515763719))))) (node (node (node (node (lf 1138821) (lf 810742499852582956) (lf 8560226106682844512324) (lf 1138821)) (node (lf 11342766245) (lf 95663954690094) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1022435875822960708) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 999880487445446676) (lf 974965) (lf 974965))) (node (node (lf 11476770955) (lf 117656804573260) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 1035930177198932026) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777813) (lf 6789122472035066576908) (lf 1777813) (lf 1777813)) (node (lf 1040507) (lf 6051252716781923729434) (lf 1040507) (lf 1040507))) (node (node (lf 29139004497941) (lf 810742494416699420) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 1022413881831981068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139652943757518) (lf 5903633721598635327502) (lf 139652943757518) (lf 139652943757518)) (node (lf 3309861) (lf 828750296527601696) (lf 3309861) (lf 3309861))) (node (node (lf 1812127759) (lf 139646433230876) (lf 1812127759) (lf 1812127759)) (node (lf 12685058221) (lf 140752723329050) (lf 12685058221) (lf 12685058221)) (node (lf 909421) (lf 1153043559927758862) (lf 909421) (lf 909421)) (node (lf 3391845) (lf 8560118003799113007142) (lf 3391845) (lf 3391845)))) (node (node (node (lf 172037) (lf 810743593928343559) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 8486340042399976734772) (lf 11611234467) (lf 11611234467)) (node (lf 1695947) (lf 140752723886174) (lf 1695947) (lf 1695947)) (node (lf 8121131109) (lf 693636810148102166) (lf 8121131109) (lf 8121131109))) (node (node (lf 95117487743115) (lf 1035941172919189582) (lf 95117487743115) (lf 95117487743115)) (node (lf 11215841098488869093392) (lf 1144050653250650188) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215052822) (lf 747674508118507532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754603065566) (lf 7969786158045244817434) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 2214797335) (lf 95663954444316) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1022413881966198798) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 6125039686479826386958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 1044923081460006944) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777241) (lf 7896017206044386557996) (lf 53328528777241) (lf 53328528777241)) (node (lf 17248428193) (lf 1022420480512458788) (lf 17248428193) (lf 17248428193)) (node (lf 1071986468854513834) (lf 7674539170375017906196) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3424633) (lf 140749300023344) (lf 3424633) (lf 3424633)))) (node (node (node (lf 139271) (lf 837768495663366196) (lf 139271) (lf 139271)) (node (lf 90671650296583557193433100) (lf 1144013269855109172) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465358) (lf 6051198665889813790732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523800663) (lf 1153009475603660822) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 125351037239303) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1117010363385905238) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 8191201122429109239820) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 972862187813453850) (lf 3227913) (lf 3227913))) (node (node (lf 12416458905) (lf 102259682131996) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 1022413882368851988) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892455) (lf 1153012773601722382) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 8560289137286418513952) (lf 3178821) (lf 3178821))) (node (node (lf 99517413499043) (lf 963864884700430380) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 1044959919260631078) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958119) (lf 8560009907512451268628) (lf 1958119) (lf 1958119)) (node (lf 3506559) (lf 7674737348549831868472) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1187973) (lf 1144013270325116980) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 1144016568389828666) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 8191029985643268849676) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872496543863466164280) (lf 7969840199041750106134) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879456909) (lf 1144039658134208517) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 1144050653250650208) (lf 31339638464533) (lf 31339638464533)) (node (lf 14899822746) (lf 1153043559793541132) (lf 14899822746) (lf 14899822746)) (node (lf 3162391) (lf 738678303980027936) (lf 3162391) (lf 3162391))) (node (node (lf 33537319477269) (lf 113256140750876) (lf 33537319477269) (lf 33537319477269)) (node (lf 846779546229620890) (lf 1022418280549646358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500755045) (lf 936826793187852302) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 8191201135623248773156) (lf 3244369) (lf 3244369))) (node (node (lf 11745419427) (lf 9372062976718496792620) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 1022439173552586808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248919785) (lf 1153018271562596372) (lf 17248919785) (lf 17248919785)) (node (lf 126450682527749) (lf 8191327249606954909756) (lf 126450682527749) (lf 126450682527749)))))) (node (node (node (node (node (lf 548869) (lf 136347495137287) (lf 936857579513495614) (lf 548869)) (node (lf 1384489) (lf 9371756733043346669614) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022431477239513148) (lf 1646665) (lf 1646665)) (node (lf 15906513073) (lf 8191183112428646236180) (lf 15906513073) (lf 15906513073))) (node (node (lf 1384593) (lf 963872583764852794) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 963872581281824826) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 6936669403027247153164) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303956185305) (lf 972859988790198294) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1204243) (lf 126452159528965) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 1144039658134405220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 69825498701903) (lf 6124985643284297842702) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473693) (lf 747685503234785312) (lf 3473693) (lf 3473693))) (node (node (lf 10478020865789331144716) (lf 1144027563506122780) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860085) (lf 1022439171270885398) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500738601) (lf 8560172033800502018062) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277145) (lf 7674737337554715590692) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 963864887183458348) (lf 1153040265150922822) (lf 1335431)) (node (lf 12416524453) (lf 963865984212058158) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1022435875957178438) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 8191246162823429537812) (lf 811059) (lf 811059))) (node (node (lf 11476885643) (lf 126450682920965) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 117654187327564) (lf 96218744414351) (lf 96218744414351)) (node (lf 1613973) (lf 7969714092754625363980) (lf 1613973) (lf 1613973)) (node (lf 1711436586065690684) (lf 720660606935629850) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12147925139) (lf 94564442800156) (lf 12147925139) (lf 12147925139)) (node (lf 12416508055) (lf 1022425976460066828) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401457315920) (lf 7969669057857863204878) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440941) (lf 7305757417884556427296) (lf 3440941) (lf 3440941))) (node (node (lf 6375858203) (lf 1117019159478976540) (lf 6375858203) (lf 6375858203)) (node (lf 8523341871) (lf 1022420480244023328) (lf 8523341871) (lf 8523341871)) (node (lf 109412288176133264657432618) (lf 675621312126959636) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424615) (lf 8191237165519779430438) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1351813) (lf 963865983540641797) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 1116991671688069172) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 6493893502061884063756) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114405) (lf 6051252714582900473878) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 117656804655190) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 9150548944137946316878) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415255) (lf 7969786150348663422988) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105593) (lf 7674674281662374150170) (lf 2105593) (lf 2105593))) (node (node (lf 5972893717) (lf 1144009971319816220) (lf 5972893717) (lf 5972893717)) (node (lf 1405189058262794264) (lf 1022425976594284558) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 130307766132901) (lf 7305631307199385174030) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277113) (lf 8560172043696106668064) (lf 3277113) (lf 3277113))) (node (node (lf 11208532131) (lf 9371756731943835041836) (lf 11208532131) (lf 11208532131)) (node (lf 140749837828256) (lf 1022435873675477028) (lf 140749837828256) (lf 140749837828256)) (node (lf 8389500973) (lf 6051252713483388846100) (lf 8389500973) (lf 8389500973)) (node (lf 3391869) (lf 8560226095687728234544) (lf 3391869) (lf 3391869)))) (node (node (node (lf 335889) (lf 98962489376775) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 9371981916323250487348) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 666609714825691148) (lf 114912858267791) (lf 114912858267791)) (node (lf 2040055) (lf 8191102048734865047574) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 136348502524000) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 9150621006130030886998) (lf 12550840499) (lf 12550840499)) (node (lf 12691900407449987383320) (lf 999876089398935564) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244301) (lf 7969930273233320935450) (lf 3244301) (lf 3244301))) (node (node (lf 3959644179) (lf 1035930175722176540) (lf 3959644179) (lf 3959644179)) (node (lf 34638710399003) (lf 1022425976996937748) (lf 34638710399003) (lf 34638710399003)) (node (lf 108203214782563297027211302) (lf 8191147080333092323342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 6936768495413189017636) (lf 3162439) (lf 3162439))) (node (node (lf 125906229502117) (lf 1026915279752134700) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1022424879364341808) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 7231862348601457147924) (lf 16040911055) (lf 16040911055)) (node (lf 94560953008135) (lf 8191327247407931654200) (lf 94560953008135) (lf 94560953008135))))) (node (node (node (node (lf 548871) (lf 8321728519) (lf 140751447654462) (lf 548871)) (node (lf 7046766631) (lf 837765194645454894) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 140752723607612) (lf 7047028807) (lf 7047028807)) (node (lf 17248690353) (lf 7674692292762348781588) (lf 17248690353) (lf 17248690353))) (node (node (lf 1646761) (lf 1116994971095728186) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 1035930175722487866) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 7969687071156861091852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445854497302812360920) (lf 8191246163922941165590) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094675) (lf 136348368339064) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 1022395190134030348) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376054863) (lf 7231790287708884205582) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 792721499508572192) (lf 3408159) (lf 3408159))) (node (node (lf 6375612443) (lf 1117010363385823260) (lf 6375612443) (lf 6375612443)) (node (lf 33538661785629) (lf 1022418280818081818) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257865) (lf 1153030365788028942) (lf 15638257865) (lf 15638257865)) (node (lf 3375457) (lf 8191327236412815376420) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 1026915279751708679) (lf 1153040265822011472) (lf 1597579)) (node (lf 15637881001) (lf 95665833902126) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 1022439175163199568) (lf 15638143177) (lf 15638143177)) (node (lf 2007219) (lf 1153035863748902932) (lf 2007219) (lf 2007219))) (node (node (lf 42334217674763) (lf 139646903238732) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781442908838841073806) (lf 136347495694412) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 6936714439023520940044) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902398014) (lf 8191075029336124031002) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777027746147745798) (lf 94566321848348) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577257623) (lf 1044959917515800588) (lf 16577257623) (lf 16577257623)) (node (lf 827491) (lf 5903651735997144842254) (lf 827491) (lf 827491)) (node (lf 3178801) (lf 8560136014899087638560) (lf 3178801) (lf 3178801))) (node (node (lf 6375858191) (lf 1144050653250650140) (lf 6375858191) (lf 6375858191)) (node (lf 17248526521) (lf 1022435873407041568) (lf 17248526521) (lf 17248526521)) (node (lf 1941675) (lf 6125012668180596998164) (lf 1941675) (lf 1941675)) (node (lf 3359083) (lf 6936804530807277813808) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 95663954444295) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 927840487606960180) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 7305550241306580729868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443547829) (lf 6936696430122569564182) (lf 16443547829) (lf 16443547829))) (node (node (lf 113811198713999) (lf 1035945570965700694) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 1117005965339394126) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568621101254) (lf 6936804511016068513804) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3416479) (lf 7231970438291049119770) (lf 3416479) (lf 3416479))) (node (node (lf 10268893333) (lf 963869282075574300) (lf 10268893333) (lf 10268893333)) (node (lf 1515689) (lf 1044959917650018318) (lf 1515689) (lf 1515689)) (node (lf 134706081079461) (lf 8560009904213916385294) (lf 134706081079461) (lf 134706081079461)) (node (lf 3391803) (lf 7969930276531855818784) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 8486340038001930223660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1022413883576811558) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 6936696429023057936404) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 7674692312553558081592) (lf 3506557) (lf 3506557)))) (node (node (node (lf 598057) (lf 1035926879268028468) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 927843783054819386) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439694991) (lf 8191020978444014092300) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577781975) (lf 6936804516513626652694) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 139646433230855) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 1117018059967332448) (lf 1466531) (lf 1466531)) (node (lf 16711885001) (lf 8191246158425383026700) (lf 16711885001) (lf 16711885001)) (node (lf 3162383) (lf 8191327230915257237530) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 117653516156956) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 1044959918052671508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128108608413863) (lf 8191183109130111352846) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 8560081973902582349860) (lf 3342663) (lf 3342663))) (node (node (lf 8412526040113556504708) (lf 8486529189186280128556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 140752723509296) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040714415) (lf 6789194534027151147028) (lf 16040714415) (lf 16040714415)) (node (lf 98959536390151) (lf 140750105329724) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 286739) (lf 139646432673799) (lf 140752387293246) (lf 286739)) (node (lf 3825606697) (lf 837765196524503086) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 127558583386174) (lf 5973352521) (lf 5973352521)) (node (lf 1153052362329948336) (lf 1153024868632461332) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1812045835) (lf 1144016568389681159) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 8486529196882861523002) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912791167120) (lf 6051252709085342334988) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445854497302006923448) (lf 1153040261929697302) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12013756563) (lf 139646903238780) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 1022405085738827788) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114587351) (lf 8559955861018387841038) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 8560081971703559094304) (lf 3195173) (lf 3195173))) (node (node (lf 4228128783) (lf 126450683084828) (lf 4228128783) (lf 4228128783)) (node (lf 12685107381) (lf 1022431474957811738) (lf 12685107381) (lf 12685107381)) (node (lf 16712016073) (lf 8191327224318187470862) (lf 16712016073) (lf 16712016073)) (node (lf 3490145) (lf 8191147093527231856678) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 94566926483500) (lf 1153049062854688862) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 837768491838160948) (lf 3959791659) (lf 3959791659)) (node (lf 5167996995) (lf 1044959922616074328) (lf 5167996995) (lf 5167996995)) (node (lf 135256306630834) (lf 5903651740395191353366) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 81000833945388945089052676) (lf 113258758144078) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 126452159529036) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 7969732107153134878732) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118878) (lf 747682204699901978) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 963853893275631750) (lf 95662612267036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107986675349635222) (lf 1022401787338113038) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859779) (lf 7969687072256372719630) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 936836688792502304) (lf 3309873) (lf 3309873))) (node (node (lf 6509830173) (lf 8412499018511429255212) (lf 6509830173) (lf 6509830173)) (node (lf 12416589985) (lf 1022408385884373028) (lf 12416589985) (lf 12416589985)) (node (lf 1859787) (lf 693635710636474388) (lf 1859787) (lf 1859787)) (node (lf 3252619) (lf 8191201142220318539824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 1144009971319816197) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1035926877187604532) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 8559928838321111941132) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121147495) (lf 7969714098252183502870) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842263877932630150) (lf 1144031962022789206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450153) (lf 9371981930616901648462) (lf 1450153) (lf 1450153)) (node (lf 1108007568553853078) (lf 846753699920838668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3383707) (lf 8560136011600552755226) (lf 3383707) (lf 3383707))) (node (node (lf 10805780629) (lf 1116991671687872540) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 1022405086275698708) (lf 12416622761) (lf 12416622761)) (node (lf 9003074085041039229092) (lf 6936723447322287325198) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162431) (lf 8191327234213792120864) (lf 3162431) (lf 3162431))) (node (node (lf 88253503491431971867082756) (lf 1116987273641558060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 1022425978204897318) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735119) (lf 7674566191972782178324) (lf 8523735119) (lf 8523735119)) (node (lf 3408255) (lf 1153024871048380472) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1253511) (lf 1116991671687872519) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 1035930175722324026) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491791) (lf 5903633720499123699724) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528440164409) (lf 7231970436092025864214) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11879456911) (lf 1117018060839911524) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 126452159529056) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 1153035863212032012) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 6493992592248802672672) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025429) (lf 8322121756) (lf 33537051025429) (lf 33537051025429)) (node (lf 103366643826858) (lf 1022407285433204758) (lf 103366643826858) (lf 103366643826858)) (node (lf 9076870068535266394278) (lf 1153024868229808142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359055) (lf 846766894060372004) (lf 3359055) (lf 3359055))) (node (node (lf 10847144904496058220550) (lf 1035922480617537580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486173379) (lf 1022425979412856888) (lf 127007486173379) (lf 127007486173379)) (node (lf 17248936145) (lf 7969786154746709934100) (lf 17248936145) (lf 17248936145)) (node (lf 6442680327) (lf 7969930291925018607676) (lf 6442680327) (lf 6442680327))))) (node (node (node (node (lf 1204357) (lf 837764097616855084) (lf 8560262135479863541828) (lf 1204357)) (node (lf 11879653543) (lf 95665833738286) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1022439174357893188) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 1044916484390240276) (lf 958547) (lf 958547))) (node (node (lf 13624254603) (lf 8926265420) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9371981919621785370682) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449541) (lf 6936696424625011425292) (lf 16443449541) (lf 16443449541)) (node (lf 1007675) (lf 6125039693076896153626) (lf 1007675) (lf 1007675))) (node (node (lf 83417800140907063963435012) (lf 837764092583575580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 1022418279878557708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690018385) (lf 6789077437138304417806) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 7674674284960909033504) (lf 3162407) (lf 3162407))) (node (node (lf 4228079639) (lf 1035953265466703900) (lf 4228079639) (lf 4228079639)) (node (lf 103916332548268) (lf 1022407286104293408) (lf 103916332548268) (lf 103916332548268)) (node (lf 893003) (lf 1153049057485979662) (lf 893003) (lf 893003)) (node (lf 3424613) (lf 846767993571999782) (lf 3424613) (lf 3424613)))) (node (node (node (lf 303109) (lf 837765192095219717) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 9150422829054728552500) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 140753059471464) (lf 13893197963) (lf 13893197963)) (node (lf 8121131061) (lf 7674539171474529533974) (lf 8121131061) (lf 8121131061))) (node (node (lf 774698310208405636) (lf 113258624155726) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369121227842846736) (lf 139646433460300) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881991) (lf 8191102043237306908684) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204243271902) (lf 8191147086930162090010) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3825410071) (lf 1026916379263352860) (lf 3825410071) (lf 3825410071)) (node (lf 66524279119913) (lf 1022418280012775438) (lf 66524279119913) (lf 66524279119913)) (node (lf 107598678076773038304280644) (lf 6493974567954688507918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 140748226281504) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777233) (lf 810742497369554988) (lf 53328528777233) (lf 53328528777233)) (node (lf 103366442483872) (lf 124805576114212) (lf 103366442483872) (lf 103366442483872)) (node (lf 1941613) (lf 7969687075554907602964) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 7674737344151785357360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 204807) (lf 98964972601396) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 9150611980239078457396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929432590) (lf 6124985642184786214924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798679) (lf 6789140491931134230550) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973581) (lf 126450683084805) (lf 1140973581) (lf 1140973581)) (node (lf 3557187603) (lf 117656066457686) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769369) (lf 8560136003903971360780) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 999883785980330010) (lf 3260681) (lf 3260681))) (node (node (lf 14563942553) (lf 927843783054671900) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 1022418280415428628) (lf 136901614280857) (lf 136901614280857)) (node (lf 57731273252903) (lf 6936768483318561112078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 1153043561135718432) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565667) (lf 8412679162496524402732) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 140752723427366) (lf 15369543875) (lf 15369543875)) (node (lf 2089199) (lf 1153009475469443092) (lf 2089199) (lf 2089199)) (node (lf 3539327) (lf 8191246182614638837816) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1253509) (lf 1144013269854748679) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 927843784262795322) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 5903651734897633214476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872496543863466033208) (lf 8191201127926667378710) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940557) (lf 1144039658604183652) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 139646433460320) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826911) (lf 5534689832924518449166) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7674584212968361459744) (lf 3211543) (lf 3211543))) (node (node (lf 33537319477261) (lf 1026933971449659420) (lf 33537319477261) (lf 33537319477261)) (node (lf 102816283967642) (lf 1022424877619511318) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273498665) (lf 972855590743687182) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342673) (lf 1153024869706203172) (lf 3342673) (lf 3342673))) (node (node (lf 127005338427555) (lf 1144008871808827436) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 1044959920468590648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709713) (lf 6936804515414115024916) (lf 15906709713) (lf 15906709713)) (node (lf 126452763508764) (lf 1153040264479834172) (lf 126452763508764) (lf 126452763508764)))))) (node (node (node (node (node (lf 90119) (lf 136348502523932) (lf 999907975236206654) (lf 90119)) (node (lf 2751782949) (lf 837765193303277614) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022435875286089788) (lf 4899528773) (lf 4899528773)) (node (lf 17248886993) (lf 1153022669609173012) (lf 17248886993) (lf 17248886993))) (node (node (lf 1646737) (lf 102261024309255) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 8486466146488078221370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 693631312589963276) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 999881586957074454) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 126452763689062) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1117019159747559526) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510338127) (lf 6789068429939049660430) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 8191102054232423186464) (lf 3490077) (lf 3490077))) (node (node (lf 2214813719) (lf 117654187327516) (lf 2214813719) (lf 2214813719)) (node (lf 33539064438813) (lf 1044959918186889238) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196222757233557544) (lf 1153029266276384782) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293529) (lf 8191246171619522560036) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597575) (lf 94566926254124) (lf 8560289158177139441734) (lf 1597575)) (node (lf 15637749925) (lf 9150548926545760272430) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1022439174492110918) (lf 15638012101) (lf 15638012101)) (node (lf 679987) (lf 7969930269934786052116) (lf 679987) (lf 679987))) (node (node (lf 13624369291) (lf 126452763508812) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 1035945568885194828) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007189) (lf 8191075021639542636556) (lf 2007189) (lf 2007189)) (node (lf 2089087) (lf 7305631313796454940698) (lf 2089087) (lf 2089087))) (node (node (lf 12147957909) (lf 1026915279751708700) (lf 12147957909) (lf 12147957909)) (node (lf 16577405095) (lf 1022431474018287628) (lf 16577405095) (lf 16577405095)) (node (lf 1585320401457315872) (lf 8191029986742780477454) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 7674692299359418548256) (lf 3457325) (lf 3457325))) (node (node (lf 4228046863) (lf 126452159528988) (lf 4228046863) (lf 4228046863)) (node (lf 1432213954964701230) (lf 1022424878290599968) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1958125) (lf 8191029990041315360788) (lf 1958125) (lf 1958125)) (node (lf 3457383) (lf 8191246172719034187814) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1613957) (lf 963865983540641799) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 98964368621620) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 6789041407241773760524) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2040053) (lf 6125039690877872898070) (lf 2040053) (lf 2040053))) (node (node (lf 5301985295) (lf 1026938371710943318) (lf 5301985295) (lf 5301985295)) (node (lf 11879702673) (lf 963883578277150798) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 8191147079233580695564) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 8191183115727181119514) (lf 3195139) (lf 3195139))) (node (node (lf 3825475609) (lf 837768490630152220) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1022431474152505358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 134705812644037) (lf 7674566188674247294990) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309881) (lf 7674737335355692335136) (lf 3309881) (lf 3309881))) (node (node (lf 11476967587) (lf 837764093791649836) (lf 11476967587) (lf 11476967587)) (node (lf 1153024871049330848) (lf 1022439172210409508) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 7315497005) (lf 6125039689778361270292) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 8191327243009885143088) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 1026919680013271092) (lf 598033) (lf 598033)) (node (lf 103915460059301) (lf 1116991671956865076) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945487) (lf 7231790286609372577804) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114783975) (lf 6936768487716607623190) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 8926494816) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1117010363654537302) (lf 12148170915) (lf 12148170915)) (node (lf 14564384969) (lf 1044912086343729164) (lf 14564384969) (lf 14564384969)) (node (lf 3260685) (lf 8191291202118238208026) (lf 3260685) (lf 3260685))) (node (node (lf 12550627475) (lf 1116994970222805020) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 1022431474555158548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 131407277777095) (lf 1153018271159943182) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 792723698531827748) (lf 3211591) (lf 3211591))) (node (node (lf 6641602578041397330052) (lf 1116987273641721900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 1022431476434206768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 7674584206371291693076) (lf 16040911023) (lf 16040911023)) (node (lf 95666437472284) (lf 1153043562746331192) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 155659) (lf 9060712476) (lf 999917870841004094) (lf 155659)) (node (lf 3288670245) (lf 8412553062806469427246) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 124807723647038) (lf 5436416069) (lf 5436416069)) (node (lf 1153052362330144976) (lf 7969840197942238478356) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7379454317793767374980) (lf 102263507877946) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1116994970223116346) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632502259728) (lf 8191048000041778364428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445854497302812360888) (lf 1153030366324899862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 1144050653720461432) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1022398488668962828) (lf 103916265447573) (lf 103916265447573)) (node (lf 8523604055) (lf 7305577264003856629774) (lf 8523604055) (lf 8523604055)) (node (lf 3211553) (lf 7674638256163890004000) (lf 3211553) (lf 3211553))) (node (node (lf 2214780943) (lf 117656066375708) (lf 2214780943) (lf 2214780943)) (node (lf 68723570810925) (lf 1022420479841370138) (lf 68723570810925) (lf 68723570810925)) (node (lf 16712016101) (lf 7969930266636251168782) (lf 16712016101) (lf 16712016101)) (node (lf 3408225) (lf 1153040262869221412) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 1035922479140667397) (lf 8560289163674697580624) (lf 1335443)) (node (lf 8560118009301034123428) (lf 1144009971320225838) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 1044959922079203408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2023651) (lf 8191327227616722354196) (lf 2023651) (lf 2023651))) (node (node (lf 42334217707533) (lf 139647037456460) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071953480082866318) (lf 139646433230924) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 52232775721031) (lf 738667308863750156) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544365527102) (lf 8560009910810986151962) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893331) (lf 1144008871808172060) (lf 10268893331) (lf 10268893331)) (node (lf 101167016493206) (lf 140752723214348) (lf 101167016493206) (lf 101167016493206)) (node (lf 843875) (lf 6125012664882062114830) (lf 843875) (lf 843875)) (node (lf 3211569) (lf 1153024869437767712) (lf 3211569) (lf 3211569))) (node (node (lf 10551960966120767406094) (lf 139646433460252) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12685025441) (lf 1022439171941974048) (lf 12685025441) (lf 12685025441)) (node (lf 1958115) (lf 6493947549655459119124) (lf 1958115) (lf 1958115)) (node (lf 3457387) (lf 7674674293757002055728) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 1026916381478387758) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 963869282746941492) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 7674485122781442850828) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 720658407912374294) (lf 2007221) (lf 2007221))) (node (node (lf 113811198697611) (lf 1035945571099918422) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686289) (lf 113258019946574) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962077846) (lf 828739301411323916) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3449251) (lf 7674692296060883664922) (lf 3449251) (lf 3449251))) (node (node (lf 10805780631) (lf 98962489376796) (lf 10805780631) (lf 10805780631)) (node (lf 1515673) (lf 140752723230734) (lf 1515673) (lf 1515673)) (node (lf 130307497435301) (lf 1153009475066789902) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473723) (lf 8191291205416773091360) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 837764097012875308) (lf 1351717) (lf 1351717)) (node (lf 1017924579749298371) (lf 1022420480646676518) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1957999) (lf 720657308400746516) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 7969840217733447778360) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605869320014184452) (lf 1035926877187244039) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 963872580610654266) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491847) (lf 8559955859918876213260) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023655) (lf 828744798969462806) (lf 2023655) (lf 2023655))) (node (node (lf 5436219409) (lf 139647037456480) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 125352647884896) (lf 1466515) (lf 1466515)) (node (lf 16711884953) (lf 7969930265536739541004) (lf 16711884953) (lf 16711884953)) (node (lf 3178773) (lf 1153040262198132762) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 6443073564) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124557991190806554) (lf 140752723279892) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131407143297191) (lf 1153022669206519822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 828752495550857252) (lf 3375437) (lf 3375437))) (node (node (lf 8412526040113757855876) (lf 9150611975841031946284) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393167559) (lf 1022420481854636088) (lf 118211393167559) (lf 118211393167559)) (node (lf 17248936169) (lf 6936768486617095995412) (lf 17248936169) (lf 17248936169)) (node (lf 98965106622492) (lf 7969876248729490063420) (lf 98965106622492) (lf 98965106622492))))) (node (node (node (node (lf 548883) (lf 139647037456412) (lf 8191246189211708604484) (lf 548883)) (node (lf 7046832169) (lf 9371783754641110941742) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1022425980218163268) (lf 7047094345) (lf 7047094345)) (node (lf 1153052362061512880) (lf 882786895388983316) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 9597722763) (lf 113258623778892) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 9371972912422530613306) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777861) (lf 6125039685380314759180) (lf 1777861) (lf 1777861)) (node (lf 9445854496202495295672) (lf 8560289131788860375062) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 801725406134829203) (lf 139646433460231) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 6936804533563976614036) (lf 1022407284762116108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114587343) (lf 1153002877996924942) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 1153018272367902752) (lf 3227941) (lf 3227941))) (node (node (lf 6375612431) (lf 136347495694364) (lf 6375612431) (lf 6375612431)) (node (lf 12685107373) (lf 1022435873004388378) (lf 12685107373) (lf 12685107373)) (node (lf 16712016041) (lf 1153040261392826382) (lf 16712016041) (lf 16712016041)) (node (lf 3514795) (lf 8560081975002093977638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 1144008872278605868) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 7600896326860307644468) (lf 3959808043) (lf 3959808043)) (node (lf 5167996939) (lf 140752723837016) (lf 5167996939) (lf 5167996939)) (node (lf 2007157) (lf 6789095455934860443670) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 1026933973664432206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 1144040757645852748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 8191093036038052151308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754603131118) (lf 8191102050933888303130) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1253401) (lf 927837185984806940) (lf 1253401) (lf 1253401)) (node (lf 135252279607446) (lf 1022405085873045518) (lf 135252279607446) (lf 135252279607446)) (node (lf 1859747) (lf 8191048001141289992206) (lf 1859747) (lf 1859747)) (node (lf 3326257) (lf 972865486348337184) (lf 3326257) (lf 3326257))) (node (node (lf 6509830169) (lf 783720901484331052) (lf 6509830169) (lf 6509830169)) (node (lf 17248493745) (lf 1022413883442593828) (lf 17248493745) (lf 17248493745)) (node (lf 1859755) (lf 7231817312605183361044) (lf 1859755) (lf 1859755)) (node (lf 3375481) (lf 1153024870511509552) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 1144009971790233646) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 1116991671688233012) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 5682263784414951669772) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121147479) (lf 8191075027137100775446) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190414786694) (lf 1144031962157006934) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450129) (lf 9372062995410194464846) (lf 1450129) (lf 1450129)) (node (lf 1777753) (lf 7674692288364302270476) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1153024869035114522) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 98964368424988) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1022407285298987028) (lf 12416622745) (lf 12416622745)) (node (lf 9003056068993060733092) (lf 7305658328797149446158) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 8560262115688654241824) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 927836089560449068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 1022431475763118118) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523735087) (lf 7969714097152671875092) (lf 8523735087) (lf 8523735087)) (node (lf 3441023) (lf 999900278654746680) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1384583) (lf 1116991672695062580) (lf 1384583) (lf 1384583)) (node (lf 130304812884133) (lf 1116994970222952506) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297862) (lf 6936651388628737638412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500640313) (lf 7305757412386998288406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14026940559) (lf 1117018059967332359) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 1144040757645852768) (lf 33538930286629) (lf 33538930286629)) (node (lf 1663131) (lf 8191327223218675843084) (lf 1663131) (lf 1663131)) (node (lf 3293461) (lf 6789140497428692369440) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025421) (lf 139646433067036) (lf 33537051025421) (lf 33537051025421)) (node (lf 103366643826842) (lf 1022408384944848918) (lf 103366643826842) (lf 103366643826842)) (node (lf 9076870067985174806694) (lf 882783596854099982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457359) (lf 7674692301558441803812) (lf 3457359) (lf 3457359))) (node (node (lf 10847144907794660253702) (lf 9371981911925203976236) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023044291) (lf 1022431476971077688) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248936113) (lf 8191147083631627206676) (lf 17248936113) (lf 17248936113)) (node (lf 9060483100) (lf 8191291220809935880252) (lf 9060483100) (lf 9060483100))))) (node (node (node (node (lf 1335429) (lf 94566926090284) (lf 8191291226307494019142) (lf 1335429)) (node (lf 12416524455) (lf 7896134300734210031662) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1044959921273897028) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 140747420975124) (lf 958515) (lf 958515))) (node (node (lf 10403045515) (lf 6443073543) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 9372062984415078187066) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564237461) (lf 720652910354235404) (lf 14564237461) (lf 14564237461)) (node (lf 1711436586065756268) (lf 6493974574551758274586) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10182728842672787832836) (lf 94563100622876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 1022420478901846028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690018337) (lf 6936651389728249266190) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 7969822190140798730272) (lf 3211559) (lf 3211559))) (node (node (lf 6375563287) (lf 1117018059967332380) (lf 6375563287) (lf 6375563287)) (node (lf 4228341807) (lf 1022408385615937568) (lf 4228341807) (lf 4228341807)) (node (lf 892971) (lf 5903633724897170210836) (lf 892971) (lf 892971)) (node (lf 3457381) (lf 1153024869840420902) (lf 3457381) (lf 3457381)))) (node (node (node (lf 565253) (lf 837765197128482862) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 837768495059386420) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 5903597691702104670220) (lf 1663171) (lf 1663171)) (node (lf 8389566565) (lf 7969687076654419230742) (lf 8389566565) (lf 8389566565))) (node (node (lf 79174300680324) (lf 1144027563976278094) (lf 79174300680324) (lf 79174300680324)) (node (lf 1369121227708629008) (lf 963883576398102606) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653084887) (lf 6936768482219049484300) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249067257) (lf 1153018271965249562) (lf 17249067257) (lf 17249067257))) (node (node (lf 5972893719) (lf 1035923578652311580) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119897) (lf 1022420479036063758) (lf 66524279119897) (lf 66524279119897)) (node (lf 107598678076773038304280612) (lf 6789122473134578204686) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178809) (lf 7305793446681575456800) (lf 3178809) (lf 3178809))) (node (node (lf 10625756950164750401552) (lf 8412526040109193527340) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140750106329264) (lf 1022424878559035428) (lf 140750106329264) (lf 140750106329264)) (node (lf 8389501029) (lf 8191048004439824875540) (lf 8389501029) (lf 8389501029)) (node (lf 3187075) (lf 8191246178216592326704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 335879) (lf 927840488210939956) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651596) (lf 9371972909123995729972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 6493920523659648335884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114800375) (lf 6936714444521079078934) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731791) (lf 126452763508832) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 1144031961552781398) (lf 3959840803) (lf 3959840803)) (node (lf 12691792317210438467608) (lf 1153024868095590412) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293449) (lf 140747823628314) (lf 3293449) (lf 3293449))) (node (node (lf 14564139161) (lf 963872580610506780) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 1022420479438716948) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563847118798918) (lf 792711603903922190) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 6936723459416915230756) (lf 3227973) (lf 3227973))) (node (node (lf 125906229436579) (lf 9150548925446248644652) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 1022418282294476848) (lf 15369576645) (lf 15369576645)) (node (lf 1958095) (lf 6493992585651732906004) (lf 1958095) (lf 1958095)) (node (lf 95666437472263) (lf 7969930289725995352120) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 1384581) (lf 102259682131973) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 8486430117691059191866) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 6125012663782550487052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775456473) (lf 8560136009401529499670) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879587985) (lf 1144039658134208519) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 9371981942711529554020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690001999) (lf 5682263785514463297550) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 7969732118148251156512) (lf 3277079) (lf 3277079))) (node (node (lf 33537050976269) (lf 1035941170838618140) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 1022425977131155478) (lf 1548349) (lf 1548349)) (node (lf 66527500755017) (lf 999877188910563342) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424599) (lf 999889283538468900) (lf 3424599) (lf 3424599))) (node (node (lf 15503515811) (lf 6862999539014284247086) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 140752723574840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709681) (lf 828743699457835028) (lf 15906709681) (lf 15906709681)) (node (lf 126450682527751) (lf 1153043563014766652) (lf 126450682527751) (lf 126450682527751)))))) (node (node (node (node (node (lf 155655) (lf 8321728517) (lf 972891874627551294) (lf 155655)) (node (lf 3288670247) (lf 7600896323561772761134) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1022439173821022268) (lf 5436416071) (lf 5436416071)) (node (lf 17248886961) (lf 846758097967349780) (lf 17248886961) (lf 17248886961))) (node (node (lf 1384601) (lf 1026922978548154426) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 9150548933142830039098) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 7305604284502109274124) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303956054201) (lf 140747555192854) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812111379) (lf 1144040757645852677) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 1144040757646032998) (lf 103915996995733) (lf 103915996995733)) (node (lf 8523620447) (lf 6936642382528994508814) (lf 8523620447) (lf 8523620447)) (node (lf 3522845) (lf 6789194540624220913696) (lf 3522845) (lf 3522845))) (node (node (lf 2214813711) (lf 1026938369496236060) (lf 2214813711) (lf 2214813711)) (node (lf 68723570860077) (lf 1022405086678351898) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257893) (lf 7969885230639977381902) (lf 15638257893) (lf 15638257893)) (node (lf 3342681) (lf 8191291207615796346916) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204363) (lf 94564442800135) (lf 1153043563685855302) (lf 1204363)) (node (lf 12416589993) (lf 9371909855430677545006) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1044959921408114758) (lf 14564335817) (lf 14564335817)) (node (lf 2023669) (lf 8191291198819703324692) (lf 2023669) (lf 2023669))) (node (node (lf 7453250302387237781643) (lf 136348368306252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792729753094504590) (lf 117656066375756) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443285653) (lf 8560009903114404757516) (lf 16443285653) (lf 16443285653)) (node (lf 14093884496544902529118) (lf 7674566195271317061658) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810731505810817156) (lf 1035922479140667420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 1022435872064864268) (lf 16577405079) (lf 16577405079)) (node (lf 1585320401457250336) (lf 8559964868217642598414) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 7969840204539308245024) (lf 3522861) (lf 3522861))) (node (node (lf 6375530511) (lf 1144040757645852700) (lf 6375530511) (lf 6375530511)) (node (lf 12685090993) (lf 1022425977802244128) (lf 12685090993) (lf 12685090993)) (node (lf 1941731) (lf 5903651739295679725588) (lf 1941731) (lf 1941731)) (node (lf 3260777) (lf 8191291208715307974694) (lf 3260777) (lf 3260777)))) (node (node (node (lf 122887) (lf 95663954444293) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 927840485727911988) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 6936615359831718608908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712114357) (lf 6493974572352735019030) (lf 16712114357) (lf 16712114357))) (node (node (lf 81605370723237347941498886) (lf 1026938371845161046) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450159) (lf 9371909873022863589454) (lf 1450159) (lf 1450159)) (node (lf 135804653068439) (lf 8560081960708442816524) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 1153022670011826202) (lf 3227907) (lf 3227907))) (node (node (lf 5972959257) (lf 98961147199516) (lf 5972959257) (lf 5972959257)) (node (lf 1515701) (lf 1022435872199081998) (lf 1515701) (lf 1515701)) (node (lf 134705812644005) (lf 7969714093854136991758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326265) (lf 8191246169420499304480) (lf 3326265) (lf 3326265))) (node (node (lf 12013838499) (lf 837764095133827116) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1044959919126413348) (lf 4765294659) (lf 4765294659)) (node (lf 1941733) (lf 6493974571253223391252) (lf 1941733) (lf 1941733)) (node (lf 3441021) (lf 1153043562209460272) (lf 3441021) (lf 3441021)))) (node (node (node (lf 335897) (lf 1026919677798285319) (lf 335897) (lf 335897)) (node (lf 95119232770189) (lf 9372062981116543303732) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439695047) (lf 7674512144379207122956) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114783959) (lf 8191147084731138834454) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957261) (lf 8322285575) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 9372062999808240975958) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 140746884104204) (lf 16711885015) (lf 16711885015)) (node (lf 3293453) (lf 8560226083593100328986) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 102262903357468) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1022435872601735188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407277777063) (lf 6936804512115580141582) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 7674638258362913259556) (lf 3260743) (lf 3260743))) (node (node (lf 8412490009117514285188) (lf 94566322274348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1022435874480783408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718415) (lf 747678906165018644) (lf 17114718415) (lf 17114718415)) (node (lf 98959536390149) (lf 999902477678002236) (lf 98959536390149) (lf 98959536390149))))) (node (node (node (node (lf 286731) (lf 139646432673797) (lf 140751984590910) (lf 286731)) (node (lf 3825541157) (lf 8486340039101441851438) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 124808529051710) (lf 5973286981) (lf 5973286981)) (node (lf 1153052362330144944) (lf 8191201126827155750932) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1138699) (lf 1144016568389681157) (lf 1138699) (lf 1138699)) (node (lf 61027123601455) (lf 102262903668794) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027448521) (lf 8559982881516640485388) (lf 14027448521) (lf 14027448521)) (node (lf 9445854497302812229816) (lf 8191291199919214952470) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403111059) (lf 1144050653250650119) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1022399588180606988) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523604047) (lf 7969660050658608447502) (lf 8523604047) (lf 8523604047)) (node (lf 3244321) (lf 7969786161343779700768) (lf 3244321) (lf 3244321))) (node (node (lf 4228128791) (lf 1144031961552699420) (lf 4228128791) (lf 4228128791)) (node (lf 68723570810909) (lf 1022424877887946778) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241481) (lf 8191291195521168441358) (lf 15638241481) (lf 15638241481)) (node (lf 3440993) (lf 6789194543922755797030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 1035922481221517356) (lf 1153043564356943952) (lf 1597587)) (node (lf 1400875) (lf 9372062977818008420398) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 140752723771472) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 1153040261795479572) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 963883579015348302) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953480082833550) (lf 125352647884876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232775720983) (lf 7231862344203410636812) (lf 52232775720983) (lf 52232775720983)) (node (lf 115457101795695841518534718) (lf 1153009475872096282) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429659287) (lf 810743593928343580) (lf 14429659287) (lf 14429659287)) (node (lf 135252279705766) (lf 1022398488803180558) (lf 135252279705766) (lf 135252279705766)) (node (lf 1876195) (lf 6936669404126758780942) (lf 1876195) (lf 1876195)) (node (lf 3244337) (lf 882793492458749984) (lf 3244337) (lf 3244337))) (node (node (lf 10551960982613844508686) (lf 6641611587432091074604) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 17248526513) (lf 1044959918857977888) (lf 17248526513) (lf 17248526513)) (node (lf 1958091) (lf 6789095454835348815892) (lf 1958091) (lf 1958091)) (node (lf 3285391) (lf 8560118009296671146032) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1171591) (lf 1035923578652311557) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 9150548929844295155764) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784583) (lf 7969633027961332547596) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023543) (lf 7305631311597431685142) (lf 2023543) (lf 2023543))) (node (node (lf 783705509597364358) (lf 1117010364258517078) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450157) (lf 1144027563506270286) (lf 1450157) (lf 1450157)) (node (lf 1108007568621101206) (lf 8191183108030599725068) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3482023) (lf 7969840201240773361690) (lf 3482023) (lf 3482023))) (node (node (lf 12416393367) (lf 1026919677798285340) (lf 12416393367) (lf 12416393367)) (node (lf 2039993) (lf 1022399588717477908) (lf 2039993) (lf 2039993)) (node (lf 134705543946405) (lf 7305649321597894688782) (lf 134705543946405) (lf 134705543946405)) (node (lf 3506491) (lf 8560226086891635212320) (lf 3506491) (lf 3506491))) (node (node (lf 55528357437477) (lf 9371783753541599313964) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 124805710331942) (lf 1613893) (lf 1613893)) (node (lf 8523735143) (lf 7231844334202947633172) (lf 8523735143) (lf 8523735143)) (node (lf 3359103) (lf 8191201146618365050936) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1106053) (lf 1116991671687872517) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 102261024456762) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439662223) (lf 1153002877862707212) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023639) (lf 8191183113528157863958) (lf 2023639) (lf 2023639))) (node (node (lf 9731956877) (lf 1035953265466703877) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1144039658134208608) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962432152) (lf 8191291194421656813580) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195157) (lf 1153043560733065242) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477275) (lf 125351037075484) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399648923) (lf 1022401787874983958) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805189808295) (lf 846754799432466446) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 7674674287159932289060) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 1026915281362780204) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 124806918291512) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927441) (lf 792714902438805524) (lf 16040927441) (lf 16040927441)) (node (lf 9060319260) (lf 1153029269363392572) (lf 9060319260) (lf 9060319260))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720902088310828) (lf 7969930296323065118788) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 963865983540887598) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1022431477776384068) (lf 7047159881) (lf 7047159881)) (node (lf 1153051262549885104) (lf 936830091722735636) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10403029131) (lf 113258757996620) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 9150620990736868098106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2007257) (lf 6493974566855176880140) (lf 2007257) (lf 2007257)) (node (lf 1024123) (lf 1153043560464629782) (lf 1024123) (lf 1024123))) (node (node (lf 1220629) (lf 783720896249823260) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1022408384273760268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699579599) (lf 5682272792713718054926) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260709) (lf 6936804522011184791584) (lf 3260709) (lf 3260709))) (node (node (lf 6375858209) (lf 8322285596) (lf 6375858209) (lf 6375858209)) (node (lf 103916399665325) (lf 1044959918455324698) (lf 103916399665325) (lf 103916399665325)) (node (lf 9150634525732254580904) (lf 8560289127390813863950) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375461) (lf 1153018272770555942) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106501) (lf 810743599364210734) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 837768493180338228) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 1044959923018727518) (lf 13893198019) (lf 13893198019)) (node (lf 8389599349) (lf 6936669408524805292054) (lf 8389599349) (lf 8389599349))) (node (node (lf 81000834017453136398098436) (lf 1035941170838618117) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1369121227842879528) (lf 136347764326476) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 103367511432038939215151126) (lf 1153011673955860492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754603131102) (lf 6936768489915630878746) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 1677910037) (lf 963865983540641820) (lf 1677910037) (lf 1677910037)) (node (lf 135251876954262) (lf 1022407284896333838) (lf 135251876954262) (lf 135251876954262)) (node (lf 1876069) (lf 1153006176531857422) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 999887084515213344) (lf 3424565) (lf 3424565))) (node (node (lf 6509830161) (lf 6862999537914772619308) (lf 6509830161) (lf 6509830161)) (node (lf 17248493729) (lf 1022418281489170468) (lf 17248493729) (lf 17248493729)) (node (lf 1663147) (lf 7305604288900155785236) (lf 1663147) (lf 1663147)) (node (lf 3408249) (lf 999895880608235568) (lf 3408249) (lf 3408249)))) (node (node (node (lf 57349) (lf 1144009971319816199) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 98964368785460) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 5903624713299868942348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800679) (lf 8560009908611962896406) (lf 8523800679) (lf 8523800679))) (node (node (lf 927837190347636870) (lf 125353251864672) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959857203) (lf 1144027563506499662) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 7969840193544191967244) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 936833390257618970) (lf 3211529) (lf 3211529))) (node (node (lf 14563877013) (lf 1144013269854748700) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 1022408384810631188) (lf 16711622837) (lf 16711622837)) (node (lf 9003074083391570215076) (lf 8191102044336818536462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 1153040262600785952) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 9371873825534146887724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1022435873809694758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449731119) (lf 8191075026037589147668) (lf 7449731119) (lf 7449731119)) (node (lf 3473791) (lf 140749836894264) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1646727) (lf 98964972994612) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 102262903504954) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 675616914080448524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872496543863466164312) (lf 7674692293861860409366) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805715085) (lf 125353252061284) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 136347764326496) (lf 33538930286613) (lf 33538930286613)) (node (lf 14966939803) (lf 1153040261258608652) (lf 14966939803) (lf 14966939803)) (node (lf 3326229) (lf 6936714450018637217824) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 963883575726948380) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366643761306) (lf 1022413882503069718) (lf 103366643761306) (lf 103366643761306)) (node (lf 1908841) (lf 891790796243058702) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 7969840206738331500580) (lf 3211601) (lf 3211601))) (node (node (lf 11745435815) (lf 1116987273910353964) (lf 11745435815) (lf 11745435815)) (node (lf 127008023109831) (lf 1022435875017654328) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040730801) (lf 8560081965106489327636) (lf 16040730801) (lf 16040730801)) (node (lf 125351036682247) (lf 1153035866433257532) (lf 125351036682247) (lf 125351036682247))))) (node (node (node (node (lf 1138823) (lf 94563100622855) (lf 1153035867104346182) (lf 1138823)) (node (lf 15637749927) (lf 927837187193028654) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 140752723673156) (lf 15638012103) (lf 15638012103)) (node (lf 974947) (lf 7674737328758622568468) (lf 974947) (lf 974947))) (node (node (lf 11476787339) (lf 125353251864652) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 1144016568390221882) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449493) (lf 7305631306099873546252) (lf 16443449493) (lf 16443449493)) (node (lf 14020088513050675347516) (lf 6789122479731647971354) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182836929063844724740) (lf 927836086473162780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 124803965501452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332689952801) (lf 675618013592076302) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 8191183119025716002848) (lf 3227943) (lf 3227943))) (node (node (lf 4228079631) (lf 125352647884828) (lf 4228079631) (lf 4228079631)) (node (lf 69823216705583) (lf 1022413883174158368) (lf 69823216705583) (lf 69823216705583)) (node (lf 909355) (lf 6789077440436839301140) (lf 909355) (lf 909355)) (node (lf 3359079) (lf 999890383050096678) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155205) (lf 837765192095219719) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 9371783757939645825076) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 6051171644292049518604) (lf 1663115) (lf 1663115)) (node (lf 8389566517) (lf 8191048005539336503318) (lf 8389566517) (lf 8389566517))) (node (node (lf 94567463469188) (lf 1144027564110495822) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879702701) (lf 8412679181188222074958) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 792710504392294412) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249067257) (lf 6936804518712649908250) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214797333) (lf 1116988373152940060) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423310975000) (lf 124804099719182) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 107598678076771388835266596) (lf 6936696425724523053070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211577) (lf 7969876233336327274528) (lf 3211577) (lf 3211577))) (node (node (lf 10805772432) (lf 9150395803058917769260) (lf 10805772432) (lf 10805772432)) (node (lf 140750106329248) (lf 1022425978070679588) (lf 140750106329248) (lf 140750106329248)) (node (lf 7315693613) (lf 8559982885914686996500) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 7969930285327948841008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598023) (lf 963869285229969460) (lf 598023) (lf 598023)) (node (lf 90673421238057828838834188) (lf 9150620987438333214772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 6789068428839538032652) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130791) (lf 8191093041535610290198) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473615) (lf 126450683084807) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 9150611998930776129622) (lf 3959840787) (lf 3959840787)) (node (lf 12691900403601495359512) (lf 882782497342472204) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326217) (lf 8191246166121964421146) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 102261024309276) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 124804502372372) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798886) (lf 7305703364793423233038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 8560036937906308562980) (lf 3260741) (lf 3260741))) (node (node (lf 99517413531813) (lf 963864886579478572) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 1022420481317765168) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958063) (lf 6936714443421567451156) (lf 1958063) (lf 1958063)) (node (lf 94560953008133) (lf 8191291218610912624696) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 1646725) (lf 102263507484730) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 927843786141843514) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 6493947545257412608012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956283625) (lf 1153024868766679062) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14027071633) (lf 1144039658738401380) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 1117018060235931748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701911) (lf 5903624714399380570126) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 8191093047033168429088) (lf 3326231) (lf 3326231))) (node (node (lf 10478020867438799962132) (lf 1117005965339246620) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064504365) (lf 1022431474689376278) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500754985) (lf 140747018321934) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 1044925280483262500) (lf 3178841) (lf 3178841))) (node (node (lf 15503581351) (lf 9150395804158429397038) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093574) (lf 1022424880169648188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17248919761) (lf 7674674278363839266836) (lf 17248919761) (lf 17248919761)) (node (lf 126452897726492) (lf 1153049060572987452) (lf 126452897726492) (lf 126452897726492)))))))
set_option maxRecDepth 524288 in
private def p29753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5a88fc4e30db701b436d87828ef31de436c511d8f021de63d98778a2370b4404647158f661c5247fc8fb11fe0232888c0f50119443e0ae808ca1730b1c1e150b589ce133a832c2d505a60232527c2c11493177c15644b78276052425b47cf866e0cbc087814f02651eae0d985268f4b19942f086b48f27443c35a477d8f761df23b9c10101191dc63ab87508da70afc154469d8f621e922d1c6690d69093e532824f222113de1fb8570849f093c53384f714761a743e087d10b451b3e3e787490d531a64354862106c9168e3a4824f14ce13dc51d906512a5093e53286cf14aa1454524912109f6093c51d85a30d391b3e2d290368d9b41cc3e0469d8d3616ec34e86a30c7a0e1c52d85cb137d093e2d5824f14c91b2e3e2878c849f446c88f824f2239168e3e186cb0f1a42d4293424f89ee299c3c98a550a2a292489085bb0b4a1a5c2898a4f217217242e389bf1486296c218852b0c7a1a743e087c70f921b4c36686cf0ee61eac3cd877108ae40d42d1844907c2297c12786650a7a15dc2b851218906290a88fc7930c6213cc1bd511d89ee299c88e85db0b7144762788792a2371e4c27b8a670a2a29242e685d114be199436086b4a2331f0485fc7d10ee51ab629690be89ef13dc53289530d5a0e44888c5c9137d1ab635689ff2172299427b85bb0b4a090434c86a30f821b4c3e782e906e6445c52f81ff0cda444415451178cae173c353511581e6034227bc4f70d5a27fc856c24121a121c61f1855c89ef44541be8a650d5a27fc12086990f2642e443a887109ee059c0b290d30b7217342f28a5f0cae438485651158d5a41244ff50f38b8a02bc83750c1898a0cda356c699217217541d186ad0f86430434c90f314c943063c984f3218142f617490bc8d5b1b2c3e986aca1830e8c2ea86990f2642e42788a650d5a1f3c369878b0f82445434e86a30c7a296c52a8953148606cc1c88527137e120c86090c4a22b170c4df823b05d20de2889c6db00d91d063d987408f0b1e143a2c7890e8944461d3832ea21f18bc1b9510d8bbe184a3d6c7ad0b45442e2ed86b2a2131724877c43921dd441e2ef82a8a1af0bbc17890d709f1441636587c2a2071b4c3e0869ea20309042dc50ff8d321ab287ec24702ce0de287dc085011206fa852c3f7207521be2e986ac8f2743f43c98a650d2e295485c887310de43fc87d8f5b21e60eb41d487c31f8e3f94365878d214943fe85c9012a1fb42d452a50f78bba42223c9ca5514ca254c0d990f70d2e295485c887310de43ec1d883af075643cc78f8f110f964294368c6d10f2543ee82489ff0746299c87cc2e9217a40da87bca5512a606cc85c8f3707623f9c1c890d5137d429610985270a4a03b4209814900da42941a250f583f24362879c37d072a43ca870c5c321c21a9a879c9bf0b861a8a878c66f09a542e685c90eb14ce13ec81b50b9a172293c8758a670bce142c52450b9a1d6299c85c90eb14ce199c27d86baa1df17742dc50ed887610dc01950eb8a0e2952874c6990d3a439e86190e58d32195c2e786a88ac714b42b150e38a62178c1fb866b0ae9438686186a2a1bf087c10c8552a1bb14c429a8200a1b7168c3e087d10f55435e21f90d6a1b302940b290d7887a00ca86ac23b20b11e8e3d187d4a1a714cc29a8032a1a30ba41bd50cf8cb2142435350cd8f621dc2865c21704223db2864c6990d51431e12082aca18b14bc2e59088a18742c43e750c18bba29223d1c7bb0f4542fe1f18562a17b16c41b950bb859e09f285cc5e71492141452a50b78d2e1a72353c6990d4d42d60d98952a1670ba41ca8372a1631f443e050af8f621ca2856c395137d42ae06b80d5004e020409950a9869e1a42853c34300da42963a186db8f5e1b6a851c3c907f50a7e0298567053e080218fc0430432070c0f44315862a18ac18f40bb807e09c405d50a1821a18ca84fc2e306e542763378132a1370b84198509980820b841768126a07719b481d50978c5e132a84ac4bd0c653d568498f55082a3d2a849c41708263d3a848c04102aa0232847c5310ada16e2846c1c303ce07943258318a117070c0f34f498c9a0c627a1c053046e08e41004f3d9e7a3d242028f429e7b102c2088f3c88cf119c1e583f884930724124503988ce40e2844c23b0b713bc6103820d1de1421e10a82111de54216029821d0119420e0858126a103084c19f507f82160554093507d80aa107c046507b807e02ea389c7bf0e251d8e3de87628e9719741af470b8e961f14385435f8bd21ad20d7c39d018a06ba1aec35d06be023283cc429011941de2f5847ea0eb10f41fd50738fa21d22838d0610a4541be2418431089141b6174837b20d716dc27c504d8b8a4132823c52b0c8216fc82350698a5e1542833c66f0c65419634c83a102c20e141198368a0c70ba43195061a07e1e2a82fc1df011941762889040a0b718fc2e1838d0d3d41661748372a0af1a6482b504f8d32413a82bc6ab0d5a18642cc869ea0ab141c34c8161209f413c36987c10d42186430e86ab06ce414e3e990518f8a1d2a827c6990e921f3c1b386210d554136057825ea0970b5c1b2504985d209041b9504783a214fa822c4830a45410e1748374a08310e427c503f8fa21f3a81ec0af030140ee29885e503fe15d281cc3cb080140de33486baa06b13f421883e308ad) (ReplayFast.packedGroup 6 0xdc05940b7806e02da095c0490255047e01c811e818f011c06341f3809607ca0f8c04b03e1048601c812083eb012c0fa411d807204721f3c04d07cd0f9602683e48d571a64355455f8a5a157a380c7c50e011dbe3e2876e8f331f143cc47958fa21e7a384c7d10e11005e3d780168ebf1ebc3af47178f5e1c5a372c7af0dc91d9e3d787a68e631ebc398475d8f5e1d9a363c7b30d8d1d5e3d9875c8e3f1ecc38f46f18f661bc239dc7570e751c9e3ab87268e0f1d5c38347058f2a1c123c4c7b10f591e1e3dd87b88e6f1eec39b47618f761e6a3aac7550ec11dee3aa87868ed71d543bd475b8eaa1daa3a9c7890f511cce3c487328e431e2439047198f121c62362c7bf0d891c6e3df875a8dbf1ef43a946dd8f7a1c6a036c6df00d91b5e36e806c8dab1b5c03646c98daa01b200bc6c9002d1b1e36380168d8b1b1400b486f8d3221ba1b2c69b06c90db634d836c86cf1a6c1b3436b8d360daa351c6970d451abe34c86ae8a7b14ac29e453f8a5614fa83ac05520e946160279184a2b717248ad5115809e44528acc53122b1293e11b8a4ea32f17a435c509d80a2427214fc21b053d02ee07c80baa1bf14bc86f50a380aa428a867c5d3219d40e602a903888cf0154233508b8432422a83fc04120fd420e02090828403014c10043fd80aa0ff2200c05508010fee02a83fa87f301541fc43ff80aa0ffa0f3c04303cd02fe01f80be817b00fc05e41cb8a6a072a1e6c5330799049e020812681a7013c06940d7809e035a2bac5310ae904ce028813281ab013c06a40cf809e033a068c04f01a1030601f80c08aa714bc2a945558a5e15522b9c5310ae515c6298857083cb010c0f241ed808607b20f4c04303d107ae02181ea87bf01141ef505b8d2e416a2abc52f0aad117e027845e8047010c01145518b8e15428b5c5c922d5437602990dc8e971afc3a55195819e027c8c9c0a10b7146461fe85330c65463e3198115231146362da8632a3173cb47fb85211ff546262da85b3014e434a8c3c5cf0abd117e07a845f230b02840685177809e014c15547298a6207fc394425b8b7e074412d44f78cc21774298858909ed45be29a85b503d209fa22cc43109061162891c6452245456e16887509f4335fc1458fa0a26f198432284e70d1d1a56015843b226d1a4e34986270d29440e0a8814f0d1d3d0e322863286a3198c2ca83510d193cc677f8dd705f23c7a011c075004607a2444cd7d2012114480248879e6235042288f328f8734ac61e817119fd1d462ee84910c251d263a8875722dd1c8e34b8748852740fc3cb406f80f201ec03782c7069e06fc1e1406fa29e1c8c03780450aa2460c8bc8293106e219442c88790b7a18f411a869f873e456a149c72300de460c149834f04960e6c8bb4293a2f201bc02285510d3e2134443882911f60e7c149469f8b7a18fc34b803f008601f44448817059e09fc331834f216216c47a183c30c260cbc0d884810c561a3c26a88490d3e14a4365c6cb0f8522260378889073a45e41d18890911345e40379103052622228c1c03f00860df48c0912910b20e3440d5181859e0a128adc5d50d9f1a5c36750e78282429a444c63f0d2e01142a88817103620a46e285bd0e910a4e037803f00860b3c13f90b10b6a0a4c3f2883d20aa2122149c6630d2e01142a888890526221a444d0e711121fec82a88dca1cf16f431f90e6a20701142a8910311f501be037807d003a456a8bfc63d0b7a45f634b869ea2f70b3c11d827ea2b7198c174915f040216248ad51798cba457239cc7390e4b1ec439251778082010c8bacf7b1c260be47e9517382e22e1a825c5dd0c1d3a6e74e8dc702e2325a350c6970d41371611a904a992b3a6c64a81711b891ca62c4865f22b10a4e2ea80450aa208d416b83650e9a1d443d887570e521f6c87288f10b12456485881ef05660a4a8b6cddb195205c475750b18b1217643074e1b808200fc021916c8d9f1a7c85886ce8eeb1ec43ba4ce59c3633940bb8f3899bf3854797817719bd326e8b88c9b02e23a828b8c16b02ee320a881c5bd0c7e1a5c4488855046a0b5c1b28749a2061d22873c69721ce1a7a391c72300f601e40df516f8fb64392391c723058e459a8b6cde11df205dc656516b807e010c8b4c2c1046e09fa391c85122d245ac022855111ee456c2bb834f0786190429582b3059e20cc2df82310a7a1e6c3dd872304b60df41df5169a2d245ae43b914f8c8e453a8b4c0450aa223dc0e88833059e459e1a783c2a2cb16c4309514f8082010c170914ea2c707445dc5161840a2f628a0d14100d9457e1a7832ea2bb176c35a515b8c8a454a8acc5d90ae5455e02080450952135429151558bbe0b1c3075153869e198c34645518a5e190c2c68550a2a3139c265479d8f621e728a7c34f063545362e7855c8db31ecc36c806ca29712343bcc77900d94486036912103a545263cd87bb0f8d1e063d9878109c51be63de86f8a25b056489646ef8f7e1bba223c431088d451e1c189c6a28b270c8a1c383139d450637086d6a27f1e043d9913d8e1e06f289dc2bb068644e63a0872ea26f0ff423f513580a2014c19b51338f661e02375c7bd0dd544c61a7868e8eef1ddc370c7bf0dc144be0ad912d81fa0232895c05100a60cca894c38707062062893c34f0d19449607f808ca24713b434751218e26)) (q (ReplayFast.packedGroup 6 0xa440f8530985f2074a983c1110c654c1604a80ef01794c0e0a581270c9a427484c863283f707ec980c5e505514bfe01480f103f2033a97ec6dd0d914b060a892c0a5f7041408f52f982360cfc97bc7450de94bd62e585528dbb1b740f892f3850e033a978c0e3006e012408286d50dde4bb2977c02d005205a22f7c5fb0bde16e2976c17702394bae083816b023944fe035806700c644fc26e52e98d1210ac2cb92e90aad4b3621292cca5d31a2437fc5c70b2d11f63ad86fe88ef11dc23e4e8b809a012474545e18bc21aea15cc6d70e660ae2973c52120614b961ea86e98eaa1ba2971c08709dd4b8604084eea5bf19a435b52dd883e0ffa749c4b31d254b6e3aa86f6a5b3056c27752d788161b6296ac2e1253d4b4e33685e503fe15ca19ac20f0076012409d9112865b0cd4317832ca5a3050c08284b102554b3e27786450cbe18ca24dc49b0c654b362a083dea597044c31952b9820a0472958c2e10c6542860e381e88627089401690a106264ab62a381e89e734ae479a92b11e7210349568f32a59339340d38d408e3301a4032806b03a61c6437a86e7258f046c00680b0a4bf01a4032800f0026497a960c4c102653ce679c841125823cba962c327064218ca961c3290c654b0695c84951e69497e058925f02394afe33784cea57b041c0b8811ca577118426283f8a573104c7998417255a3ce295bc09701794ad638c86f4a5671be409552b1892a3cba957c2ed00654ab63028f3a8e9b020424946a9812a03bc068469ba07e41cc35446238c6218b4199461f8d36187c3c4874d0fae1aa230fc61f0c464aae86492a9a0a60d92953c099254b03ec05e52a3844207a2950c22303cd4a7e331832ea53b444c03686fd0eb604ac00a83e4a537104c29080eb22953fe63c386789fe73fe47f9851f1e4d4a6632684a8a52f18841b2529581be0374786529381d6038469d4de3807200f401d8de29a1700e401e8d0aa52319b42ba528f8baa08d4367528d882630b23a9c6d70ea616123d7c65721ca1e8c3d7505588324152945c7870fa94a260e081d2a50f09b40f3470b96d60bec5e341af873a08d40d7870b06d14a1687f90610a4d4a0e1c892818b861a8a93fc2e920cd49f604281bea4f7430c35152798cc63d0a93bc0f7018149d607880d4a4e7178c0fe8574a4e3178c2dc526f81de0302936c5d50d5d49ae0cc8d40a4d31cdc17f52678da21492932d0bf0ed9498e120835f0c5e0dea930c6370d41497e37286f2a4b7444c92d525d8ca21aaa92dc78309bd4966331921ca4af07fc19b47778eee02d292ac5c10d45494e0878132a3570d248d552518ca248aa927c64d0c6549362f1866b07ee15c2925c1d10c8214f21b6c3a121fe1aac2cf862106d9490e1d19242a4930d1c923c2e11e9149161c187b0a487175487f51ab85c246aa33fc67f0ae144c63319130a3eb0e548fa52418aee14f291fc66906bd48f607e81bea4770bac1005239869e44da91bc59d22f948d61708349062d48ce11b8280a46308dc156522f83a20bf2898c6452261427e171918d213d48b687685b8a45742dc86186aaa3c3178c8f052298c9641a2913c6bf0cba1ada912c0950065488e2f486baa443170c85b521f8cc248728dfc63f237d487632383570d1d486e0f18552a433091c1bb52178482477290ac38f0c7e1a82909c3c90951484606285d708b112e61f084b8a41f18dc8cc520d8b6e0a02905c083010e06fa904c08507bd481e89c82bca40b0b8c18c52038cce1aea748ce91031a364a900c2750b7147ce28385d310de120c8f98458a3ff1bbc36a51fd83c6172c2ab51fb84660da28fcc5eb0b7147de83085248f7b0e843de51f584760dca8f9c1930a4d47c636585248ef3105410b8779091547be2de863d216d47b604f80d6a3d708ec8ee51e9813241ea8f3c1d904f9479622187cb23c71c140c051e187ee11d28efd1d70a4947761c9909ea3b7062429251d989ae14928ebc78d0f16441481f91d5a16e166435351d389aa19da8e8d0c322f9473e0e381e4a39b03d415651cb87920fe28e4d1990906471e8bd87caa38b45f43668366a387061474351c1821e42728dfc38f22f946f61ea875500d946ee3ca87b4a3730ce418b51b7813a033a8dac64509d61a3a3dbd1050f6d46ce31c85790cf146c60aa8126a35f027406b51ada142049a846c6d70e660aea819d08d206546ae3238318a35304ac37c86c8a34f192483451a5813a44528d1c09d01a146860878168a33f1974359519d858a0b0c046519b85ae0db281ec1b3207946662e090b68f77120c3dd519581ea03528c3c0ff037d460625d84eea2f71b4429151718426429a8b7c22103d90b2616682c90119457e36b914d8e660af289ac5c121d144b626b8676a1c308d41b650ab81e6035223bc5af08ed42367f28675206141561e483fca06b15e433b4dc58d2e4382438c04f23291f46297916e8d2b007c34a47cfa26a1f3a3e2c04321191efe32d88708f7b0e2482a47bb8ba240d23dcc52d230d1ece0bc91708f631a6c6e247af8a5a45323d6c5c923011ea62e4917a8f4f089c896479f85d2457a3cdc05121551586296856086d31a6c1b4453b8a5614ea08dc03902351576296855c83ab00ec0ea41d78076075a0e9c03b03a50f5e01e83d687ab00f41ea43d9807a0f6205ac037016902c601b80b08167) (ReplayFast.packedGroup 6 0x30ec61a867517f94e062158596a6ff14bc29a822503d14df623286a8a6f70b4430953798a6214cc25d83fca6ef0a2c15c53758dc202c23f4c7e90fda02329b9cc35185e14845d8537188420f7a9b7c3df09514db610f832ea6d70534198512b8c5a18c48954d6d808235b29b4cbc716d60be45fd422d83ee08b29b1c7d320a20d9a3a4c39f0e921ec29b0cbb70a722fc29afc31f05514d4607d8492a687143c55e52c3844607a290dcc25186212c45c14d9b8582183a6c2c21b040135b6085809721a53546325921a8937012424d8d288db71b6c26e4d1586861e1426f48738dae1d1484048678b4a16ac156449b809635645a6804d1b16219c2b792c3009a362c0258d5910ce15ac6cd856f26862d34315864906460c7c6b68d5110e6365424d849f1b0a4d4468a4867a686012c6ac804d1b1601445a6832b06520c8c6b6886709824d1c89b8d950c920c7c9b08d5110e6366a433cd6d009635640268d8b20aa36149b186450c920c7c6a893611b3621cc29c8d9510ce127c9af5361843e4d829b1c04d1b1641546b6804b1ab24644045841d083e46d46ca936326cf0c7c99a93658b9641a29b1cd9b1b0a35442aa88f4a6c3107c2cb48738c92191447a86751b0a21cc253935f85f234529aec109024d4d0e326804b1ab22d349a148f58cea14e447a475f8ebe1e0a9a8c2f90a72219a9a4c43908f54d1e2648632a6870cac9615341a13a4b0a99ac1c303c94cb607c907a9f230a447c8531385d219b4198524185de09141b9521f8aae08948344eb19d6232ac0b88ddea1ab055c841467f8cba4d4232fc65f0cfe18ca7bcccd91ef2094c7d95089877e182c1dd493d9a9239540d28f36926703c48db44f78c0617dc2dc42938a1e141c50f4129852613dc49b89351286143427b89370cb2250424e8939126646643e0903f222e1a9c49e85cd025124fe3229346926b176c81b44f7927242244a182930a0e43543e487c70f821f2c3ba8787207e1b4488b893d126613dc8f9893489ef127427b924d269224fc2bb84d50ca219da86ad0d5125e4cd44a05203a6261ed286ad0d5127e198417190891286141c149924f0d8630e286ac2e32112250c2838941265a1f4c88b91f51279422614986218bb6480a22bc22303d90a4e4a08457127e4d0c14944b985c6493a149c4b9126e4d6c4a182930c9a13ec88b893d0cd60e4c84f4457897224dc86a8293085f139c90f4293925e43549ad8943097224dc9a0893f26ba24ec1498917128216fc0e8866109f6127482d838d0f921f1c3e0879d0e6e40fc29e91170aee24f42ec84f70ae224d425d85d30d261efc19c862105f90a4e25c8937268224fc33090d526b6250c27d849d0b9225042de9241127a14c42ec84f70b124d7c2b89089126a120414983e1085e174c1be8457223245f2920d0d5268224fc4a085bd04764d6c4a184fb093a173c88b86570f7e1f5c3e9837d0f3a44141499240a6bf17642c4860c852719142e4823b097224dc33090d526b6250c27d849d128216f4273868b0aee1624304893d04fa445c0e68292a6bb14bc321927ea483416c48b85c9093a16f4167827d0c2a0734920534192824d049ad89430ca212e449b84fb0d4e174c2888934a1ab4d6c4a184b9126e435417191f5127a13ec88b86c3128224fc9a1c7d3265b44149078932a37316f42bc91b8a3eb14c4335924ea1ab24bc4a093430c56192449d91f50fa6441482d917f06fa43528fac9410b7a4d6c4a186c3127e194425c893709f6127488b86a7127a174c49a91f5249a245c2bb905b03a24cb43e45343897224dc9ad894309f64d0488b9342a6831f4c8829335a0b642cc48b47bfa3a21a9a30bd0650c2b185c2d286148a5b14b43df44b989564d6c28c85dd128624e427d894109721f0481f9117127a04a617485310cda04a47a1893e897312748cc89328253135c32c849d222e24f417485310cda47d4831891726821f1c3be8787266a19dc19c8577066215c409484b8a6b71b042ed85a2a6b305340995357a16e4d563db86768abb157433b83e109aa132a9a9c5130d754d4635f86b4a69f434c83145e18cca17829a6c5e7206d1e563ca87c0a697179c35d5343a68624f29a4c3f70cd6132a89ec6d922794d1e3319062a68b10c422b53438a6249fa9a0d05b0c9a24ba1bbc09706ed4cfe0fe8032a67b1b0c2c49152a16708ec859533b8c96078c99cc399062d4cde100832ea66b127433d533385c219bc19853318dc602c2997c0e5056a02c4370872ca65b1e7429e532ba516432224ec49d12714ca621283dea64f0f8c86785090fae1dd422b449d893a250c4a08637127e1afc4a0863d127612744a18637127e197431f892f0c6a0d5c2c6868ca64b19a4958449d893a2502987c23306c9127649986350c6e18f431f85c1127e24ec49793250fa64414351837d0b8e15442c6855303c64c3c17186c306ae1a4c24e8318a64b18f449d852f0c7e24bc31b893f0a0e445c49e865f05c23d0a991c66d0c654c8613e8283059a02f298fc43d07bd46e63eb87d50f3a1e1c29e8679039a46e298ec62f062d4c6e0f185cb04f94c66142828103b208f4019531787121a8a86ad0d5122d0a4e149853ca62b198c1a4909aa62740fc35353118c7e0e0c8be530f92620e1c48b521b8b96486a986c59500de0232340c1110cfb1a0433e8632a617))) (q (q (ReplayFast.packedGroup 6 0x437e46e983ca48a40f343d78dd20f5aa45c243054a464a99fc053267d52262b583faa90703d423291a2a8fb1774308947b8b5211ea92fc5eb08f145362a481e89cf3085c73bc1490db139d62e486108eaf052433a84e287ab00f43ab86d900160f52739c0f928b112ee07991b683ab16c42db847e80d351f4739840f1cf201a424c8da080d3520ca3e8e73080a39d42078e79082239f42068e77080601a4021822503aa13bc83e84bb01fe03d473d8e4b0e33065468e41d5a8fa39cc2078e7902b6392c040948b1c6e101473a840d1cee100ca448e7b08c2124a034c0691cb902de92f871880d351f473984111cfa103473b80690c123992034d49518ea51eca3e8e7300d20194035825303aa0f4c05b914d0dcd525e17c8120a92b51f4739840d1cee522ca438e36a8f7522c71b947d1ce6103c73c840d1cee52540ad8e4b28f6521c63a5495a92a522c71b92b718ea51ec0df8e4aa92b51f4739840d1cee03fc07d8e4b28f631d2a41d47d1ce6104473e840f290639e2a45d48b28fa39cc2068e7701fe03d472581871a39522ea3e8e73080a39d42068e770806522c24954938de6047aa48c5a50b6209f2012c04501f6023401283dea91f03eca0580bca91b03d4438548b88c2118c73d81a11a3941e61149078a90b029405185b8a8fb5214a3e5489832a347423191a2a90b52143028e7ea90f025c95254859cee104c24a8e78a9071a0c73f548185ca00caa3ec49528f951fe01881e6a8fb39e420b8e7ca8f705dc6d084991cf2103c2518e72a8f31194a3bc0f5092551d627c947382ca00ca892c14d224951c614d946f81e621c2222c43108894ce61709338a8db14cc298862d09964b8620d83fa855f021497042a7855e16c415347db8fb643faa35d0b3124551a633784d0a8cf0e1c4af54658f921e7429f545785d2515aa31c0f1234551861a3909aa8bf18ac198545d87721842a2dc0f728b3025c83d5457869e0cc2a2ac6370f7d514e2ec8570a57304dc95c509da13a18caa28c4c502654576360915ca89f444c3c184e08aa7171c2a9544d849607aaa25c2ed0229512606d8cbca8730a44a1c426784ce16e237ec6fd0255511e0e081f0a88b054c0df5443809a44f2a20c41b08c60fe2a1fc46f0d514ace95986eca87b19d426f543b884e124aa1cc55b03e94b3e20e815b09764b3aa1bc0f7037d0a1623180d084f709ec2d58284a86b01349ec52cfa59e0ff2a19c4ab025550c623280d088fb04ac23e83e6a85f0bcc08f542d82b65002991c02d04020bb499145678ace177c100542b8a92165aa0dc171283550a620f83fca84f10ac27754258c9207a2a11c1e526ca07a2a10c0f70179507e31383270631507607384430165506e04980b28a2f199c28b934aa83308ac04654178b1a4c1e2e3860ea2f34c1c09946bd8d7a45e2386c70d037950560848132a5af013496b54138036008404654118032007c04652c78dc24b1a97bd2f702410756035825324be075438a87170dc61bcc058800d02390c1618281e8a81f08ac2cb540d8bc615ca975c13f25d5502e04c809b0b71502625f9402a80f00e40de870d0e1e1bbc36c8007023950162a483dea66b086499a53d980724f6205ac0390286104c9ec40918122110c05a537b8b924deaa01c15124a5500601f80f701191dde20680e1088602443bb848a88d311a423885b885370a6c15085b8a7ff041c17c811a84c3082419f425984b2167413053fd883e15ac83a53fb8a8e0c7a9fcc151097e04ca9fbc6d70e8a0cfa390c72103e54fd62359184a7e711bc1fc53f188de468a3aec4e70c8a12a2001c75d2226000c1f253ef883211bc8e55079820241e29f6c29d040200a40694c55807a103c88947b38f6631540b78c60a7a74f4c0bd816f16211e862588b848f331e643d053eb964a148459353e99866147461b53e7813a434a9f2cb950a422e4a9f0c5b527c14f0e9e18bb717da0bec5ad53e381ba2d129f0c28325460a029efc349272d4f7631493bb879e12a29dbd3b7183a10346165161a77645845e3528985f64a229edc147027e2d9a9ecd11327af1bcc08e53d581de025406753d3971a05b458e53d1808600fc14153c78b6a18c429785350c520a0413e8d6d278d4f06889867527814f3e5f6816f17154f3607193cb812602c29e4cc0102de2e42951c52f0a6a4a8a9e3c31903d14f16318862d065d4f0e9e18b5d05ea2d529e1c2f705f22ee29e0c74306814efe8af804d174d4ef6601852118094eee108820b17654ee601e803b17794ede20a8411182d44860e09120a76b4ed40bc816f16a14ed65ae816b17194ebe9d786d4a767038c0758b24a7631b6436a86e3258f1bbc96353af8dde04829d2d3a5163a05dc5ae53a582f24e929d6c1b927154eae00f807101790c3e1879396a75330b42908c32a74f0d1c9cb53a582f62c325ecd3a517d2081c5ec53a5842a082c5e55379883a4de29d1d3a117562eb428d8ba8a7434e84614851d18554e86290851f18614e7e5b3852116c94e765d2816b171d4e6e5d4816b17252d8e5b184b1169d4e6684180731ad94d760a5935ca72f14bc29a92c2a72b14bc29889930af226429c9cb270cea2c6a9c8cbf517e2110c58d538f88c60fea9c6c53917494e2e074915ea71301340248b7ca70f02f40138126a70b18b4298853309a2133c23083faa707) (ReplayFast.packedGroup 6 0x9c473944238846011402780f3221d55fe0a99082a3ff050c08391feaafb009c0408126a3f309048fc557ba95e45248f75141a2824b52a91c5bf2a45000e10b8002aa07171ca8155438732550a284c6590a11548632b9520a49716fc9254305838e0c1297ec04b25f946e631e91b8aaf30b1c1de557786fe27eaabac5db296d55ce29885d90c22502c167932caabb02bc4eb5491859e0e640f1931b292255743d6557189061112ab7cad1156255b628291c8aad708d41b255578cd6555aab4d149216d559e2bb84811ce955961e483de9b3717242ef8d9aaac7177423c54db8ba6536a9a2c4832689540e2ec9502a45b17749165561a60a11eaaafc237297d557695394b6aab717ac91846d3846e177c3695559a14612a28ffd1ff023d41162819044aaaf0fdc26945098ba61424357474fa3c61d3aaaac3811401098e131826f0b71554e0ba8ca887df162c33585d907de15c2aa8c0c50a1e35f28e2c1612389553e2e4860eaa9b1c8c1b2514d847245322bad4cb0ae9552e1f883ccaa9305640df5269a4d21f1aaa1c2bf2a850d7e333835eaa8f10a4249554581be457aaa1c2372635536e21894daaa830e743d854f38cda53caa9fc097284154f61d190c8a21b0b1c886553b82d638ba955c39f0baa08d49555539a90a05a29b1c16107424d8c8645537a1160cb2a9ac2e1068e0cbaa99c1951add54c62d88280a0d3171c834552f8b9209faa96c1f9065d54ae21e84f8aa5307e488a55278af21ee2a92c5c90501545e16785c9149e08dca8b55238af2492aa90c5cf0ac5526e0cb91168d3f0e1c11985c30d3d526616b949929364c42a8fd04924820802439c21310e552761c1949caa3b08dc15f9300a7db086c9f6551b873a4912a8cc0f101a14abe17592aeaa2f1aa414055159ff63ffc33a8fd2aa2716dc21e843f27a200ca9a7c4d3083a41d287ec2e921fa410c334934eaa2305ac70653538086010418e45e98bd24d4aa87c51526954d4e3339352aa1b175486451598cda4562a85c21904014d0e2869342943f175450f5509932e47bc4c851bb8af246cc8dd87b8943f174c50f549da93a1ec2880c5df220152ae2ef94aaaa0f3ff46b981a71cfd54161b885b8aa07161c3084c7b82fa31eaa80c2372462445435494fea1eb43d488a54ff838609fa75cc16b1d7153f60988114a9f7161c9694ab58af22ad239dc73b0f994636337918ca9f319b4a1454f7a81602faa7ac5b30c6553ce2f18570a96300a417594b103f207142d7843922294d3e0b2934e8dcf1d1437354f180a601542ba54ef81160802a76c15f215953ae0e18200a46b4b2c0b446478c8e48d2a74d4910c21539e2f584390b7153960ff832ea9c717ac23a4f5983de0ce41974e579eb2352c0d38e56a9c3010c01f827aa9bf00ac01781689abb06546ae54dd86fa4122a6dc5c50f11536672981a71a8d520669f8e4b034e3ca238cd4810e3239eaa40c191031a35c268dcd1b1e3e39240d38d3c9a37520473781951a35535e6ce8dd7034e33faa6acca5187a069c63954d382e63a7aa68c23b05c60e5c1bc506ba0d6435c1bc5321a642025c14154cf81f20302a66ce9d02ea325aa65c05507ea00caa64c21d0401531e2f49036a98b03eca2c54c385520a9c2f591a2a9830544099530183fe4c0292bc66d24ad52fe1409305246144561549115056152f601580d0a1bf437c10054bb84020cb290fc557243e0792a5cc097017d52de16794b58b92184a98ec6272639479e11c91e687f307fc1fc8337065e00bc0a78132a96707fc33692d3065e15dc19c8678a96308fc0fc81caa95f16f431e853ca95b177c11b82c10b920aa418f827ca937528c3e0859f293552ae11b85c90b710fe681d92d3083e0fe2a54d05b2186490a87bc5c9087243daa53c02904724c82a52c0af071632aa1bbc0bf01320dda393c7270f99528e8e890c8a48b4c443669244a61f0b5c1bf930ea80f04fca034d1582923452986c593261900062048000a59f4de4967465f8a62197a9e3c5a7278d4be60a092f8a537051c94d519180aa46423afc4090ebd000e0a480029cf3105c73c5439841650e2991d0dd264551563289454a5e304e4978530382124c0a993c5d3264d4ba611592e8a943108424947d18b4e1f423e2c2190f891d5e20b8756a92f0504a4b402588420092892c05122494ce61a39338a7ff05049ff4567843e159a048c0e101214a261029288a7db03cc9f652ed827e4bb2984c20f261146ce32991b2a4231414908529d844a4a72a4fc4652329522620f9488a29b08948a652ad844a4ab2a0ac12325310c161118304a80b052ca0a53e1884a50129e6c5a727c14b560b693cca5770d2496a452d8ba214b294ac41b257549ce3369272a50f0884943529381c24a528fec0ed25251ee632b87b88f3f198c3cf4931825224c224dc0470935192e32591fca39710648e550a38832428a845c043211552060c681911ad50b9e1739480a4670b04919549d8ee21f34350549ba0e60d92a4cc5990b3a4aaa99dc2e1068e4cea321c58d0d86190c8a945d7818a175c1d1850f0d5e1f5c8578775052e168422e50c1a07607fc860510f844e443aa4ac22103c91d7e09e83c709620f643af84dea85703ec06045558c92155294ec4252855129e2538632a453468c37ec5eb236d000e33a834280030134258929d0006)) (q (ReplayFast.packedGroup 6 0x2e8aaf8c5b50b4e09fc16082cb21b957beaf589fb06fe2ee2af6c9ad03662beaaf5cb0303a227eaaf4c2f925f1579e18f832eaad355a429d55e58732079aaf1c3472bb957862da852f06fa0e2482c8a94abbf135431484a8abbb18b43188330abb72c3c5bf844316f557665e48bfd05f22db2aebc21f21b9565e29885332b2d57563168631053a0cba135c52f0a6a09ac39cc22103cd0bf616b86410466074412d873905f945065d28b21171e038c09f91409b0b361419755d3aba62eba5dfcbbf184e14e460a55d39826064c0c48b4b172e4f9e08793e6aba303c415655cf9696304c1468be8ab8314bcae055cd86960d3c2d385b50b5a41641d3860f0c26572e214886eab93299c52e857914c5571e4d589a10af2269aae2c5ab0b62183a84fc64d213d570e2ef90c6ab83192493f55bf87c256f2888c42722213fe67fc87c6ab7b445c3d19520ab7700c40fe83faa8f71694a3d55b990120e2c43b55b7871a0e443f455b590220e444895269a4d245f2345c4e70d15419e9579066ab67164c2ca808ca03f364422a901eab6340bc81384511b312b6621c8ad899e733cc77481711c5540d632990348edf174c3b754a78fa644148f7473b883a109c23a4301871e485439d8300a2a71b0c8a941db8b96076ca5355af80a2015426955ad8a363ccaad5c29b10e156a625684b11d2d47ee05e80c10b92502a54bc2e3152d1d3e1c280af0e9e47eaa7ac213271544ee109913aa5531454a6351fb870a47ea91bc14f24a548661c38233073e478e2ea8618a1ff170c1c8917ca1b70e840b08af8a09f1f4c30e91e295f30e248274af782ee334a578c0cf236e4862575c1871af92b662f3847e95572aac57b4acb88360ff2356c2d70c7e553232dc65b0d592aae9ad86ce951b0e240b083690ee21f343514a29a9ea13e24f2c52b0b7a436c8bf47238e460daa4cac53f0ec21f1c8bf4369846a0da2437c5310a5e165a367c6cf0b822aaa367c86f151a48dc57c886f151a0e8457c86cf0ba62b2c2e78af10baa28a4a7d90a515d62b6431e850d21fd1b3e57c886f151a186411a8233145227944ca87c1207e4394a8e8af08c331b3c30c861d255156961d083648c33432430c86ce932b265443793171519523630e917c91c3196428686ae90df23844379042999b08940f34a8b8bb214c42e3948d2a052956177824506f521be1c98a5515ee42cc4f2905b0f8240fc4708a8b10de18bc327837b048228a4a86866915f121be1c98a5515ee42cc4f2905b0f8240fc8ae8af911c22a2c43784fb20d9238e666816d1e312386ad295a714aa4d6c57c899511c2238c0b2816721a62a2c85989e5155652e40578cad09e607446718aeb0a1a192493f8ad8ab4f0ba4326834707260c5aad2d5a707265692ad3d35b15f2265447088e302ca059c8698a8b21662794ad3834b03da192493f8ad9155652e428680af09e6338aad3d0b3266a2954174935b15f22a2c4f2832f0c9e19bc3368ad915e214342e786af0fa6441482d8af6ab4b42cc4f28995155602bca5c8a8b19a60e4457b55a38e0a1f2aad0ce7f031a35ca8e8d35d066143fe8e8886f90de43fc35591171596175432c8af11452429456c46ad8ba21ab2545ca8b14aa193417191dd0726485c51483a315f219a41a3918d28c250149024a8ba166279457b85c3071a18fc9ad8af9074628a41208a8b1596174c28782c726022bc4acfc6570f7d2a2e9ad8af9074628a4856824115ee42cc47188e10bd6567c21c816702ca434c2dc899502be27941c682f3058e171c1548aab29722bac18f91bf015e07443e58a8b1969567e27990ac8f27176c3608792a37f17048df559d812e00ca8cec2a9233a04bc1a6832ca00f1934021804106351bc628f90068d8f1bc4363805b0235566e10682b50e5e1c5436c800903a544860259120ab331e74a5751c587124712896c6552259565e20f83faa46717249195595846205841c28368836f06d40db93f6ab2705841b5455d8ca615728ecc1b323b1563eac7833eaa7b1754a9e55918bba11d2ac7c583041e52baac6d58b0a4e03a4071825cab1703b4073825cab130fc423a45d783de0f842eb52bf8a0e490a94bc65913150da61ce8368a4e70e7c87f5237871226528f0c3f72aae4784939813121d9489e20a80e7229547c687f86ab0b3e4a5a8f1d051220a48dc1b44f598f8e1e1c3e4869d0ca618d431586270abe3d6433c510b8bfa16e254dc04d0096548254cc6c122152a5e1c983749517065c8f14a858bbe0b1c3084a7d882a4fda539c09d2341258e23a878b883a0ff2222ca8b14e611145398a8b12c606cc2ee8a7d150a144482e8a971536141c3c585250a4e13542409349013a05a408792be952f29f428b8a8494fb29cc5458963153206cc2808a7d153614549138a97241e135c8f84a7d95161404539896303661e2c29284d7152e2a2c4b181b314e61e2c29284d51395111653e85051516120c54c85c112c61eac222878cab0f02740b4478b95162a64283878d220a466430c878aab0b0b3ca925583a11a084c10a8678a833143c4374a938852506251ccd99031a3a5a507c6630d21272e36191308f171e2c8eb903f0c6e18f43538a97152617342ea86c3282e0b1c507476f8ca21a9a222c76f220a1114879921523de0f3c4e58a930c9628e235dc65d0d7544861029120ab03) (ReplayFast.packedGroup 6 0x934179839b21a20cc419783c3021e4d749b48605043e23f4100807f010a570c86980cd23450936126912b029618c43148a690636569c54f8ab90a7626b40b095ed17362e7c5c382531ada2c4a126c53b0b260df40a580250c6218a44889007049a0c6a48acbdd13ea2eda126c5c3049644ac31685ad0b6a18c4298853506620cbc39e83c30d86574c302821f10de0804201842b050e0ab493794050d4612ac3e4879d0e4a24541268bdd13eb094c58d424d849a05140a48baa849b1d1c126833e922b14bc5e18bc1173652bc2908aee8e8f083c1098bb4849b1d0c3a387310ef6245410982bb049a03b45e04915973e2f9c5f2852109b90936129824d0576562c59249118a76092c2c9912b004a18b42d685b50c6221e41cd90d106620cbc08790d3013a1cf41568a0321ba087cae7473d8a6214d448a453b8b26052c012862912222ad41be8a5d0a6227d429789f10c5a18c429a832f03de2a5431e85bd0d8645fc4fc89e90f921f1c329879d0d3a1e1c33b86790a7615842af912d09b20524ac783c70ba21cf43b183e494bb0df431686310a5e14c43149339059e297453185bd0c7a0cc41e1935d0d8645fc53387c90f8e194c3ce87870cee14ec26a93ba956b29a499c89fa9223052c012891105e644ac31685b50c6214c429a90d121660cc4197810f106a4d748699369013a087c1008ab1858e570a54ac3c3122b0b4c1638200922318c4316832f06620bcc2c9814b004a18a41cd935d059e4da41e1821f0d8621bc212842b095123f631685ad0c62169c30886130d8623e69b6886e8b2718b43188ab5077515f61c186ac829718b4318852f2bce14bc29a8ad30c6218a447e83190b26010c89580250b5a16d42d38ab117f618445f48c09152a084c0a5810921a62b4456a8911122a2bec58488f904960a040ef857d012a100c6198b4b09b6551247cc62d0c6214bc47c4ad5839a55ea568c52f20be2c0a558c8fd0c6218a418c8593044a5774437814b010a06fc1dd48fd8c5a18c4297839911f3422c19745938c5a18a42c986cf8d861a3a2c9c6cf0c52454c021912b0c5a16b429785350c52164c2ca8ccd0d064dec04691032bb91b3e021912b0c521eec36780ff02b656cc8a947bb8c5a18a434886050d1d1b3e29785350c52454c361937f0c1233341cc83c48afb109c31886290632055c0ef40258c5215dc8a9802483bf010c2da85a70502077c07d808c8a5314bc29a80430442446c0f342fd8a6214cc26083fc804b0094afa85770c5a16b4318852f0b4e0bf4580863715aa1844294857d09aa109c57786cf11fe054419846cf892255ba2bec5770b4e16b456a86112bea14bc17e8b010c6e14c457e88fb004a44ac316857d0836123c5778ad1156217442e091990f9243343ba906f0f7602a457084d1099604c427d84f308b2030c8c4457d8a5215dc2d385ad15aa184429782fd160223ec012912b2bea2bbc2be867509ae2b849c29125026204bc5d088ff0a3a03ec07a8bf909e646222bec5770b4e16b4297861117ce15f45f688fe8afb14bc2988afd0afe15f447e88f90c5a18c409a90a7175603a484682870d9d429e316863126d52fb624080ff17da2eaa294cad505fa009429495f497db14bc57786370a622bf42bf857d11fa23e40da938b244230443e5819722f514a629785770b4e16b4577861109022c0431b8bed09aa14a43c691050d42417eaf089a08a5314a40d989a097db14bc045853307be15dc2d385ad0c2218a42548bed010e18b4318862906620cbc08482192672049a5f6c52f156227c44d0942b015e4e4a56ac02515712b4e11082cf03cd0bf601282fd157318b43188ab585a60b1c367d0dd065d0bf629880252bea15dc2d6852f0b4e184424082fd09aa47bc3e586d1157215e455a86ce957314bc2988af5156b14a40d995c685ff24242bc890c85fb15dc2d385ad0c2214bc29993710aee169c2d68611090216f4895852f0a6214d42998629156a12a417e82ff0082458c045848f23de505418881e70f924c6486680a9089210c456a857915a52ad655a8ab885ff15dc2d385ad0c2218f42de912b0a5e14c429a8629095201048f787c90f3a0bf40e6853f007a104454a81090296458c18895c720be079c17f908b2856080c1c88bcd17da2c745ef8c05009603940a48675214d417e86985a70a664c6405c905ea2c74d7454ac52f0c46578c18f42fd8c5212a4316863105fa4ce48e842fd8c5247bc3e4879d095218f42de86310a5e14c417f82fd062e2a54ae442fd8a620bfc9b082170aee169c2d6860f0c2218b431883b106624e34a15935d028a0bcc19f874305fa14e45f1825316410bf60a2821717862ed429f867501d2243c62a4025abea0bf401295f70aee169c2d6860f0b6a14bc298853506960d1c1d581e92b9209f417f8a95871a458a17fc9f90af227d2012c5770c52454c17e95f50a6214bc57e8b010ca618dc2bb85a70b5a183c30883390b6a14d4314834b068e0d341d581e92b92416413e8a9513e20e0c16b905b17722f7c3e382530e6e1e1c58e82ff0cf6009408b84d509510bf619c95f50a5e14c415995f7068e0ed41d382cf2b92573417e89f1071a302a17ed5f90af2111417e89f4abf327e454e82fd871a0bf2afbc5770c52454aafac6290aee14bc5818531160e15e48a98b08a71b4e345cd55f3a77a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d0200cc227174a00643708b8f0a522c840b8871d07662f8a38ec0e50e3a4f2a294cb8f0a520ecc5f18c1f143a041c00c86ef02e6046c17982fb272e2ef260fc15901de03ec01f80190e26050c09b8c1916f6109c842912517a2088c5de83a917fe09449444529974a089e5c7801903e71bbc97540ef80321c4c01c852917a2012c342822717c6081c1b18ba5027e307c143828b16824f5407783630a522f441138be3040e012c0f9803916421c748a040ef844e2f8c2948bd10072012c00c87130d0a081c1b18ba5027e307c1458b41009e0a1c37785350a6646dc04e807901de00cc590810325d9307e0f9908c943b0ea45ff471d8a5e14d4125825325422ef2113c71d044e2d040c98c0c8e3b0ecc5d2422780321c4c2948bd10d0a1bbc0278227177a0ecc5d2813f0e3a00fc04a90d3020602ec5ff82fb02f2046a38ec52917a200643898685044e2ef4590871d074e2ffa113c04f044e0064370852f0a6a010c9cb81e7250e0c2c179824b16422ffc0be92c7279604dc5c793e716f51c7612b92888d0b305c297853501da03840738be316822c8405d9287265a2ffc5de824b251107ce20181f28a530c8c5bd8c0d031e2e941b1c3b7183d00662d685b50df6006410e8323277643745bd8c0d25a20ab40c78ba503eb03c40df41f38a5e14c460b8413276e3064344940e80332f4438e93d1003207cc60e820b03ea07c40e093a7177907d66068c1f05120ed45f141f39836303431685ad183e2f442d985b50a5e14c43428605281e181c60b841f08562f8c1548c1508ea132c60c8289095a113c50e4019981a1c74318852f0a6214cc00c8067027e050c5d28c19259e4fe460a802703e63074344842b281d07cea1c855b168207d407892f28033303438e80390a5e14d42949465003230748b193b903e607045de8043272e088c0f3830b23d62ffc1b18b4101be036caa2436380a214c429993e7171e0d8c222855b182a11bc262840083e74c2c0f981f11682156c14380d508de305200cc529181a053c028804b0e3a08ac9ef8bbd03824c2c0f88b41050e0a240678be300320254a088b2108064e4c36a53df845614bc29a804327be0234ae58403182e1b5407380ed2a8b2c849438be2a8cb081c1058be326f63072294c14f00a20214a328205040e2ef42948be2a8cb03640428c0d00961c7429785310daa458c60e940f27be1a245de8c190382104c9858c1701ea2d029e8c62d0c620cda968c137020a04ac255862d0c6214c4314808902ba464460c92d118294ef625585310a6612bc2598c190f1630529ddc22721ba0c8c14e8c0d16f606945a053b98096082c36a53998772307a9c9c0e701b6305c5a0804f20f14e362bc8c1ca2c7100c8b1840b05fb0bf460a43198c6218a4135831925454dee3038c1ea65b025499640bb812a02ea9b6c5ad0b6a0ab4aeb4b3981ba03a459c473d8b5a169c39e936d2bae183a9b6d36d0b4e4554886821f2b954db616386c3069e09341e15369a6d206140c38b30a6d32dc40cc8b34a6c3010429a8533013a042c019530d84665532946d27d14d228fc1c48956a4fb49f41c78381153d49f64d6838312d1429e8538a9f2aee29a28d9d1b3184145ee8bd8ba6a443488420b8415185148869468c32a3a314bc2999370a36730b42ad8bd4a2f72e742ad8baea2e716f431e946523dd458e208841718314516298853307fa14441fd41df8b4e16d49e885ad011a0b4473a81df04f9301629c8bc2980330ec60f853917912fb69c68bae939f2fb44fd892d0712273a5f6cbed153e0e444b44bed870e0e144d64bcd885627d22c9c593167b05dc0b68b5095ab08acae549f5845221ba39cc52f0a6a1ce20a5cb9f04a22e8a012c14b004a08ac2d685b50a5e169c298834f068e165cae58ad5272e021420f842b27722d2c85d905913ea429c5dc8c03180a30040268bed221a184caeb83b3179a2e8c102929b089a114406a8b3c97db4e5c5a58bb9217614bc1db8ba3277a2bbc52c81d113d12d2e2d685a7074e0eac30949f582960d1c53493970b6a14bc85d905913e900960a5802517da45141a3905f169630228a2c14b004a16d48a2834720be302482c90a6a28b052c2da85a7068e0b3c82f9143a72e09f25f6c14b17da417e2d685a7074e0eac3074bed829600942da86310a5e30245f69397178e417c9cc83792176429c88dd5eb14d1429e8539144a17716d42d390baa14f0e341c38a3ea0bf00940a59397178e30242da85a716560a0c12b89fb138641648a14bed868e052a5a5d3970e1629a256ac52f0a6208ac56a4b018b5a169c30886850c252bf658e8bff0886300a56ac4250b2d2b4e8b588348f6f1edc8d94ad196262e7c1298b9a956b079c1858280952b2dbc599818d170d298e10f820094bb492c4fcc7610f8e416a2c9d17316a514ee042808310dd0936895862d0c6214ea0a5d12b0c5a18c41268ab902960ec429dc331065e053429d414b9572164c0a585b50c6214bc2d38629062e416413e8a6913eb57bc54f491197722f7c1298b1c91fb05340df4593849a052c89580250c5a16d4318852f0b4e14c43148331065e053429d86c307620c5c13e935d2786270c4ab83911812087c93e85968a7716b429785a70a62184c307842901fe087c9868596849b052c89580250c5a16d431885310a6a164c29d824b1572) (ReplayFast.packedGroup 6 0x12c5d7821100761b543778bff257a2e1a5ffc6f5173a03cc04e92fc86c70d8c8e88ac1158b128c18c4ac18b5a169c3084363975e47445d4852f0a6a088c9cb830f03ce0bcc1858b53092a2eac0a1930500722e8c12584150b6a169c589828101ce05f496393b906c62e7255fcabf176125fe188937e92f716b42d389f50c2512ce00c84b3157e14c422690a3174e114456244b389662b0400c91d10a5e14cc00c9329018616b42d98bf108f2309c2d6852f0b4e14c44be897b0af225fc361860c97e314bc2998b7b88320f7a560c01915822dec5624bd1881239da562d1d117512b061f084b3018616b42d9848108f22b1400c849507c214bc4bd8bf117a215dc560898097e32eac1f0862d16e21344258897697a314c44be852f12f618b43148baf22f615e44bf83230d212b1600c8b6109022b12259c01909662afc5c38bd123a22ea407080470a5e14cc24a84a317562d845a983df2126050c5d7803902e602145d180c1049609cc1388b9f210e457a5e8cb130946164a5aecb5d02e605c458e4b5d961a05d45ae4b7da3a201142d685b30c6214c402a90a320aa462423d84a3098a0452562c5ad0b4e18441dc860c957f2dec00c44b389e62f4406180190b5a16cc29891d108f6428c25981d383a630ac2288c248967006424a8531214618b42658be3095a474455e8abf09652b0631e8b7c957f14c4560852f157e1b0c56186390af22b145bec5bd2ad112ce6178c390a3630d2256d21b096612b42578b7c8967308c2598b8097c705349294bd189e6030c00c862d0b5a16cc2988bad23a211ec5d490a308a62e9c24a8bab2746132c2568abc977b14bc2998097241202f238ec051021e1c725d2c0ff171f056c0df4b7b8a5e14cc87d83de96c314bc29993289683128c00c41d388a611546104023809e489200cc01916c22ef45d28153004613cc5c781bf01ee03c40e98b4103322dea5dec02309e62e3c0c48c0c9643109c2774a1d8212434a38bc7a3222d075e08493f88047306c00c8b610046075c24c8c190a3a2e94389c153230d1a1631686310c5228a20ebcc1b0046075c60c871700322d8431686310c5228a44ec8b410e26020c04381bf0d09276602793608e2f12ac256852918291c4e60d85310a661c4ca368abd0802115460a47138186306c00c8b61008216b42d9847f083614a49c291250d0b06545d245298a6214cc565422793b202bc55141d7803212645b04023983600645b0862d0b5a16cc298853300462e940a990fb037e03c45a0847b0342069c1fd8b8f16f6042c24c84cb26b1074e0a9804100a204240fa918882370d1c9ae40198a522e9400c80239836065c606401983ae008c294939d0d0a2c845d29487044e2f8c074801917e2074c0a08713183250245bd81050236047a389c1172bbd14a611380190a511a1600c81d70046089c0bb8ba50a534f1490582fd8b5a16d486e95d10c5a18c49b581be844f075c0118227164205dc0be8ba5075a2ffa113d39903ae008c5d2939d02f256045ff41d780322fc408b8213041e2f8c18c8bbc8047006401195dc83a700645f8852f0a6a0bcc17c82f7177a2ffc13981ea823704140248c1700322fc40a080390a6214cc37686f30df2444c2018407182a50cc1fe40238046305c00c8bf10282045c01c86310a6218a402882fd044e1d0c37986850a522d0402386d50e261c5c5de831b05f24ffc08d8b8f0206004c0e981d70e3a2c841298be312a20d049bd938c8e3b14d4299803f2b391c5e0118c170d0a00e417e801917e205042948b41008e1b5437082270de6014408b85ad0a5e169c29a853300860c6438b82f30236040c006810700662e3c04b8b210162092c66686108e2f006408b831917c6011c5f88141007214bc29a831f03d62f4412593768a53008c60b8685044e1bcc17e805100322fc40a080390a5e14d438b8be30e3a2ef402193e7171e041c08d82f305ee0c7c9bf81eb17fe2f4460e824b04e64ee459086e10a511c7611386f30e2e2f8c0118c170d0a0bf4028801917e2050401c82f927fe046c5c7800700264f9c36a803f0e262c8412981d28e2f00645f8811706322ef49ff8b8f2baa12ea342c0ed01d62f8c9cc8ba4844f008c60b8717044e03b4070868517c62d045e886f584360d8e14e90dc844f00e40118c1705fa00645f881412226012c5e8800700322fc42978227063e2ef417c87ea85fb100c209840705fa3062113c2f325f1008e1138b8f020e00645f8802305e60d8c97c4023844e2e3c083801917e20504011811b0dea1d141b1833e8a53024c07280b08047089c5c7801917e20d8c0a08117007218b4318852f0a6214d4299862905f20bdc5de8bff00860c640f4937f004607ac18f827317c6022c60e824b17a22c84072804b27961b8c36c92d722c630549c7918e844f00645f88117044e2e9429482f305f20bdc5de8bff06324dfc1d880ee8a53006408b86310c52521c5908529177a0c6c38e8bff279a095c48c471d8032045c31886290a520c6ca438227174a0eb45de8b210b6a169c5f1827f04a62462294c5291682089c5d28a1d0e3a2dea50ec0ff11f91c760d28c0c8a5300640218bf10282013ca41809d27ce434c60d8b7b02064ef4959811a86c7085c1098c1d0c122f8a077c5ad0b4e183a00cc0ef00320d8c5d28227981a065c0c98c1b2906)) (q (ReplayFast.packedGroup 6 0x2ec5cf860b17611c3620d93848dbb4f7400641f381762c4c0f981592bb907ce05d8b1301b206fa090c3b32bb902ee07180dd01764ecc5858121161e07cc0c28b1083e7520c0c88b288243038c05d81f32766182459580dd16161bd458b870d1646156c36e804f27ce048236ec00d0a5e14c402188f10a722c52090c0e301762c440c48b1e817707cc075812117fe02ec02786f518062f5436e87111726062460747118a6a14bc9438bc11ada2d94944824b1ce51b7607581210a6a07cc297928717822ffc37a8bd503820254388806301b21b723adc73f067d048606e8121167e1d6c38e818916651d6e59f818f16611c3623183e58a6214cc9704363878e0f920f9c0e901d62ce460d8be50243025495240198406085410b8211156a2f72006c019092a0032033c40b2225005609086ef0e19003600c852f0a664ca429785310a6a0054101800d186607cc10a820b17ce2f5c94387a10401003600a8203001a0d8c2d685b50a5e169c29885350eb608440338ac504020c8c401939703ce4a1c18594be958b14bc29a8bd9250e4582033c0150eb6082c5a0800d003247441b18ac517aa14840334ac5802a1d6c108800d0406085455a832315892ad62da852f0b4e14d45da8ab5272d2b16298853504020d8c3d088039776063c5b947a18a5e14d40f3826b2465019e0338b75031e2f3a033c06700c6080c297853506462d5c58b9161272e079c179824b02ee200a3adcb41002a019c0318203001a00648e883630a5e14d49d48b6b0eb64e5c0f382f30616092c60481790f422cac401d2c70e191e865a08b6b06c6003400a801923a24ea43ad9397061630240bc852f0a6a14cc94383df17b2106489f83230f411d6e1b191610646304c0c78b8483e730cc1088bc2802b0064251801516ce0d8c9ed800d10062df400c91d1185203ac9108b79172a07cc5de8b2683e700541b1801923a248849ed8b67185203ac006880316fa2de45ca804525e22e0402893e7168e064c6084015803247441b18ac506c607cc290800d00324744910880316fa051c2978533165e00e436a806d0dde1d6c1ef808516f62de49f28015256e2c9200acc2125da4bc400a8b7f07ce0c8c8d94b2f86c607cc00c91d109464e7a0f9c00d00324744910880316fa07cc1b18147067214bc29983df094602245b08b2f172e1b6c2558b6f16c6494c5a8818916bd2dbe5be814706722e5c88f86db01122de42558b6f272a05dc59184b124a62c3a5b7cb11167a4e52597c01923a2488400688030a6614bc2518b6107be02240428b7d06c6051c5de9305017a009c597803916f21b6c5c884ab096204cc5b74b2f96a2061c5974b97807200ec01b8c1d16192df65e9832327112dee2558363028e00648e88c21009a12c45bf814f24a62e4c5bc84a316c92de60b58c2496c300648e88363158b03645ff93b3012a02f2401cbf1003107ce00c852f0a662dec1b18147003247449d481f3165630b40759221184e013401b86d50dde003425186db16d612ac3d092ed029e040c09941f3984e01341b1801923a230b407593a9028e48842518b6b0072200a006c01923a248841b1852f0a66305c562800d03e630cc6168b2b275203ac2518b6b07be00e420c8c27009a200e36d86d50f421bbc38e92eb172d07ce00c8ac5001a0d8c60b91d1244214bc29984a303e62fdc5fa8b1b16b61484075803907be10645f9804d0db61b5425886ef16f24bac38e8b8a83e700648e884a316c22b14006862d0c521a441b18c17244207cc0238803183e14845929305168907ce00c84a323a20d8c6158c2916ce2c9c0758bbd16fa1b540f993e49857006425191d106c606c433a8aab0a424e7c5928bbd260a4e6c9f28bff184b041c9ec4b618b5a169c5b083190c21200e00c8ac5001a18b43148691008e200c60fcb27260a2d1a5bec36300321b5403686ef0ef61d5c5b38b2725d62ef45ca4ac596fa085410b821117ba2b145db4b7d97f6084c1078be9158a2f1a006cb7d06c6038c00c91d12442003460f84a3280e2daa60fc363003205dc2518b6a801b0d8c00c800d183e05dc2518b5a983f00648e8800d16fa0d8c0718037182e48845f8944317e500365be862d0c521a4400c800d1006128c5b348038cea2aaa006cb7d06c6038c01b862d0c521a4460b801923a248840bb8bf1001a19d4401913c801b00346114b7d86c6305c00c91d1244214c49d093a916824e7c5be8bf7042e00346119055098a4bc45c0400d842e0d8c0bb80e3006e14bc29a804d25ae1b5437186ef25da0484a4b800d05e62f0ca2680b096fb0d8c00c91d127522d049cf93a1182e48842908bf5042e13cc1b18177003247449d080e3015214c49f28c1f1842428c2378b7c983f041ca1a421d8b5a16d42988535043a080484281012399307658a830f163528760288a1c8913104c244911d09b92f2e1028bca983703a40718b189833051c09c8b8097a701340258bd2982f051c60ac14517ed303610190dd22c12ffe07593e296c300e401d8b548f4330cc3d08c26957f084c97c4423972a2e5c33a8b8a86c7108c1b18abf003247442d685a728b912ce31685ad0b6a18c415695d7065d108e5b0801886c700642598b350a5e14cc99491d109462ebc5d4841516a64c1458980e715820d8c0a081431742108c5d5436386c62e6c37a8b9d0382) (ReplayFast.packedGroup 6 0x4b4c4529117294e22a200dc5551002006c2bc85770c7217a43288041008a22bc3fd864d116a241490784a90f8e13543c3867b067222f245ac64d00f60104022807f249a2c7a3fdc01b0aee15544008579115e239403d8079007e010c022807d00fe22d48b587fb103221ac92687e909de217c05784d719d214e465947fb9002483c3e0903f0f921c942aa801b0af215dc2f4865100f601e403e807f05fe4b4c353882f0b3e07441c6904d0ff522d62aa8801003615e42bb88d2915f1554400801b11ca15e42bb88d30af215dc2f4920f0f8240fc48688b890432434861920e803723942f488010ca215548b588b50036243441088bb115e55ec32681d110b9006e2f488010ca2155403d807900fa01fc17f916b116a445c00d8905105e22bcabd864d03a221aa00dc07b0082006c022807f214a13bc254862b0266495a45ad4a7116a20ca472c555100218e42f486510082011447291990f921f1c3ce8787166619dc26a84a90c9a2184925916b10492cce2aa88010aee15e496988dc95a74114830876e91af429427748b58fae1f543ce87870c720104022924b0cee1354254864d10ed1f3e85682e9214a07fc33687ce9003229c2f48aab0aaa45ac418890b23de1f2c38288010f7a0e4444594ed207915562aa88e911e515562aa88e911ad15564748554915f194402080450c6e483c45787c68aab2b4c03e807f113e15542cb88f70bd218dc90787c70f821e1c81f912d121a231485288b495a715dc2aac04500861554479889f11ee483c3e0903f00f601e403e807f05fe17a488b92d311e12436281876e91a74b4c48248b9a5a622e22f4c5e9115617a447488d311f523a602180450c92155e2e3855691a717a448985e911d22b4c469890d00f601e401f8043241e1f2c3828811037e56d40d980af207a324c0b081d11122485c43c48d38cc617a4474801b00f60114020875d026619140128079008620440df81b311a613cca30834f20c621e444881611d3e369c17c8e98966309547b448d38bd20114020875d11a623a4280801b00f604cc0219461069e3cc443c4b2f89ae195433d45e98e9601ec020804500fe17a427784a90c4e4572591cdd5194605c47544b1f89de12a2587c1a103323952585cd49033a3462562cef505f63c5a55ac62b09512426751926b1c9923566308dcb02da36c2460c1451c0122f617090069163170c986486790ce4432457c78723a612a2450c66f1057193495845fd857e538217fc5fd011a010402284fb298e5044a09882b0872228401288e90a0222ac27c891311a619bc852875d037e05a44088909121a41241b795c10366483c3298637249e165c47d87c710f20bfcabd87871bb20be433c48a189f6531c2fe808d1056010402180452822504c286850711824174852875d11ba2aac44d88e50b9e06fc0b486370b82570487490b70b2e235c0cb857917da3d6493f482b9056143c28388b0905722f428288e88ed30b841a390068d8f193417093528bfb13eca63804f00aa1da42fe86c7117d17f627d94c70ed217f240fc053009e16dc2d782b08ed31da4401c8030a1a143c457480380aa014427d90f08ed3015402784fb0d8f10e483b45fd80aa014427d850b21e22352069c0d31d16171c363882b1d1e012c731880301a6171c8458e5f0ed231e4221881f1142094c29c8e670bfa3a52415c04b1cc6200c06985c72116397c3b48c791d16106c30185fb2aca399c74a8e8904a614e441548038b92034a3d0c0f508c6124a3b4c047260a3492363ce8908331064ab240d3808e34940258e631d162e0c06980850d8e0a8c15280cb0ed216e2363c6c7008e34940698083010a012c7318e8b170611a4add8201211e028406b46c7808e349406980f301ea020c0258e631d1616c40e482010ad61842069c0471a4a012c7318e8b17061e84069847110e1015e02b800b0012001c002805905f605f4363933081a7034c0158029013e028484794ef07f51e860238d250096398c7458b830546522c23480d08ed34ff496990748e434c2495a93fe8e231054846421b84360cb2294c49f0c650f964af935b12d2141c4b3852926b625a432289650ca20f944ae87a112b61a9c88b85d5088a429449845298c6a1c843e943e592be0f9426b852887cb14a49ad89690cb2257c27f863507ca1114388911687cb19244b0876912be4d6c4b4865909fe18d431587c70f821e1c81f86a70baa0f92388c7d50f0e19dc2bc87108f4314a44af935b12d2140c2e986510d4e1f4c324910512c21da68f789668e4344148cc89588e2319244b045298c8a259223ec7d705ea56621f2d4b31261004e00980d9171e03643148013001a0f3ca2284a883e719d468a4063801a0f3c3148b8f09510186138942a802702ec0308013290e004c05d806300464da45c3406588c20f92031c01300c6009c9524063817601863168631175203840768b35173e1bd419b4023807e14d42998022802707cc388801301ca02ec5cf80d9288a1b72009d5dd03e6036c05d80130dea0ecc59a4013abba1e8430487110e1a14a405d806100ca018c006880307662eac5ce917b174e0f1c25883e708fa1da400987209007577405d83b316e11c36316870d09a11e860f980e501ce02ec5d4812117c91c460f980e70e2230bc07380bb175203941dc8be48e2303645c781f301ca))) (q (q (ReplayFast.packedGroup 6 0x51d2446c01b221d222e00d90789107006c86b47d180361f4243fc01b231d21e600d91888593006c16447a780361e9a43bc01b20c921ae00d90ec90cb006c86c48618036434a42fc01b20f900ce00d8032811b006c046435d80360d723d1c01b0b924c623b9c25504a232c2373c281047a08ec0b4465b8dce0d12284c65b0f4614223b4c01b084e1dca34bc15b0ed100d634b803490bb01345e8485b80764482390c0a30e4121661d38ab88fbb065c3ee428581ea0a121b1c40506c5015e12b805690ab0814a2348518cd25182426c51515b1212617694fc90831934902483d8c9a4ce218bc64d062d0c76326831c81a7012406948378c9a4ab241ac64d237120ce014950087f319b41fc46998d32536a418c3a32aa11b8e31f949c87ab16a4a894001827a0002114c66d218102ce36095788087006c2158229225d004622183d50dc602cc0028011008520be32693fa905320a479d8f5b03563532414c8292026064c6cc4829832e06546bf482587220e344ab4823a0c648d22ced10520a20b5c988859d06c9206e330924e9033006c0b385af087243d2406c16106d1201684c85288fdf20343f7920f1009205e2d285a908f12046039880980e206fa3f4c193034a39423f2c8a10a311f860a381450cf51f7602780510f5b064c0c78d2488a301540278f4d1a9211447a3472180360914a39427584ca09d43d441c183821c823d4c47308d616e218dc64d06351e2600d8a928ed343ec2774727841a0a24a2343d9878e10141ec46c7881a00f407581450da91ab633091508d3f0b8c8fa468b865a48ec1984641807200dc62b44878cc21914345407f9c2605dc66e407d8bbe01ee12082a880f3006c046910f04521a32021c03d088610348de401b8ed2006a01fc7250f921a8a00ec2f91de5006e01f8043072a121c1be801d00f601e403e807f26b6006c4898835102208c447488ff03a222ac8df87272099010e00e804326b623a447d4043a6b6006c243803f003a224411a801d122616f41be839d0d59006e00e801b26b6215201fc48726b6007401f80430f5a20d440888e911f60744a5288aa890f00749ad8878889305dc0b58c7e8883190491744318c9a4c921e9cdef197e05dc785425982e23af2037c2fb05f2332a00ec01d00de1da443b83d3003a10c412c880908820ec41d18e1a88830074404806f007e010c65b80af115110c600e876910ee01bc21883d383a20f4a218c2590862010c1d18f7288630074037837d0882007421844418d8e21da218c2f32b710f4e47488f680df0074037803f00861eb4419406f803a20cc2e483d312161b0c03743d3803a00fc02183d30f5222321e9c65106fa096400e92ab05ae0e6443b4259803600744284119870601161cf88648083196434f4035871a170429581d113f2411c82d87c90e4a21043c4401d91d21da441e801d0036011441b8817109a416c0e887c90f3a411c92583d30036205c41b905b0f921c94866838d0fba1704020803f006a010c3f280af209a316412c85a1023208542248849090e4232022c83d0ed220bc00e8431105220643f085d50b8245fc3e0903f008a208c40e8824808b0104022875d10b220c2218c769105e010402284311036416c3e0903f2a7a194432c88f30eba2312218c07b00f201f403f95b70462175400e869900f601e403e807f22fe27943e4879d086202bc22090470fd110c68bf87cb0e0a1f24392801d0462175434c89e50862170403d807900fa01fc12f81d110ba21843f4881d10be41740af903c9083110412f483d8ed2172400e85c1108220f4417885b06c2460c947485b807e010c42d837d0f59216e417883d0baa210400e85c12946194432c865710b6220c46788cb05d214c493c485b808200fc02180450f521d74445483d9082007400d88370c7e17242e0803f00861ea41679183107a09fc16b822f2a9921061d0801b007e010c1d187a91079207632c84ff0f7d007600d803f008600743b4884110b6207443f839f10d521fe474889f0b7a006c420803f00864914435c7a910fd219611a91e2803b1da400e4619870e186200ec01d10b6416c3e0903f0036229c42088598ca254f200ec01d105f18f431f881b91d2219234fc4ff0d4d007600d801d00fa2104322869f267a21fc100879e8ff741cc81f8507074247c22fecdd71c4e148471645e98c9a0d5c346455584824c0217fd05b2292411a00dc01b0c8a155417f85e90bfa45ac41945fd8fae1e7400d914f10ee492c2bb91528bd3155442c801a85ff01f403d807900fe0bfc00d85e9222e1ca448245558aaa1fec2aa801b229e20bc8bf837d209217f4894881a905f01f403d807900fe0bfc2f487c1207e445c44a916b105d155600d8645008a01043ae914f00fa01ec03c807f05fe17a42e188950aaa445c465886b0cb2416c1c686a70f921f2c2cf85510f3a1c9436888f1114a411c0e8825f0886455c46e4555808a006c8a787d3220a416c2aa855110c915562e1801b229e18f48bf94dd0aa92256394801a90b301142a888f68ff7006c02285510ff5200631e91988fc30e3c3f047fba2d620a22aad05b22fa0e1c42c401b8bd20104022807d00fe155429b88010036226c3fd85770b2e45ac40e88a9294e243444a88af2af6074494c885a915f01ec03f88d68ff7006c2aa85e900f601e403e807f05fe) (ReplayFast.packedGroup 6 0x82a626c20f042e3daa619c0491865310e6218e5b05f639aa625c2f91c852b1656282f705f23bda621c2f705f239724e4c51f0a423f12480c901139130ce0238d18985b00e49d74bbb842e2eea460cad3118130ae0a0813f026e39225f5cbeb0c651b9637986e528352496027892496c32d7c5b08193031e345a612cc2501c603ac6604c25992e039c7864c03980634ec06d8c96984330846158c249837306c6a24c2b81ce038461e4c259942036c6a24c2181c603ac06e8c4c983f3abc6a681991cb117a633185e8983b39440d38f4c98371fa47994c17828a04e46cf4c0fa52647f46b04015827e0052601c0e301ba310a5ffc89f0799278e09d89e297ef084c5fb4bbd827e2ef25fbc14125ee0d125f9c24323260aaa5f8c0df1a892f9e20390209217094c4854bd781be039461e4bd5820a04aa5e8c195031a3a525e7c195031a36925e1c18d18f12ef60a181371ca5019e02680669777105c9e04b9d8dc200140584b97811e4dd25c8c289051a340a363c6ef0d8d2e161d5833096f710742608b7982a213ba411c40d078e208a5bacca302ea3aa2184c64d061218ca105cb75041608541038f9884172dd47c7820b1f5d2dd6104821704263e525b9c2f705f63db25b7d2db07b11ece46a817b0f652d9e33584d096cb0f6c0194b6382e605d462b48d5993623525b0ce391d4606346984b5f96be067c0c4819b1a312d7e4848187030a347a5abc16d02d631ba4f5cb0b13d606140c58d2496172d5c4f58b0a96af34ac71981a71d552d466a78d5f04a6312a5a0d5b108a6113c6c54011881a004212cc25919912ce61e6803286cb0e1c11985c3291a0d92296c64d0a6219b4958445b87c614b4ab3845a9667056407f8788966308dc58fc52f0b9616e2587d34f099d1866119861895f3170c90c44e1827a12c427048bb809e22ea57bc1c503c92b6610b803902824b5a569c143028e05246e44a9b8b6616b423c4a93813a028c1564a1d80724ec24fcc54928fe4f824f8c0f127e611bca5e49ef81f652824f6c1c3053e10942a4908b263e098a4f5c187161d27966d98ea302ee32124f1c141028a36724edc17102da3732492c0f30119178e2f18478920b0144029832c835f058428281ae8ee71dcc482479782fa05ec6eb475d9c323f9c671817d0f2d1ab63ae84190d5923967bc88e504a2095c66248e5966232d23cbce191fce3df43cb89248f9f1f3c64e8f2102fa37323e7c8e502f21f3a4e4d2e7205d26f666c8e0f02ee3ca24d9c049020a46a2492c2fb1231244e12b890b8a721d82483c661216924167ba825319a9240e0d181a91c81240628f851d205523fe01e803b006e32ba161d33503da0b0c154486d90da2a6c43d48fb8a0a140456348f78a0e4d0a479cf191df20be46e648f19c7e063469a47538a7210443a948ef874627f2474c39d1405234e2ee9348919f3dcc7e482f91c0d1d869ad89f10ec2272449289ef02c20e844698af88ec3233c3e0903f0ec1233e49289ef119e27b43cf908b2b4e48544de4761a6b61d844f848e595ee381a467c9ef26b6233c4f848dda576422c1a442e585ca079a46dd08b0635235e29386cb0d45233e46789e291a7141c4f147618ec2278a467c7610fb21b443e991050a0e18dc17486a106fa24940d9838f0a4a26f426b90590c9a46344ed47618a0e490c88b89b3056227aa1a4c2e106920c6a29ec6390ec21e1c29e8679039a0ce418b47cf9b9a05ec63142b18bca09040ff90ad0f9e445404e82b09197205c30948c98b9e3712462c4d70ef122de337866d20a922be12992d49147041caf4486981e24fc2427c50315a516761c1859c8fc314442d0477981d619ec33b87e10ef120b62d485af28165082411d41d08864b9240cc241215a207c40c481b85c20c5a388c2150e211fe621c8511290e55823b3c39f24d916163a187670b091e8620d87a08f2f338c12b8f7c8e0305249fb468983ba437a32ec21929d5168692690e3043e07f41fb866d0bc653c445784cb2aae04c40a8886b117611fa29fc127005a0792223c1dd263d025e04b816886031a241e2421d8712203201fc03f1205060e38087d2807f0c0441685c30ff20e4401b803b007e45f43e4872504be08c44278233088a1f2c382803929da060a01fc301105a1fe41c885c3006e00ec10e8445046600fc12f421d8c7e21a431b8901060220b43fc83910b86087445b803d001a0b8c40d88c91e861974483927b219d0e5e2e5823b072e53440f1932086031fe48598445088e00ec01e803922e623bcaa188690c7e0b5c1804447888e2404427821d116e228c46d844ba41e44649084447909e111c2de864311dd111e36182cf043a22dc01b803d08961e5c3b6853f11de16342238614889740fc46d92bf26b6241a223c481088e228a10ec8a30b8208742ee803d001a00dc01d8439118a1f243ce90cd0e4a14fc22588ef0b42171c324825f0b7220b487b94ab047a11144278045120e1454334882309f1231645185c1043a1a8a29fc03b007a18f429f421d807a003410e882d21ee11141c487f8843b0e443fc401b8036087245ec01b143922ee00d91109173006c83348b580364672457c01b23c1185e00d86169157006c9164575803615d2454c01b20d5229e00d92ae914b006c87e489f8036532a44dc01b2249225600d933e85cf006c17348918036)) (q (ReplayFast.packedGroup 6 0xb26091812500660b248f34fa19a92069472a4f898be63e227ccc5a90b5e184a6face3119f205dc7ad4cc59bea05dc6624f959dde33e40b88e309ebf2ab405789e89d673e546eb8ca502e23aaa6f3cde7188132e610a820d040e3d7a620ccb905120a346204cb9997231226f3cb9102e234b66f38289051a34b26f3cd3105163aca5c8cb911bce0a2c6844f959f2a36f40b68c6a9f2b05dc0b58c8c92f716b42d3897b0c193e3e28383a1261e414c92e4d839b0610442028d889f1317fc2dc4f7f8832540c8514ac98b863dfa50fc5cf0ba6287c81d8ac89f0710ac21386109eff08cc3914e8f9d1e063c8044cb3996636927bcc5dd08fd03a607480e31989309e21394788fb700342088405184d1b8e1ce86e28ee31dc43ed4f75809e015423b41fd83fa00ca7b7c1b30d971b2c29248d78b82120c46b4f61879e1542365c6cb24290d661ac808c962f173cacf4b11a0a61d9a3a4c74914552c362de876083832c6c5888b0d162a070458b429ba30a0a6a715c04f1c550a8615090aa9c83062480946b78cce1ada70fc62b065d37fe0d08d409ab33e84144828d1ab134a60d481ab1a5137e670e8ce702e23b7212cc2591bf1303e6078dff0336067c6944dff9a6e06947204c0f9afe3a1c0cc8edc87cf3f6470f82f91f050f1e1e3840507cd2c2e0b58dfe93d721aca7148f193d62c2c4788191181d300e108821704160c7c7b0474995f62a3c52b874915e528e651c8c029d37260c283897894733a6c51c4bd5a5721bb637686f98df22f527b6c8a706613dae124832c9ed33b940c490088023039c00847198e325202460c13f118127ae0af89ea91f7141c47d44e1881213823fcc7f920b93d9e0a681f484370d2c10d4249813e09227b1c13725f52a6e54d847a97ab04dc5ea4c4d842631327acc153286d27e611289f8886f10dcaa54f0b8076566a783c03923fd20d632988348e2303b4388466b8c7e49a22bac66b0ae93676865820d1efd35767db8d5d1e15315e78381411b8d11ee2d985ad08f52d8e62b8b629897312c6ce4f4598e6094c7214cb9851632e27a1c6450d19360e6c1840b1b011b9607386e49947328c779820f1e0d0926151824892c714cc29885b30b5a258a737c145027239ba77dc5a50b560aa277ccef901d603a47e04ef99e2203b47a64ef781d603746c741ed844207b277ac03921cd0b9684c833083db0b940f64ee9805202f2644cc891d5e39640ce8f5a9d5303d48db4c89991206140c58e969d3706540c88d289a4f349c78a4b419682407cad84e57951e0e0452b4bd197a2395a601ce591eb6069c6a64bf19aca3f1c0d58fb880ff01fc7964b57a2da2d5c5f88dc097af2f5c6014ca182f605e46374c899c8206447774c6d98da05b40b58c5e98cf319c6dc8c891d4d319e6508c8902da319a650cca11ba531ee63d8f0c998356847964277998209da731c2e70639172e2e58e629bd70bbc0194c9b99363cca6eec16b02f23b52224c4491d3533066608deb05ea377254ad36915292f5e0748bd69d3305c40b98cdc97e305dc6484b5f96be2fc207ccd5b1d6e0664732407981f201e2708c16f02d638426f7ce991d5e39640cd8f3a893f127c6f74e999d323b740c78e409d3306248e14e8b80ee01cc277446b88d656aa744c1871afd307e60f8e891a6e06347204e89830e06146944e2b81e601e270bcf511c5605ac7744d279bf205ac75e4ce19e6639440cd8ea6993733840bb8e1697a32f4464d8d26991f461427c48db91b654d262ec3b124912cf659e8c8f1b7d1126744844902da3172647c177191d336e7698e1102e2336a727c955128a0e1c48c4c8982d605dc64442e59e920b9418a4df1a66a473c19741158c6204526cbc2e71e91330613b82fb05ee3d8264dc1911b2d325e02680491c9d31ee66081771be12d8e64b8c9b1ec208447d748d589e61ece3d988d516c631ec6d34e89889236b2636cc8102ee36ba045c08b25c52cf60b5816d18d9164e2c98b13167a2c340b58b109bdf14a41838dee9cef25344cb838312bd2a6e9bc8a9a9cc700a40f442838b4e16d41414e5f8b4e16d41404e5b9c1605ac7664e298b524832615c5a52a61305e60b8c2a994f376465381711d59386e20e83fe9c0309949004ca182e232826f7c1572359379611b91ec9b670b8418d4db1838a07aa116c905045a02326cfc64925e911e6435847884ef3d8c7d582f91bd9099e13b82669abf5094a114ac5958a370c6e482f51b9534566af8d151c160be47ba4d8b9fc23e2417c8e289a4334846e9401d9b8e00747834d619e9a351422a8f449abf345417b82f51bc935566f88fad05f23d9a690cf1b05f23bea68acf6f1bfe0bec7e54ce9809a012c0238d5498cb00e401e803718c93216a1190a1190930966128ce89a07063c0c68d78985730ac6ce813b1b91325e64d8c96984b03a46124ce9984a03b40728ca098b300e401d803718b1332601d8ddc9967063c70c4cb19e163c440d48e4695a32fb456887609633003413d8b1917be2fa44898bb496c310748c0490996c2242260ecc1d1a89045608a8860981f065468b47e99a421fa47404b5f81d2303a484c90916be34ac0d28e3297e32fc46074caf830a063c0c88eda982f04fc60b4ca3841a084c77a4bf181da2fc264dc215041a084c62b8f70992f315c6264c858a6a18ca62bc20326ce) (q (ReplayFast.packedGroup 6 0x325213cc26904f216e26c4c627099d361e01c803b1b85360628d8f0e9a9f34147f690290822405a63ec04d008e35a46c38d4f1b0223d46c44c6998fa31a40b68dba98fb05dc0b58c8a98b731f462d816d1b5531f60bb816b18f936e601c803d1b9d34f678b8e9c9a1f36e472d485b9e023bcc00e885a9a0b104c80d4b0b9d862c2c78d4c459e9619d47a74ad3988a34140bb8d3c918323045698d0e939b3ac479349b7807200ec6ef4385870a27344db4de19e4e37847674d479bfa392a687cf1d028205146ea4c4f989e343c6a3501b881a105480d5019a612353a7f6c40f082e40627e6c049008e3472703cf211d9205ac7034d0f82ee343a66bcecf19ae05c47064f259e4a372c0a18f269eef104c2068fec9aa7012c0238d529e4b051c09f8e0c9cb7396c7924eb1aa223b3a73ecda11c6e05c463a4e09a7a62e8a6fecda102ee31d26f0c16d19ad37266d7816f1b9109de75085211d9d01be13b8ccb1d6201bc7048e7c96e734b40b98b9085eb2dcc6f082f51bf93b3615c90fd1c170a346a94cd59d9a382c0b88cd480df01bc1298eb09e2f05cc6e34ea79eee3f326dfc22503c936e66df816f02f236e26dfcea702e6374a662cdbf1989333e78f8177199d35a602680471ad11b6e20986da9bf73afc6fd816b1e2d45ce683816b1a5d45b628e851b1e49382617c87610a723822525ca3514953dde70682f91eed3e467c88d5aa2d73b44707817119b13b1e252916a9c0b3814763817119a1458e8b18ed4a2d7054c8d64cbd9bda32f40b88eb6a2c73a6470945bf83a216fc12f4ff59fea148479451618a4619dc24085771509453e1d7860c8ee30e7c3b8956a9f931e1c9698577225926fe5328391137d26de1c489b69b8b17546e24a3d9f920e3c1c489fc870b27341c28a3c939b0e2c1c0838f139920968a78825071e270a8abc04f00aa3de28a9c0bf2afa030263fd4cd02de05ec63f515180620ff20fec66d29e650341f981fc93a74a04930925513a5453e534838b13f5187e11a839f0c3d27067968cdd02da3b521c2c381070a27028a4c1ef2575451e13f839a8edf1dbc8a0d0c324c117a62bb85e8a27f1944a86507d8cc6496440291aa946b0e3c1c48a34a0a719248344f2b8c5e1a3a769d4c9066d207e21f843d103e00ca756cffb1cfe12bc7fe47178e2e549a2c5c5d90cda162c73a841b28a531b6361941698d731b46354e278c6e4d549304e11a6460cb26ecd08b1b65155e83485570bda38026dfcdbf02de05cc6ec4dbf9b7e05e47564cc59da638447954c99a76a2e8a631c5df058252d2588ce131e5a05ac76a47b1873e2c443d84b69a0a641f24f2cbad16d205dc59449db93ca276c64e816b18c531ae6e48c9902e23a7a4deccc51e211e5e6778e2702ee3d32177c9bd0f2e32940bc8c6a8397091417781ca9fd32e440bb8c4081374adc05e809b09f13e4e14682911f2539f673e8fe8996b02bc65a512f9d92381c0b88cd29ee321ac59c4e7d9da6066c73e4ccb999637ec0b88ebe980731346018f71041a3eba894c37b073543c6750819d1c95424684890f11e6d449676b8ea3035238ca88ecd3f03423a827e8c9051ed93a0e0e288369c830b3caa74d7b9af63732601c21518050c2672f830904f5318601c803718c138ee10982151fa1345611181e499572b142908d1480df31840378caa99c338ec6704d7b99fe067c6d346038c06390474181991af539060cd819f1a4524064808e409eaf4474742819b1a493d46598823726bd3b66109932e920324047a84e4192023d5a71ec6290c5a1a422c8c5910b1e0232699ce411eb5180e6998ed9034a38f22fbc45f0c0617dca3851219ea60624806511d833e3a1288cc5a90b5e1842848d0f121213a166be8edb03323a1237ec4750dfa11da888c5dd260e4dc2142c2850056510255fc2f7157d43f6144820705712bae87e818915d543f676d81931a6943c687890fca21f0b1c25d50fd995e38fc0cb8e38a1ef30ac73a50f58b5616c43084f519eb6146c7a84ed7833a068c7264d4d9d5e35340cf8f3a9a8701340238d429c7738ec0c481851d0138ee76b818f1c7543c60c481851d094366809818f1d2d435e5e78d109cef435c73b90d8978732945e18c50a1db35f4742818d1e6d437e361921c8a1723dc56e850b159d39de86b838f072226ea4e3d0df1cee0e441c489c69cef279c1c28a8e9caf39dc72b8e7707120e3c51b50e7868e54dc40d4835906a43862968992a1bf265ca338922a1bb020c0f449958b7a18f44ca50d9929a0e3449150d793ce265c1c58a56a1a7198ca2b50c1a1a643041c69146a1a7295c51b8387137543064f3837f151d42d613683ba8e4718fc16b872283db09b40f65099842e4b5a849c92909ae2482848ceab03363952847c48f09224242842c4192a06415283ec39f21c141e64b3895506fe24aa83bc62728bd41d64d68825125929fe1c08a7ea0d749f451f838914d1419e1d089cca0cb07fc1964bbb82922eea823d049025141161a383baa05714b41fe502187420e8c4984b0d8b862c3280fc34d069602324dbc391136d25161c3838d12893f861d08fe0a00f18dc9284fe18746284a7ecc3f316710aae2d582aa9f97194490186789f932504aaa8a1286b71704a2a435986b60d623a6c0890e991d4e10887529f5b08e40194a0fa58a283a7d5c10b2a71) (ReplayFast.packedGroup 6 0x99470091090bb2146406386150b2e4a742a381fb0951031e87d920b11363852045c4f10aae482c3e885c921f609fc2d88c81113603fc4388c0e80771d348c3400f91721462004c4f30192022c3d9803b073617742248c6b0b261ecc21c851104963804a559109047a08e4007848f08ca11845eb8b5718d6084c15e872f0e2a002462c8605167a39e459184ef02a22422007cc59049617742248213089a30946338e75057a1cbc39587350e3e1bac3b5800f08de033c1578b23082621742468c690a42374464f400f84261134ab18f1718b6379c0f88855001e031c3e18c3f02ee3402045c03b0872144406485dd0ade123c232849108c250ac95380bd23f6092c2e48b1f0052009c314800d16b24744706803d011613bc9fc95cb03d204d40098b630fb60f9a2b7c03b0bba15bc1e294b5073515be01d85dd0a221134064856f24de0e6c1c28b5f1b92071c68782131932372493780bf018253dc014802701020abc2fc85c703d604cc4e68cc5136e3f345dd929b158915be01d85dd087214442e48e75077609a413c8f970a6650a4982956280770f0c279803a8aaf17242ef84bd8da6332c8b442678bda099a0e3c1c71a7a05bc0bc8dac87cf0af48af872f0e2a00260268047001235a480c8d0c838f3c246f6816b1d6d00ee28c84ab019200ec30285f30e9a071c5b084bd2876309c2b8808301f61ecc1cd923103f712fc70a41c78be618142ff86dd291e2c8c2248c6b167a105c10981f28077146425580c9038e12fc46086dd07760e6c12585c900761aa46f28b23089231ac6128c6704fe13c42098213057a380439785ed226650f459e403b8736092c25f88c1098a12ac5af803b164611246358c670826084c15e872f2266137429086411a86457a01dc39b04e62d7c12584bf0dba230426284ab09e209e42f68d9f1806212409781fb09424d0401d8b0b0aae0af4397874106860cfc6c583e70cea2b6471245579f7e3f0c7dd840903e500ee6748b5f1182155c2b7915f007200ec6c38d01030e36a22b7c41508262f9a2abc8c10ade155c01c8cc88adf3d5442d45578c2e1b6c2b741fb96be23046f18d4f18fa444c8af87831b8e15bc26e8521161635549fb41c78a3203240fd83bb073617242788497092a24243548de50b2609fc84a94ab0aae071c86e80d483f7032428c81fb1efe51a230bc5210ade4e2c6ef8415080e05ac770456f9d7237ca0fdcdcf07750326279935d0192482c87d8153288a049c8c380f103f6129470884390a22054c093802f24be45141fe8ec70ade0a9a13ac153024e00bc30b897b2ac653e476341fb819214640a98127004e00bca22807126ba3772064c1fb0192021c0938027010637849ae85c904ea45a4067890884eb4d7410c832c819303240fdc39b077503266f083bb0fa217240648275149e08dc8b481fb2956117ca8181e884eb032479385d90fa217249ae84f1094612942dc823d120a0cb433693231eda09d459c83f50a3109d609380731fb200ca064c7d10b924d747f48a4f0bbe08dc8b4917729564fd413a80c91fd93fa69ae94bb1e4f17249ae8f2706593e5e298843924e137866f08ff31f2e3fa27f9d15326ba4eac13485c90a621764884827928163fb628c843d1bb93fa68a99305149e4d742528fe9010238440934fe9a2a64c14527935d017a00a4a5d4f9b8216025a7cbc083010e4e1a6f0cf590775322e07e944496eb37845ba817b02de322a648cbcd0db9270664889c09ba305c46e84b9597562e540b68b269f2309ec8a682808b9703dcaa444a7a79a09ec7a880cf0b9621c2172d35d05c90c4e086802d279a09ec25383131abd3d3e0cd8e4a96b32d645cf816b17113d2e099802d02224cda79fc6311709332e7a8933498bf317c6654f13a7a62b42787c3db117136e67928db89e03009c8d88e0c9df74d745c247af9e2e0cb21c0d06b0f5e11141c4838114c1382e7058f909d4b1944995867a9c5f0a341448f009bef3bec8804a7f94fe3c3a663ccc71bee05dc7894dfb9c3205dc79b4dc99b9237ea648cc912aa63aba648c16f02f632426eec66f1ed93286a438ca09b1337740b98eae994301fc6508ca902fa376a266cd89242613326e0c1771c5d36de0b78dc0990f18acaac909698d3321c6db81771d492c8e6348b229ddb1484a9d8eec994f1c7c3974b3d967a329a79ecd591f723e5c1488d649c6705dc67a4daf870a458a640c5ab22c9315e2ee947b0c25216e62b885a98e713648af4c5f98be05d40be8dae98bf317c0b98c8098e331cc0bd816f18e131ce63981751c653c9e0e494fe9e2f15ac5314f078a8a503a780cfe91a713bce9ae89069de3293c8f48a489d9f1724a74448988861222386c74d0e1a46b26e4cdc902f2534a667cccf1c053ac684680e501be311a705c2891c153a767cd8fb1051635ba70ac66f0d15383636e940a9b6b05240a08e0c9a1700e401e8d0b1c2a067c6da4c95828232526e5cff322da3fd2133d37f04cd36e64e68f770db614846e58d3d1b72457a6e3ce9d003a3c3c7838dc69b973c247588dca9d87011c6dd4eb18072457a710cf3d22be2e7c7c44dfd9de23c041028ef29bbf14842038e209b9f12a4313862b1709370e0bb8da29b770a348464dab86e20e6a661c51b1e7d325609d8da094ff37cc0bb8cc2949703dc04d4a35946a29fc5254c5b98b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c5a842cd8892084c5558675167a18146df8c6718b2104c612914b11d6212c41388e72952218a13bcf8316f109d686885ab215a0ec41d58a55018e020c438890884cf13cc000826721f6482c1d683a914aa42b486880c711363202133c00109e6099c1d38b57093246c425282f106f65714640822b0add099e00084f314aa0f0c16982c716ae4d7406341c7a74a2c4c5d1817d16a507167698330818f0cb49898200801f033c06b8511055d0026014801f004e08f445540018002002406381c509e6003c9ae8c8b22a60b1c2fa8601070a3824a378908838b002427980c7038a454c0008c8b13810716004935d00020b34a2282bf038a4f542798c1e838b00240638001059a511427989c0818f0e6c007c2cf00010026000800f00020b3c00483ad09e60ee46d740bd89e60262004c0010012003c46a4099962236246db8dda801f0b3ca67400980020e6c1d782710a8d000600080090b96003c83f930526ba2422007d35b0002003c9378009069a13cc2ab83ab038e0e14278942b1c0e396c5af8099198a085420a80bd1e4a031c2e38457136e3b0c0aad1731a7d031e792926f285643d45248cc51cb6381c0e395730c22177428c80c71aa605543888039108e06cc6bd40c78cde0d2c19181c50402134404295ba817b2d84ab18519097e242204cc385193217b42fc94f6801f002427882750756003c2ef8b312959003e13a8009075613ec00084f309e202642e4834d06964f5400780bd1d9e55cc73a93970bba146425588490cde53ac13384a11efe031a133c1c71a1e03b41258cc5042a0af43978415060a342c19b945119d236e436c8e57147a28d40dc8155110d031e96284d0817b002400084f309f613c404c8275001e0eac2e485ed04ce42ec13e940b0472031c05e808500e2503c32492c50952512c5b240c78002002427984f104ea099c2f684fb0132003c9ea83ab1a1e071c1259503018e4a4420c827716e628f213bcde301da381c7928f771aa63b3487e820d1eb9031e191856b018d003e1d584f1069a0d2c24a8b61001e0f3428c866f097e09dc7679453060a53ac19b43058c564d9418242778cde0eac2e485ed04ce42ec13b8497281653c445c427589f6002400084f309e202642e4834d06960f048868615296a0df41398b4b27aa17742ec851904ee09d404280710172503c3248f0f095109d633794b50bb2173430a885f09a20c8c6938e171ab209d47768d4c84ef125424b92e8813317241a6834b01f64a94014801f01320254a0887891492100c20d84210b16532467482770756450c7c4427784960f04720837d04e617346f18d271ab232e413a93ad1a9909d65558a190e920d6c51641559a5a2e44144828d02d634e2007c5110bba509c73a40018012003c1db83ab04ea41fc8d88155094a128c00086b1235a0c4c297939727a6397c1158ad08003003c00483ab076e09d483f8499094a46c40aa8339069615bc189864f064a19b4000866f0a310006612849916ea4d7422682770a7e0e142b8844d121211bc1c08dfd1c9600047914381831e062471b427796ea48cc87b8577070233840f8858504ee14847a7458595561d2493086371ff10e066128ce10ae231fc6388e570702148400082071e0515c67908e71030a3b22189c313235a0e14704456fa36200849ae908f0a3219bc386427587560edc46a400fa6b6003a0f8d06b03e228f2007c4f30012003c87d9549075201c407f80f11f3232044bd95251b5e3b1c33782750a31003e007855787360f02007c0090a8e46c40178021004e12941a5800f0fa2320445c91090a31003e1a587d1211e003a2a3c4f316ad10160a68f4a87cf31141f3867519e205b477343e799da05b477142698c2a1bfc3094009a6b60022132c405081e308a064d3232681031e5b385e30a31022e83b84a880df0be47854009801201bc93b85c900de002407b80c9011623f49828b8f2416031c28c8ef1065a071677482012ae615ac5b340c780de002407b84f10192022c47e930521f61774ab18e75228a52ac88482390f5d022e07b81bf00e643ec905808b28564a942e48029004e02649a888ab04fa14bc0f4408b81ee06fc0398b8f21f60e6c2e48269254a00a401393510dba22aa037c4f3001243ec90580c90116317c0e28385197a318410980c719aa03b413280f111fa2e3c64a8cd70826458c0378287211a012473e406f87ce033c037802903c90f9e5ae8b8c80df033c01580d50bba317c43885f90b8e336c1ef867500de093a132c385197a33540768c5f0426318413283e7008e36d466b84131b7644ba1f3c38504ca32f466a80ed18be084c63090fb25b212fc24a8c951f9a44bc6dd819f081a3b2a132cd07188e05c469740c7838a022c279800921f6032427d9479070a461c0ad8cd718be43ec905889b192a120465e821318c206c47e691630c0a336c33a84171556149c3c69105018e0a1c75840c798be335c66d8675225e031c8bf8fe116110716045800921f6482c06485c9246609ecac281c503d2099487b95031f223a0c25481fb25b10996004920b011609ecac281c503d214dc91984f30362032427d8481230e056c1de8605018e41ac72b8a3d0baa4a140f8c39f1fc20e3c47740c798be32f466b8cdb1c7619d400184170b09022e279800921f6482c06483b107361f4427885570116) (ReplayFast.packedGroup 6 0x27942c980790b5a467c01285310a66185c273878b084e16cca0188f708fe013c75480f50bc60d741ac95dc86bb18b42d3862907360d748b4937f0d191906320847b8a62185c2738079084e16b4a4392a526a2009c04a847b0d29121e5ef8b8902de2e7a03cc6890c2e139c03c86170b5a258c24389e511ee1aec01244878c2e01e44b186a9090e1a1438e86b50d7e009235ac8f7175a2d240c68b828d0b01e4342448780f2185c2d6919f0d9e009203cc6170c82139c30b80790d7e14649828a9a80f301e424386410c2e4c1454d862d0b5a1ad428c40798c2e1a0c2d68079233e009427386cf92c61ac647b8c3880f3185c24c80788d13126430b407980f21906279859280f3185c27686170d0610ac31685ad0b4e18a49d580790c2511ee9fc8a9483a700341e7862d274611ecacb84cb280a12b455e8aa303a6576c59a8191169118be5cd8ba31626244c5d7458b801a00f492d81470b15185e1a786290c5a1b3a307d35d2bb917fe0a48147174117c63a38bdc8bc716cc29a853302ce22422e6cbab0b1704f45b8458599324ed45c3817316a515c610682071765151e9e98e09162605d45c342f1801e0bc4000864d26064b14923453f821e025a278d09b10360cb4336950a889333fc0be8c3c87cf42ac48442f1801e000417882cf058e0c3687383470b8e1934873881b28c20cb4336868885e3003c822800085a3094c78542cd8722430c940416d868e206a007c00f0a6216b40b682cd11fa053487d920b0762461c07e8268814f22f42d985b505a20b04279827701aa029a13bc511280907ce2d685a704ed00d62d685a7006a183a03ac07700ea21ba0b6c2f1001e0c34316915d004a00041cc85ad0b4e14c429a837d05e613ec1f382cd097e131442c84f303e618442bb953503de4db4531926f050e2e54612832502da2e845cf840582920cfa0b6c52127ca05b459243259556287c32886a70fae1f4c34e91050abe274c57941f385e20b3426284bf001e0f9c255830d00020e6400683cf0b6616d429782f3018218143ed84f32856164c5ca8311117a2b4405380bb028e465414383250e8e07cc19f8be887cf1444178c00f061a000417882cc861b2d2c56a905e85e350141cc862d0c6214bc46d42cd801e18b4a308000818316b42d3860f078600d656a8612801f0004450800f076200d43d283a90002482c91f80c110a109662ed8268818319a42024035801e0ec41d483ad006a13cc06085190d2e03c40df813508e61194a22926f000219341798c81089200ac06782871c0a096467980ed067d09d66738f8104a63ee2130d0cb1b3a31347d740c189e6003c1d880c1280a303a060c00f00020eb41d483b1006a0b8434b851924160004326831b095227e42ee86150c1e44442e3947e80cf402c290900e801f14fc1d784f30002003c1888307061a09841c98035093213c425180010c9a18cc3588f892606019c93780c1017e021401587e520ba40acab1406780023e2445088ff0d621464133844d0bf2353c16680670a32309400082f3189a242423782750366325c9fb42cd95560b341f3806785e2019a1f3cc25189a09d48a583e6859b0124475888507420b3229fc4f3001e4c0c6f744c78be2442a007c547006a003c13080010c9a030405f802b1142021413382af0b8e4dba007c4f30a7e003a224c4f10b720d6c254400f800213cc130803516ae0eac1d784f10b0a3e2400785df055216e42e38dd8801f30942248c6b0002276c17985711056131c1958c5b05120cfc09a88c10266009c00745718ae200022c2c00109e62d5c1d782610c9a13c47c485851056131c1338519102e42145bd84a88b0b00042798b5704c20eac01a8571a13618bc18d866f065a099c2b7c5c721150d6e2e392cd26e21852130c03504c216c41ad45578b6216ac7d545478862000229fc6c116ad09860008393006a098418693031ed609849818380867f084c15d9139067d09d60a2827484c300041c984f30b6216ac01a82f313b62d5c1d583af18d61124109853f013e092462d82890a8e0aec397874104c2278c4608277897e09da2a3c0d92862309229fc00109e62d5c1d78bd708920eac63582130b6216ac17983811056131c13b88c1065642046f387430e620aea1c0c4f3121100d61cc8001806a00021adc5ab29ed0cde6a68193031234da000c3372086000201ac001006a0e5419b80bf048e43421a6c2310b7d0cde01a8001216652e2192cb8b02da2c6a01ac0350c6213cc00085b506f500d69ad800109e600d482143138b8e487a182c41322bd09d609d81491ca5099e8778518806b099c000803526ba09d4147851885e30bc40cd818f1d3d0bc672481891c690b367268c7702da38e2147c2e90cde2e1213ac5dd006a4d74279800104ea099a033c8e31d8100d6279800104ce00d428c84f114aa0eac86882e9120a49fc424866f048e2e1401984c509420f3201ac4f3000243442d5822f215a1774226826707620ebc22483ab18d6084c4ed8a55072a13ec82e827504ee2c8c46082cd00ce30943088c671b7e14842098c591d861f0c17884d7051e00d41448a8b14c6316a178d13b22e20e8c4874035806a0e8c147c845211900d65138ae915c227845288aa9051e00d2033c4490426276c302949f08c22cf45eb8675000644ec3a18de7051a1cc499a82bd18b2)) (q (ReplayFast.packedGroup 6 0x1dcc9c542238a5e01e4298940f03be16d404285a700360c3c13e85ad20f60d1c78041f380f20d1c00041eb83be01e401a83c483bf006c24c80c1003601e400785ad0b4e077c308806504ca0eac20681eb285613cc342840d04ca00341e785b50c6214bc89482f306221ad425e834515a2108c0c48c13182219d45f741eb8756169c2d68611001a00f41e785b30b6a18a4125839926ba2d8c00993891c42457c5f0818f16ed077e060801b00f2003c1be84fb001a18b42da86310a6215dc4bf86050b9a13cc1d586c1081a12f401281df22520bcc259926f024604943478277065e51440f795d7064a0a1c320801117ca0cfc5fa41df8c5a18c41cc8efa818301e4060401b8dba006c0ad85ad0b4e3e0c0ef91870c21077e03c920b10dd04e6318852f0a6a1a1c0f5401b84e60eec36e82730c4603bc9bc87db09aa01e42d685a702ba2df47c1861103e6006c5ec81390be24e5c11181de8273004c2d385ad0c22120427d8079001a00f42da86310a5e0c7413e8001285614cc3178b1902721a248468e77257e1b04012427389e61b7431186f500f218b42d686310b4e18a428a861103e609cc613887e8a2b01e400786dd09aa13ec2d685b50c62169c18d912904fe3e0c308848126a21bac28a860f00491bd61d580ee8c4701e436e842b10de087c298852f03e6503c31146eb8b5a16d42d3827f0ff24d42341c5b50c62169c34146bf861e1b3a2b8c57117962ed2343c5f11e9105be5d88c0b02de2e6232dc5ad0b4e183230bc079001a14bc0238b47167623d459b43598bfe08641974205801a30bc59682050021049e1358631074e0c6c32d40798c2e01e4343912b06b101e61ac80792255023e1c388b080f30d640398021011e01e41d48357272e1fb409386be86b3023c30b815b230e0d62346c6eb180d0d6630b808f0c5a18a437a83590772010c34643598d860d6237ac08f07662c02375c00d0a5e30dc594891317890c060068bb90a723022047c6c3069e44ac04784ed060218b4314834f0d1a023c21588768db3083c61646cf85061b1e006852f181630ec596891317911afe6058b6d05f62f22180c6c306010d06128825516290c06180862d0c52449a180c3410602023a09cc13f02722d3a35ac00d079e14bc0268bbf0fed1a3e3168f3e8d070c6c8a34341811e12643168629069e0d043418609075e1a32341c6c322cd183e29785330a62445c4cd89931312269429186590c7a475a299c7d30fb2441436885232a1109ce139942a86830d3c316862906821a341d7853289c304fc27045ff801a0f3c316852f0a6a18a4af28c848a670d0456044e1828a2d6a1a0c08f069e10ac341853309c20d04047862d0c5213cc2768e2b0bfd0d06047834f0d060d04299c5ad0b4e0c6430944e180f20d3c047868309c214c429984e70f160d74307465b8b6a18c4894460f801a2ec46178bc916da2e645fe820f0d8e4ffa2ffcbb1187206545a644e1869e023c341834180f219c431686310c522fac5b68bfd2bb22fda047c34f0f760d3c36e834113b2042c71e8577081a01e400683cf0a5e1ad461084f32746164c4b684e1011d0d761ae86f517a5162e18b860e86830d3c2c583408b272644abd89968b1718a4316868f0c0e38f2011c0231742084c5cf4023a6fe4f9409180230b1502569f281850d9e22f404a858b830e17fa1a0c341069e0eea1a0c34f0f7618a4316834f0d1e0ebc1a044e1841e4e421a0c34f0dba38f44bf840d00f219c400685b50c62173425e84e122520bcc1a08123011e19040088ba917822fd45c98be50cb622ba047c0790fe61fd42c9808f10c10d06318834f0b6a1b74270912905e638f44bf84bd0b9a0bf42068671001a00f4937858b0bfe011c88987430682061c9f2458b8c620d3c2da86dd09c244a41798e3d12fe12f42e682fd081a01e4338800d007a1fcc889874306821fcc17e86be86830d045d044e187320bf42e686dd069e38f44bf84bd09c219c4298853326ba1b645d58b710092162c25584b128522e9a36cd35d27ca0614367cb7f0a422e02270c6dd0732003401e834f081a01e43f991130f0614c471e86710a664d7435f8bab09c2513c25594288d7f003401e913c82972e6c5f6814b0ec11aee1418923138e244235acd6d09e64e8c3fa462f85060034297862e8d2b00341e7896d138e2bf2185c00d079e18b4297862904460c2c6424689801a14bc58e8bb912163022342c0bb173e03945894641a7d62c4a2ffcb35168a14845a345f1801a0f3c2d3853504461ba22e6c0bb175203b45cf426584ca0032270cbab16e213845d34205979208145ed459385fa01e4338800d007a1b5488f86e1185250745934585850600341e7852f15fa2ee44b7894703a2247225ec5f10e8e08345db447b98321732206c5ff182a2eaa1aec04d008e2d0a17ec00d081a103c61440798c2e01e40ad91870c2e01e41ae83b90d0e18c490582fd253d0d7630b807902b648f41acc5ad0b4e184a03cc617093201e21a2c00d007a1b5c3a2834517ba24548af407980f20d640e394870b090d6630b83590d0e11ec32089e50b2601e4318835d06360c6435f85310a66185c273878b0b5a16cc2da852f004a23dc23f8ea90732422c154435d8a6214cc30b84e70f1616b42d985a70d7e009447b847f009e3aa42f1839b075e12f21acc47b0c82) (ReplayFast.packedGroup 6 0x348a0a5ce911ea5030606082ee827328bc1ce8a9c824f0034507412187ea225208dc1a9032e3942080d0f10316064471b4025a12200948928caf1c7103060cb81ab018103be32892968183112469f40bb9966375a05bc1972249029e05380b70346065c0d58d2a816f029c5758eab033e3522053c0a7016e37fc75140b78316065469840a795d63cda04ac00d24fd01e66fd8ce280eb18ac795406587061c8a031c5d50c3d015e2ea8770807b057c7ab40359eea27aa012c18b1dad008e2e8845a803736c416140198b861862009c20f11450036006807310120034009807900ea015402980510c5a14bc29895af1d1612b446888c3118e23342bc93e922f5004e006804f00a213cc54a400d801a00646458013001a0ed455c4013804a008c00d8019002601e432d80a70d7e00d2012c00d075a00341d380230036004c012860b00f200d69c180b71555009603c800d074e008c00d801327462aac1d793828047006c006801300f216b42d986070c1227d420f84750c5a132c2d686b30d62009200dc4990031003600c800d02a6461c5608019001a0194a22400d803200d4006830f0775003601a8023012a006c2da85a7050214bc58c868906821d84009868d003212640069059138d003600693e90a3a301201ac0230032004c31686310c5200d418885ff010e420c51440358032169c011801301de12641d5840d00361a1400683cf0b6a14bc13f8ad10b6613e44ec8035032a065c59f4035801a00f461b8bc517f230c430b86750ea5008e00d8019002616cc0608605093213e44ec81d2803700643188629002618b46b68a288033006400d80fd0069006e01185b50a5e169c00d828100ae04e458c8689068218c409c831d0b6a04841b9838480af019401ac0630031006e00c80f70035008e01a801980ae02ec0e38019004601e4318852f0a62046c18c8f4927860a0c4a7895112a624644aa83010af20404abd411b8032015c05d83b50046196c36e806106321b3a05dc859003102de61c8bb10a3a30d202bc019299e0b3c00c402380f2324200cc00d007a16d429785a7004602ec08d8281038e1a1409c809516321a241a0876100ae104400c8539162a2d5415e813f0e5a2e749c5405786822f1c5b58b2b0e16083402b813f016e2872090c52f0ec201e429889191252249c2bc870a8237008c2d685a7014e184205dc0230c5a18c405d830b06b102ee06085a70b5a008c0098611014e16d4318827f07560c6c34185e32251029e07d801a8047008c06086050a5e16d431885a70a6a029c14081c7199a0c742c286310a6a14bc666831d038e004c00683cf0b6614c431486dd09f24ba42f193c31c9d029e00d806580f214ea011c0c1075618c431680790dba10ac47c401b8136004e00d801301fa23f409040138236006c09380bb0932008c00980650e721264032852f0a6a4a1c05395dc80cb182c03240138046049c00d80bb00260c3c1da82cf28561b1a093c0bb0026008c00d800d079e14bc29a84f3024e12640a592a3250e088439c9415024a21e40798925085a11bc91980d4829718c42c541278046196c1da801a823701e40008013003618c4297853509e6151c9438317076a05ba080c257165502ee05d801b0c1602ec00d8013004618c408a81011e920c649e686c68203006c05d86dd00c304040304115859e50aa05dc01b0026008c32d80bb076a0c6205dc00d079e4edc08a80790c6214bc298831d02364f0c3f58953129e25445f68579017613845b58bc70db22fea08dc3b50cb5045603c86310a5e14d400081c7250e0c72009c01b00f2003c0118013074e126413583af00cb01e400683cf0a5e4e0c600899c80c3109c44640138036004c2798126802713cc011801b04d601e400782c1181a046c03095f10596092c03287db06ba003401e86dd0ed204d40a8815d002604540e08b970da9046e011801b0b5a169c8a74023803618b4318860700460ecc39e832e8047006c03c8607004618245e685b50c624dcc2798379059e533c2a386948047006c03c83ad179a003c304852f0c0e4dcc1d3840d13220df42bb82b309f6003427989970b7a45fc3e4879d0e4a52bc0118923039e046c12e8011185d046e29789910b7a01e4555859f046208cca2a893912be498c012402384d6182430382712be2081200dc01b0046054c8c38ac10236006c011852f02960edc2da863102a618b42d385351eb20a04666831705c9052e0a985ad0b4e461c309411b804600d603c83b1006a0932011c01b0932077c1dd802303be006c03c85b50a5e169c2988339061e09f4560942b16321a241a08761023624ac49489270f6e47ba08dc5b50b4e09f4297800d079e13cc78940958b6a169c13e800d079e14bc0a5402383d6077c00d86310a5e14d430282fd0b9a046c20681f3004633342c54023881a14bc2bb8e5f217635b40e682250b26008c29780790a62165c20f824b0b9a0bf4006803d012a4efc5cf41f380f214c4297800d007a18c429a8001062e3334112824b0b2e4f1c20f848703e601348af8213279e2e820f9d3c9174d046e03c85310a5e07ac36080250c0a0bf42bb81df003613ec2da86310b4e0c3ca07827d083e0dcc5be81f304461aec32095f304e6445c3eb869d0f7207bc2b88265023611ea139c445124e0e1c4d24265801a00f40088ba917ca))) (q (q (ReplayFast.packedGroup 6 0x1a2403884f522ae200c04d8071009e014403b86951786128c249807300e201dc249801f009e01444598897036602bc6a48f410eee307234ac01f009e01445e181c102ee24f202ac4f30d11008634484f326b623b400f807100ee06cc34488ad00aa013c27a9157117e124c010468f9ea638cc716468d83223502344c04f00a22422241d0312b52409a228d0710d4d01ce027805121da1f74228405387425062010c4831ac1007e9ad88150fea014c03980710042007c0278051037e141c4788169156212741d190ec80a7204402a80530d1a1a243ff468da6b6205427d804f00a2445c3e9910509e6307c36187ee8d13176494840458b86011424e4687a38e1a8a122d05d02ce059421c85110bba171c14d84270e4209141f885711d523de2342c1131bd605a2341cf3b1dba062c80946818a3e360233ec64d05ce0a0a1b6c5d511c1093e8cc823b8f921f043e58775207e1b448f941db94ca4d6c5338aab03b628ec3de895283b708ec4ff89530002076c96f8953155600040ed8a670a0e0e8c809423b83b6093c0f0d10d06ba117c55841db8d82299c0f087c103b629920f0c95321d60db20edc95323de296c12788750002290c2e09255262e0df44df8a3b03b622a411d816702ca4c84432803303c243141ed85ed1abd0db681f90730cfa28ec0b0836c8cfb490c88b89ff0562297a12ec25d17a119960d1819d1ce1196e60d8d030fd1124607880fd09221774041808504d20fdc46546478bd6431a033c0671e75190679d8e891db910b604f842c8b2703c4a22453b8cde0a0a24fc52909590d4e73d81851e5105ee47884310b2505e67558ed102f205ec6de8c8d08624c1447841558a763a847688431032a0552111d1dd068e485c1c98223048a10c42dc425985ca0002059c6c10e96457416380b3232e0004178866506a60d5487d918704b10d263238349093e437a189c64900660f6c189463396de0472316c41302921b5a30cc6191e2a18b473486331d7a066c7dc46338c323c543168e6909e63f1c0d48fb888db159423692dc860f0c1c1414631883e3c5c2b591508c5b05340df8fb90c5a3af4078819f1ac918b647e80f10c5918be4a6850712ad184e20986128c5b13cc5f8462984f630ac7148f5086771c3c19d87808c4711848e5461f896256f230cc6191f8e065c7dc46198c3213cc75e461983123ee230bd2a528564d44004c5c900110cd6082833505f2524a309c2f90e01183e2908fe28c0b147c28e8fdc8bcb33e4654851d19ed0e162f585e5214507ae1c281ea8bef448c8da88768be3440c2434441871a11022f7c661050515ce2f281ff0ae64a44832822b083e1e9c0ac885f01e20a9a0fed4f300aa07f22a3c96b15462a9c2fb8a41071e17bc4e885470f8240fc839860514da183c55485f1257e445c50b82b11549183e4b586bd0c1b000449a460585ae08ccac945ef8bde2aa43028a6d148225ac55386e3142e1d2c00094c68c0b0e5411d87928bdf2a9c4b585ef154517de4b58aa3154e17dc4e88605155217be3de85ee8c0b0e642ffd249086221422fbcaa312d62a9c2fb83930bfd17de4b58aa3154e17dc2ffca6d0f7a0b9455445f7a42e285c4b58aa707220c7432785f7155217c46e245f78c9a226445245f18a0e2a8a2f7d0b314d9178e28383a107061fec2ce87c10fa6415a2e8c39d074625a224ec5d1126225041c38917070624bc9ad89431272127481085072676103449d89370b7a196491545d18ba24d6c4a189390ff624c22e8c7c11282127435045cd99ce05d476e45b9868e13c22dad2910b2d16ce2e1917c8b5b03bc4c786551355169e11e8fac83d707ac83c45938b26375c67f81a11b4d164e2c98d11030e36f22c9c195031633f22c5c63726ad16166998eee8a7314e46444211a0263cec0c88e86816f08447bd4025a12202dc01243338cba0cca05cc8a7214202e413f457190d65624019455d98c6155e192845f149d151e4e8905b1481026665080988a7704047684539a36e28e229ad4df2a550d0e1099207068509963e7826505dd14ce07a91a2801b00346fb4009801a0022298c00d0bdd131e00684c684cf003413340c9801a0322297c00d0aad0bc600682f08a530034a824279801a09e228ac00d127d13de006880489c3003483e44cf801a17da25ec00d1f1112e6006910889670034415449f801a127a256c00d2a71121e006917888d70034235447b801a3802234c00d17e5116e00689ec889300344164431801a4c0a216c00d0f51109e00691f884c700341314423801a4b12208c00d0a51103600688a086f3003493c4373801a22e21aec00d22010d660069484868b0034a374341801a539a192c00d29550c7600684b8863300349654317801a11a2188c00d21390c3e00684f6861700349a34301801a4d0217ec00d20c50b9600684308597003434042c3801a19f2159c00d10e10a6e00685b8850700343194129856204a213ec131099d09de8a487b884e316ac2d8860c84d706a472441e787b6079a132c1a91a8d097633a8d1a818303043e7424d821e47042658132844b10e4a714223872621020aac7b3260a0552102c5cf0af215720f9c5c30b8224720f5c94512360e0c48c41dfa93643920e9d1e524a9073e1d083a31421071e3cc95228383435ca6b416fa1560034079829a8297052ca6c81950322) (ReplayFast.packedGroup 6 0x13cc075c0110862384c76a8e9901c703dc47e40dd81ba35cc0088feb06463e74148849d07660a9a06ecf67002100564118fee80233cb407581bd09e63cb400880e323163b540c38d73099e0f12008cf2d01d606f41378ff101d63cb406e845b1fa6051419d8ffb07b2107423793ef050a1aa4a028fef1fee337400a805d002110761378ff106763fec1ec8f2d01d6037422d849b280a005219dc26f1fe2502476a841d01d63cb40c393f90c7a35ca137c26f01c75024071426f81d650147fd84091e5a013407580dd08b600540ded2371daa06247f540159c2600547fd41479fa6083c13740159e5a00e40a3913d1fa63cb40a381bd06760052137c26f1ef5150e2798ed481d712fc075918b0a86038e0718fea8a873cb4a418feb032635ca075c45b06c9038e79681891da9037607580e301ba3fdc66e937d1ae5116e21880bc881719c4179800087b3104c11092951fed0f1e6b98f2d03263faa036c13d09623fbc7ff840b006e012422d8fb50af60f643af87590eaa1d8c1e383630ab2156c2bf844d1f3a150c036457b80923ffc7f784b1027a116c7da84d5081600dc2bd87630efe137ca8a85830d92038c1d98f2c8af7116c7da840b006e0f1c1b185590ab615e42bd844d1f3a496c2a1d3ed01b635ca22dc40b006e039410a86d50d92496c38d876307b215e41e3429f88ca06747fe426f9fa6082410982171f3a3ed422d8ffe84db013424d93ef1fe1098e137854319990886204840f1fe20f247f741098212098c1d98fd2821320bc110810902164c8c14e8c0e84c7010c7fd81490672009c01781c3053e1aec99a826d04c61c2c3048ff68e17337470984430dca13d476a46e58dca4af20f3c03103cd1c06a4480311e2d1aae324828288230ca419584108d3338646d181a71a111a2e7f38e71034e35ba342c6850d1606440ca8c77260a347a345d0ed260a338a342cf371c9a32740d393051a81195614e84ba8c7b00bc9f945ef9d0a17a62f481a1033a347a2f4cd31034e38e22afd223242e0002295c1670d09138605084f886cb0d949ad899886cb265c1b2895f09c22aac29583a3093a42cc11190ad0562177c12082c7220e248c4a68a93132607e482d87c90f3a0594a918313132114ae555836512be14ac4a6855f2832497487289790a1a264c3f089848abf265c3e9910520b651aa295c3650446257a270c3650a2a257a1b2c9970742138455586370ca214ac1b290e521c10d9627083a1132e2aac31b86510a560b843e99051220a0d944918399267620d44c8452b86c2265c4a68e572931138636186710742265c29589850a1a196435587d320a244142ce8365129a248c1cc89cb09da1382295d2391555134696989508987108c26842c18986198c590427792ea06ec4c1401980324d6c4c742458b6604663fd87c0803326344ae85470232261c295863d0abe12741608921070e16cc3e4869d058e0064361834f0e520ef44c4839b0bd209da00cc2c704660e1c2d987c90d3225dc3e38787131603bc00c85cf1312090e980824304890b062a3855f093a0b042e485df02321b4c527955f03ee07e4982839903d217ba2afc119130e18f44ae839f15f224842e482cf0abe262c36190b1226a26222afc95d073e04644c3863d227e1f4c8829198823317044ae855f093a2be408c89212676252a2afc55f12ba1b0c4c5863729f626241d091348abf157c2ea85cf093a53ec4c4455f8b82257432a85770b1a161c07789890abe127457c8119124252444a5455f8b82006449095430da6252c0f793110f2a157a32ac5c70caa455424e465595f204644908d51129500661d080188bdf0b0411b952e802f005c9eb44fd865a4704197435185c217ba0ddc63709ae13f48e441b9893a06ec0dc8a128377282c3458501141106e63858a0b06a218dc36582f30d16282426b8655107e20ec2928523037206ec38087c70f0e19ec896821714f91c0638083508e17282c1a886370d961a2c504878f0f1a1e1c882912d23de43fc2bb870b14191b2e3458a0906a2282c26b89fd093a14040d986cb14251a2e509868b14151c2e6a889b08d171a2c9ad8a148ccf199c2898a988d170d4434587d3220a1c069078a048d170d444868a070fc21114283911686a328441a786630d86191489b85f1267a0d44345417382e63ca21f9cb6907e51bfe170864d280a507c243405580aa3c7478d851b1e3d1bd628d8d488de31af485c46eb99021b1cae246dd89fe44b4945911681d303a478880e519491b662d885ab01ea0aca36bc24d20d90b0e1a786631e860ba416191308d9f4c1431443f38baa49ca1bfc37f0f61091681d94b307e61a0200fc01f04891a1600f86848cfb007c33e45f7803e17da189c01f062515ce00f85728b4f007c2d34571803e15c205cc01f0171018600f80608d8f007c5994479803e11e235fc01f1ee1164600f85908593007c16446bd803e407a35dc01f1b2d1ad600f8e628d67007c59c46b1803e1c82351c01f0f451a5600f942c8087007c0214373803e0dca344c01f11691a0600f88a687ab007c1ea42e7803e0b9a307c01f2801181600f888a8137007c441408d803e21da019c01f006501de00f808c80e727247df407193923f0202ac6050c1e3f7a028c051201a148480440518a3a1bc2027cf110d023c32010c1a51c7d007e40880550042)) (q (ReplayFast.packedGroup 6 0xb0c0ad8b8f0d2a461c06c8c812b0a07ac00841ed86ae1934361866305c207b42f8833284073e7c7db828b1af907b6331834880db0e6403641d7904a41d20a4c47302910476324811c839f18e481a41c98cda15ca08fc143023d055e0ab84f6837b0ef408383be833b38a4253419b8ca623120c2c0df1d8505662e482c8829303cc235414789d613b403b413d869e04e636186630bed041e1dc83ad002a03f41d98107043604aca229247059e07aa095d2412092031a08ec3dd0b2241a208ac10911d228fa088c81f09f104261d083a30d95041e07e88fc81d741dc70840e385ea233a06ec1eb0029036e3138e1e816f073c09c40998d161a640be8ce31892069c63b409380fe39ec768819b1fcd01fe3328ec9035238da03ac1a903563472036c16d068e42d2035c29d215500ee0e48f16802b004400a8d7301c2036c06f8ff719ba04547da4015a60a004466e80e51f6a039c2678ff6802300547fd806b00763fdc28d8ffd0826004473f80dd1c26041409b804900da12ac25884d71fe201fc08e811f05e600040498fd300ea3bd2049c06b002a00ec8c580111cfe03747098105026e01fc08e8ffb1fee146c7fe85cb1d32150a03ac01501ba0ce4104821322ea01d43498f9d1f6a1f1415f863080ff00547fd80111cfe01b42588ff1095601ac01d8ff70a363ff420980dd1c2604dc01c80490de6444c03f8fd3066a082410982171ef63e747da8fff038615ac78b846d04c640e414c829a80ff004473f804901ba384c01c8137002a3fec01d8ff708261bcc889806d09623fc4255806b0a363ff40de918a80db004473f80dd1c261bb40088e7f01ba384c09b8105002a3fec035803b1fee104c28d8ffd023a047c17980010ce2026426f403b80fe01b401d83c680ff01b400880151ff639fc0498ff10962113406e8e13016e330407f9507020a04dc02480e300fe3fbc1b187650ec61bbc3bf811d023e102c26f40e38072496c3388148812701b40088092816f01b400a8ffb002210247f8809388c2541a036c0151ff601ac0368ffd0a363fdc28e8f2d002239fc049829f027a3b52049c0111cfe518c0ce8ed480ff108405b406d802a3fec0368403082651e47fb406d80d6005403f8ff100da3fdc8c584f301e200547fd80111cfe12c406e8e13026e00e476a930519ba024c07184251ffe26cc0eb814681c7024c06e8e13002239fc05b8105026e01240b893d8816f080c0a3815900ed01b600a8ffb002239fc23286a928f23374210806c80ff01ac00a80111cfe01fc796918b2906042203fc06b00fe11bc078943f10d254649fa8cdd24ea3b5404f80b7083651e205bc0111cfe03747098105026e01247fb8093070a0a6c20c85410a9a02dc9ec4093802239fc06e8e13026e3fbc22186e480ff005407180eb231501ae00a8ffb01ba004473f806b01263ab42588ff1020e01fc075c0dd1c2650fc43480ea81c7520c20d80e2820f024c00a80111d5a35cc0c28e7e812701ac04980151ff6004473f80dd1c2604dc26e80998df21dfa049c0151ff6004473f80dd1c26041409b8413081e105c1108ff71fde3ffc04c86c702561bec37793e122ea3d8a035c111002a3fec0088e7f01ba384c0828137009212ac75684b11fe20474379806b016a31540838ff680d7004473f80dd1c26041409b811d0dee1dec00a8ffb09623fc475684ab00d6138c0498f2d037a3f4ca8a82130412107c7da8f9d08ce18c414c84c6837b06f47ff81d7842a0ecc7da41bd802239fc20f89f11ae606160cc85428127004473f818f1fd500560c28ffd002239fc00a81911e59005600a8093030b004473f818502b613cc76a819903ea35ca0c2c0111cfe3cb40c2854280ff4c1403f414980724f6488980010de650ba071ced501ba038c709413d802239fca418ffd03523faa088c0111cfe03745ea8e1280db10a403640dd81ba04443898ff6822303740088e7f027a044476a40b7816e3ffa09ec499002204f42798eac827b03742518fef1eb23374221854701ba054c0a484a30932461c7fb953f19ba004473f8ffb027a3fbc25581bf01e235cc0de84f31ff906f606d851b08a612220a4ced501ba004473f8111833251140788d7281bb004473f8f2d01ba04260c28ed481bb13cc06e41078c463fba06ec0111cfe3cb40c88ffc8023037479680111ffa065c7f540eb9d323b52049c0931ff9038e30b8e9881bb00447fe88fd01e2024e6b981ab1fd500560788b8e802300440a680dd1fa613cc075801503ae4fe4709802f020604440a092cf1fe201340498ff7080e042408380e319b904267e982090426085c10781471f3a3ed47ff8f7b02123fba083c0e727b1024e25f8b2105820b2c7a14015802a024c66e80db01ce03946b98ff7099e3ed2049c0e3002100567fd801519ba10c42798ed51c26041c06e8fd3029203ac0498ff1009a10249ec8213041e051c7da8f7b1fde07b429b8632812713cc76a8107002203dc06e8fd3029203ac0a6943f07b2126c9ec8203042e217c7ff401581ba3f4c7fd814909e603ac76a8011029a00547f884c507b25144a02802f0206384c94a8ff70dca110c7f7826d028e4f6200ac0dd1fa63fec0a48409006e013400a91130de613cc76a92bd0862384a00ac4f31daa024c07580dd1fa600440a68213042e051c7da8fff002a18147fb40dd81ba) (q (ReplayFast.packedGroup 6 0x6e48a0953c833704c453b801114ea18dc217844507ba161c538917f03361f1a098d35b14f229dc0088a750c6e194420f85470a1a04c4217844507ba161c538852d14660e344e2951d03721754a9e847d1f9510be9ad8a7914ee18dc36e8a6e87bb4d6c53c8a770c6e194496981b92a7a1f540cdc787225a29ba098ca7703361114296813083370f749ad8a79083e151c2868a77002229d431b865110fa220488b87d50f0e29bc26b84290336477a214c54714de4d6c53c850d222e1f6436887ab12b10f762bb935b14f2107c2a38a77002229d431b8651089a433c3eb869d084211141f195210af207bc53885c720a60f7421481b9058e2a14a3b82a688530f8c86787d3220a1f5c3ba85d30a1a031422e859b216d108633692d322b2514c2eb81b8883f29dc2068131826228ca09ec13d18d904c61c78958805f00bc01381311fa110760d3868c86a701e421890ec851731e40d28c5082bb1414283828a80ef10ac0ae807685ff04041a98ed0856713cc6e542a1935a268417f892c84731a0c2c2819703463aba0ecc02508620764924823883b30764150819703463a82150cf2103163b22088c13109f252c4088425789c2035a11cc0a7260a08e4334903721f24d2c1508c2b03d508e682181eb014e4c140128257083e16ac2d8823704720acc1a28081077609ec19092c30c92107220fc1eb014e4c14ac2441d8b5616c42db82370db20d1423a83bb06160c9c2434257814e1aa4012904304ae0eec1a384310f660d9420e81d903d63794ac241d983b23f9a12bc2c72155076676881891e5101b61cc81d906ea0d1c278924924663d6403642558bea18041ac425184a22bec2808ae884a3141c2868ada8287050c12a8cbf04a232b212ac25704aa3d920a1cf731f62094c66940739dd638b40b88cf480e314746e0404f809e01c428e8072827f04fc0a18f34883b141474d441b91f6142a204c409095a13e220bc43f087a1a04141440f94b21434526429991120a646bc845520050d9e16b83a106cd102e1a381bc843f185420f856b043e522413480310acd102618c84f8880710dc01943d9868e0b8433694e4878f2ffc01943c59e5e35d40ca9000877f03c4a318c8e877b0ef486c8f5a877b06a40cb8e58877306446e143639cda3c640c88fd485130d8c290851f1b25080e7058e9c807b0a241014021807a17bc0108d34876735741d6c3ad0356065c69d43ad9ac6064c7884375a80a4922136c5df0c2239d42b7826c81c30eb41ba930501c10dd61d98d4901be0dd478843b3a60a0eb60748ca501ce3d341bac60b1eb5038677b8f4d01c23522183c64d060d0d8e6c7851d1b1901c60388f1086af0ec4777434981fe14c421c954686774d24565884c866f3d6c93b8cf8866b235c4c14333869e06f2187c32b09650beea9b8db285eb041c30c42eb890217f428f851b1ba90b2e7b48f4c859317b42fc829a83cf079c01941b5836a4e2a144cf931aae0a246b141e783ce1ba2160ce1d05f63e0215cc3370c810aae2e7881c853f1f1c3ea91d4850b037c1098284853b31bc17c8cb68533114c2278d7685230baca96428baaba2a82142c28d057109f62f481a90356068c68b426d8b4a0aaa12ec25d2a7e0edc08386eb04da0ea4137d05901b909762e583a9076e097400a426d87520edc615954f0d8e52da12ec3b70752410c12e810704da30ac2d181f10b9909b61d4904303d50976083862903d50706a6b8bcf19f606440e0410da0fe46c4086837482f74904977417989d21394046417389ea0a6a0a5c107027a0bc41638173097605ec218849902960b3c739817905e609740d98c3329aa00dc13683b50c0e182c68d8bd118422eea136c431058e0b54083853884bb041c0a582c705aa04f45558539020e0ed4303825c82f3041c09e82f1058e05cc25d817b0862042c24c84f5059e41fc1368e7702f21c62136c2d304da0ebc2fa8601025612b2136c2cf020e24040de8dab061d05ee0b98107059e0b1c09e82f11ce612ec08380c102f30ebc4144173820e04f4178826d014d05ae0bc817b02d605ca136c107027a0bc416382d5019e42ac21d84f880a3014479a95ad1e6d098e079823ba09246da110c10b1f361b9a0c6cc4918ee063464e421b8cde09f20f6d117124d055e0a0908c828f57044d040b986ca07b44aa863726b6255c3288147089a1f9c3f581571296135c27f91d70a46149410791170d4e16642c585d50aee02e2107c6370faa1f4c3c39105241e1de20abc1470fc225444aa81ed26b6255c4a3920f0f8240fc0ab41ed8022076a093c6450a22139c77989070d5a163409341578c5e445a0a3c955028e252c4a4935b12ae251c0f681db02ae0d944a7823b100107b64a3935b12ae2524410836482af17049ad89570ba6198432285510b1a0d942738691079e140c261957107c21db485f9344828f25249ad895706ca433c3eb87d3219a44144a381bb0b822004ab881db1ec2253a008c6c3002102e6268849c802344c40a380b9028e0b0c1cd8010828f055c326933d028d055e32182c3069e198c2ae81bd073649640ab88dc81bb0e6c06e4147885e07b205cc20f0b921b0c1618643027a4d6c4e5923906f2051c176915b0a3214d42d380b8841f1b0c1a786630b2a3d0a104c20901be5122104cd5b01ca311a008c6c3069e04f41e2920b21f6) (ReplayFast.packedGroup 6 0xc5c23d854b08ad0b16038905d055729cc0694295821221ea038c0d3052a0caca878323087210c4982904117c6500c9298a730caa020417e9229236e18d43268ccb050e0ac482482a3084e0df42dd8297058201c440588130fe20aac3fe40718d1e148403884bd0f2d0b0646f88eb162e239a14bc05900b6017c6528f111e620b4477f4295809601347d284631f4e10e402580d3086237a498284f919762f8ca018f051f5214840bb836484ef110c44e4273953e2a447b78a3e82931f043e590730da2476c1b54139827209cc1d7810704ee05242d5910f21a104e61398139001e015c167839a82df18fca2a87bf0cae0ac44d14149829205ba09cc3a7027109de27982b884e70ebc12cc1070472443c41440718bca01c46fa41fb8ec2416c58141cf8f1a44143c78787039e47bc583415782561742064c245020e010c0ad83b109ce461c0df920b01e21244064815704b208d20abc86709f60cb430a8e15043e15a426940c9848a12fc26081070762056c8c381bf01e2219c27384910086482c0fd80f701b20bd45a08157092e032479e826f852628820abc49b19f23f94809902f204e366421880370426101c14681571c6109662798c0e83f70d7c35b87a503f509160088696813714ac04d423d9b4a05f473d4137827604dc7014235a02636640d28e9680872e9402183b702b648f430a421d8212429a066c0cd0805010e1db822b02b610ac021860f0dd60ea4a92834704dd03f607f80fc842304340f5420f8286275207ec0fd01e2315a103d21124ca41ba0f9c81906b9078e1c38ac8836b0b0400a40cb858a032c32341878cfe096481b4045877a084200cc04500310566475884b073e2212050c029014211ec0f24123820e0f9a02bc045081a0062022c05726b600444d589ad008a12ac020836500c602e4091849d2a3617044ba41238b9208dc4d6834104ed015e0088056823300cc09186ba80cb354432581e32636163c1ed823d02b21ad202bc6590082015c24e839f0baa43243e98045095604642ce806482330d9427f86590082015c24e839f0baa43243ec86d10fa641443eb90af046a011425589a909ae061c4b9880b100e092c08c8295052e081c2918525090a06d20c3c23506d2466c1be80b900da05b208cc1870a49015e022823700ae0464a8e89a50da607bc28484b91301046602b804500820d9425584ff0712019605c806380da20f202bc3a1008101161b2935b0956010400885ad041e0114403880b135a24ac4d484d700ae25cc031849d00ca15dc33b87fb0f69019600889a909ae13fc96989a5222e04f43ea87d9133e1e1c36885c722c1018e2e284d709fe0e7c2ea876706fe4aac10e80631d4a1f5431282df05ba1ed421984350efa44b436284b7042e1d6a02bc92b046613fc30e863b00ae02e424e83d9134a445c3e990512b49011610784ab26b600442d68365008201944d5892909fe0114122863f01720f6446489a280cb083c255935b002216b41b280410c6e135c08c892d101e204c11985c30b66389c28087c70f961a1c3c386d1082a19ec2928217036e01940c4857c823318dc0f9811922f9083e255935b002216b41b28041139e07ac27f8351070e24a43f187df2126247431b91d7109e148c292820f0a5a445c139435183d60df4924836526b6273c00889a906a2186c29689a5027a1b744cf85770946414a1a8c365002226a426b81eb06fa4924091935b139e13fc0b684ab0b5a0d442e381dd0a5a26942e7911708a21f54240877d096a0f841f189810bba10e423c84a32b2210b43594351933e04f429689a4827b18e42bc86dc824f18fc1ee404186ca01049ad89688083259c0208965024e256c4108958824f01044b2896712b2483c3e0903f0a0e01044b286510d4e445c2ea8445093a429400c8131008225944b38637241e3f243e34041824e01044ad412792ce25642e083970ba6140c35387d70fa64334882957110020f3c2a8896080830f94020801906a2049a020c5dd027a1f0481f84ff0082445c2ea84450e52127209ec96712b2200409e8960872f0f9432786590cae006422284e70b1242a21c4c59d0fa60e0c8f886cd20ad0bd61d882f4816702cc4c5421d846a0e7c2ea869a81672aac572821d144a0e2454387bd15ce531c00780b28713087451282cd1586141421d84290fa610bc210421d95ca0e243e09073043a2a1c81f92bf15ce19a418e860c87130e5c1c48a86872f2b941cb921503b50e5e1cb8ae4859b0b3427d94c715ce141c55542cd886e0b34573843b8cd2157a166cae5086e090435284b908520b344ee4437950e10dc9548ae6886f2b943de8aaa885f485c57281db071e262a210d10508422b92214cae7222e490c2148ae2872f47bc9418adf072e2772214c2b114490e265728389084349542a3441f801e40c41d88f5287bb466482d891c833716ac2d492d3098e4c02098c13126b629e453b801114ea18dc328819b0a8e0f7422287e114d6174c28784210f7e161c2de8a7087bb4d6c53c85cf026229dc0088a750ca249843e0903f0d4e141c537419b82624d6c53c8a77002229d431b8651095614340cd857707ba11142e791170f7e1f5c2dd859b0b861dd44e2841f14d60f8c993845d09022a1406281b8883f0b3c2ee8611090210a21eec19b0aee4d6c53c813114ee004453a865125a6))))) (q (q (q (ReplayFast.packedGroup 6 0x644d6850707423e3c92e866f12561f5c3ba80f5093a0fcc0af905d02b2260207ac02d01e9014e1b2802d002226a402080190a22144c4d68f8f0cde24ac02980f50939014e4d6898100a61f5c3ba815906c9052e0088041017200640a589a906ca055c2888513130226b40298f8f0fae24ac3ba814502e312740acd21112e5055e3108365020e26a416b89ad0a0e0e847c7925d12561f4c8288145093a55041f9837d02be13e42248e28828b041c0a2414b8032199c05c804106ca178c08383830c7e06c416b801912ea1b8c24e8145125a078c047815f0346417419a41458bbe172409083b12abd048e1f095a91d26120a090c23718c60d246cd40e981d2333c19f89bc823b17ac337811d099611fc269847502a21cec45d81f70d1104762f583e107da158c0f786888223445c0dc8729088900d601983e908ee00d4067410d83fe066c81d92d304520fd4303862b08d20dca07ac237064a177c52484b90b92155c30886a91066105c41b952e81e718dc31f81da81d70c740004029847e00a2073c1a908390356360957481a30e8c1b640b18c720812050cc2b033902360738488802f00e400b4077828a53d2014c0292a5101ce090813280e30c1c184406f847229cc414406b89b20a12033c50123b101861d0838880bf057c0f1405d89f219bca8e8111161d016602e80591ae2064c7f3405d9e4234fc0d58f28809b17f41758e250a3a374a025c5e7067500be08780ea805b04e416382d3009601741f7802d1c2a017c016c107009605e40268667005e0b3c163802d076a410c00a90c1057208e410e949f00cd00b6167802f00ba022416a811d22de012c333817902960b1c0839089017212741b2935d005a32ac1d181d71d4d017602e808d025e012a02fc3b5009a041c6f7405d809a012c163905d024501660cb9532809b012c3338179005e0b3c0a582c7020e12741b2804d21120acc0eb83a309e60142026c14b0096199c163849d005e02e416783b520fe005406e81d7248252541d181b4809700bc0a580190096013402c82cf248252540a580b9058e0b54083836509e62bc412c83b50c1600b4562819305110166026804b005e0b3c0a58019248252549ad82c7093a0b4c02c802d02ca53040ab405985a60b541da807700c209c482c404d8296410c00c404b829600bc00c810d05a64d74095402f859e052c169840b076a181c300840d0032490454b909f1082095408581e7263900b60718315017100ae0de81390785004e7a28e468017002c218859305fd002e2188593004a164c1be800b013a042c0b483bb044641fa005c09d02160df41318168800f001c0ec91af269a4f5457880f3216603d404183bb20b2088c85e8af70136002c0eb821105de40843ae400783b2001c9ea91af2b0e042c00982ef0031004e176802d0cde16840e2400b9cf63f9c0c78f28800f29cc0ec400580e2012c0358059000a49d41dd804b01a601c400280d70052035404182010bc2465493a91af05960ca48f6837b06561e6c02c800b09aa01ac354852d09963c5c2b680a102b2070a002c05900161354025807100d61aa4069828705460a9419581ff298e07e4002812f005e001c0689519006603d426583cb002600ac8248095063a0a6c1be90830c6a332c2dd82970582015426a804f0a4217f4677805b1f0d00ae1558013800a0444069400781a6001404e8110800b012c0ff81f701a60cac143805900e201ac3548007000a0174026940500be00ac013809d08024d647598fbd1c4633ac7ed8ed925f2004c12582f31be1017e069940500e21aa406895190102494c85681ca80b30894025400b809601c4069823b06520c8c195806f0822002c2608e1b07f21e6a005c04d1c463f6c02c800b0505016602680710d5233ac0b881771dbe518c7a3400b809a01c43548ceb01a60544025800b000e001402c805f00ba4be417c8f8504324cd418f88bb049614dc2a7901d0162405422183d680df034c11d935d0096034c1918fe300e21aa467a806b1f8a08ec003800500ba38b403792f905f23e2c99a824b265e0a1c8d7927522423baa037c0710d5201ca02dc05900b6017c129806e80e71a3ca3180728477012c18780d2809701c4025809fa35e095a025c0710096546404f8107220d012e13b804b1e0a3e7c155823a84ef012c7828f9f00e21aa465d804d1f4a034c120827905520e147d181891d6a043c29992c11f4e3ea4290827684f3012c7cf8071234a08ee0c48eb4844b0c8c06940139dbe3f6c71180131f09072e75980188387016402d8fb71faa40346718f7d2022094c33a834282b3034c260815900aa0c2c20684a5052a17f479882f90a423e2a0bdc27924dd026e04e810f248215c49298081047501c6069804b009a01c428b87e108624c1404d80f508c623f47118ceb1e8e05dc40995bd0ff9026e069807120ba4c1421c84310a2e013404d8e230dfa08948028ceb01e20b740bb8f468137034c038905d05a219540e582c5260a10c404e810f0fc2145c23884c907e213042b8831d01361ac40bd92ff03860c2c18b837d0c6a16ec160805105220b7434787970a423cc414b83a310f50b76810881285a3072c162807101a6012c0268fa509920fc404d832e83970b14038905d013a034c08784390096013419184231f4a1034238846307e215c4358817b0396) (ReplayFast.packedGroup 6 0x14e0298029013e002c04985dd0bbe46bc02f8053005201649468a35106228f2049c0530052024c04fc02d012302441e0409380be014c005802900b207ac94685c9005a0d6411091a11cae06cc2838f3705de4c147d0405980b2561c539930502160992047cc2b011e09ea048c6c30001023e58f81e880ff065468481771891014e03f839b00164bbc2e4802d011e014c841810b0a5e021c256827f03d217b425191a680a7023c1d5800b00a6561c03b800b073613d41924077813a033c041802e80a701dc04786c30052000403f839b149e024c0e081b302ee014c0118a2b073a063203bc08f0d8600a400086c1075600b41cd85c900fe092c00594df26ba043c53991a1095a169c5eb8a49076600242ec85f30bda09fc32e820b013e106c15e872d0dc2036c29d8c870982125467480770356065464d83c50122327203bcc6515a6360c03b915f028233fa04fc39b0b92002c08784ad0bb2537c2d3808f005a29cc524807f04fe1974361802900021b041be815f06a6005401e81091461023e1cd85c90016023c087802d25de537c03f85a704fe0f0c91b92c30cde0c84355408f805a0e6c2e4807f001600a4015907f0aba023c27981c1012605dc0c680471785024e04980471f41024e9648078811f02748d78751019d01fe00593050a7e02a41c08685008e01ae3d68fa0808f039c0cb81ab1a31002e023800a80bb0044007404780d6017402383b100fe3b440148fe70126067c9ae809f1ae101fe02e807f034206ac764407f80d6017403f814d012501fe02e807f03ea34ba03fc05d0052068c03f8d6f26ba4c148974047808e023c06a8d37034635fa06ac1a103563b72023c08f00d600a412e805d01aa3b147688d350736011c125810701923b6c75d8eeb034a0a3410980df1c7e0ad49ae814d0e6636f48c380390c5a3b9206ac08f00d602de809819f1b31027e982916a811f4c14078806b005206fc2c9814d1f2a240c6fc406b81ba00a2030ce6b1d7e06646b3405d8052037482081eb06fa545c0149041146a395c282800b147a49d40628d3502ea292c628400b801600a400882f080a7008c547400ba082002c04f80a709f2117c029935d0049014e1cd837d208200a4759805d00a62b3406a850f15f5002e0148061260a002c3d94061805205ac0308e570a0a28d2030c16b223a062c0aa405d80ba13ec014904109f216bc03090370a0a141c03581611501018627d84f90b5e4104282850700520e6c1d886b900c22b5a02ec0290366023c02e839a813f4c14053405d89f6029c28285010a0e13ec82084f9013e16bc0c3805d158d023e0148101223a4d7498287b280d706cc750810709f6410427c85a90b6e1124140815d1905018609c904109f22a041df8aa10b5e17049188a8d144100560308029004600541cd806b09e604e43de81b31e22038427a8f5b07563c7c79b8213073a1b0c19280f3016e215c50188530d420cf484687cb09b2499a035c0150736008c014806104ba55fc27980c9076204e43de81b3016a38c48098fe5206200e40a0839d0496051442b89330022366403580b6802b13cc014802303660434abf920b020e4bbc0308fb31c1e044401c825d1f9e084c0d980151fce0e7415b86c30e6603cc35087c10f961c24368808f0f561494076862c80c300a401181b300c24bbc07a810d04ba55fc083920b002a13cc7d98fcf1c1e084c01c814102221b0c07986a10f821f2c38486d1011e1eac29280ed06090446125945b03ca2392086c4f31e5103d61cd813900c200a401181b3016a03d41d884f3202613d419281b912660a346cc40f58052008c0d98061027202d41cd824b09e63d6c07083ab09ea3c7c79b82130d860c9405b8109022a0cf4447889318e609ca05ac2f509e63c42030c0b50052008c0d9806101bb004400040b580523b4400086c30029023e02480470359018677783b11d55008e011805f8052176c0c340238052395c029805f0c7e023c0b082d703c601844f480dd073a28b405a917d0f921dd434e951d15ea0afc11b8a4f0bbe03d425c80c30cde2b3c0118adc81bb471405ac5c11559023e548863f011e2aac3288131005a170480394550ede0a7c08485cf14f61e1c1218444811f18fc09891990f8240fc921811080bf28dc86d8a5880a7395c014805326b6017c51b8a5902c2143c1d08a470fc2294c32b85cf21ca413c9b1405f80a64d6c27d8e570052485402f87c90f822a4434e903f0a1e29ec3f0905d0872111432b85cf21ca04242f5866f023a16ac2568409092e086a02fc63f02c20b5c0f1935b242a1b8c3e0907306ce27a4516866f01e9014e27d8e5700524d6c20d8439081e48543e0907300be014c541405f8c7e1434548816105ae1b8c0f18a2d064a27a2029c16106ce203456e94c7144501061ab8ed08053006433380410172014c008801906ca178c4d5805f0a22260c014849d089625d2014c01900be144427d8011017201040a5805306ca178c4d58813005a0e0c31f82d70bbe19bc07a802901ba0e6c093892d021a0eec3e487c70f96170c11981e3011e269c19c8d150e4a1e1c368866b02c606240a486530cf2421cac680b50a4d017e05c804100a6017c371849c80bf006433780b90082052c02983650bc618fc16b80f5073624b402f81d880a70064029862106ca00444d4804105ae)) (q (ReplayFast.packedGroup 6 0x1f5c3ea869d0f0e00fc4c6801f0a221f844cf89a50cde02c201fc017002226a41b284d726b626b4283925d0fb21b443ea8787005200fc0d880970a461204050802d005218ec896857721ea434204bc01726b626b41b28507002226a492e87d50f0e00a40b28167005a0d9421c85dd002e4d6c4d68223017218ec597912d067215dc1dd81fd0a5226942e3813d133d00fe00b801113520d9426b935b135a141c8fb925c803342cc014401786ca029400c90b30022025c05281b1007e006411180a5002e03bc28380b901e60e3484991de814f1bac82c4097807e0df40528019208e00fc016801706fa4afc1dd87d50f0e00fc05580970d86029400c8339044602e4079838d12422cbc4944097805a0df41e0403f802e0d9428380a90b86029400c801101de02dc11180b901e6025ca5480a70f7e1f243e385c70b3e173c39287871312268c3fe899b007e25c48968b2f0b7e096c2c0833d015a560a05bc01701520d94283802d014a006400b82230aaa1274a5480b88157029485980188153029400c80a9002242cc49440a9802e0d9428380a5003219c432886372166424c49086a123ae1f04292903f03be03440948926814b0d9404995c10149029e00b94a903e61272052c093081a02e48598011002e141c58680a5133a1d84a54838d093a515415885cf1335029604990b3161a004420680f3002e141c052891d23de093c3e0891f207e1f840f640a5881a02e4008802d002e416ca54838d03a21f0424e8995207e177c1588ab100f605bc0fc90ad079e445c2e98165019a25f200bd35b00220d940168813101e26ac31b89750b82483c3e487c70f961c943c386d1002e00644c790b309ae06ec8968b2f125a14044c18577042e148c29285dd0902121430885c71342571c05280b903ae0a840e884430aaa097c118849c814b0bcc0db4017812626ac4ba920f0f8e1704859892d002e051c52e80b905c60e4c18e864f0a79005e1b289ab014a136c859892d12ea483c3e387370f9243342e08637102615dc33a80a71342571c3f0869f130602e40eb906f2ae211040e8830301560f4416d82d9002d029e2e391a7079e55c400f8982814b26ac4ba85c1216624b4052863706ca5704ae3956d0fc2260a052c58b0c9e0c7405c95c114ba2682050c2230171027e14e8cd08133048c2418e8d095e408a04bc0f322f9000e3ab8785000501a611a8d291afe069c74340479d0206447994041808606f2012c04700d1008627c802100820092049c40d0011008621c843f2a320084020c04120da0022020c093025a10c44248439087e16bc2db952b0cfa0b9437f832b0836445406b80a707620102049c431087e54ac019906d0012103409994c10112053c21f864d05ce0c6c22384a8811f117c7cc40758a0e2782038c02b17c601c40208f67005501c6820841a808302dc0388be3280a36f40a6804121f6482c3078c8d02fa0d5c8b54041820e2f8c75d8ec5280a36f40a6813302062afc0204071820e0c8c21182a7007a193412e849c80db46dc8d7810f1d5212ecac3815124a613042d0808309ce5704ac89381223101ae2d885b723da1b6423a4047808e039c68f81951c99008613e802080d301ac876404f89e6013a02dc4fb06c6065c1354059a0fe55fc1e140238732008a02bc2bb0e5e423402b902d203a42647ef40578e22101c812405381a63edc79b900919c6404473780370e21012e8d182af0a321b0c022402980ae0022011c39500110056004802d073220f4924806d1eb219bc038400b80160e3c1c589b4801726bc1c88a008013002c02984f300960ec41cd855d25be002c004805309e6012c1d881071266315c014805304ba482c005810700960ec406484f321f60024017893306fa55fc0d8815f00b2042402d8015004606ac6ca851b1b21016e0498a3080b3537c8098615083619bc265870107f60cbc2b28ab5259a12b2004c05321f6482c005804b07620e6c014825d01fe124c0048121005e05a2025c00b09e6014c083800b00b207ac02d804b0d9e24ca02dc0530016537c977810f0a7e169c1ea920b011d012e02c81eb00a6041c005957f00520974a6f805b146a556c905804b03e2026401780968097178428b804a80b7016402d85051cad016e02c8053020e002cabf802900b602646be80f7018a3bc451e405b80b200a4029825d020e002cabf805b1cce349411e828d051628f407b8ef080b7069409b8d111ac635ac0be82f7020a0a2c84094370e7e056c377811f1b250166029800b00b2518c02d805f8d1601d473d81a51ae1016e49a800b00a64684051810700b2518c524800b00a6043c0a6805900520974977920b2342028c29f8107014a023c0f2805f060218d4a31957f036201a402d8093021220c4107409395ae2bec0d78a9e80d3002c0af8029002a008c35085050a0e1f044eb8a81144241ccaca405f8016014ca3181072afe00a412e815f04060a9c02d801500461414137405b940228c408480e280b3014c005805914e605348c388d280b34d34029802904ba002c21c832d2a7e002c977805300520974083920b00b2057c02d81111cf600540d28d7101e2028483389fa80b755fc63081a900ea39ac6d0806918ea399449982a5192a03941438ccb1cba310c02d887280b355fc7f3868b260a03c405081e50286038c4dd85071385) (ReplayFast.packedGroup 6 0x43d41898596803b48dc009400b80064164003803f03aa42f400d800b003a00b487a83bb0456151421283230b690076001801b0846004e01683ba8017000c00d89ef0031001e0019059048e16dc2d590bd20864904174801b000a0d148d791b71d520eec04280810c22001c087809b064600cc188945125223c1c1e64007800641642d590bd000a0d1400d90431d5218448db80d9248242cc111801d000e024400b4007a7aa001c0358197035200ec65880131c8639146fe82bd194e1c9a001c01b000a0e4c00b801f06e214540078003004a46bc8db808501060204841804507560a3c2ee9077018e13bc0b984a90062171c1ef4003802e1454007801b000620a400d801f000600ac1a58323246e0c9c00b8515001e04e400291af236e3aa403690e3010a132c238826880070eac9ad85150862007c0878017001e0dc409c90b300360014a5c80030cde19b419591c1298202240408135236e2f5c1d68e2f09ea12f416488d304160ffc20d8ce9199e1a3c02b913b108e135c4214003800a006c85982e9003e0dc428a935b075652e42188017001e04e41c9832f266a316417e8649092e230400191af236e3aa421c959101b20b2420c8d4f1806002c0d98055005e4fdc43d83a3107100be02680551a423cc417c851b1df9002e002801b05d204e400f851526b60eac859837129720cbc1c99335002e003c21882fd092e000c8d78439021e059c7549591236e020403982c901b219241be83611556002c93087c90e4a1a7404783a313d229645778f5f0699000e460864918b20eb427a84a1097a0b240178d4f180606146278ad3006a000c6298d4b02ee344a01ac1b30de900be3cb81970356351200fc0170726008428a8000803b3454a4a83ba8037006c1d89059048e16dc85e904305d249041db80050446005c905812b005e053492984fd2a3e227c1e3865f0002125436b401b803600741d48333007d007600d81bd0726005c16180008037041c00d83a9014d006e00d814d020e4d6c0de8071019200840df918706de470407e82c3065e087c265401b800a00844998068801b36141dd4005a09204e4856816502ce0df400b90b3242e004403e800103f2007c065800500b2003437886bd11fa032403a808a801b123c01a4005803e032c226904906fa003490b801101e607cc2dd8241002e00048be87cb0e0a1f2434e90ad027201f40fc81ef0bbe2064558817b0b8e42cc00d816502ce057c158828726b60d841d883ab097a17e4ac88571006a08b420c813511fe001408b843102fe063c0cb8e8f1cce3a540698710800b23fc6018c250002057c02d94031a9e001463d8cc7009e29fc8a58aab0006007202dc097032e016c0d48c4b067e32c200fd04906fa003490b801101e607cc2dd8017000245f43e387870f921a74856813900fa07dc2ef8819156205ec2e390b300360594158828726b60d84a3191a30a66021404080d904d2165c84183ab011e0a3c00f408f98b2300c0f7800102be494c18084ab092e12844608d4f000a31ec663804f14fe2aac00186db003b23ac46f91bb11b1001646082bb211a1cac43680050dbe065c1d2850f003901d690b801704ba43ec90581b104820004034802101e2518ca6185eb002e485c000802102be01a400680f326b6078404785c706b616ec04f8419099a17ec8be87cb0e0a060404c82cd0a8e089c81980af00e9027e13486150ad6564204bcc170176012c79880e88097063c0bb8c78803f316460b802523460364299841b0096034c667868f0f2e104c00f86732b0626f200fcaab03b606cc798401d9946007469082bb0e6a1dac245848d03a6330a006c00b003e485c00b8819216600b4558800d002207cc9829335156e27dc0ed85c7015e2bfc0e88aab0366324a00fd21700160ac482490ad21664d6c1d882c3161227dc58283b10586076c06490b328b655fc00b825d05ea007c196907703de4cd404a809f0166094c2868f8d0c3e398200fc01705d205345f191c101d60cbc55584cb03de141cadf4019802e009421880c0801719c4859935b002e00b400580190482485c5589107266a000400b89fb157602bc9828a69104a008457d815f036640f4381879d219a43cc56b83410b8e2c0c88d952319262c1c7b381c88033002c016867121664d6c00b8a31044600fc4128a69004205940af8afb13f608c400b8abb297202bc2e2903d040e1c0c3838ad70e4a1f342ee8439209a16fc0fd81cd0b8e007c24f825111c9002e33890b3002e0e8c00c8223001600fc0108167017e28ac28389b5002e025c50d80af19b20ec467c4097802e28ac0d989b5194a02bc50d403f844600a60008016803300b412091072166485c99a81ef15624c1400b90ad056241240f9815f06fa171c0148019148a295c5308507207a060c88b402993ce27cc3b085070e2d00663388017001e00640e8809715e62acc2838cb4803319c400b800f155e02bc57681b30a0e0cdc1d88ca4802f005c00c892b26b626b4014803f0746004424e89a9005a090490b9107056207cc05c81ef134a171c4cf8097838e549a01fc365012e005c9ad89ad002226a4328803f1302143c2e986af0fae1dd40148ab1018611644b9409786ca00449ad8017135a26a4328803f1302143c2e986af0fae1dd40b8403f802e00444d4802926b626b41b2850724ba))) (q (q (ReplayFast.packedGroup 5 0x6e00682f1008a00b401080252b0e042c982800905e6034c05d807905de3be4000803900962ef41d580b5083e3c7c2098872801b338432d800d260a561c08584f30f2d00661728008801b046c0234007881a500a000c0010042000c27a84810002001c0048535081a14b4a0182af0f161bf48d18024800f001c12240018932005c000800f05e2010c923400b80060022003c00301250016064804080070ba411180030042005c1bc800080070014869822305d242cc00180170002001c083945b2afe09749058331065a04ac33793350762032413a8e871c3a404c7c08fd7201e0be425789b8800f0014869801704460004012930500061a1417490b326b600b40038331065a00ac1dd866f266a0dc4005908321aa13d404082c9097a46dc02882871ebe089c286805280170d8c01b8c1700f20f4c1dc80e504263ce472688f300924fda003c00521a6005c1118001004a4c14001868520fe01e43e783b907563cea002c22305d242cc002945b2afe053400b825d09fa4cd462c80072166088c99a801704ba05340018f67037e461c06c80c907620bd47c0900f093638747eb900b041a184a003d0b304460ba4002814d0a2a005c12e84fd266a55fca2d810700064d6c0a180e3138600044dd85070eb90016003800321660014a15801708621f3a003c007000a3aa428a82232166000c1b894c5002e10c4000835300fe13d425e8f3a800b002c1b881390a2a088c00b80010862001c174800326b600349ea91af236e01b464d83d3184a113404280830102014436b9253062e11c41fb830b2b8216ec2cb8635094209a46728d0518ca0eac10a80051182452a006c5150446005c00090b300064d6c0069253010251641a988d308350036218801709560254a5c8353193601fc64e8d411b9a114c250849719be014409f808d1e69002e00b84312166000c1bb87ce800f145400385df000609042188017216652e464d9049027230941e9800f05620a1c11182e926b601ec0b98323266a0cac2dd802b18b20a0c2fc86350942125c682826100a22304002908c800f41241208139021e0ba42ef82ad00f62a4c29987a1065607e435f84a10505001647388df21d223aa001c00500360ba400192412086416485e8247000e0b0c869879f0cc60d3c087801d001a04bc039865e800f006c1118007001600a4012400b800e000c82c82470b6e410c92082e900360014087803f003a19bc00583c7003200341da88288017000c9209059048e410c08780330792002a00cc01b2166000c821801d2482043c82c8247217a0eec1918575069600fc0038033044616dc1e683eb0d7a007c07d8018803f) (ReplayFast.packedGroup 4 0x16004840d000200140038a89000200240d9816107421d3c03189de800f0004004840d001e13ec28c843905e243ec083824524920dd403181530b2614b48c3956307c20ff418682a729be07bc30195bd09ae2c12002c4fb02622adc2a383a100ce418492e4001803200240008431000a3174006800f075210340384005800210c40028007001e02f2003c00500de0002002c00108620064004864d05e200b401092ef29be001c8d08a730a7e13d425480a317ae0b2425e947d1efe09340448087026a0d541ef85532a0609b41008ce904160ecc0028e2f18820a646728c9b006e489a002ca2d0526211c02b4001803200240008005001e00341db8015003a49dc00d881a803b00248c381252491006e1db8107003a006c2fc810721f6002417981dd00ca271c99992470b72099c96c8593050e14bc301820901f21014030401d8012193487b90f5003641a42a6933304cd006e8738008801b102c0044005820e43ec004802129be54fc0068069000a518c07885932b0e5054aa4811307be0c6c2a685492095003601094df25de041c00483b1076e0464013809d0d46271c02f400185e200840128045005a003427a83bb000212f40118f6a801b0d1c0044001801200641788021004a561c0068001282a006c27a864d06324ccc45b95910835)) (q (ReplayFast.packedGroup 3 0x103401082f3000e10c4a018a730656230401e80e8800f3c7c010800905e6009472a958700ee04ec0858006801b000c2598008800f0a1c07440058012103400084fb001e001400382f1020e14641ba924900c61ef421c81530b26461c2969563088a0f84ade81ef054e0c32003c009081a146421c80010366001400782e10c9a0bc487d810724920dd4031811702a6164c29689cf13a6461c3e487cb2ac61a7438283e120aa464418682a721ce05fc834864f03de05842bb8561088900160078009081a00040028b0915762ba426b851900ce10e43c887250a5a073c58185dd0b8e0a6c0b68063045e07344e7904d13f5) (q (ReplayFast.packedGroup 2 0xc0048347002500060038001000600241a3802a800f001c1c980010752017401192df00421034038832d00d2518c499859304920d042e382fa800f008c001839a80030174006800307620ebc1d5802306fa1b04008800103660024206802102be52e400385070a0209442a389e113a6568c81e40078012) (ReplayFast.packedGroup 1 0x2e002c000924908624c5400580030002492421885930446001401092ef0a5e041c1a38a4909e100160058223000217fc00240038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29753 : (runProg 6 (evenMask 217) (s29753,get4 s29753 0) p29753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h95 h96 h106 h109 h110 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29753 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4038 u78 78),(R Z7773 u95 95),(R u1 Z5 1)⟩,⟨Z966,(R Z5206 u126 126),Z966,Z966⟩,⟨Z1817,Z6542,Z1817,Z1817⟩,⟨(R u120 Z2900 120),Z7123,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4375 u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,Z5541,Z1126,Z1126⟩,⟨Z2030,Z6768,Z2030,Z2030⟩,⟨Z3092,(R Z7259 u95 95),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z379 68),Z4697,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,Z5861,Z1313,Z1313⟩,⟨(R u15 Z2408 15),Z6887,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3452,Z7411,Z3452,Z3452⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4857 u78 78) u126 126),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1506,Z6214,Z1506,Z1506⟩,⟨Z2680,Z7009,Z2680,Z2680⟩,⟨Z3727,(R (R Z7538 u64 64) u95 95),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4146,Z7825,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z5267,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6630,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2922 57),Z7153,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4491 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,(R Z5662 u102 102),Z1165,Z1165⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6787,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7297,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4759 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1370 91),Z5998,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2472,Z6911,Z2472,Z2472⟩,⟨Z3505,(R Z7444 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z720 15),(R Z4893 u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1569 15),Z6306,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2735 53),Z7043,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3786,(R (R Z7604 u64 64) u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5354 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6718,Z1931,Z1931⟩,⟨(R u57 Z2955 57),(R Z7187 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4594 u112 112),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u120 Z1212 120),Z5720,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2224,Z6823,Z2224,Z2224⟩,⟨(R u120 (R u96 Z3299 96) 120),(R Z7344 u95 95),(R u120 (R u96 Z3299 96) 120),(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4782 u78 78) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u27 27),Z6070,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2598,(R Z6937 u95 95),Z2598,Z2598⟩,⟨Z3583,Z7465,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R Z5086 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1656 u95 95) 96),Z6378,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨(R u53 Z2761 53),(R Z7067 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3873,Z7675,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4286 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1102,(R Z5410 u126 126),Z1102,Z1102⟩,⟨Z2008,Z6738,Z2008,Z2008⟩,⟨(R u121 Z3028 121),(R Z7214 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4662 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5806,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2267,(R Z6850 u95 95),Z2267,Z2267⟩,⟨Z3373,Z7381,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z602 15),(R Z4820 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1447,Z6138,Z1447,Z1447⟩,⟨Z2637,Z6976,Z2637,Z2637⟩,⟨Z3641,Z7501,Z3641,Z3641⟩⟩,⟨⟨Z903,Z5164,Z903,Z903⟩,⟨Z1765,(R Z6458 u95 95),Z1765,Z1765⟩,⟨(R u117 Z2843 117),(R Z7086 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R Z3978 u78 78),Z7721,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4042 u78 78) u126 126),(R Z7784 u95 95),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),Z5226,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6562,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2904 120),Z7129,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z172 68),Z4402,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,(R Z5557 u126 126),Z1134,Z1134⟩,⟨Z2052,Z6773,Z2052,Z2052⟩,⟨Z3098,Z7269,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z415 65),Z4706,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5872 u126 126),Z1322,Z1322⟩,⟨Z2418,(R Z6892 u95 95),Z2418,Z2418⟩,⟨Z3460,Z7424,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z708 15),(R Z4871 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1510,Z6246,Z1510,Z1510⟩,⟨(R u120 Z2697 120),Z7020,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3756,Z7555,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4166,Z7835,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z5295 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2932 121),Z7161,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,(R (R Z4506 u102 102) u126 126),Z228,Z228⟩,⟨(R Z1177 u95 95),(R Z5679 u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6792 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3233 u64 64),Z7302,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R Z4765 u78 78),Z493,Z493⟩,⟨(R u91 Z1381 91),Z6018,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6916 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3540,Z7450,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4901 u78 78) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1644 96),Z6326,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2740 117),Z7054,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3799,Z7624,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4226 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z5370,Z1070,Z1070⟩,⟨(R Z1948 u46 46),(R Z6722 u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7191,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z310,Z4601,Z310,Z310⟩,⟨(R u96 Z1219 96),(R Z5733 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2235,(R Z6828 u64 64),Z2235,Z2235⟩,⟨Z3323,(R Z7353 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z566 4),(R Z4788 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1424 91),Z6090,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2602,Z6943,Z2602,Z2602⟩,⟨Z3589,Z7472,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),Z5109,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z6398 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7071,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3877,(R Z7688 u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4293,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1110,(R Z5417 u126 126),Z1110,Z1110⟩,⟨Z2016,Z6743,Z2016,Z2016⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7237 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4670 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5816 u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2272 106),Z6858,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3380,(R Z7387 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4825 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,Z6158,Z1471,Z1471⟩,⟨Z2648,Z6985,Z2648,Z2648⟩,⟨Z3649,Z7509,Z3649,Z3649⟩⟩,⟨⟨Z914,(R Z5177 u112 112),Z914,Z914⟩,⟨Z1792,Z6486,Z1792,Z1792⟩,⟨(R u117 Z2847 117),Z7104,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z3986 u78 78),(R Z7739 u95 95),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4046 u78 78),(R Z7794 u95 95),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),Z5232,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z6582 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2908 120),Z7135,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z176 1),Z4418,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R Z5571 u112 112),Z1146,Z1146⟩,⟨(R u120 Z2066 120),(R Z6778 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3102,Z7284,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z427 65),(R Z4729 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z5966,Z1331,Z1331⟩,⟨(R u109 Z2438 109),Z6898,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3488,Z7431,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4883 u78 78) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1520,Z6266,Z1520,Z1520⟩,⟨(R u120 Z2705 120),(R Z7026 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3761,Z7568,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4178,(R Z7847 u64 64),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z5312 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z6678,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2943 121),(R Z7171 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z249,(R Z4526 u112 112),Z249,Z249⟩,⟨(R Z1181 u95 95),(R Z5697 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2198,Z6800,Z2198,Z2198⟩,⟨Z3243,Z7310,Z3243,Z3243⟩⟩,⟨⟨(R u91 Z535 91),(R Z4770 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6034,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6923 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3548,(R Z7454 u95 95),Z3548,Z3548⟩⟩,⟨⟨Z758,Z5059,Z758,Z758⟩,⟨(R u96 Z1648 96),(R Z6346 u64 64),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u117 Z2745 117),Z7058,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3830,(R Z7643 u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4246 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5389,Z1087,Z1087⟩,⟨Z1984,Z6728,Z1984,Z1984⟩,⟨(R u57 Z3000 57),Z7196,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4612,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u120 Z1224 120),Z5742,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2239 u105 105),(R Z6838 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3337,Z7359,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z581 68),(R Z4794 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1429 91),Z6106,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2607,(R Z6958 u64 64),Z2607,Z2607⟩,⟨Z3596,(R Z7478 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z882,(R Z5129 u102 102),Z882,Z882⟩,⟨Z1718,Z6418,Z1718,Z1718⟩,⟨(R u53 Z2818 53),Z7075,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3881,Z7695,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4302,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R Z5526 u102 102),Z1116,Z1116⟩,⟨Z2022,Z6748,Z2022,Z2022⟩,⟨Z3052,(R Z7248 u95 95),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z365 68),Z4674,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5844 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6872,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3415,Z7398,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z4844 u78 78) u102 102),Z657,Z657⟩,⟨Z1481,Z6174,Z1481,Z1481⟩,⟨Z2660,Z6998,Z2660,Z2660⟩,⟨Z3675,Z7520,Z3675,Z3675⟩⟩,⟨⟨(R Z938 u27 27),Z5182,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z6502,Z1802,Z1802⟩,⟨(R u120 Z2892 120),Z7112,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨(R Z4015 u78 78),(R Z7753 u64 64),(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,Z7806,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z5251 u102 102) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6610,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7142 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4480 u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R Z5579 u126 126),Z1156,Z1156⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6782,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7293,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z452,(R Z4752 u78 78),Z452,Z452⟩,⟨Z1337,Z5982,Z1337,Z1337⟩,⟨(R (R Z2452 u79 79) u112 112),Z6902,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3495,(R Z7435 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4888 u78 78) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1537 96),(R Z6290 u64 64),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2721 53),(R Z7035 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3776,Z7586,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4191,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5335,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6706 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u57 Z2948 57),(R Z7179 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z257,Z4534,Z257,Z257⟩,⟨(R Z1205 u56 56),(R Z5706 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2214,(R Z6809 u95 95),Z2214,Z2214⟩,⟨(R (R Z3261 u95 95) u125 125),Z7338,(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4777 u78 78) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z6054,Z1394,Z1394⟩,⟨Z2576,Z6933,Z2576,Z2576⟩,⟨Z3568,(R Z7459 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z771,Z5079,Z771,Z771⟩,⟨(R u96 Z1652 96),Z6362,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7062,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3860,(R (R Z7659 u64 64) u95 95),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4258,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1097,(R Z5402 u112 112),Z1097,Z1097⟩,⟨Z2001,Z6734,Z2001,Z2001⟩,⟨(R u57 Z3011 57),(R Z7201 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z334,(R Z4651 u112 112),Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5799 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,Z6845,Z2259,Z2259⟩,⟨Z3353,(R Z7365 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4814 u78 78) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,Z6122,Z1435,Z1435⟩,⟨Z2613,(R Z6970 u64 64),Z2613,Z2613⟩,⟨Z3632,Z7486,Z3632,Z3632⟩⟩,⟨⟨Z895,(R Z5158 u112 112),Z895,Z895⟩,⟨(R Z1736 u42 42),Z6442,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7080,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3885,Z7712,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4310,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R Z5531 u102 102),Z1122,Z1122⟩,⟨Z2026,Z6761,Z2026,Z2026⟩,⟨(R Z3074 u64 64),Z7252,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4689,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R Z5851 u112 112),Z1302,Z1302⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6882 u64 64),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3422,(R Z7402 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z664,(R (R Z4852 u78 78) u112 112),Z664,Z664⟩,⟨(R Z1498 u125 125),Z6190,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2668,(R Z7003 u95 95),Z2668,Z2668⟩,⟨Z3691,Z7528,Z3691,Z3691⟩⟩,⟨⟨(R u91 Z954 91),Z5191,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1813,Z6522,Z1813,Z1813⟩,⟨(R u120 Z2896 120),(R Z7117 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨(R Z4029 u78 78),Z7760,(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4039 u78 78),(R Z7776 u95 95),(R u1 Z7 1)⟩,⟨Z970,Z5207,Z970,Z970⟩,⟨Z1818,Z6546,Z1818,Z1818⟩,⟨(R u120 Z2901 120),Z7125,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z169 68),Z4386,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R Z5552 u112 112),Z1127,Z1127⟩,⟨Z2032,Z6769,Z2032,Z2032⟩,⟨Z3095,(R Z7260 u95 95),Z3095,Z3095⟩⟩,⟨⟨Z387,(R Z4701 u126 126),Z387,Z387⟩,⟨Z1314,(R Z5862 u126 126),Z1314,Z1314⟩,⟨Z2409,Z6888,Z2409,Z2409⟩,⟨Z3455,(R Z7414 u95 95),Z3455,Z3455⟩⟩,⟨⟨(R Z677 u46 46),(R Z4858 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1507,Z6222,Z1507,Z1507⟩,⟨Z2681,Z7014,Z2681,Z2681⟩,⟨Z3729,Z7546,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4154,(R Z7826 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z5278 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6634,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2927 57),Z7155,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4493 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1167,(R (R Z5673 u102 102) u112 112),Z1167,Z1167⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6788,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7298 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4761 u78 78) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1375 91),Z6002,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6912,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3530,Z7446,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z721 15),(R Z4895 u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1573 15),Z6310,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2736 53),(R Z7044 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3787,Z7609,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4217,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5360 u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6719,Z1937,Z1937⟩,⟨(R u121 Z2974 121),Z7188,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z281,(R Z4596 u112 112),Z281,Z281⟩,⟨(R u96 Z1213 96),Z5722,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2225,Z6824,Z2225,Z2225⟩,⟨(R u120 (R u96 Z3308 96) 120),Z7347,(R u120 (R u96 Z3308 96) 120),(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4783 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6074,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2599,Z6939,Z2599,Z2599⟩,⟨Z3585,Z7466,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z840 65),Z5087,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z6382,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨(R u53 Z2762 53),Z7068,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3874,Z7676,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4287 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z5411,Z1103,Z1103⟩,⟨Z2010,(R Z6739 u95 95),Z2010,Z2010⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7224,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4664 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5808,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2268 u42 42),(R Z6853 u95 95),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3375,Z7383,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z611 15),(R Z4821 u78 78),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1450,Z6142,Z1450,Z1450⟩,⟨Z2639,Z6979,Z2639,Z2639⟩,⟨Z3642,Z7502,Z3642,Z3642⟩⟩,⟨⟨Z908,(R Z5172 u112 112),Z908,Z908⟩,⟨Z1782,Z6462,Z1782,Z1782⟩,⟨(R u117 Z2844 117),Z7087,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨(R Z3979 u78 78),Z7724,(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4043 u78 78) u126 126),(R (R Z7786 u64 64) u95 95),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R Z5228 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z6566 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2905 120),Z7131,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4410,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R Z5567 u112 112),Z1135,Z1135⟩,⟨(R Z2053 u56 56),Z6774,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3099,Z7275,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z418 65),(R Z4722 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,Z5954,Z1325,Z1325⟩,⟨(R u15 Z2419 15),Z6893,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3462,(R Z7425 u95 95),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z709 15),(R Z4873 u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1517,Z6250,Z1517,Z1517⟩,⟨(R u120 Z2698 120),(R Z7021 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3758,Z7558,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4167,(R Z7836 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R Z5296 u112 112) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6662,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2934 121),(R Z7162 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z238,(R Z4510 u102 102),Z238,Z238⟩,⟨Z1178,(R (R Z5690 u102 102) u112 112),Z1178,Z1178⟩,⟨Z2189,Z6796,Z2189,Z2189⟩,⟨(R Z3234 u64 64),Z7304,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4766 u78 78) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1387 91),Z6022,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6917,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3545,Z7451,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z725 15),(R Z4902 u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1645 96),Z6330,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u117 Z2741 117),Z7055,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3801,Z7633,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4227 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z5371 u126 126),Z1076,Z1076⟩,⟨(R Z1949 u46 46),Z6724,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2981 121),Z7192,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z317,Z4602,Z317,Z317⟩,⟨(R u120 Z1221 120),(R Z5735 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2236 u105 105),Z6829,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3331,Z7354,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z574 68),(R Z4790 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6094,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2604,Z6944,Z2604,Z2604⟩,⟨Z3591,Z7474,Z3591,Z3591⟩⟩,⟨⟨Z859,Z5110,Z859,Z859⟩,⟨(R u65 Z1698 65),Z6402,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2786 117),Z7072,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3878,Z7691,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4294,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,(R Z5521 u102 102),Z1113,Z1113⟩,⟨Z2018,Z6745,Z2018,Z2018⟩,⟨(R u121 Z3039 121),Z7238,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4671 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5840 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2282 106),Z6866,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3382,Z7389,Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z4840 u78 78) u102 102),Z653,Z653⟩,⟨Z1472,Z6162,Z1472,Z1472⟩,⟨Z2649,Z6989,Z2649,Z2649⟩,⟨Z3651,Z7510,Z3651,Z3651⟩⟩,⟨⟨Z915,Z5178,Z915,Z915⟩,⟨Z1793,(R Z6490 u64 64),Z1793,Z1793⟩,⟨(R u117 Z2848 117),Z7107,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨(R Z3987 u78 78),(R (R Z7740 u64 64) u95 95),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4047 u78 78),(R (R Z7795 u64 64) u95 95),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z5233 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z6594 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2909 120),(R Z7136 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u1 Z180 1),Z4419,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,Z5572,Z1151,Z1151⟩,⟨(R (R Z2078 u102 102) u112 112),Z6779,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3103,(R Z7286 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z430 65),(R Z4730 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1334,Z5970,Z1334,Z1334⟩,⟨(R u109 Z2439 109),Z6899,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3489,Z7432,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4884 u78 78) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1527 96),Z6270,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u120 Z2709 120),Z7028,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3762,Z7575,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u126 126),(R Z7852 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5328 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1877 53),Z6682,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7173,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z250,(R Z4528 u112 112),Z250,Z250⟩,⟨Z1182,(R (R Z5700 u102 102) u126 126),Z1182,Z1182⟩,⟨Z2207,Z6801,Z2207,Z2207⟩,⟨(R Z3258 u125 125),(R Z7323 u95 95),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4772 u78 78) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1391 91),Z6038,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6927,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,(R Z7455 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z762 15),Z5067,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u96 Z1649 96),Z6350,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2747 117),(R Z7059 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3854,Z7649,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4249,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5398 u112 112),Z1088,Z1088⟩,⟨Z1986,Z6729,Z1986,Z1986⟩,⟨(R u57 Z3001 57),Z7197,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z330,Z4618,Z330,Z330⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5746,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R Z2241 u105 105),(R Z6839 u95 95),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3341,Z7360,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z583 68),(R Z4796 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),Z6110,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2608,Z6961,Z2608,Z2608⟩,⟨Z3606,Z7480,Z3606,Z3606⟩⟩,⟨⟨Z885,(R Z5135 u102 102),Z885,Z885⟩,⟨Z1724,Z6422,Z1724,Z1724⟩,⟨(R u53 Z2820 53),Z7076,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3882,(R Z7696 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4303,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,(R Z5527 u102 102),Z1119,Z1119⟩,⟨Z2023,Z6749,Z2023,Z2023⟩,⟨Z3062,Z7249,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z366 68),Z4682,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R (R Z5845 u112 112) u126 126),Z1288,Z1288⟩,⟨(R u110 (R u109 Z2325 109) 110),(R Z6873 u64 64),(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3417,Z7399,Z3417,Z3417⟩⟩,⟨⟨Z658,(R (R (R Z4847 u78 78) u102 102) u126 126),Z658,Z658⟩,⟨(R (R Z1495 u95 95) u125 125),Z6178,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2661,(R Z7000 u64 64),Z2661,Z2661⟩,⟨Z3680,(R Z7522 u95 95),Z3680,Z3680⟩⟩,⟨⟨(R Z941 u27 27),(R Z5185 u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1803,Z6506,Z1803,Z1803⟩,⟨(R u120 Z2893 120),Z7113,(R u120 Z2893 120),(R u120 Z2893 120)⟩,⟨(R (R Z4023 u78 78) u112 112),Z7754,(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,Z7810,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z5256 u102 102) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6618,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),(R Z7143 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4486 u102 102) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5580,Z1158,Z1158⟩,⟨(R u106 Z2176 106),Z6783,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7294,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z461,(R Z4754 u78 78),Z461,Z461⟩,⟨Z1338,Z5986,Z1338,Z1338⟩,⟨Z2459,Z6906,Z2459,Z2459⟩,⟨Z3498,Z7438,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z717 15),(R Z4889 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6294,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u53 Z2724 53),(R Z7036 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3778,(R Z7588 u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4197,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z5337,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R Z6710 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2950 57),Z7182,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4546 u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5707 u102 102) u126 126),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2220,Z6815,Z2220,Z2220⟩,⟨(R (R Z3263 u95 95) u125 125),Z7340,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4778 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1409,Z6058,Z1409,Z1409⟩,⟨Z2581,Z6934,Z2581,Z2581⟩,⟨Z3570,(R (R Z7460 u64 64) u95 95),Z3570,Z3570⟩⟩,⟨⟨Z773,(R Z5081 u112 112),Z773,Z773⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z6366 u95 95),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2753,Z7063,Z2753,Z2753⟩,⟨Z3861,Z7667,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4266 u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,Z5405,Z1098,Z1098⟩,⟨Z2002,Z6735,Z2002,Z2002⟩,⟨(R u57 Z3013 57),Z7204,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4653 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),(R (R Z5800 u112 112) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2261,Z6846,Z2261,Z2261⟩,⟨Z3355,(R Z7367 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z590 68),(R Z4815 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,Z6126,Z1436,Z1436⟩,⟨Z2623,Z6972,Z2623,Z2623⟩,⟨Z3633,(R Z7487 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z897,Z5159,Z897,Z897⟩,⟨(R u106 Z1746 106),(R Z6446 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7081 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3886,Z7715,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4311,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R Z5535 u112 112),Z1123,Z1123⟩,⟨Z2027,Z6764,Z2027,Z2027⟩,⟨(R Z3075 u64 64),Z7254,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4690,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R (R Z5852 u112 112) u126 126),Z1305,Z1305⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,⟨Z3424,Z7405,Z3424,Z3424⟩⟩,⟨⟨Z666,(R Z4853 u78 78),Z666,Z666⟩,⟨(R (R Z1499 u95 95) u125 125),Z6202,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2670,(R Z7004 u95 95),Z2670,Z2670⟩,⟨Z3696,(R Z7530 u64 64),Z3696,Z3696⟩⟩,⟨⟨Z956,(R Z5192 u126 126),Z956,Z956⟩,⟨Z1814,Z6526,Z1814,Z1814⟩,⟨(R u120 Z2897 120),Z7118,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨(R Z4030 u78 78),(R Z7762 u64 64),(R Z4030 u78 78),(R Z4030 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4040 u78 78),(R Z7779 u95 95),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5223 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6550,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2902 120),(R Z7127 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4395 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,Z5554,Z1128,Z1128⟩,⟨Z2041,(R Z6770 u95 95),Z2041,Z2041⟩,⟨Z3096,(R Z7262 u95 95),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z389 1),(R Z4702 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z5866 u126 126),Z1316,Z1316⟩,⟨(R u15 Z2410 15),Z6890,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3456,Z7420,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4869 u78 78) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1508,Z6226,Z1508,Z1508⟩,⟨(R Z2692 u56 56),(R Z7015 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3730,Z7549,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u112 112),Z7830,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z5282,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6642,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2928 57),Z7158,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4494 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1174,(R Z5675 u102 102),Z1174,Z1174⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6790,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3211,Z7300,Z3211,Z3211⟩⟩,⟨⟨(R u106 Z482 106),(R Z4762 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1376 91),Z6006,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6914,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3531,Z7447,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4896 u78 78) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1575 u27 27) u32 32),Z6318,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R u117 Z2737 117),Z7050,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3789,Z7615,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4219,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5361 u102 102) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),Z6720,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7189,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4598,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1216 96),(R Z5723 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2233,Z6826,Z2233,Z2233⟩,⟨Z3319,Z7350,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z563 4),(R Z4785 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),Z6078,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2600,Z6940,Z2600,Z2600⟩,⟨Z3586,Z7468,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z843 65),(R Z5103 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1658 96),Z6390,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u53 Z2763 53),Z7069,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3875,Z7679,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4290,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1107,(R Z5415 u126 126),Z1107,Z1107⟩,⟨Z2012,Z6740,Z2012,Z2012⟩,⟨(R u121 Z3036 121),Z7228,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4666 u112 112) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5814 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2270 106),(R Z6854 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3376,Z7385,Z3376,Z3376⟩⟩,⟨⟨(R u109 Z644 109),(R Z4823 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1469,Z6146,Z1469,Z1469⟩,⟨Z2645,(R Z6981 u64 64),Z2645,Z2645⟩,⟨Z3644,(R Z7503 u95 95),Z3644,Z3644⟩⟩,⟨⟨Z911,(R Z5175 u112 112),Z911,Z911⟩,⟨Z1787,Z6470,Z1787,Z1787⟩,⟨(R u117 Z2845 117),Z7089,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z3982 u78 78),(R Z7731 u64 64),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4044 u78 78) u126 126),(R Z7788 u95 95),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z5229,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z6570 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2906 120),Z7132,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4414 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,(R Z5569 u112 112),Z1137,Z1137⟩,⟨(R Z2055 u56 56),Z6776,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3100,(R Z7277 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z421 65),Z4726,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,Z5958,Z1326,Z1326⟩,⟨(R u15 Z2420 15),Z6894,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3470,Z7428,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4874 u78 78) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1518,Z6254,Z1518,Z1518⟩,⟨(R u120 Z2703 120),Z7022,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3759,(R Z7560 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4169,Z7840,(R u65 Z31 65)⟩,⟨Z1018,(R Z5297 u112 112),Z1018,Z1018⟩,⟨Z1865,Z6666,Z1865,Z1865⟩,⟨(R u121 Z2936 121),Z7164,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z244,(R Z4512 u102 102),Z244,Z244⟩,⟨(R Z1179 u95 95),(R (R Z5692 u102 102) u112 112),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2194,(R Z6797 u95 95),Z2194,Z2194⟩,⟨(R Z3235 u64 64),Z7305,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4767 u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z6026 u64 64),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6919,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3546,(R Z7452 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4903 u78 78) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1646 96),Z6338,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 Z2742 117),Z7056,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3806,Z7637,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4230,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,(R Z5383 u112 112),Z1077,Z1077⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7193 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z323,Z4604,Z323,Z323⟩,⟨(R u96 Z1222 96),(R (R Z5736 u112 112) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2237 u105 105),(R Z6830 u95 95),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3333,Z7356,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4792 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6098 u64 64),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2605,(R Z6945 u64 64),Z2605,Z2605⟩,⟨Z3594,Z7476,Z3594,Z3594⟩⟩,⟨⟨Z864,(R Z5113 u126 126),Z864,Z864⟩,⟨(R Z1706 u105 105),Z6410,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2806,(R Z7073 u95 95),Z2806,Z2806⟩,⟨Z3879,Z7692,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4295,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R Z5523 u102 102),Z1114,Z1114⟩,⟨Z2020,Z6746,Z2020,Z2020⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7239 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4672 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5841 u112 112) u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2284 106),Z6869,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3412,(R Z7391 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z654,(R (R (R Z4842 u78 78) u102 102) u112 112),Z654,Z654⟩,⟨Z1473,(R Z6166 u64 64),Z1473,Z1473⟩,⟨Z2658,(R Z6991 u64 64),Z2658,Z2658⟩,⟨Z3671,(R Z7513 u95 95),Z3671,Z3671⟩⟩,⟨⟨Z916,Z5180,Z916,Z916⟩,⟨Z1796,Z6494,Z1796,Z1796⟩,⟨(R u120 Z2890 120),Z7108,(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨(R Z3988 u78 78),Z7743,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4048 u78 78),Z7800,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z5234,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z6602,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2910 120),(R Z7137 u95 95),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4470 u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,Z5576,Z1153,Z1153⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6780,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3104,Z7290,Z3104,Z3104⟩⟩,⟨⟨(R Z436 u105 105),(R Z4731 u126 126),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨(R u109 Z2441 109),(R Z6900 u64 64),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3491,(R Z7433 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4886 u78 78) u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1528 96),Z6274,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u120 Z2710 120),(R Z7030 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3763,Z7576,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4186,Z35,Z35⟩,⟨(R u53 Z1038 53),Z5329,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1881 53),(R Z6686 u64 64),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2946,Z7177,Z2946,Z2946⟩⟩,⟨⟨Z251,Z4530,Z251,Z251⟩,⟨(R Z1203 u32 32),(R Z5701 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2210,Z6803,Z2210,Z2210⟩,⟨(R (R Z3259 u95 95) u125 125),Z7329,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨Z546,(R Z4773 u78 78),Z546,Z546⟩,⟨(R (R u91 Z1392 91) u95 95),Z6042,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6929,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3551,(R Z7456 u95 95),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z765 15),(R Z5071 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1650 96),Z6354,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u117 Z2748 117),Z7060,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3858,(R Z7651 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4250,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5400 u112 112),Z1090,Z1090⟩,⟨Z1995,Z6732,Z1995,Z1995⟩,⟨(R u57 Z3002 57),Z7199,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4620,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5751,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2242,Z6842,Z2242,Z2242⟩,⟨Z3351,(R Z7361 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4797 u78 78) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),Z6114,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2610,Z6964,Z2610,Z2610⟩,⟨Z3613,Z7481,Z3613,Z3613⟩⟩,⟨⟨Z887,(R Z5146 u126 126),Z887,Z887⟩,⟨(R Z1734 u42 42),Z6426,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2821 53),Z7077,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3883,(R Z7702 u95 95),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4304,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1120,(R Z5529 u102 102),Z1120,Z1120⟩,⟨Z2024,Z6754,Z2024,Z2024⟩,⟨Z3072,Z7250,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z367 68),Z4683,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,(R Z5846 u112 112),Z1299,Z1299⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6875,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3418,Z7400,Z3418,Z3418⟩⟩,⟨⟨Z660,(R (R Z4848 u78 78) u102 102),Z660,Z660⟩,⟨(R (R Z1496 u95 95) u125 125),Z6182,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2665,(R Z7001 u95 95),Z2665,Z2665⟩,⟨Z3684,Z7525,Z3684,Z3684⟩⟩,⟨⟨(R Z942 u27 27),Z5186,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1805,Z6510,Z1805,Z1805⟩,⟨(R u120 Z2894 120),Z7115,(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7756,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u102 102),Z7820,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z5259,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6622,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),(R (R Z7144 u64 64) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4487 u102 102) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,Z5585,Z1161,Z1161⟩,⟨(R u106 Z2177 106),(R Z6784 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7295,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4756 u78 78) u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1339,Z5990,Z1339,Z1339⟩,⟨Z2461,Z6907,Z2461,Z2461⟩,⟨Z3500,Z7439,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z718 15),(R Z4891 u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1567 15),Z6298,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u53 Z2725 53),Z7038,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3780,(R Z7596 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4198,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5338 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6716,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2951 57),Z7183,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4550,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5718 u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2221,Z6819,Z2221,Z2221⟩,⟨(R u120 Z3295 120),(R Z7342 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4779 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1410,Z6062,Z1410,Z1410⟩,⟨Z2582,Z6935,Z2582,Z2582⟩,⟨Z3581,Z7461,Z3581,Z3581⟩⟩,⟨⟨(R Z784 u32 32),Z5082,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z6370,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u53 Z2758 53),Z7065,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3866,Z7670,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4270,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1100,Z5407,Z1100,Z1100⟩,⟨Z2003,Z6736,Z2003,Z2003⟩,⟨(R u121 Z3026 121),Z7205,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4654 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R Z5801 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2264 u42 42),(R Z6847 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3357,(R (R Z7369 u64 64) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z592 68),(R Z4817 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),Z6130,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2634,(R Z6973 u95 95),Z2634,Z2634⟩,⟨Z3635,Z7491,Z3635,Z3635⟩⟩,⟨⟨Z899,Z5162,Z899,Z899⟩,⟨(R u106 Z1752 106),Z6450,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7083,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3907,Z7718,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4373 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,Z5537,Z1124,Z1124⟩,⟨Z2028,Z6766,Z2028,Z2028⟩,⟨Z3086,Z7255,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z377 68),Z4691,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,Z5856,Z1310,Z1310⟩,⟨Z2406,Z6885,Z2406,Z2406⟩,⟨Z3427,Z7406,Z3427,Z3427⟩⟩,⟨⟨Z669,(R Z4854 u78 78),Z669,Z669⟩,⟨Z1500,Z6206,Z1500,Z1500⟩,⟨Z2674,(R Z7006 u95 95),Z2674,Z2674⟩,⟨Z3719,(R Z7536 u95 95),Z3719,Z3719⟩⟩,⟨⟨(R u91 Z958 91),Z5194,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1815,(R Z6530 u64 64),Z1815,Z1815⟩,⟨(R u120 Z2898 120),(R Z7119 u95 95),(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨(R Z4031 u78 78),(R Z7767 u64 64),(R Z4031 u78 78),(R Z4031 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4041 u78 78) u126 126),(R Z7782 u95 95),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z5224,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6558,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2903 120),(R Z7128 u95 95),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z171 68),Z4398,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,Z5556,Z1129,Z1129⟩,⟨Z2045,Z6772,Z2045,Z2045⟩,⟨Z3097,(R (R Z7264 u64 64) u95 95),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z392 1),Z4705,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1320,(R Z5868 u126 126),Z1320,Z1320⟩,⟨(R u15 Z2411 15),Z6891,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3458,Z7423,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z707 15),(R Z4870 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1509,Z6234,Z1509,Z1509⟩,⟨(R u120 Z2693 120),Z7017,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3732,Z7554,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4163 u112 112),(R Z7831 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z5284,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z6646,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2930 121),Z7160,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z225,(R Z4502 u102 102),Z225,Z225⟩,⟨(R Z1176 u95 95),(R (R Z5678 u102 102) u126 126),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2182 106),Z6791,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3232 u64 64),Z7301,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4763 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),Z6010,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6915,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3534,Z7448,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z723 15),(R Z4897 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1643 96),Z6322,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u117 Z2738 117),Z7053,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3797,Z7620,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4225 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5366 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1947,Z6721,Z1947,Z1947⟩,⟨(R u121 Z2976 121),Z7190,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z304,Z4600,Z304,Z304⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5724,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2234,Z6827,Z2234,Z2234⟩,⟨Z3321,(R Z7352 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4787 u78 78) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6082,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2601,Z6941,Z2601,Z2601⟩,⟨Z3587,Z7471,Z3587,Z3587⟩⟩,⟨⟨(R u65 Z845 65),(R Z5108 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6394,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7070,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3876,(R Z7686 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4291,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1108,Z5416,Z1108,Z1108⟩,⟨Z2014,Z6742,Z2014,Z2014⟩,⟨(R u121 Z3037 121),Z7235,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4667 u112 112) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z5815,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2271 106),(R (R Z6855 u64 64) u95 95),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3378,Z7386,Z3378,Z3378⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4824 u78 78) u126 126),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1470,Z6150,Z1470,Z1470⟩,⟨Z2646,Z6982,Z2646,Z2646⟩,⟨Z3647,Z7506,Z3647,Z3647⟩⟩,⟨⟨Z913,(R (R Z5176 u112 112) u126 126),Z913,Z913⟩,⟨Z1789,Z6474,Z1789,Z1789⟩,⟨(R u117 Z2846 117),(R Z7098 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨(R Z3985 u78 78),(R Z7738 u95 95),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4045 u78 78),(R (R Z7790 u64 64) u95 95),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5230,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z6578 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2907 120),Z7134,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z175,Z4417,Z175,Z175⟩,⟨Z1138,(R (R Z5570 u112 112) u126 126),Z1138,Z1138⟩,⟨(R u120 Z2062 120),Z6777,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3101,Z7280,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z424 65),Z4727,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5962,Z1328,Z1328⟩,⟨(R u15 Z2421 15),Z6896,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3471,Z7429,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z711 15),(R Z4875 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1519,Z6262,Z1519,Z1519⟩,⟨(R u120 Z2704 120),Z7024,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3760,Z7567,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4170,(R Z7841 u64 64),(R u65 Z32 65)⟩,⟨Z1023,Z5311,Z1023,Z1023⟩,⟨Z1871,(R Z6670 u64 64),Z1871,Z1871⟩,⟨(R u121 Z2938 121),(R Z7166 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z248,Z4520,Z248,Z248⟩,⟨(R Z1180 u95 95),(R (R Z5696 u102 102) u126 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2196,Z6798,Z2196,Z2196⟩,⟨Z3237,(R Z7306 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z529 91),(R Z4768 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6030,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6922,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3547,(R Z7453 u95 95),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z729 15),Z5057,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1647 96),Z6342,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u117 Z2744 117),Z7057,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3823,Z7641,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4233,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,Z5387,Z1082,Z1082⟩,⟨Z1982,Z6726,Z1982,Z1982⟩,⟨Z2999,Z7195,Z2999,Z2999⟩⟩,⟨⟨(R Z328 u79 79),Z4610,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5737 u112 112),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2238 u105 105),Z6836,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3335,Z7357,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z580 68),(R Z4793 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6102,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2606,Z6952,Z2606,Z2606⟩,⟨Z3595,Z7477,Z3595,Z3595⟩⟩,⟨⟨Z877,Z5114,Z877,Z877⟩,⟨Z1712,(R Z6414 u95 95),Z1712,Z1712⟩,⟨(R u53 Z2817 53),Z7074,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3880,Z7694,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4301,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1115,(R (R Z5525 u102 102) u112 112),Z1115,Z1115⟩,⟨Z2021,(R Z6747 u64 64),Z2021,Z2021⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7245,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4673,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5842 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2293 u112 112),Z6871,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3413,(R Z7396 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z655,(R (R Z4843 u78 78) u102 102),Z655,Z655⟩,⟨Z1479,Z6170,Z1479,Z1479⟩,⟨Z2659,(R Z6992 u95 95),Z2659,Z2659⟩,⟨Z3672,Z7516,Z3672,Z3672⟩⟩,⟨⟨Z917,(R Z5181 u126 126),Z917,Z917⟩,⟨Z1799,(R Z6498 u95 95),Z1799,Z1799⟩,⟨(R u120 Z2891 120),(R Z7109 u95 95),(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨(R (R Z4004 u78 78) u102 102),(R Z7747 u64 64),(R (R Z4004 u78 78) u102 102),(R (R Z4004 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4122,Z7803,(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z5249 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6606,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2911 120),(R Z7139 u95 95),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4472 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,Z5578,Z1155,Z1155⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6781,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7291 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z440,(R Z4751 u78 78),Z440,Z440⟩,⟨Z1336,Z5978,Z1336,Z1336⟩,⟨Z2444,Z6901,Z2444,Z2444⟩,⟨Z3493,Z7434,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1531,Z6286,Z1531,Z1531⟩,⟨Z2716,Z7034,Z2716,Z2716⟩,⟨Z3775,(R Z7577 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4190,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5333 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6702,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2947 57),Z7178,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z254,Z4533,Z254,Z254⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5705 u102 102) u126 126),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2212,(R Z6805 u64 64),Z2212,Z2212⟩,⟨(R (R Z3260 u95 95) u125 125),Z7333,(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4775 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6046,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2560,(R Z6931 u64 64),Z2560,Z2560⟩,⟨Z3566,(R Z7458 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z767 15),Z5074,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1651 96),Z6358,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u117 Z2751 117),Z7061,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3859,(R Z7657 u95 95),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4251,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1093,(R (R Z5401 u112 112) u126 126),Z1093,Z1093⟩,⟨Z1998,Z6733,Z1998,Z1998⟩,⟨(R u57 Z3010 57),Z7200,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4650 u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),(R Z5752 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6843,Z2248,Z2248⟩,⟨Z3352,(R Z7364 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z587 68),(R Z4798 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),Z6118,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2611,Z6968,Z2611,Z2611⟩,⟨Z3620,(R Z7482 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z888,Z5147,Z888,Z888⟩,⟨Z1735,Z6430,Z1735,Z1735⟩,⟨(R u53 Z2822 53),Z7079,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3884,(R (R Z7704 u64 64) u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4306 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R (R Z5530 u102 102) u126 126),Z1121,Z1121⟩,⟨Z2025,(R Z6755 u95 95),Z2025,Z2025⟩,⟨(R Z3073 u64 64),Z7251,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4686 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R (R Z5850 u112 112) u126 126),Z1300,Z1300⟩,⟨(R u109 Z2336 109),(R Z6877 u64 64),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3420,Z7401,Z3420,Z3420⟩⟩,⟨⟨Z663,(R Z4850 u78 78),Z663,Z663⟩,⟨(R (R Z1497 u95 95) u125 125),Z6186,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2666,(R Z7002 u95 95),Z2666,Z2666⟩,⟨Z3690,Z7526,Z3690,Z3690⟩⟩,⟨⟨(R u91 Z948 91),(R Z5190 u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1808,Z6514,Z1808,Z1808⟩,⟨(R u120 Z2895 120),Z7116,(R u120 Z2895 120),(R u120 Z2895 120)⟩,⟨(R Z4027 u78 78),(R Z7758 u64 64),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4143 u102 102),(R Z7822 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z5261 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z6626 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2920 57),Z7152,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4490 u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,(R Z5586 u126 126),Z1162,Z1162⟩,⟨(R u106 Z2178 106),Z6786,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3180 u64 64),Z7296,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4757 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1340,(R Z5994 u95 95),Z1340,Z1340⟩,⟨Z2463,(R Z6908 u95 95),Z2463,Z2463⟩,⟨Z3501,Z7441,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4892 u78 78) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1568,Z6302,Z1568,Z1568⟩,⟨(R u53 Z2729 53),Z7042,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3784,(R Z7602 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4199,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z5339,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6717,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2953 57),Z7185,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4552,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u96 Z1210 96),Z5719,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2222,(R Z6820 u95 95),Z2222,Z2222⟩,⟨(R u96 Z3297 96),Z7343,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4781 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6066 u95 95),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2585,Z6936,Z2585,Z2585⟩,⟨Z3582,Z7463,Z3582,Z3582⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5085,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6374,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u53 Z2760 53),Z7066,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3868,Z7673,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4278,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1101,Z5409,Z1101,Z1101⟩,⟨Z2007,Z6737,Z2007,Z2007⟩,⟨(R u121 Z3027 121),Z7212,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4655 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),Z5804,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2266 u42 42),(R Z6848 u95 95),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3359,Z7380,Z3359,Z3359⟩⟩,⟨⟨Z599,(R (R Z4819 u78 78) u112 112),Z599,Z599⟩,⟨(R u96 Z1439 96),(R Z6134 u95 95),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2635,Z6975,Z2635,Z2635⟩,⟨Z3637,Z7499,Z3637,Z3637⟩⟩,⟨⟨Z901,(R Z5163 u126 126),Z901,Z901⟩,⟨(R Z1761 u102 102),Z6454,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7085,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨(R Z3977 u78 78),Z7720,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4374 u102 102),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z5540 u126 126),Z1125,Z1125⟩,⟨Z2029,Z6767,Z2029,Z2029⟩,⟨Z3089,(R Z7256 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u68 Z378 68),Z4692,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1311,(R Z5860 u126 126),Z1311,Z1311⟩,⟨Z2407,Z6886,Z2407,Z2407⟩,⟨Z3430,Z7408,Z3430,Z3430⟩⟩,⟨⟨(R Z675 u46 46),(R Z4856 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1505,Z6210,Z1505,Z1505⟩,⟨Z2675,(R (R Z7008 u64 64) u95 95),Z2675,Z2675⟩,⟨Z3725,(R Z7537 u95 95),Z3725,Z3725⟩⟩,⟨⟨(R u91 Z961 91),Z5205,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1816,Z6538,Z1816,Z1816⟩,⟨(R u120 Z2899 120),Z7122,(R u120 Z2899 120),(R u120 Z2899 120)⟩,⟨(R Z4032 u78 78),(R Z7768 u64 64),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29753 ok29753)
