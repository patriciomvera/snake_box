import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s25204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95668115906606) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1144034162723766362) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040730767) (lf 1022408384407977998) (lf 16040730767) (lf 16040730767)) (node (lf 141303419117745) (lf 936849882931986452) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1384601) (lf 1035923580733145134) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 1144009971319881774) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076798002144061571222) (lf 1022407286104293408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347548) (lf 1153011675298037792) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1543675923) (lf 9060712506) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672815) (lf 131948912001078) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585318752055656528) (lf 140752723574840) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3211553) (lf 1153043561538371622) (lf 3211553) (lf 3211553))) (node (node (lf 1810593) (lf 139647037456508) (lf 1810593) (lf 1810593)) (node (lf 5973286981) (lf 9371927886321861476428) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 6125057699778824273932) (lf 811083) (lf 811083)) (lf 3359067))) (node (node (node (lf 1138823) (lf 131951999451141) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 117653515960364) (lf 3288670245) (lf 3288670245)) (node (lf 14027432137) (lf 124805710135316) (lf 14027432137) (lf 14027432137)) (node (lf 2056439) (lf 7674539171474529533974) (lf 2056439) (lf 2056439))) (node (node (lf 11476787339) (lf 119855827861556) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 9371972905825460846638) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909905995) (lf 1044959918857977888) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099734106302) (lf 7674728328156437577760) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 84023517546404981246148614) (lf 1144026464598868044) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17248542905) (lf 1035947767908483126) (lf 17248542905) (lf 17248542905)) (node (lf 107598678076773038304280612) (lf 1044959921273897028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506477) (lf 8191210153817619808312) (lf 3506477) (lf 3506477))) (node (node (lf 122608365592731) (lf 963865988372807726) (lf 122608365592731) (lf 122608365592731)) (node (lf 6107537483) (lf 9371981935014948159574) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 936826793187508238) (lf 2056363) (lf 2056363)) (lf 3539301))) (node (node (node (lf 1351813) (lf 112155286667269) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 125351036928044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134419) (lf 17181925396) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7674674279463350894614) (lf 8523800663) (lf 8523800663))) (node (node (lf 1215997189231337478) (lf 119855827861558) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12013813906) (lf 8321974324) (lf 12013813906) (lf 12013813906)) (node (lf 8389369947) (lf 140754334023716) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 7305658340891777351716) (lf 3227913) (lf 3227913))) (node (node (lf 3825475609) (lf 1026940570868416602) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 1035940071326974010) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 140752723771472) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211577) (lf 8191345265104976052286) (lf 3211577) (lf 3211577))) (node (node (lf 10805829785) (lf 112160789856310) (lf 10805829785) (lf 10805829785)) (node (lf 44535388872717) (lf 1144039658134405220) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1153012773601722382) (lf 15906676941) (lf 15906676941)) (lf 3375473))) (node (node (node (lf 598033) (lf 139646432804871) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 126452159529004) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 1022405086678351898) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248886969) (lf 6125039693076896153626) (lf 17248886969) (lf 17248886969))) (node (node (lf 5435957261) (lf 117656670355514) (lf 5435957261) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 119855089664052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612319) (lf 1022424879364341808) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195157) (lf 1153043561404153892) (lf 3195157) (lf 3195157))) (node (node (lf 10671579283) (lf 125353252061284) (lf 10671579283) (lf 10671579283)) (node (lf 12027664485213765386246) (lf 1144039658134208570) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257865) (lf 5903597691702104670220) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 1153042465382170712) (lf 3342661) (lf 3342661))) (node (node (lf 29140078370853) (lf 963882481047224396) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301325) (lf 1022421578413490188) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089199) (lf 891797393312530452) (lf 2089199) (lf 2089199)) (lf 3391869)))) (node (node (node (node (lf 286727) (lf 10603642887) (lf 286727) (lf 286727)) (node (lf 127005338443943) (lf 1144039660281905252) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040648847) (lf 1022425976594284558) (lf 16040648847) (lf 16040648847)) (node (lf 9445818464107209818288) (lf 140750239547412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1138699) (lf 1080959577141149742) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1035923578652409902) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 1130504672277626912) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 1153012774809681952) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403111059) (lf 963882479369502796) (lf 10403111059) (lf 10403111059)) (node (lf 1432213954964668462) (lf 981896874993221686) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1859683) (lf 1022435875420307518) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 8191210149419573297200) (lf 3195173) (lf 3195173))) (node (node (lf 88521357615247) (lf 10603675692) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047159881) (lf 1080976069077368908) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 8117360102938608271372) (lf 1958125) (lf 1958125)) (lf 3490139))) (node (node (node (lf 1335435) (lf 10604290172) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 8321925164) (lf 7046832169) (lf 7046832169)) (node (lf 16174948497) (lf 138001460477972) (lf 16174948497) (lf 16174948497)) (node (lf 2056419) (lf 6789122477532624715798) (lf 2056419) (lf 2056419))) (node (node (lf 7453250302387237781643) (lf 131950455947316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 9372026949020989390894) (lf 11879702673) (lf 11879702673)) (node (lf 104576584816600607743361050) (lf 1022408385884373028) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067249) (lf 7969930276531855818784) (lf 17249067249) (lf 17249067249))) (node (node (lf 711652314142883974) (lf 1035945570965700694) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 2105529) (lf 1035953265466703926) (lf 2105529) (lf 2105529)) (node (lf 130307766132901) (lf 1022435875957178438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244337) (lf 1153030368606601272) (lf 3244337) (lf 3244337))) (node (node (lf 122608365592719) (lf 1080959578684653614) (lf 122608365592719) (lf 122608365592719)) (node (lf 13758980291) (lf 8855464095949909688410) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 7305586271203111387150) (lf 7584194661) (lf 7584194661)) (lf 3457383))) (node (node (node (lf 188423) (lf 119855693643820) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 963882476215304236) (lf 3959808043) (lf 3959808043)) (node (lf 14564352197) (lf 1022413882503069718) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 8191237156723686408214) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911371) (lf 131948911968263) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716797751741530148) (lf 1026932871938015284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810651) (lf 1022424878693253158) (lf 1810651) (lf 1810651)) (node (lf 3178765) (lf 8560081973902582349860) (lf 3178765) (lf 3178765))) (node (node (lf 14563877015) (lf 119855089664005) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 981902372551442490) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1130525566756962392) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 1153043563551637572) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 126454441230390) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947140) (lf 1144046255204171888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 1153022669206519822) (lf 8523751535) (lf 8523751535)) (lf 3482023))) (node (node (node (lf 1106053) (lf 95666571755566) (lf 1106053) (lf 1106053)) (node (lf 34637904994319) (lf 139646433460268) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 1022421579353014298) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753999036600) (lf 8191102050933888303130) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 9731956877) (lf 125351036928005) (lf 9731956877) (lf 9731956877)) (node (lf 1515689) (lf 125352647884852) (lf 1515689) (lf 1515689)) (node (lf 17114587295) (lf 1022439173015715888) (lf 17114587295) (lf 17114587295)) (node (lf 3326229) (lf 8560118003799113007142) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 1144039658738401380) (lf 14698111115) (lf 14698111115)) (node (lf 14430052551) (lf 131949717749818) (lf 14430052551) (lf 14430052551)) (node (lf 15638241449) (lf 693631310173995020) (lf 15638241449) (lf 15638241449)) (node (lf 3293511) (lf 1153043565162250332) (lf 3293511) (lf 3293511))) (node (node (lf 125905424130211) (lf 112160790249548) (lf 125905424130211) (lf 125905424130211)) (node (lf 8707854109071898132676) (lf 1130517865075179532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722499121) (lf 828750296124751892) (lf 62129722499121) (lf 62129722499121)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 10604306490) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 131951999549552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071971074081079438) (lf 1022439170734014478) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 958563) (lf 140750776483860) (lf 958563) (lf 958563))) (node (node (lf 5033287691) (lf 1144009971319816199) (lf 5033287691) (lf 5033287691)) (node (lf 8781442908838841073806) (lf 7896125293534955274286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777879) (lf 1022425977802244128) (lf 1777879) (lf 1777879)) (node (lf 14093884496544902529118) (lf 8191147090228696973344) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161240211) (lf 1026932871938015239) (lf 14161240211) (lf 14161240211)) (node (lf 140200551768223) (lf 1144026463994478646) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 140752723623998) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 1153030368069730352) (lf 3162407) (lf 3162407))) (node (node (lf 105014166282383) (lf 125354929586220) (lf 105014166282383) (lf 105014166282383)) (node (lf 15638012103) (lf 8855419057754612645974) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 8191237151226128269324) (lf 1941675) (lf 1941675)) (lf 3408225))) (node (node (node (lf 1597603) (lf 139648581034110) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 117653515976748) (lf 12416524455) (lf 12416524455)) (node (lf 6107619411) (lf 124808529051668) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 6125057705276382412822) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121270128132100) (lf 139646903238708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 131948911968308) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 1022421580024102948) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 1153035864554209312) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 1080981567373705302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416589985) (lf 126452159529014) (lf 12416589985) (lf 12416589985)) (node (lf 1044961022799544484) (lf 140752723689542) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473717) (lf 8191327247407931654200) (lf 3473717) (lf 3473717))) (node (node (lf 8191210140627843104910) (lf 10603675700) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1794251) (lf 1035947769384976474) (lf 1794251) (lf 1794251)) (node (lf 8389501029) (lf 6051252710184853962766) (lf 8389501029) (lf 8389501029)) (lf 3309929))) (node (node (node (lf 1237127) (lf 126450682658823) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 981902372551442476) (lf 11745452171) (lf 11745452171)) (node (lf 14765719762) (lf 1022431474689376278) (lf 14765719762) (lf 14765719762)) (node (lf 17114783975) (lf 1153035863883120662) (lf 17114783975) (lf 17114783975))) (node (node (lf 6420178585566483398790) (lf 8321941511) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638441930775) (lf 981902372551442484) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087639) (lf 1022439172344627238) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 8191210142822503530532) (lf 3293453) (lf 3293453))) (node (node (lf 972878685320454294) (lf 1144034161046044762) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11953940559313576148996) (lf 1144031961552699450) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 1130525567025397852) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 1153042464174211142) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 112160789856314) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114897932) (lf 1022399588180606988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 8117459183229922230286) (lf 8523735087) (lf 8523735087)) (lf 3473779))) (node (node (node (lf 1646727) (lf 918829990421299246) (lf 1646727) (lf 1646727)) (node (lf 91276186993368266130636814) (lf 95661404373038) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804653084887) (lf 1130517866014703642) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056315) (lf 1153022670011826202) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 126452763508794) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 1144040757645852724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376103969) (lf 1022421581366280248) (lf 6376103969) (lf 6376103969)) (node (lf 3277079) (lf 8191246172719034187814) (lf 3277079) (lf 3277079))) (node (node (lf 10805797005) (lf 1144040758250029158) (lf 10805797005) (lf 10805797005)) (node (lf 15503909063) (lf 8412679180088710447180) (lf 15503909063) (lf 15503909063)) (node (lf 909421) (lf 140746883760140) (lf 909421) (lf 909421)) (lf 3490125)) (node (node (lf 125355399856260) (lf 1035945572643422294) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 999887084514967572) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 119857371365383) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 95661404307500) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 124804636262420) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 140752387293204) (lf 974899) (lf 974899))) (node (node (lf 10403029131) (lf 3892740101) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9371909855430677545006) (lf 1450033) (lf 1450033)) (node (lf 1777817) (lf 1130522264463933472) (lf 1777817) (lf 1777817)) (node (lf 115457101795695841518534718) (lf 8191183119025716002848) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1243022086067363844) (lf 112158508154885) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1564833) (lf 1080981565829988406) (lf 1564833) (lf 1564833)) (node (lf 1876069) (lf 1022435875822960708) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 8191345257408394657840) (lf 3326247) (lf 3326247))) (node (node (lf 105014032031895) (lf 95668115243054) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564335817) (lf 1026938371106963542) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 720654007852498958) (lf 1958059) (lf 1958059)) (lf 3375461))) (node (node (node (lf 172037) (lf 3490021383) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 131948911968300) (lf 15637749925) (lf 15637749925)) (node (lf 1728707) (lf 124809468690452) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 8191102048734865047574) (lf 8389566517) (lf 8389566517))) (node (node (lf 918813498284261508) (lf 3892756487) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 119852807700532) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 1022435873675477028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 8191345248612301635616) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 1144031962022789206) (lf 5972893719) (lf 5972893719)) (node (lf 1153025970560958624) (lf 139646433460278) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 108203214782563847118798918) (lf 1130524466708447312) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 8191246185913173721150) (lf 3424567) (lf 3424567))) (node (node (lf 158331889188880) (lf 131951999451188) (lf 158331889188880) (lf 158331889188880)) (node (lf 1679437) (lf 1144034160576266330) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 1153009475066789902) (lf 8389500973) (lf 8389500973)) (lf 3457387))) (node (node (node (lf 204807) (lf 8321859589) (lf 204807) (lf 204807)) (node (lf 11068532859376786292772) (lf 1144034160575987756) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1761367) (lf 1130525562327777302) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 1153042460952985622) (lf 16577798361) (lf 16577798361))) (node (node (lf 3288473615) (lf 139647037456438) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 1144031961552699444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967070935) (lf 140752723427366) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 8191246171619522560036) (lf 3260687) (lf 3260687))) (node (node (lf 1270046982567772170) (lf 1035953267681312868) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15369609413) (lf 1144034160575987770) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960214593576) (lf 1044959923018727518) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3547567) (lf 8191345275000580702288) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 126454441230394) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301381) (lf 1022407284762116108) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 720658405899026452) (lf 16175194287) (lf 16175194287)) (lf 3449251))) (node (node (node (lf 1646725) (lf 981880385204600878) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 1026916379263418414) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976533143) (lf 1130525562596212762) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 8191291202118238208026) (lf 1007675) (lf 1007675))) (node (node (lf 14027071633) (lf 131948912001031) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 117653516009526) (lf 1564735) (lf 1564735)) (node (lf 6241853521) (lf 1022435875017654328) (lf 6241853521) (lf 6241853521)) (node (lf 3195163) (lf 8191327237512327004198) (lf 3195163) (lf 3195163))) (node (node (lf 14832328845) (lf 1144046255673950320) (lf 14832328845) (lf 14832328845)) (node (lf 5436416071) (lf 9371909871923351961676) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411)) (lf 3490135)) (node (node (lf 30239724199971) (lf 1026940572411920474) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966988999) (lf 124804099375118) (lf 14966988999) (lf 14966988999)) (node (lf 132507057660081) (lf 936838887815544852) (lf 132507057660081) (lf 132507057660081)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 95668115193863) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 1035953269224816740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624729743) (lf 1022413881966198798) (lf 13624729743) (lf 13624729743)) (node (lf 9445818464107210014928) (lf 972878680487821332) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1646745) (lf 1035923580867362862) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 963865983540740142) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076770979996205891734) (lf 1022408385615937568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756268) (lf 6494001599448057430048) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1812111379) (lf 139646903238714) (lf 1812111379) (lf 1812111379)) (node (lf 1432179320012849198) (lf 8321974326) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1585318752055656480) (lf 140754334187576) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3244321) (lf 7674674293757002055728) (lf 3244321) (lf 3244321))) (node (node (lf 1810573) (lf 95668115193900) (lf 1810573) (lf 1810573)) (node (lf 7047028805) (lf 1026932873548824652) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 8191093036038052151308) (lf 811051) (lf 811051)) (lf 3391835))) (node (node (node (lf 1204359) (lf 131951999623280) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 119852807651372) (lf 3825541157) (lf 3825541157)) (node (lf 16174948557) (lf 124806381305876) (lf 16174948557) (lf 16174948557)) (node (lf 2023651) (lf 6051252714582900473878) (lf 2023651) (lf 2023651))) (node (node (lf 13624270987) (lf 125353251864628) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 8855473078959908634670) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961290) (lf 1130531060557086752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099733975230) (lf 8560172043696106668064) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777044238889312262) (lf 981902375437156438) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819243169) (lf 1080983764853276726) (lf 12819243169) (lf 12819243169)) (node (lf 107598382910851810972958756) (lf 140752723673156) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522861) (lf 1153025970560024632) (lf 3522861) (lf 3522861))) (node (node (lf 105014031999119) (lf 981880386882322478) (lf 105014031999119) (lf 105014031999119)) (node (lf 6107521091) (lf 9372026971011221946454) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 140747017977870) (lf 1663147) (lf 1663147)) (lf 3359079))) (node (node (node (lf 1613957) (lf 112159112134700) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 131948912001068) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1022401787874983958) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 1153022669743390742) (lf 8523800631) (lf 8523800631))) (node (node (lf 96217938927759) (lf 125353251864630) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579237) (lf 139646432919604) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605901) (lf 1022413883576811558) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 1153012775078117412) (lf 3260681) (lf 3260681))) (node (node (lf 5972959257) (lf 1035947769988956250) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 1080976068271767610) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 140754334384208) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227961) (lf 1153042463637340222) (lf 3227961) (lf 3227961))) (node (node (lf 10805829777) (lf 117658348077110) (lf 10805829777) (lf 10805829777)) (node (lf 51132727140365) (lf 1080990362728530022) (lf 51132727140365) (lf 51132727140365)) (node (lf 131957302001868) (lf 6789194530728616263694) (lf 131957302001868) (lf 131957302001868)) (lf 3408241))) (node (node (node (lf 598041) (lf 95666437521454) (lf 598041) (lf 598041)) (node (lf 26941189349391) (lf 1144040757645852716) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232641470487) (lf 1022407285701640218) (lf 52232641470487) (lf 52232641470487)) (node (lf 17248755897) (lf 6789122479731647971354) (lf 17248755897) (lf 17248755897))) (node (node (lf 3288604689) (lf 117656804573242) (lf 3288604689) (lf 3288604689)) (node (lf 11511025036863824265240) (lf 1144034160575987764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587351) (lf 1022425978875985968) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 6789194543922755797030) (lf 3227925) (lf 3227925))) (node (node (lf 10671579275) (lf 125353386279012) (lf 10671579275) (lf 10671579275)) (node (lf 12027736542807803314182) (lf 1080990361923141690) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257833) (lf 6493893502061884063756) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 1153043564893814872) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 981896879556739148) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 1022424876948422668) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 936833390257324052) (lf 17114718383) (lf 17114718383)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 10604306486) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 1080990365010231398) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040845455) (lf 1022431474152505358) (lf 16040845455) (lf 16040845455)) (node (lf 9445818464106941382832) (lf 990899676335603732) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1006739467) (lf 95666438111278) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 1080959575597203502) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973401673) (lf 1022421579755667488) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 6789194540624220913696) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 981896877879017548) (lf 12013723795) (lf 12013723795)) (node (lf 12819226783) (lf 1026932871938015286) (lf 12819226783) (lf 12819226783)) (node (lf 827491) (lf 1130525565012131902) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 1153025970023153712) (lf 3227941) (lf 3227941))) (node (node (lf 105014166282395) (lf 112160789856300) (lf 105014166282395) (lf 105014166282395)) (node (lf 13490512069) (lf 9372026965513663807564) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 1153018271025725452) (lf 1941731) (lf 1941731)) (lf 3539291))) (node (node (node (lf 1597579) (lf 10604216327) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 139646432870444) (lf 7046897705) (lf 7046897705)) (node (lf 132505178579089) (lf 124807723646996) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 7674566193072293806102) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 8321925125) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1144009971320455214) (lf 16174686383) (lf 16174686383)) (node (lf 104576584825607806998102042) (lf 747687706351681572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105599) (lf 8117504229121800667168) (lf 2105599) (lf 2105599))) (node (node (lf 7895918115861830975622) (lf 1035945571099918422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450145) (lf 125352647884854) (lf 1450145) (lf 1450145)) (node (lf 1062977070778040516) (lf 1022438074980466758) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309873) (lf 7969930289725995352120) (lf 3309873) (lf 3309873))) (node (node (lf 7010483411371519295630) (lf 95668115832878) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14698520779) (lf 1026940570130219098) (lf 14698520779) (lf 14698520779)) (node (lf 8389533805) (lf 8117243010447808053262) (lf 8389533805) (lf 8389533805)) (lf 3539303))) (node (node (node (lf 319495) (lf 125353251864620) (lf 319495) (lf 319495)) (node (lf 3154468875) (lf 1080976068271767596) (lf 3154468875) (lf 3154468875)) (node (lf 14832787653) (lf 1130507970141470742) (lf 14832787653) (lf 14832787653)) (node (lf 2089207) (lf 8191246163922941165590) (lf 2089207) (lf 2089207))) (node (node (lf 10671480971) (lf 131950455947318) (lf 10671480971) (lf 10671480971)) (node (lf 11363716797751741530132) (lf 1080976068271767604) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832853197) (lf 1022425978204897318) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 1153018272636338212) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 119855693922394) (lf 12416458905) (lf 12416458905)) (node (lf 55530505183301) (lf 1035945568885194810) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 1044959922616074328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 1153035867104346182) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 131951999451190) (lf 2617548835) (lf 2617548835)) (node (lf 100344237589254090412032012) (lf 127558583541864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 8191210130727875624974) (lf 7584210991) (lf 7584210991)) (lf 3359091))) (node (node (node (lf 1187975) (lf 95666437570606) (lf 1187975) (lf 1187975)) (node (lf 25841409253391) (lf 95661404356654) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 1022424877887946778) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753998905528) (lf 1153012774407028762) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 10805715087) (lf 125353251864634) (lf 10805715087) (lf 10805715087)) (node (lf 1515673) (lf 1144039658134208564) (lf 1515673) (lf 1515673)) (node (lf 1144036915530088606) (lf 1044959919931719728) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162391) (lf 1153022670817132582) (lf 3162391) (lf 3162391))) (node (node (lf 120407194820755) (lf 126452763689062) (lf 120407194820755) (lf 120407194820755)) (node (lf 15503794375) (lf 1144046255204073530) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 738667307118788620) (lf 16175145161) (lf 16175145161)) (node (lf 3342663) (lf 1153049062720471132) (lf 3342663) (lf 3342663))) (node (node (lf 92370051022980) (lf 1144026466142371916) (lf 92370051022980) (lf 92370051022980)) (node (lf 8117504253868195217548) (lf 1022435872064864268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 882793492458504212) (lf 62129454063665) (lf 62129454063665)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 112160790339660) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 1144046257351671920) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071978771065159822) (lf 1044959917650018318) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 958547) (lf 990906273405468692) (lf 958547) (lf 958547))) (node (node (lf 2885902347) (lf 1144009971924451374) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715651726) (lf 918829989817319470) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384969) (lf 1022431475360464928) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 1153018272367902752) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 945853788618670227) (lf 1035940073407561804) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139650795946142) (lf 981902372551442486) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892579) (lf 140754334236734) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 8191291214212866113584) (lf 3227943) (lf 3227943))) (node (node (lf 122606352326799) (lf 131951999451180) (lf 122606352326799) (lf 122606352326799)) (node (lf 14027399365) (lf 981902374833176662) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 8191327223218675843084) (lf 1958115) (lf 1958115)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 95666437472300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 119852807667756) (lf 15637749927) (lf 15637749927)) (node (lf 6107586579) (lf 138002668584980) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 6789140491931134230550) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270329483268) (lf 139646432870407) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961229026295952) (lf 8321941556) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9224371956933029675210) (lf 1022424878559035428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 8117540257918819696672) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 117656670666838) (lf 1677910037) (lf 1677910037)) (node (lf 17248493745) (lf 1144040757645852726) (lf 17248493745) (lf 17248493745)) (node (lf 1062975421309026468) (lf 140754334302278) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522869) (lf 8191345261806441168952) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843072142) (lf 112160789856308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663115) (lf 9371981937213971415130) (lf 1663115) (lf 1663115)) (node (lf 7315693645) (lf 6493974567954688507918) (lf 7315693645) (lf 7315693645)) (lf 3359083))) (node (node (node (lf 1368199) (lf 131948911886341) (lf 1368199) (lf 1368199)) (node (lf 95668988559498) (lf 117656066375724) (lf 95668988559498) (lf 95668988559498)) (node (lf 14497235140) (lf 1022435872735952918) (lf 14497235140) (lf 14497235140)) (node (lf 17114783959) (lf 8191327228716233981974) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 139646432886789) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 1026938369496236084) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604059) (lf 1130525563401519142) (lf 8523604059) (lf 8523604059)) (node (lf 3162383) (lf 1153025969217847332) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1144034160575987719) (lf 1269787) (lf 1269787)) (node (lf 13758931139) (lf 1035947767908483130) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227529) (lf 1044959922884509788) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162431) (lf 8117540284307098763344) (lf 3162431) (lf 3162431))) (node (node (lf 12013838499) (lf 117658348077114) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 1022401787203895308) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 8191246159524894654478) (lf 16175194343) (lf 16175194343)) (lf 3506547))) (node (node (node (lf 1187973) (lf 918829990555516974) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 918829986595913774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881943) (lf 1022435873004388378) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 8191210137324945391642) (lf 1024123) (lf 1024123))) (node (node (lf 11879456909) (lf 126450682773511) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 1144046255204073524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6376071249) (lf 1022424879901212728) (lf 6376071249) (lf 6376071249)) (node (lf 3293463) (lf 1153030367398641702) (lf 3293463) (lf 3293463))) (node (node (lf 1319067) (lf 131949717749765) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 8486466156383682871372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 7305586270103599759372) (lf 893027) (lf 893027)) (lf 3244369)) (node (node (lf 125355601207428) (lf 1080981568917209174) (lf 125355601207428) (lf 125355601207428)) (node (lf 8707854109071898083468) (lf 1044959917515800588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074417) (lf 140748226035732) (lf 132507192074417) (lf 132507192074417)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 119857371734106) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 95665833492524) (lf 3288670247) (lf 3288670247)) (node (lf 7583965261) (lf 124805307432980) (lf 7583965261) (lf 7583965261)) (node (lf 811091) (lf 5903651740395191353366) (lf 811091) (lf 811091))) (node (node (lf 11476770955) (lf 8925954100) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365777) (lf 8855419035764380090414) (lf 26941189365777) (lf 26941189365777)) (node (lf 1794139) (lf 1130524463487221792) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 1153022670414479392) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1237015) (lf 112159112527948) (lf 1237015) (lf 1237015)) (node (lf 2105535) (lf 117656066375734) (lf 2105535) (lf 2105535)) (node (lf 57731139018789) (lf 1022438074846249028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 1153042462697816112) (lf 3375405) (lf 3375405))) (node (node (lf 122606218076311) (lf 95668115259438) (lf 122606218076311) (lf 122606218076311)) (node (lf 15638077641) (lf 9371972927815693402198) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 792711602964168718) (lf 1859787) (lf 1859787)) (lf 3391845))) (node (node (node (lf 303109) (lf 8925921324) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 8321941548) (lf 12416589993) (lf 12416589993)) (node (lf 1728659) (lf 138003608223764) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 1153012774138593302) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 112159112134710) (lf 1171471) (lf 1171471)) (node (lf 3557187619) (lf 125351036928052) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956382669815962) (lf 1022439172210409508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 1153042461624074272) (lf 3383707) (lf 3383707))) (node (node (lf 2214797333) (lf 1144031961552699399) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 963882476215304250) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1022439175163199568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 1153030369009254462) (lf 3473719) (lf 3473719))) (node (node (lf 10805829785) (lf 10604216372) (lf 10805829785) (lf 10805829785)) (node (lf 51132458688581) (lf 1035953266943115364) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 6493992582353198022670) (lf 7315497005) (lf 7315497005)) (lf 3506539))) (node (node (node (lf 598023) (lf 8926494764) (lf 598023) (lf 598023)) (node (lf 11068532859376786292748) (lf 125352647884844) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775721031) (lf 1044959918186889238) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577798329) (lf 8560289131788860375062) (lf 16577798329) (lf 16577798329))) (node (node (lf 5435957263) (lf 112155286781957) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730988573316399126) (lf 1026940568519524404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245099679) (lf 140754334040102) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293455) (lf 8191327236412815376420) (lf 3293455) (lf 3293455))) (node (node (lf 1270064574753816586) (lf 1080989263820882020) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8412634141899923931268) (lf 1035953265466703930) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 140752723886174) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178821) (lf 1153042464845299792) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 131951999451194) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 1022408384273760268) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 828744798566531092) (lf 17114718439) (lf 17114718439)) (lf 3187075))) (node (node (node (lf 1253521) (lf 981880385338818606) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 1035923578652377134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116066455) (lf 1044959918455324698) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 6125057710773940551712) (lf 2089211) (lf 2089211))) (node (node (lf 14027202705) (lf 131950455947322) (lf 14027202705) (lf 14027202705)) (node (lf 34638576148527) (lf 119852807700534) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241853473) (lf 1022438074040942648) (lf 6241853473) (lf 6241853473)) (node (lf 3244315) (lf 1153040263003439142) (lf 3244315) (lf 3244315))) (node (node (lf 1810587) (lf 1144046255204073479) (lf 1810587) (lf 1810587)) (node (lf 5973286983) (lf 8412697194487219961932) (lf 5973286983) (lf 5973286983)) (node (lf 1007727) (lf 7674566187574735667212) (lf 1007727) (lf 1007727)) (lf 3211609)) (node (node (lf 56628540203047) (lf 1035947771666677850) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027382927) (lf 1022399588314824718) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314385) (lf 140748628738068) (lf 141303419314385) (lf 141303419314385)) (lf 95666437472263))))) (node (node (node (node (node (lf 90119) (lf 95668115922990) (lf 90119) (lf 90119)) (node (lf 96218610196643) (lf 1080989265498603620) (lf 96218610196643) (lf 96218610196643)) (node (lf 14966939791) (lf 1022418280012775438) (lf 14966939791) (lf 14966939791)) (node (lf 9445818464107210014896) (lf 140749836845076) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1646761) (lf 1080959577006932014) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 981880382318657582) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798002144061472918) (lf 1022413883174158368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756252) (lf 7674593220167616217120) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1812127763) (lf 139646432919559) (lf 1812127763) (lf 1812127763)) (node (lf 1432213954964701238) (lf 139646432919606) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1585318752055590944) (lf 1022424880303865918) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3277089) (lf 8560118009296671146032) (lf 3277089) (lf 3277089))) (node (node (lf 120957017735308) (lf 10603626540) (lf 120957017735308) (lf 120957017735308)) (node (lf 5973352521) (lf 9371972922318135263308) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 1153011673955860492) (lf 614443) (lf 614443)) (lf 3440987))) (node (node (node (lf 1335431) (lf 131951999451143) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 125351036878892) (lf 7046766629) (lf 7046766629)) (node (lf 14027432081) (lf 124806918242324) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 126452763508788) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 9371981913024715604014) (lf 11879702697) (lf 11879702697)) (node (lf 104576584825608357357961242) (lf 140752723378208) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099197104318) (lf 8191246169420499304480) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118208171548823) (lf 981902375571374166) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515697) (lf 119855089664054) (lf 1515697) (lf 1515697)) (node (lf 107598678076771388835266596) (lf 140754334285892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 8191237175415384080440) (lf 3408175) (lf 3408175))) (node (node (lf 122606218043535) (lf 1026916383156109358) (lf 122606218043535) (lf 122606218043535)) (node (lf 6107521035) (lf 1144031961553010774) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023323630321834) (lf 5682272792713718054926) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408231))) (node (node (node (lf 1105927) (lf 112155286667271) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 8321974316) (lf 3154485291) (lf 3154485291)) (node (lf 14698569875) (lf 1022405086409916438) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 8191210135125922136086) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671497359) (lf 126452763508790) (lf 10671497359) (lf 10671497359)) (node (lf 29140480991253) (lf 963882476215304244) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369933) (lf 1022418281623388198) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 6789194542823244169252) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 1035947770123173978) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 112158508154938) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1130524467245318232) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 8560289153779092930622) (lf 3277113) (lf 3277113))) (node (node (lf 1319065) (lf 119857371365430) (lf 1319065) (lf 1319065)) (node (lf 51132458639373) (lf 9372026979807314968678) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999)) (lf 3441009))) (node (node (node (lf 598057) (lf 95666437537838) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 131949717749804) (lf 34637904994343) (lf 34637904994343)) (node (lf 47834326425623) (lf 1022408385213284378) (lf 47834326425623) (lf 47834326425623)) (node (lf 15638143161) (lf 1153009475872096282) (lf 15638143161) (lf 15638143161))) (node (node (lf 5436088337) (lf 119855693643834) (lf 5436088337) (lf 5436088337)) (node (lf 1405154423445192728) (lf 1035953265466703924) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967038111) (lf 1022431476434206768) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 14698143899) (lf 1144039658604183652) (lf 14698143899) (lf 14698143899)) (node (lf 98531217821732469624815622) (lf 126452159529018) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 7674485122781442850828) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 1153049062452035672) (lf 3211591) (lf 3211591))) (node (node (lf 88253503491431971867082756) (lf 1026932875830526028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793800333) (lf 1022425976460066828) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 140747823333396) (lf 1958063) (lf 1958063)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 10604290106) (lf 155659) (lf 155659)) (node (lf 783718705347707014) (lf 126454441410662) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071978771065159878) (lf 1022435872199081998) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9445818463007429755056) (lf 999906875724562452) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812045835) (lf 95666572329006) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 95665833590830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973401625) (lf 1022424878290599968) (lf 5973401625) (lf 5973401625)) (node (lf 69826975096895) (lf 7231916398394055458848) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161207443) (lf 981896878013235276) (lf 14161207443) (lf 14161207443)) (node (lf 17114325167) (lf 1035940071326974006) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 1044959920871243838) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 8191237171017337569328) (lf 3260709) (lf 3260709))) (node (node (lf 122606352326811) (lf 117658348077100) (lf 122606352326811) (lf 122606352326811)) (node (lf 14027399367) (lf 1144026463994871884) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 8191210129628363997196) (lf 2056429) (lf 2056429)) (lf 3318163))) (node (node (node (lf 1335443) (lf 10604306556) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 3892756524) (lf 11342766245) (lf 11342766245)) (node (lf 1080978823225868432) (lf 138001863180308) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056371) (lf 8191075027137100775446) (lf 2056371) (lf 2056371))) (node (node (lf 9887652990688889487364) (lf 8926494772) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849681) (lf 112155286749236) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610379350171) (lf 1022413883442593828) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067249) (lf 8191291205416773091360) (lf 17249067249) (lf 17249067249))) (node (node (lf 963853893275631750) (lf 1080981567239487574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2105521) (lf 1144039658134208566) (lf 2105521) (lf 2105521)) (node (lf 1062977070778040484) (lf 1022439174492110918) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375413) (lf 8191291218610912624696) (lf 3375413) (lf 3375413))) (node (node (lf 8191075032088930599054) (lf 1144009973467955246) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13758980235) (lf 9371972930014716657754) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 8191029986742780477454) (lf 7584194637) (lf 7584194637)) (lf 3211625))) (node (node (node (lf 581639) (lf 125351036813319) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 112158508154924) (lf 3959775243) (lf 3959775243)) (node (lf 14832836805) (lf 1022424877619511318) (lf 14832836805) (lf 14832836805)) (node (lf 2023655) (lf 1153030366324899862) (lf 2023655) (lf 2023655))) (node (node (lf 11745222795) (lf 8321941509) (lf 11745222795) (lf 11745222795)) (node (lf 11363716796102272647188) (lf 112158508154932) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810637) (lf 1022431475763118118) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 8560118002699601379364) (lf 3244301) (lf 3244301))) (node (node (lf 14563942553) (lf 119855089664007) (lf 14563942553) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 1080981565829988410) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 140752723837016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 1153040265150922822) (lf 3440955) (lf 3440955))) (node (node (lf 87650737709102135901454371) (lf 10604216374) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 100344827939109294114947084) (lf 1022395190134030348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 1153025967741452302) (lf 8523735143) (lf 8523735143)) (lf 3391859))) (node (node (node (lf 1253511) (lf 95661404307463) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 1026916379263402030) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038389123694614) (lf 1022425977399590938) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135255501242552) (lf 7674638252865355120666) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 11879456911) (lf 125353386082362) (lf 11879456911) (lf 11879456911)) (node (lf 34638576115739) (lf 1080990361923141684) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376104025) (lf 140752723509296) (lf 6376104025) (lf 6376104025)) (node (lf 3211543) (lf 8191210143922015158310) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820747) (lf 126452897906790) (lf 120407194820747) (lf 120407194820747)) (node (lf 14430036163) (lf 139646433460282) (lf 14430036163) (lf 14430036163)) (node (lf 16175145129) (lf 882782497342128140) (lf 16175145129) (lf 16175145129)) (lf 3375437)) (node (node (lf 1026913085091496068) (lf 981902377114878038) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 1022438071088152588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 891800691847462932) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 117658348462166) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 139648580960380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978771065127054) (lf 140752723230734) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 958515) (lf 999913472794427412) (lf 958515) (lf 958515))) (node (node (lf 5033385995) (lf 8925921332) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715618958) (lf 9371864819434403758126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384921) (lf 1130517866417356832) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902398014) (lf 7674674284960909033504) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1243006692703223812) (lf 1035940073541779532) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1564857) (lf 1026938369496236086) (lf 1564857) (lf 1564857)) (node (lf 1859779) (lf 1022425980218163268) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 1153035865627951152) (lf 3260711) (lf 3260711))) (node (node (lf 122608365609119) (lf 10604216364) (lf 122608365609119) (lf 122608365609119)) (node (lf 14564270277) (lf 9371927891819419615318) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 1153043559793541132) (lf 2056431) (lf 2056431)) (lf 3490145))) (node (node (node (lf 1089541) (lf 3490021381) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 125351036895276) (lf 11879653541) (lf 11879653541)) (node (lf 1761491) (lf 124809065988116) (lf 1761491) (lf 1761491)) (node (lf 1126035161941164210) (lf 7674584207470803320854) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 13758472331) (lf 139647037456436) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 139646432886836) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1022425978070679588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 8191327234213792120864) (lf 3326211) (lf 3326211))) (node (node (lf 2214797335) (lf 117656804884566) (lf 2214797335) (lf 2214797335)) (node (lf 17248493729) (lf 131949717749814) (lf 17248493729) (lf 17248493729)) (node (lf 1892455) (lf 1022435876628267088) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1153042463234687032) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140077751713934) (lf 119857371365428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14698504387) (lf 1080983765658763354) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 6789122473134578204686) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 1630343) (lf 131950321729580) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1144031961552699436) (lf 26941055082509) (lf 26941055082509)) (node (lf 14765670596) (lf 1022438071759241238) (lf 14765670596) (lf 14765670596)) (node (lf 16577781975) (lf 1153040261929697302) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 139646903238710) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 1080981565829988404) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604055) (lf 1044959919260631078) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 8191237164420267802660) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 1144034161180262490) (lf 50031738707987) (lf 50031738707987)) (node (lf 13758963909) (lf 1080983764853276730) (lf 13758963909) (lf 13758963909)) (node (lf 13282128667113555558440) (lf 140752723869788) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309887) (lf 8191327260602071187536) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 119857371365434) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 1022405085738827788) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 1153035863346249742) (lf 17114734831) (lf 17114734831)) (lf 3539315))) (node (node (node (lf 1253509) (lf 963865986695086126) (lf 1253509) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 963865983540707374) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311441649815) (lf 1022438072027676698) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 1153025968546758682) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 126452897726522) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 139646433460276) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376071201) (lf 1022425979412856888) (lf 6376071201) (lf 6376071201)) (node (lf 3326231) (lf 8191291208715307974694) (lf 3326231) (lf 3326231))) (node (node (lf 14832378011) (lf 131950321827952) (lf 14832378011) (lf 14832378011)) (node (lf 1646665) (lf 8855401037858544992332) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 8191029985643268849676) (lf 893003) (lf 893003)) (lf 3408215)) (node (node (lf 1368103) (lf 117658348388438) (lf 1368103) (lf 1368103)) (node (lf 14966989003) (lf 140752723214348) (lf 14966989003) (lf 14966989003)) (node (lf 132507057856721) (lf 747687700647411732) (lf 132507057856721) (lf 132507057856721)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 125354929872996) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 1144009971319816236) (lf 3825541159) (lf 3825541159)) (node (lf 7583965257) (lf 137999446966292) (lf 7583965257) (lf 7583965257)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987))) (node (node (lf 13624254603) (lf 112159112134708) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 981880384600621102) (lf 62125695688749) (lf 62125695688749)) (node (lf 52233044189211) (lf 1022439171941974048) (lf 52233044189211) (lf 52233044189211)) (node (lf 140203773386943) (lf 8191210140623480274976) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256632912558071889926) (lf 112159246745676) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819308721) (lf 1144031961552699446) (lf 12819308721) (lf 12819308721)) (node (lf 64328208785445) (lf 1022439174357893188) (lf 64328208785445) (lf 64328208785445)) (node (lf 3440941) (lf 1153043562209460272) (lf 3440941) (lf 3440941))) (node (node (lf 105014032031887) (lf 95668115292206) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638143177) (lf 8855473100950141190230) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 882783596853755918) (lf 1859755) (lf 1859755)) (lf 3424613))) (node (node (node (lf 565253) (lf 3892674565) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 139646432886828) (lf 15637815465) (lf 15637815465)) (node (lf 14698602707) (lf 127558583386132) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 8191147084731138834454) (lf 2023543) (lf 2023543))) (node (node (lf 1215980696489771014) (lf 117656670355510) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3557187603) (lf 126450682773556) (lf 3557187603) (lf 3557187603)) (node (lf 1810525) (lf 1044959919126413348) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1153043561135718432) (lf 3178761) (lf 3178761))) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 5033746499) (lf 981896874993221690) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563297027211302) (lf 1130525566220091472) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 1153035866567475262) (lf 3522871) (lf 3522871))) (node (node (lf 10805829777) (lf 139648580960308) (lf 10805829777) (lf 10805829777)) (node (lf 42336231399437) (lf 9371981942711529554020) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 8191093037137563779086) (lf 16175177957) (lf 16175177957)) (lf 3539307))) (node (node (node (lf 204817) (lf 9060712492) (lf 204817) (lf 204817)) (node (lf 11068532857727317475340) (lf 1144039658134208556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775720983) (lf 140752723296278) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577667257) (lf 1153043560464629782) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214731789) (lf 112159112134714) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 1035947767908483124) (lf 1515577) (lf 1515577)) (node (lf 17114587355) (lf 1022418282294476848) (lf 17114587355) (lf 17114587355)) (node (lf 3326223) (lf 8191345250811324891172) (lf 3326223) (lf 3326223))) (node (node (lf 1270064576834265106) (lf 1080989262411497479) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1630279) (lf 1080989262411497530) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 140754334498910) (lf 15638257893) (lf 15638257893)) (node (lf 3195205) (lf 1153043564356943952) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 10604216378) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1022413881831981068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 891795194289242132) (lf 1958119) (lf 1958119)) (lf 3219847))) (node (node (node (lf 1384593) (lf 1026916381478387758) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 1080959575597170734) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571270) (lf 140752723329050) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 6493992592248802672672) (lf 2056411) (lf 2056411))) (node (node (lf 7674638256168252850316) (lf 8321974277) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 69823216705591) (lf 125351036928054) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241787937) (lf 1130525564609478712) (lf 6241787937) (lf 6241787937)) (node (lf 3277083) (lf 8191345251910836518950) (lf 3277083) (lf 3277083))) (node (node (lf 1319053) (lf 1144046255808168048) (lf 1319053) (lf 1319053)) (node (lf 7047028807) (lf 8855419052257054507084) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 8191075021639542636556) (lf 909387) (lf 909387)) (lf 3277145)) (node (node (lf 88858040197222780681601030) (lf 1080983767940464730) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845521) (lf 1022405085873045518) (lf 16040845521) (lf 16040845521)) (node (lf 141303419314353) (lf 936845484885409812) (lf 141303419314353) (lf 141303419314353)) (lf 8925921287))))) (node (node (node (node (node (lf 155655) (lf 10604290100) (lf 155655) (lf 155655)) (node (lf 127004935774371) (lf 125354929782884) (lf 127004935774371) (lf 127004935774371)) (node (lf 14966907023) (lf 1022424877082640398) (lf 14966907023) (lf 14966907023)) (node (lf 8892402629997261095088) (lf 999903577189629972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7379454317793767374980) (lf 1080959575597105159) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1026916379263451182) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 1022418281220735008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065690716) (lf 8191102054232423186464) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5570224147) (lf 139647037456442) (lf 5570224147) (lf 5570224147)) (node (lf 1432213954964701230) (lf 963882476215304246) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1585318751787155488) (lf 1022431477373730878) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3522851) (lf 1153022671488221232) (lf 3522851) (lf 3522851))) (node (node (lf 88521357615255) (lf 10603642924) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047094345) (lf 1035940072803582028) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 7674638245168773726220) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755))) (node (node (node (lf 1204363) (lf 131951999639664) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 131948911951916) (lf 3825606697) (lf 3825606697)) (node (lf 16174948553) (lf 124807320944660) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 6493974572352735019030) (lf 2023603) (lf 2023603))) (node (node (lf 13624369291) (lf 131950321729588) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849705) (lf 1080959576402952238) (lf 132503030849705) (lf 132503030849705)) (node (lf 104576584825608357357895706) (lf 140754333990944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9408965512754617893054) (lf 1153030366995988512) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532435) (lf 1026938371710943318) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515681) (lf 1144034160575987766) (lf 1515681) (lf 1515681)) (node (lf 130307766132933) (lf 1022431477910601798) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457327) (lf 8191246182614638837816) (lf 3457327) (lf 3457327))) (node (node (lf 122608365592727) (lf 1035923582410866734) (lf 122608365592727) (lf 122608365592727)) (node (lf 1679563) (lf 8486529214475047567450) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 6124994650483552600078) (lf 1941613) (lf 1941613)) (lf 3424615))) (node (node (node (lf 122887) (lf 117656670355500) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 139646432919596) (lf 3959791659) (lf 3959791659)) (node (lf 14832836819) (lf 1022407285433204758) (lf 14832836819) (lf 14832836819)) (node (lf 7986798647) (lf 1153025968278323222) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745239183) (lf 131950321729590) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 981896874993221684) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853197) (lf 1022421580158320678) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 8117360116132747804708) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 1080983766396960858) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 1144026463994478650) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1022439175700070488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 1153043563148984382) (lf 3309881) (lf 3309881))) (node (node (lf 1319057) (lf 125354929586230) (lf 1319057) (lf 1319057)) (node (lf 59928551661581) (lf 1144040757646032998) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 1153018271159943182) (lf 7584211047) (lf 7584211047)) (lf 3457393))) (node (node (node (lf 79791760605869320014184452) (lf 95661135872007) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 1144046255204073516) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 1022413882771505178) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753999036632) (lf 1153011674895384602) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 5436219409) (lf 119855827861562) (lf 5436219409) (lf 5436219409)) (node (lf 1405154423310975000) (lf 1080989262411497524) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202699579551) (lf 1022438073504071728) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293461) (lf 1153018272770555942) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 1144039658134208519) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504451858438) (lf 1144040757645852730) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241481) (lf 1152999579327774732) (lf 15638241481) (lf 15638241481)) (node (lf 3260743) (lf 8560289170271767347292) (lf 3260743) (lf 3260743))) (node (node (lf 88255274414891845003001860) (lf 1080976071359070284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629901) (lf 1022431474018287628) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 792721498568917012) (lf 1974385) (lf 1974385)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 10603675655) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 1144040759793533030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 999913480043151502) (lf 1022438071222370318) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 974965) (lf 999907975236206612) (lf 974965) (lf 974965))) (node (node (lf 1812062219) (lf 1144009971790233646) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 1144009971319914542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1549287205854838808) (lf 1130511269347491872) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 69826438225983) (lf 7674638256163890004000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 1026932874152804428) (lf 12013756563) (lf 12013756563)) (node (lf 17114325151) (lf 112158508154934) (lf 17114325151) (lf 17114325151)) (node (lf 811043) (lf 140750239850558) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 1153029268558086192) (lf 3309861) (lf 3309861))) (node (node (lf 88521357582479) (lf 119857371365420) (lf 88521357582479) (lf 88521357582479)) (node (lf 14564270279) (lf 8412697199984778100822) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 1153025967607234572) (lf 1941707) (lf 1941707)) (lf 3375457))) (node (node (node (lf 1597587) (lf 139648581017726) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 112155286749228) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 124807857881108) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1153009475603660822) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 9060712500) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 125351036895284) (lf 16174686377) (lf 16174686377)) (node (lf 122610245066907) (lf 1022418281489170468) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105585) (lf 8560226086891635212320) (lf 2105585) (lf 2105585))) (node (node (lf 963857191877664902) (lf 1080981565829988359) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 2105505) (lf 1080990361923141686) (lf 2105505) (lf 2105505)) (node (lf 8707908163813707907236) (lf 1044959921408114758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 1153035866164822072) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104918) (lf 10603642932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 8855473103149164445786) (lf 1663171) (lf 1663171)) (node (lf 7584194605) (lf 1153003977508569102) (lf 7584194605) (lf 7584194605)) (lf 3228009))) (node (node (node (lf 1171591) (lf 126452763508780) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 1144026463994478636) (lf 11745452195) (lf 11745452195)) (node (lf 120960776290500) (lf 1022425977131155478) (lf 120960776290500) (lf 120960776290500)) (node (lf 2023639) (lf 8191291199919214952470) (lf 2023639) (lf 2023639))) (node (node (lf 11745353871) (lf 8926494774) (lf 11745353871) (lf 11745353871)) (node (lf 34638441930791) (lf 1144026463994478644) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 1022438072832983078) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1153022670682914852) (lf 3260685) (lf 3260685))) (node (node (lf 14564139161) (lf 119855828140122) (lf 14564139161) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 117656066375738) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 140754334449752) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 8191345269503022563398) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 139648580960310) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 124803965157388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 1153029266276384782) (lf 7449927727) (lf 7449927727)) (lf 3424627))) (node (node (node (lf 1384583) (lf 95666571788334) (lf 1384583) (lf 1384583)) (node (lf 61026049777679) (lf 1144009971319865390) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 1022431474957811738) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753059381432) (lf 1153018271965249562) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14026940559) (lf 126450682773509) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751532957909034) (lf 126452159529012) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6376104017) (lf 140754334122032) (lf 6376104017) (lf 6376104017)) (node (lf 3227927) (lf 1153025969352065062) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 1144040758115811430) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127008023044291) (lf 8043744298613848326220) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 936825693675880460) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457357)) (node (node (lf 1026913085091496068) (lf 1026938373388664918) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898132620) (lf 1022439170599796748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 936836688792256532) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117658348478550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 95661135872044) (lf 1384489) (lf 1384489)) (node (lf 1071978770662473870) (lf 140754333843470) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974931) (lf 999917870841004052) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 3624304647) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 8043744282121173909550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777865) (lf 1022435873407041568) (lf 1777865) (lf 1777865)) (node (lf 14093884496544365527102) (lf 7969822190140798730272) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10182836929063844724740) (lf 1080976068271767559) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564849) (lf 1035945568885194806) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 1153040263674527792) (lf 3309863) (lf 3309863))) (node (node (lf 87421577519247) (lf 139648580960300) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012101) (lf 8486529212276024311894) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 693632409685622798) (lf 1958091) (lf 1958091)) (lf 3514795))) (node (node (node (lf 106501) (lf 8925904940) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 126450682740780) (lf 12416524453) (lf 12416524453)) (node (lf 1794259) (lf 124809334456340) (lf 1794259) (lf 1794259)) (node (lf 8389566565) (lf 8191093041535610290198) (lf 8389566565) (lf 8389566565))) (node (node (lf 13758505101) (lf 8925954102) (lf 13758505101) (lf 13758505101)) (node (lf 3691421747) (lf 112155286782004) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 1022431475628900388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 1153040262600785952) (lf 3416479) (lf 3416479))) (node (node (lf 3825410071) (lf 1144031961552699397) (lf 3825410071) (lf 3825410071)) (node (lf 17248428193) (lf 1144046255204073526) (lf 17248428193) (lf 17248428193)) (node (lf 57731273252903) (lf 1022438075651555408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 1153043562746331192) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 125354929586228) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 9372026973210245202010) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 7674566188674247294990) (lf 8389501005) (lf 8389501005)) (lf 3441003))) (node (node (node (lf 139271) (lf 131948911886343) (lf 139271) (lf 139271)) (node (lf 11068262641749675245580) (lf 119855089664044) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14765719748) (lf 1022439171270885398) (lf 14765719748) (lf 14765719748)) (node (lf 17249001689) (lf 8191345243114743496726) (lf 17249001689) (lf 17249001689))) (node (node (lf 2214731791) (lf 139646432886791) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 117656066375732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451415) (lf 140748629237798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 1153029267752779812) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707979) (lf 1035953267547095140) (lf 50031738707979) (lf 50031738707979)) (node (lf 15369576645) (lf 119855089664058) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960348811304) (lf 140754334482524) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3350935) (lf 1153040265822011472) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 125354929586234) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849485) (lf 1130491476795719692) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974511) (lf 1153043559927758862) (lf 1974511) (lf 1974511)) (lf 3252619))) (node (node (node (lf 1384581) (lf 963865986829303854) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 981880382318624814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 1022439171539320858) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 8117504225823265783834) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 131950321729594) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124557991190806554) (lf 112155286782006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376005665) (lf 1022431476971077688) (lf 6376005665) (lf 6376005665)) (node (lf 3162395) (lf 1153035864956862502) (lf 3162395) (lf 3162395))) (node (node (lf 1269901) (lf 131950456045680) (lf 1269901) (lf 1269901)) (node (lf 4899528773) (lf 963882478765523020) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 6493947545257412608012) (lf 892971) (lf 892971)) (lf 3424599)) (node (node (lf 30239724216359) (lf 1144031963700510806) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027415695) (lf 140754333827084) (lf 14027415695) (lf 14027415695)) (node (lf 132507057856689) (lf 828752495148040212) (lf 132507057856689) (lf 132507057856689)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 126454441500774) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 3624304684) (lf 7046766631) (lf 7046766631)) (node (lf 12396716465226405969936) (lf 124805575901204) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111830139851395718072385586) (lf 7305604289999667413014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403045515) (lf 112159246352436) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688745) (lf 9371927869829187059758) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278171) (lf 1130525562998865952) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445881521099734106334) (lf 1153025968949411872) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777027746147745798) (lf 1144026464464650316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308705) (lf 1026940568519524406) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280644) (lf 1130525565414785092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 1153049059767681072) (lf 3457325) (lf 3457325))) (node (node (lf 122606218076303) (lf 918829992099020846) (lf 122606218076303) (lf 122606218076303)) (node (lf 1663051) (lf 1035945570361720918) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 891790796242714638) (lf 2056395) (lf 2056395)) (lf 3457381))) (node (node (node (lf 1155205) (lf 8925954092) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 119852807700524) (lf 15637881001) (lf 15637881001)) (node (lf 14430134467) (lf 17181728788) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 1153018271696814102) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961448974183116652550) (lf 119855693643830) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 131948912001076) (lf 3959873587) (lf 3959873587)) (node (lf 6241869901) (lf 140752723410980) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 7010510435711887654948) (lf 3211529) (lf 3211529))) (node (node (lf 5972893717) (lf 1026940570734198874) (lf 5972893717) (lf 5972893717)) (node (lf 5570650179) (lf 1026932871938015290) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 1044959922079203408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178809) (lf 1153040264614051902) (lf 3178809) (lf 3178809))) (node (node (lf 1319071) (lf 10603675702) (lf 1319071) (lf 1319071)) (node (lf 51132458688525) (lf 9372026978707803340900) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177933) (lf 1153011674090078222) (lf 16175177933) (lf 16175177933)) (lf 3285391))) (node (node (node (lf 335889) (lf 139646903238700) (lf 335889) (lf 335889)) (node (lf 11068532859376786243596) (lf 1080990361923141676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106488855) (lf 140754333909014) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248887001) (lf 6051252716781923729434) (lf 17248887001) (lf 17248887001))) (node (node (lf 3288473613) (lf 112159246352442) (lf 3288473613) (lf 3288473613)) (node (lf 31339772813353) (lf 1080983764853276724) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967070879) (lf 1022421580829409328) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 1153042461892509732) (lf 3178773) (lf 3178773))) (node (node (lf 1270064576834265098) (lf 125352647884805) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 56630687899719) (lf 125352647884858) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145191) (lf 140753059471464) (lf 16175145191) (lf 16175145191)) (node (lf 3227973) (lf 8191345279398627213400) (lf 3227973) (lf 3227973))) (node (node (lf 29140078338083) (lf 139648580960314) (lf 29140078338083) (lf 29140078338083)) (node (lf 130306960662733) (lf 1022418279878557708) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 140747554865172) (lf 16040911023) (lf 16040911023)) (lf 3375485))) (node (node (node (lf 1646737) (lf 1026916381612605486) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 95665833558062) (lf 97318524510351) (lf 97318524510351)) (node (lf 8191327264458147414166) (lf 140754333941786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 8191093047033168429088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 8926494778) (lf 1204243) (lf 1204243)) (node (lf 69823216705583) (lf 126450682773558) (lf 69823216705583) (lf 69823216705583)) (node (lf 5973352481) (lf 1044959920468590648) (lf 5973352481) (lf 5973352481)) (node (lf 3178785) (lf 1153042462026727462) (lf 3178785) (lf 3178785))) (node (node (lf 14832377997) (lf 139646903238780) (lf 14832377997) (lf 14832377997)) (node (lf 5436416069) (lf 981896877275037772) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1153009474932572172) (lf 909355) (lf 909355)) (lf 3342681)) (node (node (lf 88859811084653856798556166) (lf 119857371643994) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966988943) (lf 1022407284896333838) (lf 14966988943) (lf 14966988943)) (node (lf 132506789224625) (lf 140749299908628) (lf 132506789224625) (lf 132506789224625)) (lf 10604306476))))))
set_option maxRecDepth 524288 in
private def p25204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199a215c0f9010d0f1e310887f0cd60f1c215814d194d10ae1e3862110fe19a42b5856d206e2eec6538fab085606046ab4fab8b3e1654304903f01ee3eaa1e3c62110fe19a43359037177616546819039207a0f1c304903f0c4219a42b5856d0b3e16541588fab810e3eac0278410878f05042af856b0ada17fc677822701c610ac6ab84890cfa12442268d25078e13543cac4d3171d0f1e01e8d57083219c46ae850107fe0fe43ca8423182e34cc3cb804706ee1fa43fb81830e8a1a1c80b8bf720520f1c5a0442b8cfa13044a0842b098a2dea81ec62110fe40ee24c866aa073188443f866b093219ec81b862110fe19a42b6856b207225a44b28595205e3e8621486089283250449f80868e6f3e0c39b487fa07a157c2b5823f206e16842ca8315064a0bac689860919de10a47d0887f19b60a3c132887c90ff19ec17590391f2a40ec47682ff10fd1b0e36181150f7e1b923b9c6c10fae1dca81fcd430b3e010c01f83ed1a4a2fdc1e0890ea07b16541928604a07716842ca8faf010e013c14b470b8fae1c2a81cc96512d2021a81bc6210b2a15943029035864a19a2818c0ef010d2eee81a85950ce219ec5e0867d17562d7c8188621206e19ac334856d0ad6157c5dd9039062e182281cc63f0b9a258c4b0842308522e0c04384d3097e0e8424a869917321fc47f1901aa06f0c5481ac67b17822d7c8188d12a067053c043503185fa2caa817c2b1055e021a816c7510eb21e2a815c67b0ca2176c35050298cf20bf47cc47778fb21dda813c14f0476409607d8086a0471d643a8473b8e7640863e487a89f8719e417e8fc2a03f0dc42a246938fda1d2433a86930c320bba80ecf8b0fbd406e21884d1094540663f18790a02f18fc2e68690a02b166c31784b8a0270ec42d2501188461042807c3a707d140361d58437098e12e237bc7db0ded402e3828fb79f6e019a3a1c7030fae1d0a3a3c78d0e8d11ae218846aa013172434850078f72161a802c5d50d3d400e329869e8d6f1adc3f04fd18cee0e842db8fd08d771aec3ef8682a003033c2094fdf86b20fa2340c6770f061a047ef4fff8c661142340c7810d221aec30787df0d013ff63f787809fbf19dc25384a50afa3f7a34bc6750d2d3fee2eb86028d4b17543524f998c861a523c1c6730fda1fc435d86b70fbe1e0c7cc46b98d721e527fcc10902613fde2e486430d213fae2dc8feb0d21121621c843b006511fe242862508fd3fd62e886750c860c0434943af87660ebc0194ff38cea1a047f8cfc71fdf19d431f85cd0d2514f6286853c9fdb144c2ee83710caa15327f5cfc70d0d3fa6119822d0a593f2e2cd8233045a3f2a7f3c5130a2e083a7bbcf770d211ece35d87b30b0d3f963b887970e411e2635c87889fc71f8c3c143a9875a0ea40194f719ee21e0a7f0c5510a753f167e287f29fbf185c3484fdd8a2a145c0194fdb8fce1dbe3e4876e9fb317bc7ebc7e10fc61f0a7eacf6f0f813f4e1d086751fa31fc435b87830fda1aec3ef84c30d02184c2514fcf8b923f3633a86929f97163c2964fc9817610427e3cfbd0fd93f163ec87a69eeb3dd42c34fc3857e0bba348c6750d213f0620c85ec9f7f1e047dec7ef0fbd3eee3e487269f731c9c3e487f48e8b0b9403387451f6f1efc36141ed808208b40f64fb58dc23ece3ee870082bf10f425a415d82be00340ae4eaf81ba06e20acc005000e0562751c53f07223eb20f6c1cf03d93a867508ea306fe3aba750c38707063a827d8c21b044239ea7d6c0531f593ebe0298231010d3eb6108803106e53eae02a8391010d3ea673f869b1d013e9e6f9869b1be11c263ee87089f3f014c7cf4fa3845a3e8a7d2c00f000207942da81e69f47014c0e782109f43014c1188f9f842200740434f9d80a608bc10947638fb61d8a7cdc67b0c963e5a7ccc4a5094e184c2ba86889f2f178c18686a09f2b0ba417580868b070e6c04345738ae61a243ef86bb0e921f2c17785830c3d15ce2b985770c3e0bbc3e787d90e993e4e2f284169f1f05ac0b680329f171fbc3a44f7d8cea0afc32182f71f0a1a4a7bccf8b0a013dc635b87f09edb3db425d4bc586da00ca5e1c0cf05252ebe285863b0b6a3df2551c67d09922eba265c67d09962eba52fca5f15462f0a5d7c16509be0ec425b4b9d8a2214aa576c6ef0fae1b5a551caa30d761f7c5e286750e962bb2551ca0b178a1d243c087ed17863e3c55184d309aa2ebc5ce867d165f05947bc4aa3978a282c5e18aa30c862cba551cf8f0cea1a5434882f90ba22a8c0678f71175e19f40b283b10362060425b4f718cea1a442be84c1094610c45b18f7117393e3e33a84cf09be2ebc26084e5173a19042188f8e9f23033c0d84f8f8d2215f42514f8d872a199a7c5cf6f0f1d3e2633e843d09b20ec42594f878cfa10f426c83b109753e0628883590a651d2e31c85b90d050bce33a82f285e319d47c086bb0fbe0bc43a586b70fe20bce34a86970c1e15c434142f185e218541794f858fe23e0e3f1874a9f0319d43a487ed05e2186434a4f7f85720bba7bec1e30a490bce17985770d053dee33a87810f061aec35b87df0fe21a042b886909ef30ec421e84ba9eef161c3f88f758fc61ed27b9c2bf05e93dc630e84e50ba22a8c067857f0af63dc417b8153037e0c2c0d84f7185fa2cba7b7c7ef0fd93db622184450065) (q (ReplayFast.packedGroup 6 0x127c21784bd097222fa4b7c6370a1616e433988d5116225bc15b864703c614847de879d0fde1f643a487cb0fca3dcc30f868902a6127c21784bd097225427d5c0cf1019229631b85b90ce2157c2ec8f9b0ce60be418588a510191ff62dc86730c6e1ff4452c2470fda22c44528ec38b9a1a4a3f6c24703c60ae43f68fbc8ffb0104761889a8fc30a6c338855f1f36083c41b884f107e217c31c883b05fa3fc402183c720a6212a393c50d0b9e191c3fe429b81ee083c02183c7053640dc39388631146226c45885b10c6e1ea6124871a8e4f03dc14d9037041e010c1e386390f5216e4393887d11d62594122871b85fe1c6a393c20f01ee0a6c3d4903703c61c9c3f0886b111e0bf482d47e18fc23eaa393c0f7041e0a6c3d4886501ee40dc7d58727116d3eae0208ec383c63b4a3d4d0370f5220cc82f87e185f60c0448147a98f5220ca3e7d0190fc11ea681b905f107e1c9e17f88d48537083c3398043078e01a400e807705f20a6c10687b70f52218c451889b114a142c12482bf0e4e0bba3d4c06900ee0074107829b041a1edc17c867300860f1c83087cf10fa23ac4ab82451efe1434393c1fb0c8e173c3a787c90e4e1ea42eb82731f5614ea3e7c20f053641842dc82b70c7201a403b801d041a1edc17c86730086142c761886b1102091c17786470e921d343f787d90fbe1f3c82e4ec3841e0a6c83081e3003a16e431c806900ee083417c8673048a3b0c7bf87490fde175c7de4ec383c61edc0208ec311e11ff60fd853a8537418c14d88948e371744349c6730d250a6e2dc82f90ce6010c1e380350c7222dc46187fd10ca092415c8f7f0a16078c3a487ef0f321c6c39685210a4a096416482cd04520e0c14d9065827a1d12831c83720c30be482fc6390ce6010c1e38833107e212c7bf85b10d754176344861f097a10bc22a505b80823b4a82cc50b0f321cb429082c90a9e0b7433450578c6e414e2d886838ce61a0a3dbc5130f6d40de325887e9f7b142c3cc871b0a4209647d5c54f0532181238fc7c90e3d1a1633986849eff09247bf47b78abe19343db4cab8862135c25246938d063ef434947cd89ae1a4235dc6bb0e911e8e16086348e4b19e412482fb05dd083e392854f00860f1c4b0850b041e216c2da8f9b12fe22b431d81e30a421e643f78749119e23fc3cfc2471f851cc616485b38f3e1f24398420f8e4a157c034801d00ee222c1078fab115a1c942af896b0b9e153c02183c712c2142c020863b119e191c0fd82b7195614ec3d187a50fde1f8c3cc87cd0a42187c2d9842f1236133422a4ec383f63b0a7f5c79d0fb21c727d5c8ad00860f1c4b081e310b534ce2cc86089a073eec3a74cdb843233525ddd05300cd2cbe0339053016521fe2ea86a08fdb1fbc3a482ee8f73175c30247b78ba6151a392c0f70e4a25fc32585d50cd2181418e86a08e4b175c30184190e4a189431e864d0c9e25ac49985cd09aa1a443f687ef0f1e1e06021845308aa122425e85008e4b03dc02185d70c0610642118667092224cc392848912361e043dac94b0f4f10dc26484548f0319d41d08431097e128c3c087ef0f1e1402392c4cf09a61354414894b165e24ca338c5d9055618121e3c5110aca14aa07bc0f717760f1c39284230bfe157c2a7850b0cfa19ec338862b0c421ed42d9887f129625fc47f896b10b60e84123863f0b9a161c3db87b90fb21f243d387870a720d741d084bf203624cc41484e51983124423e487f808619f433d86710c5618dc22a8453097a124443f885f1092213c42383a109a618fc7bd901a90ff00fc020887e982f1f243cf487f99de330412a8bf68f6b247c489891b1086242c31f85cd0ee713043da472581ee00fc0218bbb0abe153c1e3867d0cf619c4315859f0b2a18241f6872508aa12f43b9891f1226210c485863f0b9a1ed62698fea8ee700fc0218d431a4a0f045fb47258532142c4a5897f11fe25ac48d863f0b9a0aac2d983a110b6222c12382ff0b0e1edc3da87d90fc61e9c39286c104ee0d747e446d3808e1f6c36980bc8d83173429c462d8fae1b0403344958ee6019a07bc62110fe2eec2b68595182e18241e38fab01ee157c28c862d0c5216846a18ca701ca40dc33282b1010e12540a48c410072340c6998379055607cc66d8f9d03b541563ce87d90fc9340e620803901ca0dcc01883411a4a0dfc1558cdb98be01246818141041e336c169821d0e8940de6a1862101ee329c27f8d4e8dd7051c04342818502083a07bd03701ee19aa0a5c7db0dd503de0a580f6a0a31f8c3e6861e982f2eec43f84290c42414433585ff182e3e52361c6c300cd410e82186ee982f353c677862b0c4216842ca8051009e014c02a8c5f182e336c1488d330906099c22f88768dc31f743705053a0721afa828c4290cca17fc2b68499010e165402785a100a60a440288d0319de317c60b8cdb05a6099c434504f8202047a7d9c14902511b2e0dc8fb30d9541361808a8c94ff2c0c53f8b3895670ae415f8ab28e731f6439c504b8c7641263ec87cf0c3d411e37f90458fb61b4a821c7d70e05410631f85cd09061204267835d0d323f1429c503f85d640ba81ec2fb16713eae2cf85951f5540e63ee86caa06f053407bc0f7010d40d617e8a7f85fe29fa7d5c04f00aa10425ddc5950c0a188481a487f8c4216542b586030732) (ReplayFast.packedGroup 6 0x1aac351c64b0d45424e2f19092a17316e434450b78d562cba85ac64d0a9942ce2db8ff2949716e4525473b8c8e07ec393873b05ad42c62868647209142be31c8684a15b1b1c3ef50ab81ca402e80581b8a1530b744b750a78c9642962f086a0a147052409750a18462084a84fc5790d2142762f086a6a13701ec2165099865a0a3a84bc3b1096542560a28128a1270c343535091848e125615c82f4883f125420f508f8b6218dc344508d8ac619a22a5c64d0a95422e1b8840ca11315746554f7b9ef6128c2ba857d0d123f1c34850878f221e3c35b8f6f0d1215c434850859ede128c83ec57d0d21152e2ae85450a9616242ef8fe920fa0832841c437089d42067e38682a0ff074c0f5507d839e14b283dc4c7086e41e61ac84549fa73f4c3f4434f8eca1d741a750778466083283ac1d7041941ce7f184a2a0e30d343ab8066a0df13341f44355886e0d54263844e8d773adc753845f1c5d14ae2b3852a8927193c24984350d760e5c229461f8f12187a836c09f01a141ae8338666a0d3051c0945067847e15ba831c293052a093c1085061876210dc26484b2a0bf052c35a4fdf8b823f7a154c2a9054a021a82ec4bf07421eea82dc4c720b310dc259504f897e3dfa820c4c5203716dc3444cab8b8232aa803c5b709863e647f9cfbf0d113f4e35c85009f3310c42618f7f8742128a7bec65309c61f727b9c23503e53db611e856e9df704240944cab86b22e7223fc5b7098a3fca220c47f08fa11040944b2f8c961f723fec77708d1103e2cb840e8fdf3bec29b8f4c8fc70d041b947dd8bc21a7a231c64108c51f6e31d90588fb319d482047d7806e2cba2b9c6730ae5028602780a08ee719cc3b947d38cfa3db2295c5110a551f462d58fd28f970bf47be47358a1a1cd23e4c67d0ff91f1e33c8f7e8f7f012482746c18a1a1b02140c05305011ef633a8caa8f7719dc80d47af8cea3e6228fc50b0a3d14e6286853883cf00ec0f341e5807607921a7c03d069d0d3601e834c86a300f41a840b1806e02c2056c037015902be01b80ae816700dc05941218092048208fc049023d048e0248122823b012408e41178072045a05fc047017d02f602380bc8183011c06041ff809607fa100c04b040107f602581fc823300e408c42038096080a08ac03902291e6e33c8f7286c701341b14365809a0d921b0c04d06c10d9e02683668d2b19d434a453b8a1a14ea3cbc7e30f351b1e3f786c68e2b1efc38a470d8f7e1c32367c7bf0d9d1b663df86d88ecf1efc3b3475f8fae1eba3acc7d70ebd1c4e3eb87128ddf1f5c37746e38fae1b8a0e6c75903991cf63ac873c8e671d6439947238eb21c8a3bcc7970ef11dc63cb87708f631f24803479d8f921f1a397c7d90e5d1d863ec879c8eaf1d5c3b0477f8eae1dfa3b5c7570ed51e363c687b08eab1e343aa472b8f1a1caa38bc78d0e2d1c3e3c6870e8d671f74359475d8fba1d7237cc7dd0df11ac63ed86b08ea71f6c3a947118fb61c4230fc7d30c3d1c1e3e8861e8d8f1f2c30f45878f7a161a362c7bb0b0d073638381cc80cf1b1c03346bf8d8a019a35ec6bf00cd1ad635e8066802f1ad400b46b38d66005a3a8c7510eb21fe434c4fe18b8e14347f042ef8cf20bba17bc67905ed0bd633c82f48d1319cc34446878ce61a1a34cc6750d31129e33b84a6895719dc25544a38cee128a252c677094912a633b84a88a43142c29045238a16148a292c50b0a493ece0288fb2a06f19ec81b487f8cf621fa44ac42311291d262df87488d4b19ec35250058cf64012801c67b20053fa62888fe89ff301447fc415f8cfa057a751c2331d453e5e33d8f96841b014c106421180a6084210ac05304290dce02a83728d4719ec35146a18cf61a8234fc67b0d3d1a9e33d86a68427014c10944b78cfa12da25ac67d096912ee33e84ba896719f425944b98cfa12e20edc51703b50d1e28a83468a9b144c2a6412b80a204aa096c051025904c60288130825f014409740d1809e034205cc03f017104a602881288a5b144429645318a2214c22a5c5130a95152628985488a8f144c2a345458a2615120f5c04103d507ce02081f283df01040f741f1808207c21adc04306b51d2e339874a8a5f144429745338a2214ca80cc67320313e863398fa0a01b19f480647e180821f821e3c5bd078d405633e90149fcf014c7f34f9b8d563e6a358c6b1002d028e32586688143034405080a30b49414e1b98515068a18d280fc63502261f5221fc43f088200ca3eac59d0b3602a47ee47358b9a14ea231c2b70cea18ec0f182c90e661cb43ac87ef0ff21f5439a86990c3e118c16c50198cee19e45ab4ff18aca199a7dec5b503c609627d5c4d313fd3e8633b867517713e7e32785d70a26157c80f4f8d8c7e19045cf4ec39b9a099c777452b9f1a14aa4b7c64f092219aa452c43508a522562eb83a708251ff621b86348fdb39fc6f882c71d311f86037802503dd1d262eb84230c111aee24b8666893f175c7d0429b8ce61aea107c0f7053619c42af8f9b041e010c1e387e10b72127c47588a31186255c4b282470c720bf4761449f80e601dc03a86710abe01e47cf82ab0bb2153c7cd88a5052a0a3c12185a31f5625bc24f889505fa1ff224fc6370a1616e433981e305721fb42908fbd05fa1e743f788c50fb21d243e5863f0fca0bd430f868902a6))) (q (ReplayFast.packedGroup 6 0x488a916c04d0d8510561a8875b0ec60d821b2c41506c948ae378876706c1444e576811c8ef7123c889877aa45314fc108522786760d82912c39106e544de89b81b8a417482c08b522381c20f040574187830e04a2910c08d015d487e32984e3213948761bc8360a437132490cc4370971485e17287470de54746099911523a1485606a9108a427022c06a80bca4231594907c5bd0c091d0e0dc874305c9483608a920b8dc2482638081b8a40f053c7d750378d5240da902c437096920be418882f010d44a60269128a407074c16040198032008404344018336100288fd039223d44ee89d8118a4030f1405751ff8092402a1a1c34306b547f6327864d06e547ee026833b20e147e62ee8546813b04ec88c409b813602742d2440188e610028fbc26d017d47d6116918ea3e71c0c0dc51f1810204ba361c0390d8547be01c813f070a1b0a87dc33b0a6e0d8a86bc19d20d910060a490d687c70f8c87d43f787ee10042d251ed873210b23aec37706760d841a6875d0ec947ae20783a7081a44b42f291caa3d3137c2594287880610242d2427f84fe0a1c2d2512b820644aa8f3c19b21ad479622f811e84bf040c163811684af095c2bb825e8d7f012c35f874705c1478e0848fb2a3c300a406841e78432072c0f351df886a1244229458381f6160a684cd0909fe341a8eec09f1fb9476e63984ff18dd476606b8c0aa3af17ac64951d5827e325a8e9c13323a3040408e51c382263f728e0d1c11a420dfc69f4cdba386336c65e51cf828604ec61a51cd81d2472e04b80d0a39303748e3c08d01594716288851721fd470e112821f195147061c383831a2d46fe06e80e517cd447e370911ea37b34fc27f8d4aa37746ec675821b19a946ee114821f198511be1c7846e9a8f351c69a84f51a75351e27f84f71a8d46e661a84ff186146de378811ea26f44dc37f51b58a22145c87e51b38a3632328d8c135023d313e0268049189d46be311862f09060fe424051ad818a104a8d5c5110a2e07be11c81ee894b134421884a48f1b1e3435f446f8a2614542378372a35335346a084ff1949469e1ec91a587260d6a8d1ccbd187a0b1c67f5131872603d41ee842c82db03d4898416b82da05ac7ee51a18276087c37a519f8c76146c164519d990e32041638c1a82d305a40b38032a33713545a451998b121644149519783ae0b028cac14908ea04b28c9c3b1082546461188210a31f073c0f54a6d8c7218dc53650778a9a41dc2a2518d8a6608e45ce518b81d641b28c4cf95010e15b433751878c863f328c2c45307ca114237ec6d90df9460e320843122fd46068408690a2ff13047bd460da05e182e30685890c151a8635586a0a2fb0adc32486c6a2f7051c09751798fce1e742f65177887a11f28bac3710caa11f23e6c6410f9945ce20c854f0bd945c67b79016a2df408c3fc8fcca2db3f342bf82eea2d7156c2e98602a2d317548015167847207ca8b2c6250872199c8b1c39706b545863c487e90d0d457e2e485ad22bb106c2f6515b848e0bba8acc54f053217ba8abc359078d45560e7820c8fa3172426987d10d21454e2e083e907e22e7407a85690ace021a8a8cf6f0d21453e31c86829fab3f543484f6b8a6e3daa3d5c41b098a140239ec7ab0e7a0b6a83ac56320ea15328a6c56d041e021a8a5c42d01de105a032c6590c69018e03180652279452613681fca28f0b1c0f25145825a450e086810b0c691b763b586dca28300b40c79094a27f44dc35a43f3829211d409543eb8202045a1f3c3f30b1e0faa1ebc3e707ae169289ec11705c244ee3a386e6a2570ddc19d811522560d3289cc53703fd1c6629b81ff06ce1dac38c51378296047289ac03701c21ad237ac0dd006e012408086c2882b1dac37a440f881e1052725c04d0092392a436c5db0d4d219e448886d05fa219a899c4ff1ec53d9607d842c8fdf1fbc7b2513187c210b21eac3d5085944be08e801303f9416e1d5905aa25b16242cb83eea2571d5c37446d3811e1b4a7ecc5ab1fb144a61be862c87ab0f541f185a4a24f04fc080845f024144962248634a24703a487d5121821e18d288bc10102291c3e08091168da3018c030806503ca1c3c37386d1223f045c00680aca23b01f4214856ea237437408a51198206045288bc7bf222b1bb4889c6e10229444638786e6a21f0b4c0e58200a213022c884510da0721b52870c11721c2047a885c08b017d442605e91090da91bee082815b023e1bbc37d5109a07202ba883c15b0dee1b22882cfcd22073e1417751018762137c25d50ed887e43b423e8bc5824e2f1287fc23503dd3f667ec8688a1fb08dc0f74c2d807200f461650fb812e02e287cc43d09012a5e2698a968c33186417750f781b2035c74750f5811e02f2879c0e501b636ca878c6ef023943be1c28d3ea1db10fc24047e387161f8a3cac795173543ae2668450a1d316e434350e79f8e1a1a872c145025d438e08b90e18dc21bb286fc5d10d310b2e39782caa1bb1b3c372477d9f6e1df424750db8c821a5286cc5b70d0d435e084812aa1ab185c869c57d094543463fb87e9219f1a5c34a8571219b183c34450cb994a18d2864c5dd0caa0dc42a250c783c618ec29042f78b0a0bda862c1e30591292e2db8a4aa187106420850c18d123f1c34a508b8bba422a85fc581094542f631c90b8a177) (q (ReplayFast.packedGroup 6 0xfa230fc67720ba10c430f52d5a17a078c96a87e4a0ab148482a908e87030e041c29240a6570d6422b532982021b0a993c3a10f61460e269918289c31ab427052a18c7e4a82948c5bf2521400626f9000a18f16d4863513f809644fa38cc21f0e311afe01d86be879b0e8425f83cc8e6316d486381e30e614b2e15f92cb0e49138618784e10d494c9617d89aca12f137484b5323883a402a990c2fb135145a635691688a5f156c297531f819e3e4a98ec7910a014c6e2e385eca6330bec5375317861e487a98ac30b25391c9615f8724a1c30404870531384920bba988c4d317694c3e82a8688a61b0d041ad42f79f063f8c17b530b8dc6445a984c5d708214c1e06781aa9f2306fc18584e51f214c1620d85ad0be14c0e0df816506164aa2980c5c90bd94bfe2d68a4ca40b054c809c3b1097512e62649204895719f480942db8096012416d42f785ee12aa0b3c67d0762404c25c81671fb94bf61ad8454a5f713948ba52f98cf2091c2d787b0a5ef0d2422a52f58bca4bb2979c3890c594bc62d18290a5df134c82752ed819e0a42975c16100653d961858f64a5c3175c2df84230c060cb4303516f848e45ba96fc2bf05fa40cc34192df25c1101620285a4a2df17248b752e98b1e165c30252358ba248d2973d0c913b14b960b180c903614b8e2d08292a5c340cc84052df8fbe15fc7c58fc2a5bb092496c52db849216c496c526989ba0ec49349274a5b30bbc80e8688a5af1ab47be524f8b92493a96ac72f05910dbe1b7854ca5a716ac34452d180f60aca856c50b215a423a967c051009e06aa165c2cb0fc94b36123916ea59707ec3a6873905ad3d9627280cf1ec94b2603e80c320c542fe3f287df20923ff485f510182ca4402963c1651f0d4b168a181309ecb179486483711f26492420783a705260e6c1558f64a2b3093c8ac52c38bb219c4960c28d0466418a95ec43d09b23e1c0b292bca57f49bc3f252bd8caa0dc48ba92bba3c6121a95cc4bd02bd1ef63de8f710f994ade7f58fbca56b0ae416652b385324ac616e8338a20b0bfc2e8824922094abe824878509454ab62d18292a5573e2c3cc52a989be3e42953c2ab0519410e82181228ffb1ff43f952a58b7a2e7225bc165096d4a8e3ef8f6f1f1645b2950c5cd0a791c6e12385b90e354a7e15c90ad229d136e2d487b082bf05940af44b78762137c25b415f89b6057a94ec0cf05194a6e2678f90a53307ec29e52978bae108c3035015a08a0302222d015088a12e294ac0cf0365493692687c6a52716fc021803f252149d626e87dc888b110c22292750b494a4621183a707d9438e080813321c5417e82f811ea51f13a484e45e3836e0612188c6530bc60c42946c79d0f250c462738310a517010c020853286230c4435352898ede0f22943c6850e671ccc3f552858b3618d27f0c6451fc14a0e35886c8a1f3193c87c515984164562940c03f030949fe2f28412a4fb19342a2471580a601542a641fd83fa1c54378527b87420f3293cc7e30819438e871811ca4ef040c08b526f8a1a49ba3d1c02f00621e8a93ac251049e00ca800c3b1200149ce06180fca027179480952718bca10323aac7550de549be322904883b7093c10581daa4db00bc0b7526b822205ba934c6250975499e50689cd03f626aa932c5890b2e0fa2931c55d0a8f19342a3436f80aa0dbc01952618aa22f1a92fc5e5051d4976299918d03d540062f29000a0e71f3421884d720e61fc28acc5df051e45642a3525b8a9e17ba290c5b10c6e14821dbc3b502d212d425b8445076e00ca1dac443076a12ca92cc245053a1d2c7de92578e461faa840d0811f9949568a7901d0f8d456e15c915a88c7142c23151898d5e46221eac0f507a945362b5914ca1db139487647d98a1a1f62053c59f014d493e2d5924e8ef704fc3bd51fb86ee47ea8b2c44922c944f609e913ca0eb189c83a505380aa414a8b7c64322dd442606a9108a337134c8cd46f5826a1bd28c3c5c9230d046609e811888570144215425f827a097a929c0db21e943ee1c190faa3cb04e48f251478276045289cc21f2271143e1119146839b143c0e643e381d20f8a914c233245147a61d891e8a2d716f48b5510b81aa442a87bc0db21ed43ce07390f2949716ac52547358c7e1cd23dfc1330f7d1b0631f86c0850308bc1405155845a4552436c65110d903de2c680f6a4a317940678296a2df0bf48b78fc2814f0444053816ea49f42048c3524da0461fac342523f8c9648fa819c5710aee441211dc23b2065492e1ad802b01711d662f28410801700f43ac862d00160d32836c0ed20d949262cc85a3082d491e133808b2466443405f4119858e0462884c3c52211160e11e8582814b029c05285a4a48b03ec11e85ff0565490e16381e6a48316dc1d084c3079110ae0a2842a8e6f0afc16d873705dd48fe354900484ff09fc07680a09faf3f5c2f8523d8c4a19aa889d0f5020a444a14ad045029602f4006811c851b0a542cc828c84ef172c13b523b8ff21a5a91cc7e7182e149291bc5ab229d48d612487caa3a3056c37b86dea24304048e851178266445a43fc6ad10fd1e3681c92208e33034413087188aab1e342aa411182224482919c08b24653e062e08f80a467035405752318b8214b2917c38f010d47fe01b80e5026a47fa911c65722852eee04680e11776) (ReplayFast.packedGroup 6 0x135482d83b126a511c60108055009e0dbe1d8934080d3008402a804f00d2237c1b784d3120e17841d3841686df01a446f84c1004201540278489081e0e9c20c84170a0217842ee878f22e2241a034c02100aa013c20780210912106401184d109a6238c4838653086a4d22011c4c10ca24c72010c489099e240426388e70982152446f89d90042178457f89068043122448084c711ce152446f84c1099e01540298023004201a4012804f1fa219443c885010832106c20888fb0f261f7c7fe8f9911c6138c238836f120e405c0b547938982423c47685650d5e4d42328cfe30d6e413c309901a8a9313042678055009e0e9c80888fb0b56194420884190a021e4c3c8879d1fc61adc344861321a61522328c3a70982133c2c485e10bba0ff4483816b202e1fc435b908f11da0d6483744c79202133c24484d90762137447189070c824d4c263901111f616ac80485c90fea1fc43ce85490b1217741fe83e902d60d6447685510f2d152680888fb00aa014c0278411083217b42a78cab0a921944476535380d60154029804f00e2237c2628aff0822106421685010f6e1e3c8b8d17102d52bfe2e285d70d222bfc47d50118bae015402783a720211e5e2d886370f2e1adc28f908f069212f426083e90756239a328c55102d5176e2ed86510e294d462eb858f07ea180a9a7c38f073210329a6c55f24f91cce39982cca69713542698b90a693014402a8486a68f13544f9522f80aa48ba39ec4c91f1109e63f88f830fe61cbc3fa871f182e16d412382b90c76078c8638fc304b20b2481f82cd0a4a0e0c114906484e309e42bf82708a7b1cf429e52f98b9e4be29a2c24705fe4d0e2e88692a037130c80d53418bc2105a99fc1bf030949fe1d3927ea67b3fbc7e28734a5970e341b95285857218e496c5097899210dc84b44bb8cfa4a1425d527b8c7e1a62881c6472595032e1d980cb082d136e28584da87a31f7c343429b85360bd21e5c3d10aea0f2a7e6c5b7098649ea349c6931f9a18548814fcd9f9a183c349533b8b561a0a99cc64322d94cde30a82f4a5f30bec39281fb1a0609ca97ac5ab24a94b2685f90bca51f133c8c04f7b8862135c3208f7aa4d70264019520b884a46b28b4d0c913851ca680e93128543487c18d8f7c8013088415087290e1618b400481e4a2af3aec34d8eb8a1a3168c1f450879e1e146c7655085897a423a81fc25d01be0962813d0270a0a038c06e825aa04f039c070825a9fe73ff4842479b848e1e6a30cc6970d2a15fc30c4bc58a164be43f3905696cf172434b4277853a09da5b2c55126351f7627487dc96c7040c09d920a96a7190c96f4b4b861e4a3a5a0c5f70b4914e6810853890ff0c3c43f45d593560a744ca452b8baa192c2954aff88363de255ec38f06e52a26327866c93b316dc25f86170c1e3fcc82748f5897e3f4486886950f12185c977452b8b7a15949088ff10a56180c813866891e7029493548ef8212027c0b7416b82d62762356c3b1263d155626a83578c8240220b5cb6502d613142608b4109962d4a0b5cb6508fa2d9c0b58b4b0c82135447988ef22d21224245848d210e0d5c3568b6320121fd43f887f70f3a1adc35c908f0aaa1412356d08716ca11f45b3816b1696190426a88f111ea1ab43578505036e2bfc55e8b5b0c6e16c486082f906022a242ec82ab25920ce42138f94957b1abc57f856522ae16f45a086710b6e2a2455e83010c7243021abd08716ca11f45b3816b1696135447988f111de23d45e2878f0f821f7c282908f16b615545b186af078e1594305866f06ae40fa2aac5c90b5617c42f6822901c61552843cb6508322f143ef908f16b6421c97a8b62a2d32d9423e8b6702d62d2c32084d522d22d8c80487f10fee1adc35c908f0a022d6c20c92f588362d042e08359074e41ba8b4cb6508fa2d9c0b58b4b0c821354356850108322f143ef908f210e2d6a84ec1412015421e2de84190d5e15947fd4bc588fa2d9c0b58b4b0c8213547fe8f6f0d2215f42e887bb151240045a946ad8f1e421c7b786370d222d6c2e285d10d5e48441558a8888fb0c3c27490ba854f0c3c81b416b91e223d42728aff086a2d941538b63262e2d9c321864f0922120423e836d178a2d043e88b531f0e3e3c356816b0f9206643ef81d903ae3dbc9288ff515111ab63569040978b13945b282a716c64c5c5b38aff0c8616ac82d8b530982134c80487f10d6e1ab434442a789ca0a9c8b48b66854f2bfc32185d7054e23c447a909d0fe23f347fa869105f22a240678bc50556418c14682052672134c5a952eb8c9e12443578ff0a13b2d949638b5309821adc8478b5b22ae2d04356901aa007130484746ad8c722af2273c30f21390c4621a849109010a9e1538b630b92172c5b3831115110a9e2e282a7151217445b384e70d5a400a153c2a7019e171418582ab20c50a9e99b815306222d9c06784e5112a2d042e2857d11e223d415392eb25ea0a4c10282f926722d4c26984bf094e3f8c3f887af15fd4ce606784e507623e3c1b68f92a5d7033c27288f111ea0944127924906da4baa99bc5c511e223d45e2c4e5019e0aac1858293051a06d40ea8251178a492299ac40d0822033c275427d845e075413e820ca667192c353512f8dde1c4c8975331825e04a43279142a65f0e54021804f01da08ea996c3a70846)))) (q (q (ReplayFast.packedGroup 6 0x426467048d3989a144c28a83752076234c3328d2106fa34541b984590f7d234e1ba86230c6218a42898d1906f646bc469503ba076345a84cc0e3063e323281dc3852382199468c4d239a46332481d8ce10436012c01c86611a42311c86986bd01c64262869c13b21330cd4646503b8666348a7e0c21f1a1334246904d118096087c35e4d098cc2348a623c37526fe0df446cd3611a2917f611e85fd0add234e8298d148f4b058c7ee474581ae038c60146058c461abc9be87448a77188c86986688a43144428980790ade1abc9ca42e581c606e2138c7a504e2181417c936b0b26167429081f5051e0cb417293910a75148630282f90f4a14842c9859d11a6309c5e148d38f4a181417c936b0b261674147832d05ca4e4466a47a58a2e14440f882710c0a144c10a88d319521e9417d93732631234e28b851103e209c4302936b059e32bc469851304e24e0c30247a58a26145c10a851103e209c43028ca926321e940f18a468f4b2d8417d8aa08a431444302827114120be49b58513137a283c4ef93250f4a265c0f185210aa24e443578a1291a74dcc53742e58b2616749c6909905c91e962c9859d0a263e8c8e2828e85cb164c2ce938d051e0aac172453b99fe0b3c66a4521995e32f4167938d195109c655a853b150209c459c87a5147a091414c8511165a4dac31181e31f7a1c743b093850a411e9619682708a7709c4155832d04e24dac172427191b209c43578b3684e32ce4138851316661444596936b0c4615443d2853b0c8a2c74248866c8f4b09c4675860505f2164c2ce828f19aa0994540453b8a262ccc2e38511165a15440fa853b26da1e92138cb390a222cb431b85b10b26181417c859d271a0a3c540854f11b20cbc82b87e7182e3eec3ce85210a3e1abc2898b330b9e4e342a788d311ae18149b58b370bde17b4110826506fe33141388c8291b3181417c85130a2e236410a937b150123669b5860505f2188c2c9859d051e1d169c686688c0b144c3028b330a222cb43a286af166e15449b385130c0a2ccc3a286af166e171c2888b2d0aa22ce432f85b106360cbc82b8c8b1a123f043f347458c0a311c59c87450c464dac33488d90b1640ec24f914c8e8b14443028c470c464dac334866b073a144c46988d7166e15bc10b8d1125da33b46808ca51a82038c0a0841d0e894bb62898b330b8e144459685b10a9e10648bc90569a230c646884c47862e3442302c605062e0cb468842e58c46144428982e50cd1309e2898517045e0842302c6050b261674613830b1785309e4de8605184e4dac31185110a2e2d840f88a4703c632bc658831b06164e2c335938d19520b4c623814912de04ba613d36b0a22145c0f892ed27220c6c61352eda5da343418d938aa5db1444302938d25da4e4a9cac5110b16144c03b820f0add4e4e4cb92ab14114e469b58623270b153c3345375848e4b62302d38f26ea28742888aa10b26162c5478a6f26e64aac658854f270a0c6c302538f8a22145c0f85373a6e62a829c6c5130a2e08cc108538ba6d6188c3345389a08a4e1e37f81b8a5db164c2ce92eca6eb4e249c385130a2e098410a937519b14e26289851704c208549c581fb27114e2e9c3851302d54e1e9c382bf0a261444989874f204640843f58727177a415c5e353878c464dac2a786690a26145c1308215270e4e2618d8cc6a70f144428981fb177a2f1c2d8925515e14dae194936aa7070bec9bac16b03f62a3a9b5d3751abe4df49c18315064a4dd49b5938526f733649bd8d10a70b14442898aa51552154455053838b2616741928315051d4e0664e8c3917de1bd462b50efa70232426a5cd4b07120e1c69a4d4ba1de352a8d3c5110a2a469a9c0cc830a6e328291cc5b10c6e48e4847537f87060e2468c537d8a26145c8c853799a2a146c65a5377a366328288ecbbf223a2bca98cd31915854dd618a859326ea16742898517047e0844192828ea6eb198418a91ab26ee4de49ba937d1a214dd62888aa126ea32fa9bec5110a260e6c83385ff0cc24dee1328ceca6f3144c3308517047e084466c53778cc2199419391a8a6eb29bc9b9c1e314394dc6391825ca557431c955915aa6df2f8c1e18d16a6db1adc82b536b8b26162c19283290c094da68c2835a99e32f5464282551901309e6588cf1058e309a9b3c31b1a194d961ee835aa6c734ac27e8d26a6c3144c28a847506e54d7e654851b19914d762db84c50d0d4d6e3178452a36746cc64053598c8a187a9abc4bf177149869308bc08d7f037c35f513d858e44f27e0c79d1f814d562689006a6a713042628b80a61f4c3c28f53519a4e34541e08be485930ae41645341997e33b412a8bf4a63b32fc68082c7187d4a861198fe6a3bb01fc03e856ea3af13445d651718bd633b28a3cca123ae321288ec1e314cd1cfe1ca8450860b00348a342e58cd60e747b6427582124772138c1410e8a0b9406b80e30e7e09c413a875304920c12869c6230a22144c119866b20630e742b74fc58a22144c88e4f99827606e27adc399206135fe80b8fc525412bfe7408d7f04aa3a4a3cbd21504e91e4e75d8f5b09ee3da22a4cebb1ec213fc7ad44c789fa13ec7ab42cb85961a22238c4910ccd01a62b5856d010d0086480802100aa014403488e708e210f4327848688e301a44738471120e008424488e30c82) (q (ReplayFast.packedGroup 6 0x4c0218175072a018c05680f90c4619a47ca804f182902b6031858b089a1cfc2cd83ef01e20e5402186230b26144c24886690fc610440278f9480c7113439f80430b26166c317859d0b16144c03183ef092203c43f18411081a013c04b819301a2059c7cd933480c71994226873f072a301c38485110a2612443f184230ade14ec10b8239015a0ffc031818f21c9018e62e8cd91a02018c6989341263a119c510406385a604dc61c8bef19d232ec163810100c61afa0bac01302ea0e5c3d241758e56305436884070faa05d40bf8d311a8235346af8bf518fa30fc02680e1020647bc11582291a020cc467647d59a9a350427c8d548f4b18bc288851521d60d6a395c0130c5e469c22840ad97f22f346028c0317fe04f408c82c701be437405646fb85fa09c236dc2d3224110ae09990e08547004c2888515054610ac648838b06b60ee436d8709242a2f5236dc5110a2a0e2c1ad85130fc602ec2c9859b0c5e104c2378479188a46141dc8bd524661b349858c1a8857004c288851508560e4c384835b07721b6c90a8be48db70e4c38491a70176010c0b980550c4618bc318862908a24d8480f45ff82c21e92215c0130176164c2cd84110b26166c31785110a2a0e2c209835b08de43aa151c01317c630ac151842b0b360d742c98fc88857144428a839306b60ee490a8709008e2fcc1be85ff17ba0364114842b0db6061e0a28109030d1b6e3848bd1179e18160999328885703641c9870900862f4c2158bd121ea1b5c371860488572f4c047822901b20df407c80470176014421581450faa03fc5e786c3027a2f7c7d7823717b62f6413381cb017e44e438b86da8dab127423386fa8bff1c2419b8bf485470d741cb82a301aa036436a8709180e2f72151c5110a2a0e5c1ad83b906ba0a8c36686d724661b543848c0717ba1cac05f808f0bfd1cae130826725422f6a36ac0bb1899181688b8bce85470d7405d82a30116023c62687090bff05cc5e942a381760d7462385ff0a2214541cb835b077202fc36d86d50e5640e40578c4d0e122f7463585e70546181410d8bda98d71b8c28883970a2615bc833823917be2f6408c8bce989b164c2cd8410988f0e5c2c9859b180e10422ffc261254217fc666826704da33941918d068bff0e5c2ff8c078a22144c60345ff8bfe098495086e3198609a4663831f198a308408c91ab195117fe371826704da311c2ff8cdf189a0c7c66e4c4d8dc6144428b8c23023207bc6564c478a220e5c289856f20ce3db411c8cdd195a04646114c2b8a22145464983930e120d6c5ea83b92429301e2ff8f6c97c70d7405d85930b36430a46cc5110a2a0e5c266835a8e7f18bc28885150e7e0d6a41ccd5f22e235023d6d1a70086164c2cd862f0c62144c02a87e30faa104c23c81128e13144428a839326c91c0e31b85b1261d1b466a08d5b09e635322abc051021207921c2c62f0a2214541cb93688027004c61542e5826a041489b414b82964e1a090c5130a2a4b2a009c01305ca33cc113822319c2471465940138aae0b94679813d002631340808839022e341408080491a2e0b94679813d0072144c28a86df0dca052c7db837523820de468a837308b20484169938d1991004e2ab8d1705ca33cc09e803900a20e1436886e50f5a004c60380470d7a40e49c78cb3058e097c08b8c6b01fe07945f1923326de346a0f2c5170a2a00fc93540138a22145c38186d10dca236467085571a2e1eb41c2805105ca33cc09e8039058e097c08b8c6b000e004c13a86bd007e1c245f1825503c9236602882e519e604f48e28cb3058e097c08b8c6b01fe09d40cb807502511b462ab8d050da1234e11782831fcd1b462ab8d17070a0b94679813d0072188c7db804d1a2a1b441c783910cd91b4601c85571a2e0e141728cf3027a3edc0238c07009a34549b084071a3213cc68e438586ea0e141bc88d91a31155e172855718d6040c679813d1072045c37387470da20b9a41cc2e519e6144428b82c70e0707c465945578e06155c64647038e06037481d470385ca33cc09e870303711b462888513042e08ac1138d2119c217fc1cd856e815b00e412a80ad223e20e400786d10d791c0e1728cf306ce4e3c65943678e021b8408c42e5864a33841b38c8d02760b943818d09064a33841148367191a038c09d90d300721bbc3168c4711a50d9e1b385578c5e155a81dc17717c53f0614290d686cf40ec6468367207231ac84c8be31f820cc46704fc181be3f048e3509982fa4262869c04b26fa332284ccc8d207731ac1b386e101393f06288851704aa43f46594d238b36162c0c183e92245346e0bd8d1a9a0b345c3d6c0e101ca2f8c0be8c8c86cf4df41b3455782ea11521b3c6ed007233240258d23189a04cc7e088d30d7a0d9c6828d1686cf33246918c4d02663f0401c804b0dda234c35e83670aae2f8c06f80dd0f590d9e3b28399071a0e6c68c8d151a42117c29b83669a0b039c07287ad99c20cc46464557807e33246918c4d02663f0401c804b0dda234c35e86230c5e18c431485130aae34648d790531a2a449c16a8d05063a338407180d9191a301c027809702e2470a2abccc91a4631340998fc10072012c37688d30d7a1eb4311862f0c6218a428986651a4240ec22c90531a2a14dc22a85570bce05b281dc1010266048416a8d05063a) (ReplayFast.packedGroup 6 0x31d2170c013002a11340338bed0b161cfc2cd83ef07720fec90a8c0e83df018c0098015089a019c0b38bed01ba0e542c5873f0b360fbc6038d5301e604ec01c83b906fa07bc60792330d9a40e48948d110456333c9be8cfa83df004c00a844d072a162c39f859b00ce0fbc60381671aa62fb407980630086013c4698275199e468462a4167802600541ca858b089a1cfc2cd806707de301c03181b7008613c40b3804f07f6234c8e28cdb03de0ffc13a8d591a5a0df49c041ef802600541ca858b089a1cfc2cd806707de301c0b388d3238a336c1fd806309e203cc09d83ff1ab231dc5f78d2d01ba0df41cb416783de059c170447981ba116e04e8333a1ba4882170c013002a113403385e300c507be03184f101e6004c00a844d0e7e166c03383b9072a164c6088bef24661b3420b86e326c2445c62b416781e6004c00a83950b16113439f859b00ce0fbc60380fb00c6010c237840102ce2f346098c0917f60df437a822b043e30149038c0082cf03cc0098015072a162c226873f0b36019c1f78c070772018c06b9215189e2fcc5f28bd106fa181410f8c2717b503ce2c58013002a113439f859b00ce0fbc1dc8063186e2f3c2788c3907fe48545fc40678026005422680630e12019c078cc3709fa30c2033c17700260054226806300ce03c427e8c0f18ea027436f904524a503c603180130e12019c0ba813b02ee145c28890ff002a11341ca8d37196e302c63784f1008e34ec6a0846f01e24d8c69f822506fa1b3a033c063027605dc07980130e1200542268395008618bc318804f012e234c7ee80ff022605249b0808705464d8c10b823d00ce1b0c1bc837d1a7d019e031813b002600540278043012e3f7407f81150dce1d1c99785170a2243fc38480e500ce32dc1638cf681670de47db406781e6004c3848015089a018c02f80e502ea34dc67b809711a60b842788ccd059e34ec683846f050a059a00ac0b30026236400a806703dd02b60768fc080cf019c288851721fe4df48dd4067a6fa336a00ac0ad002602cc8d38d4b00c6144c6a3833317d600543f1847918a61bd48dc401583de0ccc35f80ad17d6018c00980b3234e34d40728d4b0bfa34a400a83b9002602cc8d38063239e46e435e9039015e0034361401580c6004c05991a71a8e34d407285110a2a0d6c04191cf2372019c37a86cf0ed61b0c62991db002a479c22c921c8667018c00980b3234e02b469a80e503de352c288851507ca473c8dc835b071617f4367817923b502b60f780130166469c03181b7235213fc05680e306663392056c06309fe07bc00980b3234e352c05685fd02861c4401c80670efe116c2474305860a02ba388c063002602cc8d391b88da31e3435e46bf807200dc5e745fda6fa0a8a22dc45900c6050c00991a71a4e013422d845f1a7631440a391e718de1b3c61840ad815a004a0f7c0b300261afc2fe806303de469c6a586d10e2234d461a8beb01ca05e4361810318e51c4627f818317cd1b4600985110a2a18bc05990eb06b60e2c8d38063009a34a427f8d268d9f040c36146bf8d7e08a4115822519ba471465746bf99fe089c1118ceb238a32f22fec06303de004c05991a71a96144c6a391bd237217f467c822b0d7e34a43f184790dea314a35fc22b00c6037401b85110a2e013435e86e1023207c465c45fd80c6004c05991a7237a46e46a380dd006e07bc6a5804309fe33dc11585fd0d7e349c02686bd0dc2164c2cd911718a2014413a84108d7f018c00985130fc611e437a8c508bfb018c00980b3234e351c06e80ab23b60e5c69384070f590e5e081922c870b038c06e8bdc854701340258cca83df050c0a08cf882eb03948ec41678b26166c06880b183521032056c38b0f49018e056832f00c502b603182a300262ff4058839701e2198405640f18a22144c2fe40ad8026018c1518bfd1836321c058854f0c5e197c1c28451015a12f407891ab190103c628882c714521c0c51240b1a71e320407880b111a6320c0e5851307f643bc6508c9106fa03bc38491a7009e010c2cd862f08a24cbc8ce83ff193a12cc0c285ff15ba027c268871881630e4c38491a7271e32043178cf101621142078cca119260e1c60d80f117aa03840b38175027a04fc643932f192d05d69c78c8111a6320c0258ca1044a00ec02186bd0dc205d488c8c6082eb234c64180ed009e145c28a809f04ea00cc62280ff227e0b547e08c8a82cf324c0788bd501c2306c6508387271e3204112803b009e010c2c9858b228e181c678885702ce09d43028c4482cf215c5ea8c1b18c2471c36681850c5a11348ea40f1983603c409e813f190e198c64b40f1809e145428b8043012e00cc07f8c1b192632849c78c810c5e03c40738c8511a6320c0e5816704c205d40f781170dbe1c4489c8c9107164d848c2912283df0ccc8ce41758c5e18c40bb811282cf013c28a85170086025c01980e90c5e18c406881670bfe044a0b3c5930b36144c0d2812724f103c6650938f19020894649838701e2013c28a85170086025c01980ff0d86306a078c62f0a2214540268049192231141c5936126d102ce317845080c70a8c0318ca48163306c288851506b60ee45ea804301e21b94367870d016602c406f800f190a143c9978c8681e3306c0279117188a09d40c240ad8a22145c0f78cf080c7))) (q (q (ReplayFast.packedGroup 6 0x31640238dad02420dc42a18c57050e090c20480a107f6393c1178e3d0c0e17ac443892f119219240ae84e712f50576023804b0602174413d8fb90d31055e725804b1c72048462c80471b5a315c14381d5042904860238dad009638e47258c5918ae0a2414341178bce012c71c80471b5a025e1418093845e018607682b280bf143c888825e80bb01740c1809480bb004c1a4862f08a60174070805f1a82038400a8c9301be0cdc672405f8026017c02e80df01aa300c1fd8ce30676312403083ff19d2119c1b087650dc2445c611405f80be034c19880f30c4619a400983490b36162c30091ed099a0fc202fc05d01be035400a8bfd190a0ffc1fd801501e6234c8778ca11922311400983490c4618bc2888513193a121c2338b97238a46ca02ec05f17ca2f4402e809308b21c3c5e7409380260d24311862f0c6218a42899053071e114a02fcbd1179e040402f846700260cec033405f80be2f9c0738bdd002a0cac5ea405f97de017c1ff8bcc80bf2f3c009833b17a2018406d80d917ce2f740798bf300be146c8e28bd880bf004c1a887570dd2445a00bc10500cd005603080dd01ae005402f91bf179a03cc4698bf317b60fec5f28537002e2f4400983fb17ca0cec1ff8bcf17de119c1b287be802f037402f8015237e03cc5f980d7179a234c5ed83fb17ca14dc049804f04ea005a049c0130a22144c02089570a362f6200bc0dd00be2f4c00a80d7179a234c5ed91bf01e62fcc1fd8be50a6e034c00986230b26144428991c517b2146c00b81fd17c205ac50181a50d4e1bec594401780be037400a80d7179a234c5ed8bd90396004c8df80f317e62f3c08183fb17ca0cec02b803d0112005c3b590fa80bf004c1a4805f1a4605d202fc01301ae024c04b8c09067600540798c130a2e144487f8bff0a3600fc03080d300be014407883990292021c1a8822f0eb630043b190fa81e3004c1a4935a80bf035c6048013002a03cc609851b036e188c31785110a26145c5fd805f00e20e64606848308be2e5c29b8c0113de0a042ff81aa80bf035c5fd8013067600540798c130a36018402f8c0d08be105202fc0d717f6004c28d801500be034c2888513184e300487d85370ed2256438b823b221e3012033c05d00c2019a04bc013002a03cc06b80931826145c28890ff17fe146c0698121071a0fe404b816d0c02305204bc05500260d24317809726c2113a04bc03f036e188c317851117f6120411d8c05184e300416989c7035a05840f24093812605e404ac013069218bc22a409381e2013c01f80971fba03fc00a88d301e6145c28890ff00ae0174030805f01a6004c01e86230b2614241ff83fb02ce055c6978c5b19aa31ec65e8bcb067607f40e58c3d0d4e3434138868d0d1e07bc08b86df0dca1d8c37b86b10e1a0d8404a80931f4a079c23084d70f6214740ae82ed0e0d07be28b851121fe0c948d141578a2e005428890ff012e03c41ff83fb01a6055c46980130c46164c2898c6518c6310c63690fb039607f429b87690d4e31a40b5871704e20bfc89c41578a2e005428890ff01e6025c027803f1fba03fc1ff83fb02ce18c4311862f0976234c02f80d300260d242c9851303de07f4353815704e20344130828526be146c9bc90fb196214dc3b4816b0e2e0bf410142858a22134c4fc41fd83460a1406841ef8c5e18c40894157819e145c00a851121fe03cc04b804f007e3f7407f83ff07f6059c31886230c5e12ec46980130692164c353827102ae30bc6658cb526f207f438686e504be07ba0fec1e7058e07be1928cf482af013c01f80971fba03fc00a88d30a2e144487f805700c2004c19d8157184207bc36f876309aa0d820f7c8d30a2e144487f8ca904be0c94662415780260cec289853721f605ac3b2815719620bfc17e8a7a82af004c01e85110a26072c28d86b302ae2e9a0b3c6310c4618bc25d801511a6015c009803d0a22144c6688cbb18ee34b46ac81cb0676146c29b90fb174e1d94359815716b503ce1cd8c0681e3025c027803f1fba18bc318811b0225019e915811e80c707f408e401581c60e143a280e519ca0ffc67484f119ce0f8489140138026018c0338015070a1c24079401580c603c409d81b90e02004c00a80f100c61b8404e844d0e7e0ee40b3911703de1c24170855718a213f462a42e180260054226806318de13f463a41ef80260054226806317da2f4c5e884f108022fba0b3d0390dc20c12079c06700c603940718ce481e3004c00a844d00c630dc078846f09e230e2078c013002a11340318c2f01e203cc61e8013002a018c2268709179e1994612814102ce2fe461b84f107fe30e20b3c06300ce004c00a8c2301c6113439f83b90d9648ca079c013002a1c245e78063089a019c61180e30e7e0ee40b38c2526fa03cc61080ef248e2fe20b3c0670026005461182290e122f3c01b8063089a038c61b873f0772050489486cd09e248cc61c83ff17f103ce1be80670026005461182290e122f3c031844d009a038c39f83b9036e010c0a780f317f2013c7ad8237183e09543eb8185026a09d460c40f3802600541ca814f00863ebc6108537179e11340338c230e7e0ee42c9859d0a2602ec919826705221b344418713010e44e411b81cb183d019e0338013002a113439f83b900c603cc0b38bed01ba0b8469581ef08b6) (ReplayFast.packedGroup 6 0x4d3203ac01b10a9007e1249342803716e408b845b0c86006c44288a70602174431c9080803701dc08b801d041a01d401f801b003e010402180790f6e0f1c357820f0b7e21c444e890f1226477c18085d103c607ec096890906e636047188ebf1bea118c760831905be0d7c37a8e7a88c30a24451445b918e1abc10785bf1175113e2de8041008614ba20ac5bf1085102615b828487c740241c2cfc725a50bde6f88e1509fe385a143c5c90bdd09d631b9006836f256c1ab8926822f06dc08b804323be0a1c02088c3119e22f42988f81078e153c45d88c704ea17242aa87f50f3a4572090c04312c20f1c4ba4117808606dc143811712c20f1c4ba885b22de23fa08bc1b702420bdc42582870b92010c8ef868b008214c47c0855d108e210c1988849086e0e1408b87f708361ae43c042f78086212c1e388548243010c8ef81b7050e16e409082f70fe20f8c3cf902920461fac34384bd08aa10dc1eb43ef8aba14c21f1c8eb0086477c02085310aba0e1217bc28700863e0c35b879f0e9623dc1e388a2824306dc09082f686cb012430242f7850e1724966889a82430a1c2e485b90c86010c8ef80410e9618e43f3918125be493c3ce82f905ee048429888ea82430a1c2e480770a9e14842f685ef08320a6409042f7803a010c2c8925d11d50486143801d00860bdc92e84ab02410bde267801d0b12163c1479229081906de1b282870086477c0db88bd0c82135417b8455085e10dc45f88cf0c6e45fa17bc1b7097a423c46741b7850e010c8ef83ef07c61fc43fb86b920ae010c3da804323be24cc7f1828720ba246c2668fe320ba246c218803f0086115c1f384890832141c0db928102a623fc17e82bf05ed0f8e143804323be0fbc1f1838487df13541eb8815086e47a4842893287c7177c143864320521ebc80482f911ee4d342af82ab0d5e19c430583fb23310e3631b904086cb0d9416e87df1ede1f9c3ce828700e6010c03c91df071a0e1432683e30cd2153c2af83ef099e0f5c82d842d2002135441189090b9216a48ae43ef850e190c02191df0fbe3dbc34885c907dd0f8e3ef8f6f0086477c1c682870c860f8c26786910b921abc1f743e38fbe3dbc02191df071a0e141438075003604b420a83e3050e010c8ef8408882b0a1c321804323be1f7c7b780410f5e1a4416885c907de392471b855f0a36396a204caa307ad0d96143838d0c86010c8ef87df1ede0e141b283ef0b921a443d383d687df0a1c3ef8f6f125a135481488f6870b0a1c00f807906e60e1426783d70d5a0f8e26a881487af13542698922870b0a1c814901711e10d961c683650c9a157c1c28489072f1abc3334385850e190c3ef8f6f07ae0e5c1c243d78086477c3ef8f8b050e1e7c47043978bb24d341ae87b703ea193428982870c861f7c7b787e50eee0e5c26a902908d210c44724397850e190c3f486b90fca1ce421b87c9056a0b5c17e868f101a400420c8780871b010c8ef87df1ede3ff4143803f117a15544639291117641743d388be871719041c2c4d50d210d9641d87df1f163dbc1438643107e0bf415f916c86a321543db884e86630e842619072860b078c82a42eda33e2eba170c61720110a5e20d91788513010402185bd0a650a1e02187a71f36254446a8287123e3e6c0208f8112ca25fc31b84c10086477c49c864909a210c433b885f11620adc96442879f36254402191df127212fc82e87890fd222c442f90bd12fd0a16285904a85030b1c72f42758b4e16c42d5928b12b509c602187a6840716ac34341fd8836008a0f7c63308a907b602181e78c4a11520f2c63308a505d626683e682bb13740b741578b724dd2090c92709ae24fa08bc84709aa217a074d2b7218d024e029804f0b46165c14b40618096011c7258e391b5a04840ab80e91aea01842df85c103da079c71b8e5b012638f412a8857109a045c28d8e4f07b63922030c1211c9601842de817502ba393c0258e39024201842de81ed1c6e03a46ba83c1108a244412a851b1c7a17dc72d415d809638e409080610b7a07b471b80e91aea392c1c685f90bea4c3471e8e5b1c92095428d884c80c3011c6d68e4b02ba018472d811703dd01860f280e91aea055c09080471b5a012c71c82330a4e14a47248e370782211412a80611c7907be0748d75122e0f041e18e491cae113472984ff030238b20f2c0e91aea012c71c8e4b03da079c71b8e5b022e257448b851b03ca4c3472441e784660e4429f856e81d3392c0238dad02ae0fec72780e9239604842c8858918b2315c89183d71cae13f40df8e2c83cb0e341c58e4f078239220abc04b1c72055c7d18e37008e36b41418e3d0242079412a8d7507c6060c0be8e4f1cae13f471641e582ae011c6d6804b1c720a2c090858910a20794999886083cb012c0268d7e82af012c71c80471b5a0a0c71e81211c9614fc72d81570b7e16f40f691231c6e35d412a884d0a3605d6724816787164c320abce4b009638e429f8e5b008e36b4145886d1c8a0a0c71e81570bd605761fd8e4e82af23244bd82fd11f104860238dad0242031c0238dad024203bc72780e91aea03b471e807d009638e4725821322aa150429f8e371cb6181c12a811710ad04860238dad009638e47258c5918ae048414381d502ae083208bc1170bd638f20abce4b009638e40ab853f1cb6)) (q (ReplayFast.packedGroup 6 0xe495a45f788360f2a292c03b007a18ec29245f58c6e14922f1c2d321c5006e00d8f5a80d3006c03445d3803648ba295c01b0a55167600d860c8b0f006c7c74445803611121dbc01b076d05a600d81688b07006c2c14557803646222a1c01b22a5150600d90ec887f006c21f42a980360aa229fc01b203d14ce00d902e875f006c1d743a980360ea2242c01b090914be00d87d28a43006c7d74033803600ca043c01b010d049609281b28a3b142c31d82b720a1146e31786250c564b12287c01b0732409208ec137023902ce02680b2881716e4205445b85aa116a020c2b90081142626988f48a0f18e496a44878c6e121a065c4e5019503a612380e889cf0e9c90544bb85f6440a1f5c13307d50e3e1bb922685bf0ecc16f4121871e0482255c07f1f890dbe26e836e80c30124030448f8312462a243c6732159120e33b90be878318ec39840a78c724932021c59b014d004601e91fa8017134c8bf40058782002c36680af000a004402140b381ca02ca1a8c3c106a111ce099810108ce0d848db43e98d6e3e0c15c914f0aee0bba1d5c04f00aa103c418847109d6015402783b1082217742eb85c50eb2118c40b8805104e207c2aa87f5182e1e74239881307d20d2441685ab075620742a886370a3d11ce20d85ad0be20a743ff447180aa01443278491086a120a231c5890b1e10421d5c3ab1fbd118627c8eac8817091c99b868280bf072c02f44058816101222dc265043644ba227c6d30dbd105623990a287af274426289dc878b006c7ca43bf806e1b421b3c13d06ce3aba1dec5f90b850d8636c8767017a00441b043bb86fe00f407281410d790d7e01b80d50d690c0e08e87550605082e21a864f1981032e00d85e50caa0dc42a6931f0196082c1d7843f024e121a1a8c0dd24410d2e327847085eb16bc122829d04b10b2612382b903c618ec2da87e70fca1f7c60b871f0e5e3e2c5d78259207e0b2416682f50706089c09e86ce85bf094406680a88477006c043823b047a19a2144c01b01f6160c11d866884e316f42b2852c841f006c02886ea8183036c060412188ea46540178372822f0b448e94043807a0f041bf9070808318e496e401d8c724b4a00dc043003a006c090897f12f248dc00d8121008600744bc8117111e217c14e89030492172c3f3871f0f3a3ef4020896483fb05ec78d41ed85f64952090c01d02ea0484187882282430484021817503da16ac17c92550c9618e433985e10d563df434f9275116e238426788e5056e19242608431217e1a220f6c117061e20020bac5e100ed048623e882880ef192c3504043803622c40218b4b100d010e00d864b116100d68ad81e31f161f6a00ec1210086477c03b8117003a08343db86af041e16fc1e3827102ea00d4467896112d6246c499894b056e18ec0f6417580ee045c00e820d0f6e16fc2d38043078e18e40fe817510fa21ac432888110e221d443c850b057207b20bad019048a0a2446188c502ea22ea144c2450512237448582fb09824a12144c24520320d2c14485cf02d60b7c4a1434b91d624fc16fc2fb09864a120fec077022e007410685e710760d4420a884710920adc28681ed8c8e187a090c01b1162192c09041758b9e0a22090c87f100d01ce12492f8807f18ec86240358a1614344b0844f12d5006e00d807312ea00d401f829d10b501060208043251614c42d3925a807f006c0398975006a174401f804323be24cc2aa87f50f3a04844b085a90be2106420d81751235048602080430a624a2c2a785a7050d01ce00d88ad006a01cc12285e70ba219d401f804100860484357850b0b6a078c1078d851dae16fc48d83bd078a1b1476f91df09921e2449987bb129506de15c910480e7006c42d40358036045c445401f85fe007a00dc01b00e612f40db8555022e010c8ef8034836f16ac873407380e6010c22b84890036477c22a843707ae06dc1ab81fd124506de3fb86b90f5501ce00d85ab008601cc8ef8455121210dc2aa890b0fe2130435b868680e7010c03984cf20b6477c1eb4073808600fc1f3841900823e0400d85ab08aa477c21b81b72602153c03941b78036179c3e187c10d6e3dbc1ab81b72006248a039c04308aa10dc8ef801b007e0f9c1d383f10b1201047c081ed08ae0b7c03986370aa20d7c2a283f907f6360c76e8ed5221236f2039c0730bce045c03b82b3008224fc43e884b09820a7476342df80e6006c2f3811700ee0acc01f82df069624fc43e884b09820a746c4434b803600fc02186370aa2146c1af8d9107f2151216fc01b0bce010c16f86370aa2146c1af854507f20d2c706435f9252460c4a1434b80e6045c03b82b300863d24786866304aa3c94163883685bf006c2e48927127e212c3208772806b21d47fa88bc803700d44538639003641043ef8f6f022e22147fa88c6851316dc28581e305122ebc16f90bd0fce1c7c1a587b085bf0eec1e293710b0d0a262db87990f421d843d987230fca09741df90bc806b0a2416f801b0b6e00d43d4883f11d6142c2e885b70cea0914341871b0fce226c60b871f0f62078c5d7834b877a097201ac01b0b6e045c01a87fb10c620cc43e886b0e96078c1238b5305721f9c3f28c170e3e1cbc5d790c7207e0b24166834b0456419216fc6370c72118203ac64109aa460200dc01b00ea4a4c42140798ba6) (ReplayFast.packedGroup 6 0x2c21781b5037613245dc84cd171a41743c28fa116da0ae41428bc10f16408c223844b086a10ec3128b39142a06fc3928aab0616051c06781ab14d2054c3cd4147a0ba1e143bb87870f3a134408d812d08da051c1ae854b078e19b45e38bc90a9e0b0e2d6841b26350aee2db916120b906ee0058435163a13240058435099a2de45d281b51f42111c22584bd15b216dc21a8625085e18e415b81bb174242c43f2868883770adc2ee848717361574931866d0a6208c48c741b5801610d426684c905862de45ca8ba513b20b0c21a800b085e10ec2668b7909922e545d283a10b6e183c25e84cf13ee0aec54c80cf0d121f7c7fe84a902a60c2c0d881b5037604b215dc2c3086a002c15d84cd16f22e9458e85b7097a2d44162c2fb00810b0e324800b1672002c26684c90c922c9c32484d113b22c4215dc00b09922bd457184cd00162b3c005843513b204e62688ad8801710d426684c9071204e40058641158a1474568400b82720e242258435085e133426484bd00162b4456384d505762b6c31b908f057a1f943ef8adf0eee3dbc80b86f515b90aee2db83c70d1e2b7a005c42f086a112c1c4813909a6002c31b82c30fa20aec56a83c715a50b0e21784bd1fe61f7c22584cd15920f1c1018aca857710bc1c484d3001618dc225813906621f447e886510b9a1dd415d8ae70dea2b9215dc3c7157e40a45584139871213247d0844b086a10bc26681390576190c3208b1309a6276458342bb8c7212f400582bb09aa0af416190410fca1f7c7b786910af2412415b8b23078e2c7a161cb7b078e2df215ec3850aa90aee31c800b16de2e3c82083c70fbe2e447fe8f6f1f9e2d2417e82ba82730e2431c8435085e132425e908f0fbe3dbc09c8555057a002c24382b916910af61c484bd211e1f7c7b781390aaa3ff421a842f099a132432182bb96264bbc5834139871212f484787df1ffa132422384350872189421784cd0272190c31f8641057a0aec2af8b16857b2e449778b748577199c3578b18827312f484787df1ede1f943bb85b10c72002c24382b705720af415d8b4909aa430480b86910b8a1744590854506ba11b4234813906050aee25e8487057a0ae415d908f0fce305c2fa854f20aa1c0c86382c50586060c0c0817b16aa157c91285fb1c2235c46f98de5009a0cec06e91c7011a4a0a2fdc6610bf637a470184ff1c01147626989d88713132421a84cd085e3e841cb844b07122ddc32086bd078e1bdc5c187f1159a147458746bd885e132421a84cd0c4a111c1cb838916fe12f45bb86411fe61f045c485c920e615d41cf86bd0cce0ca433646bd8b92153c2f6828708320a6435e8a930bca4cd44f48ea326291af614e8a4c872f13542698b92871313242178435097a0e5c1c4904f0f121fdc35e86cd1fee155458d46cd8d9a2cd21c4cb93129225345da86410b5a106c2e490090fea1fdc3ce86b90be24c04282850101c608a41c4814320150e5e264842f086a3e841cb878925de2e4c37b87f10992112c1e38bab086a2e4c320842f164a14745704397888e10d431287f7072e1bde320907d0ded0e5e3fb9017072e2e7a37bd017088e189426486f717620e5e2af83968def190480b842f097a1eec3c287770d5e1afc0b5902916611bd635786be8ab7156c95246eb826a06e2374c25523911b9e98c82fd060229aa372c1032279116e22d91f28da7038491046d18afa15e49574697820a056a0e7c053039e0eda05fc5110c69018e26980cb0d2a1a5c3c490d4801f086c89786d7017e003400780628d9b0bf45b446cb85fe437a16cc6430c9e12444b7843506960b742a782d902361f62065c4d30fee1a5426987f701961a5a359c64d0aba19a2065c6cd09a61fdc3538b670d161b2c3598a5f0c9a171438a86410c86032a366c4d30fee2d9c36586b30ba2190c53e46cb8fee1fa426984c1219d1ace36587f709a61a543d786410d651b2e26987f70d4e1ebc59846bd897a134c3fb8b670fd21af436586cd0d2a1a5c30785710d121acc59a46cd89a61fdc86d46cb89a61fdc3d746bf8c9a01e42af835d0cce122423446bd89a61fdc3d784d30fee1a5c25e87f70fd2134c2b886bd219a1a5235ec4d30fee1a9c59846b39f3e2c6a356c6431661032e58c80cb13951a9e2e6927a8d4310a48d6468d82462bb4909466b813602e230fc39b0859181e280928d0bd917fe3f184108aef19dc9934523805a07aa1e7c2d305c907160e381c500d10f2e1e583cf106a1a8441e43cf806e00ec2dc83cf0c0e22621e7c5b90bfe00dc01d803d217a1f9c3f2876f0e3e1cbc12e86330b0a23a430f83cf11b50f2e01b803b007a23f44558859048e148c12e871d0e421d843b8852512be187c33589190d1a0f2c2b285bd08323fea291c5770b5e16ec4b989190a464b82350c639250e18ca291c037007600f42a7856512be16d42918feb04b91a7e2d5868fa1ce1552346c03700761a3a335c03700761abc335868d0d1f23f44b98859048e16b42fb8fe504b91a3601b803b007a16dc34387e70ede1c7c1e7858504ba17dc429466b806e00ec48c884111b6292c303c2470c0e1a1a319c6390bf118a62b286028bef00dc01e85f68c3f00f401c8359099a382a2fac03b007a16c42fa460d8c9619aa303d25704b9181697887588c030f144b745ff807600f491c45f98076))))) (q (q (q (ReplayFast.packedGroup 6 0x211604e91171c41005e233801686ff0dfc1b248439d16389c74186db1bcd20a602488288d871b0c1b281031c351ece07187b29083052c8d847d382761f4a41fc135208606e241ec2290442089c10d8ecc90773abc8239212906f04dc6f44835843620d20e9c1d303e2145c31a421b842e463c10d4835844608ac7644833807a402a173c223058e0b9a418c5f902dd178e16385e29053012c0238da688bb117422f8f1d1047101c788481da42643d46bb470d8116104a37bc6f70e19027e04f819d02dd205604987588fa303943e8480d827a04ec0998e28900f33bc67686348eaf013c3ab4801a1ea371a00cc01901711fee6f180b31bc11f6670d8e610bc6398a3ebc6f515010b8e16982e28fab1f5406e80e51b0d1f566bc80e11d1d1eae1d78f928f531eac6d980d51af11c2e38587a901c2036c6b047a99af603546db470b81ba039406b8d648dc71b8c38591170f511f4e0a081351bb51f4606b8dd48f6b3d0c27e8f3c8f6743dc8798dc48f57037406b8d628ce33f6c920462d89fa3c52315c31f2149188611382e68b3f106c92042e7827a44ec173445b826a116a2c6c0471b51128606c80df1ac1121e80a86fe868b0d1422a4481808e120436b90450c5a0d7c01e8d6c890343d49098d6888274e2405e4109821204b21ddd22302550da607a842c866f1b841dd42a58b7e4cb20bfc67105564662002c00502fe0a9427b8c32854b30ec0bfc00502fe0a940c1817b09ee2fa406e813b18e2040c906417f800a04ec69e84ff09fa35246a8818302f62fc463c810322360d442268d1e81d7040488a400581d61ecc64a8c9f0f5613bc64d817f000a038419b41398e1e04e20bfc663191204f460e4005992a05fc32f844d1d42323c002833783062f5a152c4f709e234e20bfc65f0cc6328c1158c8881d70cbc3da8337054a19f433d859f0b2a357427986fb1a9e1034209934f029a113402a80eb0312063c6208d25185a021c63f8c5f042e012409987ad02fe2fda19bc3371aad0a960df831905490cde2778d5c854b167c2ca841301d610341b4908b0c5618849a487b5066e1f4c27784f30fa212040a680870fb21fec3ea84ef0cfa19ec2d085950b1a1f5c15f86cd0dea28545008a0f14260a9414786470b8e3fa44cb8a09178a128424347fb865e344a3ecc5950b1a0abc19786088faf19ec4e747d58cf6277a3e9c32f1ab90cde2cf8595081a0d7484587b50fa6342c3ea82ff05fa357419b81f51afe272219bc5a10b2a266c19b828e8fab342c0b58d5d1afe0cd467e82cf137d1f4e22c867d09de13cc2698fab13f627543e887d318963fbc3f883e9085630a23e9c67d13aa0bf44e247d188ea06046a247cf85fa0bfc53b47b5865e350a3d9cd43194e13dc6ae47ad86fe2eea1f6c58b0b360fb23d5cc9f09e6326210fc6b5208a484a10dc7ab043e08a410d8ee8843f1eac771821f1e091eae10e822b044e3b92258c5a5096223ca117c283045e0832074c2b901d24acc1e0400f84ce003a3d4cdd91c4638a49218e248f4f04f436147559c0a368c6f28ddf1bf604dc3aa435386a600ca295c6a90a5511fe31c847e8d27091c34947a59f163dbc15f82fd26710b263f38c170592431a3d0c5b92689006e027801a8f1b07440f5478580920a5405e80010d691e0608091b08e5719cc94f471b81024b4233fc5e5266917ee2f2871a8bf300a439542118bf217ea0ebc1d704210dce829867f06e51dfe72e82d11e6d1dde15c82bf15691dce3b984d309aa29423b9ca5909a229523b5d23d08a51da6321863f0c822c5a3b2caad057e2ada3b1c2fb05fe2c422fdc5fb148d07065a884d116b105460e081508eaf03b4043475585a6444a3a3c17509d51d161a4916300261e8a39fc3a70bba1042398c1d904a61cae01382c08e43014c11980868e37033c83147199ef22d9a0e9c1d303e100d615c80348e2b153c1a547118c9e0dc41b4906a8e1f134c26a8ad0827304e4571470da2663d722d9c03f0b662eba03fc07f010a0aca188c64f06211c2606791988df71bec50084d113ed1bee26a84d313d91bde27b84f51ead17ee50c8301145917e62fc85fa8deb0bf44d646cd85fe0bec4e746bda3ea07cc152828e85af190c16b42ed85724aac8ad854f0e9e1d343378c170e5e0b74176468f8206040470e467f805e00c41604651960a0adc56145fb947a0bec50e45f985fe0bf450b45f5878a0ce2253c3a1097e129a2bcc5750c2619fc25143c7878e29022b9c0cb0f124bba1e3ca5b078e297451a8a250ab718e45a9454582a6147626484a9876248620e1c1c1038601a2245c2ff014d0f1e1e384e9132111b60a99218889717945e144398a0a1f3c34343c78d561a8c18789908713154486343038b9e4a62156c20d046208cc33441bb8106426a0dac429055a031c0a3c4630c11002e0a381bb036a002c21784cd099212f41818b8116222d1c2688acf057e18e424186848607051c0dd800b09920c0c31c838926aa2d621c4c4c9001606ec0a383030c7216dc0da8fa10896189421784bd057215cc34482f90fce1f943ef87e90f3a1cbc142926f20923ff435c85f90af241744a98955164e2eb45d982c5153e28040df855b176e106c2f891590bda08a42428389099e4b921c4c5010a0a038c1c2c48d0916402a181c1470376002c26484bd05762b8a0a3c00b15ea) (q (ReplayFast.packedGroup 6 0x2601d8008859703741df42418c720b2a0eac1a3067107460ea81d1048110162b48668875338641d48f368803066419c42259e1638fc1688f068437086c11243e789ca103a1eac4f11eb90f3e0478696875b089c3a143a9858e3b82070c0e106650da625484ea863f4ab422242e7a3fa0d040f342ad8f2a13548eb416f865e06120aec15d01ca038c789415d9d22039c7564111874e0da2056c73f0159043e7ea85f081fb16a42d783c6817f26144dd89b10f422662056c3a7225a17fc1f3409f81b6039c6e3409981be038478a4089827604d46ef400d801a42da032c3c70aa22982021c78d0b490036006817709ba179c006864b00861aac056866509d2429434e8f9b248a153c1ff84190802133c33d848901320fe4032809502224494479816f0b4e00a40449077055a03f48b38f9b0832133c18c82e7013e2bfc3e983ad017e104c30387011ace373c81c920081fb3e6c2d3854f0b8212241d6853b0c0d019622384cd00ca12ac30f40ad8c961aac334831502e9027e4c88995130626144c489870b5207b2021c04302ee0032021c4e90c96003433d80430752137404cc10f1061010e0ba869d09d2010c325800d0cf6179c1ce8099095e12b404a84550222019422482c10a4e07642584099813205ec04a85c311e50266288855d0222027c42d88f3157a118a021c6ab0c9619a4021800d013213a433d90a7063a20e4088815c80870c7c27484dd0d56192c33482e9001a19ec85285e1063a010c41c886301f9010e3348043029e174c20880ad013e20e4088431f82ea1aac325831f0cd10dfe74d8e2f05a63a221b4d26508210d461d3875885030a0478f400d801a0d4405b84e9074e178426786ab0cf612243258497093242947cd885306fe0da420843ad8b8e172c4d343698bce44c420c82f9016e02d4266900d062a025433483d50a9e1c84129854d004a150c1b485ab0b5e26521bfc0550ba60dcc1e2908c86a30034355864b06a242921b4c85506fe27741b4899486ff415c3f387e90f3a1ae42f685010b8e13044fd4369806a26ea1a8c4cd06320612173c47901c6128205fc7d3037202fa14fc1350282390a140cee70a6e3c42110c2d505a63c8a0ebce471c760b3c721411983ce429208ac91d097e253a069c4dd0a7502fe7178fa71d363a242f18e808167089c805405fa10e3c7a006c64b0d56429418b864b08fa1aac85282f90bc219ec7cb8319062a428c334800d07fe101c8918185088e1134069805f017e1f4c37480b3037102fe05f82390a4502ce059822080bf192c334867b2196101c2f084cf0cf6179c31887310bf241d420280d123ba01f429481d700bd034e89183ff0dd21f4c33485e701a606e438090390dc2045431a8013079e319c1a88bdc822b101c1ff85e70c621cc42fc9075080a03448ee8529109e0462069ce8f108647d41bf400d88fa1aac93490a30c96429418c83150cd23e5c17c85e10932125c267867b0bce11bc1b48447089a060c31a853f0e621c143e985e7053e10b41fa83f900fa034c2d2858d20ea41fc2e181d70a320a04173800d1b2e1c346b4400d83721c043709117022a3694006841285cf06e437f9045109643d441b8d9f1b3a0ddc80542818fa63ec41d682e705021f621d6cd991bda37ac1bb848085cf1b8c36b90f51b6a0b9c6d8429f8fa61c2c07e8721053e21247158def1d2a1b6c742429f90521f4c20e83ad109e1d5414f86c28a7f179c29f842d07f201f483a907f03ae1ea43e9884303721bfc822881d1ac636ec6cd83671b8514fe3d480fd0e4214fc7478dfd109639b229fc84f10850da618c85e7030a0da429d853f1c263aac73b87b3109514fe17c884f22ad14ee42889e90982278a11dc0ed0475017e74d8e6515fe3a247d4805f1be511be318862f08de10b41b484ab00d619a48bd853e879f0174628853b199a324c63783cf19ed20f63678dfe87db158c04343ad8836267a1d4c3a9088e11341f686348753025443642bb89820aea1a9c3a71fbd003e09b800e8173026405c40a9875a02a2140c2811cc500ce1d483530065003e169800e8b1b01242c6483582920422112c835107a3b141128f04901b08f43ab446f88de31321dac437076a416c97e47d38fa62032436d12507cd21ae1ca835a90cb07440f841d3959a130456340bf83a6480c05f47a786fa1e9a224c4490f460d6a430c095224a115242fc039068f04ec8054033806612141a3484b9f3221167da809c8ff716ac2d792fe8fab05ac5a78fe116bd1b3e09d86ce8e8705043a14705807200f401b8d6c8dd31f54430458d809a163223cc3ff0f510886425885f0e021c1481c86e1108a20dc3fd8d6f0dd237e2059c7d310be06e438288650166089c1108e3281671f4c42f80b30836387c6ee84791ae521963e981b90e021b840249117264620de11382211bed203640688371bb10dfe7458e7d1c4e3a346f3822306fd04666fe81191e0520d641e88348233445c08c8e3490c7044404f47d581c61f52430c7d501ce037c6bd485f807200ec01b8d6a90b700ac9364859a6ee33c41e34857874e104242ac3c7140e26dc4d289c713ae16bc0f642e585a20b92429c4e92399214625f84c513fd213e20d84fd133e27444d980a713d121362c890d0909704d40a08e40909306e438086e1108a36846f18847811e104a3d1c5150f45) (ReplayFast.packedGroup 6 0x5040478dff058e12fc37e459b89fe3cc22cbc4f709ea3caa2a3c491151113862a38fb289af49544d742718b72135c92b8258839f1bd48fa82352539025659d81cf012a2de20e7cb7713c22cec5628b07039e3e6c54841cf83da0bec05385ab09822dd42708b6e812b2c1c17e864314922ddc04a879f16a617242e690230c6e2dd45b987eb0ff22dc43db90e90d2a09c425e84c1099e073c5b743d1a0661e941e845938c9e10d4289458b8c7248dc15c873289af16e434143db8c821f3426b84310ff90f4e1ed83d30a290a4641b82908b0f0e742cb934e8a93152436689de8027004c2f943f580260fd2021c013008515ee00991448777004c1dd4579802619aa13fc01304fd15360099330814b004c052409b8026026a1fbc01307ed151e00991428143004c050451780261f2228ac0130b49144e00986348a2316e42db8a4e88b7183c96943afa2ea2c821d6c5d10a990cde26f8586866b1cc4305431f912a16fa171c543075d017609b805c8547038c22d42898bbe151a10dc4c31fa2402430783a10c2e42cc25141f1a3320c7a08ac3350c5503ce43286bc81e315ec36840e781c60eb204ac5b90d25017610e82e2808f088c372403d899a095200ac115098213144864013812a060404a862300ba039c00980f3066d004e2cd80130a26145407880e709222af414483990b261abc266914a80270a24078865f01ce124402e8183002a144c28a8abd0af2004c01e83490a22145c1ff8047043607c442c82a320150a2602e86230cd246ac144425f899a10b2073c05d01ce188c12f8337865a19a2073c0130692166c2c5906f0306039c12f85130a2a03c402e8491157a144428b821b03e2216419b804d1a5e4d449bc8910866f0a8c0098349238220ca151c13b0282309212fc0f10cbe0a8c0bd825e8547164c288858b0a26471411c86092061097e02e80f10cbe17f4289851509222af41518013194a350465f8c3f18fa3404111833704bd17f602e80f10cbe0a26311862f0c62201c61f8d01263a188202ec17b01e219948da814f0cc6188c28985150f5a4df42488cdb157a17f42bc818310a20a24028805d0d9e3292428ccdb00260d24288801510b21b3e61f86cf18f91eb60788665236a198c289851509222af42fe818326fa336c009803d194a350461f8c7d17ea04ec3d642a3808e234c1514015802a321406f8bd481cf005464980e71909011e026804718111f5e53f87d7209918162f2860484ab01c4035842c8013095400448398c0e4c222f9c5f31681075e0eb82d11071213e1688e589093272c99089da908f121422843f58bae16941fa860884433bbc1108e469087124400644bb9352282c25d89da90730b547754447888e2a3a41bc5911a6515862ae8b9c87db15841f64043a2ce08e42e080429063078c2da825c9053405c52f40e981d24aaa2a6c2ff0a9a4c4a0e1c56b0d5e070a241c43109a2120a20fc379083d2076655917306a51f6622f85008c5316f431440e985f203a23ebd0350bfd158e2ee836b0ac249f2084c1b3021206c22a3c2090ac6151a3e9c2ff05fa29f23d4c5c10f511ece2ee85468f530d6492e479583ba3e022fac0cf0e124b0a0e1c1c30be91e4e2ec82ab0f0b1abc908472b8c721caa2c3c58720251dde0d583ff035d1d8e32482bf209112c617f84b10f8d195e32b865d06711d4632185d10ea21c92301c499092e0aa2007cdcb1e423c247228eed01b2003a2cbc58f0b2e180a3acc6270cd10a36102828c8c4b18943344345957a1f8c1a2475581aa444a386c21d044e3b9a37bc7550dee1c323aac6f71d6d02a612880a88e7f01340238dd28e63108c2eb920f23491c3675e84f31d611bf608191d124ed0f3e06a83cf0dfa43d208ec2d1023916fe1a185be853718e415c829a855b0ab409c81e30ee5000e14a87850d6a1b5c00190f08e17000480547059ec2396422f8f508383466c0e046f5a3ea1e3492846e9849e179414945bf82ce16fa371c69d14251b6e3b486908d3b272c17e89da8827035c20945498fae2672257c5b9095d118623086da898f131c2a446518ca21a7236ec6250ccd1b6e36e86db09ea13dc7a946dd9d663ae42798eaa88c31b7423046db9eb213fc7af469d9d763d8427a8f68896b10dc1b484b489f33cfc27d8e9e898f131c75b84f91d61118636d84611d691946328869c8dbb13b427884ef1d511b6e27d84fd1ea91b0e06b88468d4318dc8c0469d9d7a13ec7b14697a0ba1e24065465189da13c475b461f9c0e3c841638ed08c0f163c2cb86088bff2aac81e8b6c8bf32a543b18b468bc74bdc5d745d38b72091c14d45c39b5e099c71d45bf8bae105a2c6c39d0732182a2bcc01307060ddc697454da04648ea2a1c04f00aa103a29fcf511ed63bfa29bcf9f02d5149e34385790d09127e2df9296880f101c2c7849e8a473fcc3c744b19f0a1b2a257c5b1078d00d62da80348957134c4fe44a996aa0bf459144a1a4664434885423b809e08ea1eac79309020f54758448189de13f475e44798b563f5c10144118b92171c507426988220c044ce42659d8609941348dc088df037442543af875e49c2224cdf31d3638bc740837f058e438a1b0c7bf06c21bc205ec6dd0179111e14e8a46888b1ddc328441185f61bd2203c5d70d4106d62ec81b486bf011c1af43bf832e23ba144c3990511))) (q (q (ReplayFast.packedGroup 6 0x5c73780d51c7e066c78e81bf1d2605ec03340d5837e3a4c06b85f281731efc6ff405f8df2482201dc1350d85005e6ff81bf1d2604ec361401180be0044958803a8023004478b80171cde062c0d08e93013313d478e4011802e39bc008860880bf005c0b98e6e8023004402f8e3e8023005c7378161232a004202fc0171cde00ec10b811b0132062c09e805e813305b4749408f89f63c6a02fce3f026e0b747858225242e047200bc0110076005c749814100be362c0478f1d01320fec27b8f14813f02746ff40999d2602342098dc6811f023c02f8d8b002e3a4c008821707f6069478a8e3f0b7e47fa047c0171d2600ec0a08dc70d863a4a02fc18300be005c0088e9307f202e478a405f802e3a4c78e818300cd005e01d80f9027a38fc02f8dc703260644785811d0dda1be4047813d02a6005c32f405f807603e471f813705ba05f46c5805f1e3a0654112875480bf03e471f865f093a0f3a008c0111d26023c01d8f1100223a4c02f8e6f01f238fc09b80991e3a035404f8f1a81ab023436a409980763c440088e9300be39bc07c8e3f020a026437886d90326371c06a90f4813f00440c08e92813303e471f8137023a047c7858467032a3c72008c21700763c440088d8b013201340ad80dd006e427204cc0111b16037401b805f007605047378f11042e3c6c04c8dc7242a43d436b9129047a3c7a04cc0111b16037402f8e6f011a00ec0a08f11013238fc36a82e51e3a06a47854099834a0662008c0110c5e060c78880d701723c540c28f0f06ee00ec0a0804d042e20ca02fc09f00760b74788805f1c7e04dc091809882db03742f941239c7e05c40c4818b031a362c6e382251e3a119c346409f80be3c440bc8d8b02463a4c04f815b86f60ddc78b844d1e1d048e6c58e3f00760b740918f1d0342051611291211bfd048e06e8e3f08ce048c0ce8dc724261b5c37787811bfd048e01d8e3f05ba089441f405f81f200ec16e8400802300ec16e801101f2017c2008e6e80bf03e4749803b05ba017c090c84b1bfd017e07c8e9301ae07546e3401180223c6c02f8e93033200ec16e8e93013239bc0908dc703520ce2090c0d71c7e113c31140999d2600ec16e821701323c740cf81a11b8e089406b874281333a4c033c4f11e35017e01d8e3f026e3c4416e805f1b8e019c737818b031a089478e846702461bc436c92130c55019e02f8dc71c7e004478d83b91e2200ec0828067032a3c2c08e86ed207248cc047c17d1b15019e6e3808f007638fc09b814480bf00ec71f813700223c6c1dc8f1105ba064c0c881891e3a08947378467020a048c37686f909de3c5400b8d8b030a3c3c8958dfe802f39bc046815a80233c44026803b042e005c6c5803700be3a4c07c8e3f026e004478a809906f23edc35a809f0de241147379253020a371c08e81911e15004601d805f1d2603e471f8137002e362c1dc8f1107b23c3c1bb833b013e39bc082801101aa371c0c98f1d08ce019a04fc03b01f238fc09b82dd042e06240c58dc7044a035414a835e80bf005c6c5803707723c44026803b042e050406e805f1e2a0f647878377068e37fa02fcf11009a0de416591351cde411490984f7030e371a00bc3b91e2200ec1f083e51e2a3c3c00b805f1d25005e788833b007603e471f81370022027c0c981891e3a005c737405f82820394008c217002100ee78381bf1d26017c78a80e5047e00ec090807d010a02042908ee70096085c05c8179107a39ba05cc4fd1e35017e7838237047e00ec0c2805f1e1e04840df8e931e3e01f404280810a423b9c05c842d077205b4788833b069e43ea0b6cf070076061404281bf1d2602e40b68f1b07f206662788f1c817308dc11f805f024201f478f82170bce1d2405c8631224639bc6e390f50dae1d7c2ac4185a262175c1c941219e3e0e1c1c1837d1e2a3c3c788913106820cd201dcf07037e3a4c11b8ecb007601f404280810a423b9c025823f1e3e362c0908635030a3c740d48dc703320e1c1be85791e29066606e8217043d061678381bf1d2608fc78f84f51e2e072c1c18f0f033211340c24199824206fc7498d8b01ba06642f98e3e8397085c783807d010a02042908ee7009608dc765803b037e3a4c6c580dd0c6a402a090c1bf1d26362c11b8ecb007601f404280810a423b9c0e5823f1e3e085c78581211b8e09b41ee81fe84db0e1c1be85fc83ff0374773804b2015061e0cf8f1c82430374773804b1e3e022c13691f70dae1c4c8a481ff05aa14d41408e3f02423c5c0a192f2828b1b5478e413d81f238fc0808dfe81f305140df8efb1bfe39bc08181bf027a3c5407c83750732061c78b438f871e3c420c3d0e508b21dea07cc145037e04bc07c818703023c7478b84ed1e35061e73780f908b23c5c09e8f151bfe040c2d2877a81f30514028813d1e2a03e404381bf23e211dc0df8cef09c1056e7378f1d093a056a09ecdff030e39bc08183271e0e04f40be81811b163c6c1e1911b0da5197e0c08f1a8bfb17f478a463587ba3a4a318c0dd01ae362c317d1231b8d18ae0b88d8a8c47445c6ff40afa20e02ba304c1771b1517f61fd8f108be737fc7cc87010dc2445a2efc0e501ae3c5400d8dc68b7f0de441145a586f615e61fc8f1087bb04ec6ff439399de03d41ee83930af216f4925423d847a08e4765823f1e0e) (ReplayFast.packedGroup 6 0x600e804f00a2005c01c80010076000c7178e510fa2030482286ff011206e2001c039000200ec17c801d001a150c267800316ce1fdc35c804f002e01540228ea70122137c1f3830b10f621dc22f850309820412048c05500a6013c02888050c0a0c741bf880a808b1f4424386ea80770154029804f037e0c8c3028804800701b4035806f00e220bc1858892800300e400e800d0a86133c027801700da01ac02a805300de01c408080011de63bdc001882f037e0684744803b1cd5000e06d837919ae172c17c867516ce1fd43f88fbb2042000c00882630bd617a439a8f75067a024405e836280070be414c832304e63a2412580ac8003040400e804f002e0154029805104ce0044191831d00023a9c758837f1d360de410e81370005000600e804f002e015402287d1026a06e420986ff00020a540fb82d320163ca41bc8f2e82030074027801700aa014c02280511ca238ec72685c301b60de40088323063a38bc721829f043a1c2c2094039820200e400e800d009e0064035805300de045c44941018072013c00e801900d6014c0378101022f099415980108203172401c801d009e005c0288805037e21bc967815310d20bf43e58e471d3e0934056c1350825003600c801d00aa013c207810109c6003402a80510bc213a405688171026106c7a58e5108be3d5a088c47d104d04062a184e9104d024e14e80108073015402788148033007408080190072048481b804f00aa4c2404983b10222045c483886f0ba220441f3833111c5045e02780552612024c08b82ff05fa21a2090c0390202048402a804f20224c24490809310e60bfc46f412182020074352901109d2204a01cc101206e006400e8039022f013c02a93090762255480889210a86133c2eb8629022d00e6080801d1e7a015479d804f002e036c0298eef00a2391c00c85e7008a0094037812122d6382401c8133027a107c10c81eb1da504f602a8f3b00a2391c1bc804f002e036c2398f47027a1b5c87a8e75098a14247a184ad128a11fc450413d80a24c2c723412180aa3cec1bc804f002e036c0298eef00a2391c3f08ed304320d9470440198202007402780550a864c24049888d003204844c084e910590066027805526120ec44a78677012622341cf9011123a150c267801700da01ac029805100de01c47238f3d1a1e3bbc79d80db04de09ac1bc885d003216ec6c786c507861e24251843106c23822090c2ff1201045e4b484710c6e401c49e4101809e015400e85d7062e051a056c055009e215a00ec6ab0a86007408b84df003a150c08086af0242241c339895508e224f445a84310c7248dc15c92bf01f1007608086af0a86048400e80ad099a0eaa056c1010d5e150c090801d00aa013c0df831b259e133423881770159048e91b88a0803b048c00e413b837e0594967412389be13241d5401d899e1724238801d0fe20d5c348809513b2249200ec0151fc61adc969801d0c26227c82788a08243015402786ab12fa209c26f83e7128e24c42608f7b0c7222a208fc8e7118248d443d411d80a6013c953411780da01ac0378071105d04464aa88e705fe21ea080c1010d5625dc082c98100aa013c2388935115e15543fa87f1182e3f8c082891d099a04441a9834912c62ebc42e410588e224d482e894f099210dc88083aa8203150c2678055009e1aa403c898112da405c3f88fe308e224d4808891d20ba253c1d8930881f3015402989710bba42d2075c5b701cb3f4c34340d78c8e0c0a06ac5d5142102e62a78546813b173c04e4043874e32ac0218f80816b0dc42a540a98c92027e2608482813b191c0fd853c81371324236409989a61e1c3fa82e10945023e113822b0bdd019e04d82de80bb1ca43414049816a02a2001c04901b6000a00bc0171b920c9c6dc80171b92014c6e080511b5e0c541928dcd0546004200bcda3002e009403782c703d636fa00bc05300a236bc6e0805d0e821b841f58da28023005c00883271d25005e0088e9301f238fc18c8144802300440338e6f0c5a07f2008cdff011e362c06e83dd0132371c1ff83fb1e3a3c440088e3f0202119c42040118022019c737801723c63c5a04cc08f1b160f7441d408f80ce05dc737406787ba048407280dd01ae3c546c58dc7030a0fec7878dff22463c441dc912a802f005c0c1808e802f362c06e80171cde02646ff84ff1e2a027436f904507fe200200bc17b011d00460088f17002e371c0338e6f033e3c740df84f51d25019e00b8dc701723c540df8e93013e362c06e80111e2e019c71f8135020a0fec788814b23c902e60088f17037e13fc749409f81aa004478b81bf1d26027c00b8dc701721bc43b3818507f60e3c78740b980ce02e471f40d580ce38fc0088f17002e11746e3409f89fe3c52008c1bf1d26004478a80671c7e04d404f870101ca06e204fc6e1002e371c0df8e9300223c5427b8f1d033e027c7374011837e3a4c0338e3f026a005c6e380110036053c6ff8f0701aa3c2c075811681ab37fc00b8dc703523c741fd80171b8e019c71f801119de3c4423387bf08561bcc16387171d9647d40f981eb0f1a3b9c38681c905a60804140852907ed019e6ff80171b8e069478e81bf1d26019c06a84f51e2d03560df8e93002205242ef406780ce06fc7cc8e9280cf06fc74980171b8e065c4228e6e802f)) (q (ReplayFast.packedGroup 6 0xbf415f864307a1034e32084311fe61f7c34385710aea41ca035c0db0c961abc80284cf206e0be4153806b1f3604f406980f9029e0afc0c2817902be27a44cf817113c9061632584e3200905e64f789f5134205c631b92da82bf01ac153864b0d5e401426780db01a603e40a78f9b206e0be409e815f135627fc3928431205a3dfa0afcf9b00d60a9c32586af200a40dc17c80db027a133c06980f9029e0afc0af86390c6e26da0afc5b725b2401c12489a2829f27444ee89d525ae275c13a89d281a7036c32586af200a0a9c069413d899e192c4e6899b138226fc4e38249098a18dc2db908f25b21f7c30e82b51ffa3dfc28b89c481b71abc3a48013802613340af40138d5e0ac415783250026036c0b0866e806304f40a7402b8fae17fa009c0830d5e0ac41578325055603dc0b0876b0cde15941ad8343005600c41298012814b19e43b1401588fa0052033c0a500cd02862d080a082db12448ba4169a1923fb411983710922177420b828b041a1954220807b23c1021e33e808682bf0ac4157815f02c3125c24c801c82bf1abc192923d08a1056e5668b4509622a4a0a7c549137e0bfc4cd414b9e6e0b3c78041498efe3d1a0a3cf43109e3cd20a2c1d7044104f61348548827726c417e89bc8217042c8cb40a38d56028a071c39d0e4102ce07180b281c3038488c40f58b820d648c68cab074e13341f8900f01ea0e6c00e849908ad04d6141906c82671934357855f0cd1048e3f387f508b64022090c9bd03c6265a08fc3a3074a1ac208ec45122ca115a08bc0690852031c0da8ea30521045626085268223267408b8a830222045c541811d15162a3408f87df1ede045208fc11d1516045c541811f25d62a1a08fc11715062674801908f25722a1208ac115151e134c80b8536823b045c541899d022229ac5468115151e134c08e863907c6190c538411d822e2a0c4ce84bd02be2a142608a8c822f267408a8a8f151a29ac31c918315462a1208ac6ab0c961f744ce4111a58e2a12087d2ef163d041630b84a2802f005c74b8e9509e63a62080d34b176e13445d1405386da014a07cc4dd247d03be1238270814316642c880ef0141036e158806880df052403740c182920eea000c0010c0102f60008846815b00041f640918002070a045c0010c0502260008336810f00040f84033800200ca03bc0010f5501c600081c480df00042874069800201a2036c0010b3901ae000852a80ab00041db4053800205a2028c0010b05013e0008556808700042a0403d800210fa01dc001055100e60008532804b00042424021800214ba00ec001010d006600083c4802f165c2cd8f2c802b3e6c4cd85ab0bc201dc4df82f909ad00363da8e9e80071724087400188e2000c01e801d008600340018641007a000400c841900da01ac027806f00e2253c4a285cd202e1fc43fb86b70d72048c4a386af2022005c4868015071a008c2828941091a1b0c3c9811e801b000c0218641004210c400680392022000c32080190cea009402287f3115e0ae414287a912c500e601080030002095448e904f0f121fdc06586cb05f200e2006c0430862000c32080010832130401d8ff3091a1db43c78505001a133400184c10002006420c804f04aa1abc00b84130d86022c3de8fcd0b9a2452006c4c10002106400184310c823fcc3c7850500761234244801900aa013c028800d0d5e01143c186c31ba2117c6d54043807a00642388003125624d4492901709821fc47f186b70a4d008623888e3000600f400c88e7120200840b5901723063f4431b88df11da1334995403d809e014401e81bf02ca137c0d6403d8006010c1d8803d09aa006440f90170fe23e0c35b921b02a6204420587fe808b135434585551051010e26484b7105900f6830847109be205a01dc5230a0100e608e888c80473de4348401d89aa134c49240198bba015402990b48007000c3578001003203e40358071085a260400c897d0a6a000420c85ab003a32ac4b48b6526da1f0a00ec02500de01c43d4856e80331aac001c0030002006402a804f06de108c23e8f7d102620b440b82bb1035006600e801908fa20b200ccf7d003211f440b401980020154027801906de014472c80551ea2119c20c845f0a021e4435b908f1ed201b400688430bb601ac029806f00e2044421184e9004625144a085650a7d008e01188128033130400c8843165e137400a9011128d006602880391caa13ec00c8e2e8073130401c846708be3d8c2ed867b00aa014c03780710bc2137400a894520221fbc021856e807301540288f4d09f61aec00cc64b022a1832006c05500a21c12001c00d0002000c4aa8981003200e426080551ea2014472c8d570832134422f8f69004624841fe80428073130402a8f5100a2396420c8969211e1fa435c8471127a13443ec4019916a0004035807104be260431c80190006255401c8001083213349528921069219c482040398aca006200ec03d00010066001895513021304000841912d216c484787e70f3a0064490901112fa2d9407c4019930225542608969211e1f7c7fe905d001b11c449e4003a0c201b4037806b00e2137c4174001801a006400080030a86133c413897712fa06fc967813b11f6054c4a384c10f0640a44654003803200340008543099e25f417c8827061623ec44487511195) (ReplayFast.packedGroup 6 0xd141b4817d003a085c18c832b21460184007806900663c847038f091b1a3d143478f3901be1e9a019c1bf0df600c42ec879301e60cbc02a400f829a125c19781c7063206fc85180a302e608cc37d8181064e02b41a28369001e007419591ed006608e402ac1f91c323cdc1d4862080671d6433486250226079c02a81d1249200cc06680a080ab0f4c2f281ca801f06040e3814d092e00740b7800f05120d1408c840e801f04ac0a681c7064e003c071832f022d003e0b781bf0146125c0a681c7003a046402a86fb06320c9c851800e82df06fc0518497029a071c00e811900aa1bec18c81a1091e47340b781cb80623d1a0d0c1bf0632125c0e3814d003a04ac08c832b05120d1417185e5081a47ac017843b0b4611541478fcb10d504ae0e3814d092e007418c81bf065600a409580d1040a093c92f412b838e125c0a6801d023204ac1038345081d04ae0e3814d092e007418c832b051a0c9c0df802d0256028c08c80550df6003e0df832b0062003a02ac3b500aa41642c781ca8233028c0df817306d1028e08c8319037e071c193814d003a42ec355864b014610143a38173034104661ca8319065e060408c41a18a2e0684264900d22c607ba08bc2150c9a19a206ac0d5142900ee4d889d7060a262201ac03b092200d44d5803b022e199416e89dd139a0afc06a8a1505fa190c4fa84d50d961fcc39c82d703ea1ecc9334035822e26ec01d865d13ba27344ca80d5142a0bf48b7803514221e4c503411793ba035450a89cd05fa00ec24889f509aa26543cf916f204628443fc86a70266283201dc0d5142a00ec4e682fd13b900ee01d89cd047e28344dd86dd01aa285431f8675069627d426a86a70fe61fc47f1810713fe10c482e8409047a27a2083c4c908a100ee01d80d5142a08fc506863f0a9e15ac1c8839b14223f3c99e87f524ce1e748af89e909260e9c1aa867e807727344dd803b12de035450a823f141a01b412586a680db27d406a84d5142900ee06a8a15047e283416e82eb13760adc036854f0e7626ac01d81070fe61ce416c410785d6035450a823f141a173431f8fcf0d32284407b854d020e3eaa01dc03b01aa285411f8a0d0c7e092c7e78a110bae045a036c9bb01aa285411f8a0d0c7e01b45088fcf04971fc47c1899522b62772036c01905d610a4036423f8c9a199c4dd89dd05721574503863b0abe28442d4854f01aa285433a89cd0c860bf47e787f50fe6305c142851f085e0d2422941e583ca144a06ad0b702ea01ac7cd83170d360354008423d9956281a11bd237136508ce26484b484571e2c3f5811483a713140e94227884249fa084c2d1139e13544e140bb848e042405d82771a061c9204fc645013d089620c80e4815b1934056866884430a5c820421f87d21fc430c901d05e5086630d86171eed07e619781f884170c5c18d80108403091c2dc857709861d3c3f393130c2a42e20ffcfe30d6e04520fec03b067107e6195801083ef13142608b0883d33e740a241db8c7218dc55d41d78d06415c31c8aba839b2bdc5a281cd168e190c0f48b3f0c6e075c0f58b3d03ee05ac95e81da83ef2d140e68b470c8607a459f863703ae07ac59e85c90aa207dc0edc1db012907de22c8f89097a423c38187e70eba14e20ebcb43039a2d1c0eb8ff5022227440f9c0130d5e0c2c06785f50abe05fa0ebc1e9167e2d143f886b7211e12f480181d7167907a60f48b430bae07c6009878483d32d1455b8639039a2d1c32181eb03d22cf20f5c4d309820f8a0f4c1e90e7a02520f4c1cd168e2d1455b863903b70af425e81d7896e27420eac30b0bf5073623e89d0839715a40f4852c839300ec1468042838b073c05e8fff03b5070e4da89d50ab627120dac1a3025106b67fa89be834b04444d6899b1332156c4d541a18cfa110c3d14015802a067e0d08a3309920684519819f1f1228c20d0c987147a134c51d84c1033e28c421a8a3b09ca05b451b90170fe23f4435b8a2f211e03d41e3419f947a06840cf8a3283432a8c4c3419f947613047bd8639143d005651d806b002a28e20cecd950942375a06dc9ff1402275406d89c483372c742688b26833310742a985ec826f431c0c5410789b243e206ccf3f1e8e13d474f40d78b9e0924130867313962124410882513720afc0fd86470c721f1c39b84bb00e61d3c3a68137044e3eec81090b104f61c9c06b810701b211941be905e832f14349ac419582ca486a0c9c5d1048a078c2da850b0cea0adc32183010d321fd43f987f9182e15dc3d88739081214948638baf067e0b6c2198383069a1d6c08f81f90399064617e879f1f0a1eba04cc5ad0131058e33a8f6f213e1b1a064c7610bc501260b180c9009106360a289ca82bb39e47568e151eba0cb40ae884a80ef16549714043824e179403b829308ea11ec128804280cf1794033418b9656043e0c5810f1659062e23e89c681cf039c79941899656043e57e81891616043c31c8aae8313271c2658b1f09a613041e387a121d229e406987df162a3dbc7b290171651043e4e390410fbe3dbc7fe8aa3163e043c8c184d3085e2c5480b84e502da2ca209ec13d09aa2a5a0c3c0690c150616272820a81330e8425f841b251202620bccd71058e36120b8d35326ae2e320afc0130d5e0ce20a7d347142504f654f84d1153103e62da86a081b7)))) (q (q (ReplayFast.packedGroup 6 0x6d202fc04b1dea3a1c03081a3009a3bc4068802707e613fc77c405b80ae016402f8158808b41841df80608073219c01c88b905fe235a01cc86706020bec482400980ae016402d8d7d1d221fb40048e7e806f02c4984402f895e1a22011cbc114d2078c57a401393be26f44cb86390ba50036009832d064a25bc192832d005e011401b806f00fe133c14c800d0a9e022407e80f50ff50036017804506560c5c192832d007200dc037807f09be133c3378625011e022c04f80970b92133c34887f50f3a122426f8299001a10642f8802301fa12f483c409f969e294c0c88b1a812f2d5c52b8191164900361d3848907b60d7433f802b099a0032045c5c90d221fd43ce8299260a022c0ad408f8c86190458d40898b920a1c3e287c10ec23dbc34886411f1a2b5c52986b3218e2e6203fc4cf00fe48dc101933b0c1e40243f88fe309be415c26781d301ea045456d407f8b56133c14c87e70fbe1e747b782872012153c31e866880df00dc01784cf00da00e41968325053201bc580801515621d2c03f87df021e3dbc359882880df190c0378a43157e16e43a586390fce460438f857f0b9a3ef452f86b316b901be0c8855b144d01b659a8a6503222da201bc045065a0c9403786b30c9a025c0478039065a0c941958037178229a457a938501d100de01c8089005e0cb4192829900da1e443e1809f0fce1f7c38f8ffd006d027e82b923715d500de26780a1048e096c04f8259006e259c57581df09ca137c31c829b17362eb40aa84c1200e1eec08f90270d92488204fc07f09ca137c56c809f15c5028627284df14aa296404fc4c10f7619a42be925a80ff18dc03f408f808a00e404b8089065a0c9403786b3062e0cac14c8f73148e2db4561890516c249640f1806d03ae076c7698ecf1d0209c43e187e7060e05042bf871f0ea617c40cc808f226a095a04bc039065a0c9403786b305322f245df863714ce44740778b6a80df00e4017806f14be2bcc5338b6b0572025c26f8bb6812f2f2431c84c1217a139404f8ba280df00e403780898b5616bc534406f807200bc044806f00da1dd404b84e509be028c2be85c717662ef45d084c10142415a051c299007200bc267832d064a0c5c2f885ef260a10640518a6317662ef45d084c10456415c39187df1ffa1eec2c28fbd15e1028e2a7866f091215445cd8bad170a1914218846b074e11a408d835d0cfe07a45964097805e137c192832d12de01bc01c80970afa171c5318bb31742130487480a19f7e1eea04bc325065a25bc037806d0eea022401c802f099e0c5c14c85ef260a153c3378669091218f4655808b16222e0404a8f9d08d6046c0a2406f8532022401c8bc70b8e17bc982806f24c1022601c802f065a0c943e287c30ec23f8c0368097011225bc5d2905d09be2ee204bcbc7178229a41c48af4811300e4037c0f5171901b635b8039005e133c0ff9057246e080c2628aeb15c641ec5674045807200bc267832d006a01b4037804501121f0c35b81ff20ae080c5008a09098a41ec11b40898072283c208832d006a16ac1928317053217bc982854f0aa227ac3378a09092248c48518fa3028a273a022c32d006a00bc267803900da01bc2d58325053202243f387df0f3a3dbc1438045202e153c4f884910cdd0226196803520ae48dc9ae89b701ea26ca037ca5f1426405c3f886b703fe415c4fe8a0520f64d744f3406d865a00d419286b300da16ac2d88a0480db01b419683250d6600d401784cf053201bc4ed808920ae275a044c7e70fbe1e747b782871fee15542a7916880df01b419683250d6600d40378637078e28148b7818880df01b41968035064a1acc01784cf05321a0c5a987e70fbe1e747b78f8b0c320224143854f219201ba044c9b91326281403fc1e301dd01be34e8555138501b601c832d064a0a644ef8997006a1acc5048637024203ba01ccf9b002611f41968317205600bc192860d108610547ce818c805f0cb418b86a3062e0cb4050802f00720aac0e58051a0c21bea01cc02f014200e419683170656146c7fc90a3025e194437b80d90376060c1dc83a707be404c37d803104c217946ae827f033900e601780a1065a0c9418b832b053200e403686fb00a212e2036c149139a272c4e789c3008e16ac32084810005014637d814f09ee13c40238147028a09f409a806d076219f414c84790b8a10448c985150d660f7c1de4047939a273c34f89c280733a7c7178e9b02123af2017c01300720cac18b802f035e05dc0d980ed01420cb41928097028a05ec1ea91ed014601441d3806f0c4a12cc11a9231046a085c22480e30e8603746ca8179027100e61958317005e06bc1968038805f0284196832b005e20d401cc17b0ca100be18b832b036200bc00980a2805f0cac18b81b101420cb41928039025a00bc01680ff021a08bc03f81fd0eae203411a80890cd218f40568047027a1dcc08081c1027206dc0cd82fb0175011e7a38f371c323b840a5804680ff0cac18b81b1019e01fa01cc32d065600e4079c5d7084e161c37b40e39e6e0ab476740ad9cd639c46f28e751cce0874167913c8147033c38d40a1865a0c944b7406f81f60acc037929480ab2d642608b6c806712ac509400f837e028c197818102e608cc1b486fb1aba06fc051814d092e05cc11986fb03020c9c0e3832f015a) (q (ReplayFast.packedGroup 6 0x2fc07185cd004212f401880ed1032263c29d85b90e960b243f389f901df1e7406a40ed806a02fc01882b90ab618e428e805382a6174c00a4031806a0084071863f0b9a00ec05f8639131227541eb85b9251e416a010c0e3006a02fc31c868b0d0a1f7c7b78fef0062038c01a80bf0c721a143ef8f6f202e03b41d8867d099e17341c5863f0a1a179401085150b4e014c4e9898d05721cac2e9842f2409014e39e80ec80430ec401a86390d0a1f7c7b79017099e3e2c121824f04a200840a9849513a6014c01a86390d0a1f7c7b79017099e0ec412782510042193c21e92bb22ed03b601d868b01b5038e01a80e3017d00ee01a80bf0c721304269918303fe1fc480b803b01c705ac2ad89c8807700d431c86850fce305c01d855b22d2153c2ae8137002900ee01a89d325ce15742a7803a817f00d405f89b70c6e26c45a989ae817f02fc06085c9135e26c4966898481ab20741ac808e806f10dc083403581aa2734321803513ba0bf47e787f11f0626ec8ad8994806b015c01a4005806e001206ec0f3000903660f9800481af1ee400240d382be0012068c187000901ae0358004819b04cc00240c18f26001205dc839000902c61fa8004815b20dc002402980520012053c1f10009028e18f80048143181c002409f880e001204bc58d0009024624f8004811f0a94002408b82fe0012038c0710009022635f800480ff4ba4002406980d2001203cc079000901f6975800480df4844002404f809e0012036cff10009018e3a4800480c303dc002405f8aca001202dc55f0009015e357800480a31764002404d8bae0012025c5bd000901162b68004807b10a40024039884e0012019c60b000900b62608062805300340484007800e1cfa00bc6730e9645f43ef40058066001498b802c800b00b424888a5005a00cc00b8029007a00142b885750b6e16c402280390982134c85781ff0fbe1fc47fe81050d2100164b784911512153c1a48017005201345b58af30982453c38187e700721dbc920841909ca0014188804b0b26049c085831b15520b040ec9250809b124421a805102a6005c01484c109a61a042e6804c80a31244544854f069210d400b802900a22afc2608703008a3e443e9850880a3005c01486390982134c34487df1ede405c026d2fb14bd00f60168033007a0612025c02903da007c59b403d806600b401e8329069500f61ae81bf0692124421a80290a9e198427292fb0e22297c28c80f50ca212f437b8419007a1f9c86c90af008900f600b80290ede408492086c1171500ce0168017093600f40198435099e05b450586530052424c4d480d713b500f6014801703fe1fc4260802d007a284c3718062807b276c01480170456408c90f830d13961c944d4402d802e00a401689f309a2130401e80d3142500f601689db0052005c26081751f360be44d480a7137100b623e802c80732e2c07a8bbe805b005c0148673005a2e8c2188039171603d45df850b0c6e400c3ef8af322fa2cda01cc017057600a2016c0170936040401484c1005a3dec01c8fd1163240a45a64039802e00a4260802d1ef6025407a8ad500722d32016c0170936040401486390c6e01143078017005213043098ff30fbe4d7200bc02d212e005a016c03d005a276a01ec02d142600b43718017009a00a4119815305e2133c028402d9546005e5aa802d002e012c5db402d807a12a417d802c809700f415f804d17221924951804a809b1cf4026931713f9013639e8b550e7a2edc01e80290ab62b7a01ec03d1645012e014905726ba2ea407a8b7c808b2b2c07a8ae6807b2a8c4e54039805212bc31c8045007200f2022c683005100f601484af057218e401e85d3008a2efc23e8a04808b091c3f2872f0fce1c7c15c863903c60b2441882cd207e01641999118807b299c23e8992807300a431c868b16a6062c0cf80290c722d4c46482c8805b2a6c7cd8bb68053284401682f916d200a4187830b17922a9c3a88b34805b05d45e4806d005300a4508931108fa2f22014caa31421009e0a98232802f11f44fe4009801a0ce2003c04b009a41840038ef107f6002406780271d0e20ac00b8818804f012c77a804d00963bc4669806109fe3be478084750181005e025818109823bf2004c04b000e01840048eed00523a1c0c78027002d00a6025800700123bb40228e6900b6009c23e8038804f200c17d8808802f063c4074009800e012c03081a3009a3bc41fd831305424394097807b00bd001e03080070516009a003c007019e455423e8007019e03140048061009a08c4850820f00720dac79c4009800e033c030818f008a00e402b8e731c0e187c5b18e9c800f0184004806f000e41a4016810d02da4642003c04d00123ce4037921f007203340308e0f1e4e001c8a0803d02da3e8c76c82c70051001e0268e0f000e015c02c801680df01340308e0f000e015c02c90e5002f48347524009808a01841fd801722f604bc872813121460204016820d045e09848fa8008802f100c1fd8061008a422c23a8fa3002e00b41178215245246441308009065e19ba014c13b112d0026004815c802f100c1fd908b1f46018423a8045212a41a4094815d0102084c13082830013118417b80170306002427f8d9306ce3b6a013c1a300de03440148027076608540b4813080df01f403d820d005a) (ReplayFast.packedGroup 6 0x3cc0ea82990ed2033c185800308320d447d687e324a21334426401d801a0c2c00e80850ac617ea00ec1bf00b602dc185844b04864a740fa870901e6134c06785c9003a1c84104822d0a5a1b6c04580fd0fea1fc420c807120423e0c0ff85ed0faa3f0c0328027119a234413c818a816f02dc212927281e7033c2f2830b037e139409281b309ce089c0e4801c80b7172400480f31eca3e440a984d3094e086c7b8805a81e700241d087fb0b92134c25f821b20e603cc5a7824714a503ce1d0867509a612fc10c90730ae62c6c17e8b4e81170e9c045835080e3134c3e187c103fe01c2073c0e71d7103b607680f303da03da068c0af053a040a05ec00d00ae0bac06880330cca071c2634053899a02f2011c053004501560298054826b014c09e413380a60702098c053088d00ae029802a825f014c108412d80a604e2095c0530889002e029800a8253014c373412780a6254a090c0531165047e0298a468237014c5e0411980a62ad208bc053166504560298aa48227014c448410f80a62d42086c05315b10426029893a820f014c49b410580a613aa081c05314dd04060298b0481ff014c5ac40fb80a6241207bc05315c503ce0298a9e81e3014c5ca40ed80a62c9a074c0531671038e0298aaa81c3014c5d240db80a62db2063c053178d03160298a688183014c5dc40bf80a62bd205cc05315e102d60298ac2815f014c51540a780a62872051c05314b102760298a548137014c5b0409580a62e6a049c0531541023e0298bac811b014c575408b8fc641ba044c4c501c900d620d803480fb091c1248a1a80f3189c24c849700f21ddc0d580c50476034203cc1bd064e01a43ac40719f1a454202ed089001100de01b801109ca0c44004805300e21cf40088bb907422db459c82bf0236139432785ad086a06140b6835d178e171c02e82c3260a153c14c866d00da0ba42fd802b013a2aaa02ec5c70a1a19e43e1805d1ee901c624880378022014c5d28aa3002200240298b6d177205c401b805d848e29a201bc5ad0742106c82e87870ede0f241a48b6d0cf200dc2bb84db0a1a2f045e3855d0ac214c42c491f524c500de2d683a1083641743c3876f07920d2421884d1167219245b682bf0b8e172c0788bc715560c2c57a81cf0c760fbc5e04009806e00240298b8c8013004423e81cd0012004401b8acf0c720ae491b87df1f16293c2e9915b02a601e402e8037001216ac56781cd246e004403887df1f16293c8ad8079057218e42e98153037e4aa45c080a9162101c601b82f9061601c203cc0370bf100260e6803700120afc5884009806e0024567405d9f220252004c0570011006e166825d207e040c04680ae8013004401b81bf00ba002416e8a4f001a01e42fc80c100362e1425e85068037002416e8037149e003417482eb01822e1407485b30a0e153c1a48171011600cc00d908280f318e40ab817109f20594332807f2435017631c803705f20c2c54a851100b901c692a8a94808f01340534037839a00dc023855b00e2017c563407189a6011c0e690290fe207fc01b4047808e073401b8aad0c7200440df807103ee2c24857848b1ef6134c3ef8a73012a3dbc7b29017161901c6008807109aa4b1c04a4071806e00440b2821f075a0be49548a7280bf2a8c008403780be00da036c667064219b202fcb0f00be2b343218fcf0fe23e0c03681cc806f00dc5bf8b0f00ae018403880950c9e0d2c248807d086a1d140f2407180be032c3bc84d300ae190c2188089170e01e4353405f85fa073201bc037001a015c56680710097012c02f80d680e32e0c02b800d011e01c4019408f9706015c04980718a9e01c40478a4c8127015c01e8039003218948808010811f03a40e64037806e124404a85550fe23e0c04740798fe23e0c03c408f961e01e656681cd05fa01b68ad8a4c80d71a7c53a87a115f1016e34890170d5900c602d803100f1014e23e8010808f073415c87648077076c0f54035827e0382013caef0aa22ba2010c05f014500460088175004200d417c830d004e260c4c492f500d5009e186831705f200d43a587df1f16456c03586ab01260442010c98500d63e6c0ba8999053a082a009c3490b3d004601a8021137a00444e782b70026054c7c38021139e004401a89bd056e009c0094011804200d44e789bd0c720adc50084c1132e42f405489f7007600340088021006a273c4de8639056e280426090bd015227dc3f38c170c9e1244023806d0cce25bc14e855d0ace0c5400c89ad018e17949604047937a282438a90c6807700844cb8035140213044de90bd06521f9c60b803b141202e4863403b806a00844de899700ae0ca42dc8639016a151c208854f044203d44f5403187f200ca010c68b007600c406d8031006a02fc31c86850fbe3dbc010868b006a069424581ac804302fc0108031008e00d431c86850fca1f7c0298989137e0adc32192bd13a613540b1842f0182275c26480c880a702fc01a855b004200c431c86850fbe3e2c7b783b1257a270c1c5857f01361252023c0350d161a7c95e89d30ab6011a018c031006a12f405f805313120f5c3a5905b20f61f9c3ef89d7182e3dbc5d78349099e26fc7fb808e80a700c401a84c5017e18e415c8053131615142e94053857200d42ad863900a64032018c0350076070a010c03b006a))) (q (q (ReplayFast.packedGroup 6 0x5ec0058061001a0004009865700f2144a009c003001a12f426684cf001216dc24481a9044a02ea002c011000a000c0df800d013e0374027801902a2034c337876b03460082002c01300161334008801700360054001800d014200cc02681bf00c2059c3a280050cb60ce200dc003037e00f401c804f003205440d380d28027005c001800d00c60472000c01100be0004009801b172619041cb8ae100062d5c00980d90039006e0018b57009a003400d802b15c201bc52b8bab09220bb2000c01f000600340df84e501ba027c000401f8006004c269800d00c6002402680230d2e007a011c00301b200aa00fc0d900de2c6c52981910059005e001800d00950056229800b08ad004e00180470006004c07080572152000c02b801301c2046c1a580e9017e0adc062854f0781004e08d80230026030405f80c5002e005433c80da802f000c02b800d01d210bc26480c901b61d343cd872522b6054c07182f924320044028808700fe030c01440158006015c00680e90c92116431d82b70a161c1c824917d182e1d3439690c7007e153c16e866f001e0ce417c915b01b5004e00180e9017e18ec15b80c50b6a142c33b843122fa1e645d7834900ae1f6c32681e7018e13340cb80088007000c00980150182009c01b40158026000c05f80c50026000c06d80150006004c00b80e1086218ec2858037099a007c05280e8803f091c00a81e30b521c743a6825d212202ac0a9933f0021005e02d8013000600da00ac013000600dc07a811a8027000c00f8013098200542d5801700910056001802f004a496400f84c10b56047c1628014805f007c00180130076130401787e70f3a3eec38f80250b96005c2d580d1015e02347ec9305048a153c2a880b90c9a47e40fa8034807718dc31c808c804b000c00b80a70026024c53681030226007c260802f05920442009c003002e009408f8101016a04c40888639002605ac01d87e7246d00ee0fd850d048a172c00f85ab0e3e3eec2bb80358f2e096a009c01f0aba4224004901b0fce1dbc38f82f503ba004a012c01f0982000c00f8017004a184431c80d10232040c05781290b9601cc100805d0075009600185ab002e04ac34487e70fbe1dbc7c58035004a00ec2ae801323ea1eca01ac0a7025e4c4a012c5c70a1a007c2d582470aee03d40044013803e48c429880130011007e02f80170b56000c00f4017802e0034008801b837e0c2c06784e5008606ca00bc0030022005c26084c50012009400d84cb0145009626580f68037000c2d58011002e1314004923709961f9439787e70e3e18e4262800909820154093824705720a6c164801b0f2a023a00bc0030b561a1c3ef8ffd1f1601ac00b815300ca129407b80ff2122028a00bc06b000616ac34387e90d721f7c7c587e70e3e004418581bf001a098494d844b048601b48138071002e016407d81090242049c0dc82b922b618e437f80a90ea60c2200bc071000616ac34387e70e3e1fa435c8011001a0c2c2258243037e01ac94d806d204e033c37493070fbe3e2c3f2872f0ede005c083810f021a03c403282b90c72212c12082cd004a088c0a0800900ea402c1c080e4804b000c0868639021e0ae416681e30f52025200bc003001a0c2c06780770e12019c94e810b0dd206fc00b80f7057600240298025099a195c4304017801a0c2c2258243000616ac34387df1ffa18e401a80ff08621eec2c08017020100d62d586870fce1c7c3f486b9204e1f943978633057200d40f08075070a039203ac5ab083a217c8558141048101c6008800d0616033c03b870900ce1ba40df929b0b561a1c3f486b90872140c20d848900a6002201ac5ab0d0e1f7c7c590910fd21ae43f3871f04ba162c2378439006a140a036c0af023e02740518639057202a400a406ba6060042032c09d021e42440864049811a062c04d82c5012500ee2d5800302d6045405c82c5022d007e07680fe8007017c0018049147e007c2aa87f10d6e000c02f803b00921d2c55c401f8092017c00f80031691012600f805f000600ec2d585c9009218e403a855b1625012602f8003003e00ec2d585c90e1e2b4451186410aaa1a7c07c87f5097a074c0778ada803f012417c801f230e1fd43ce864f092210d4036854f22be43ac004401f80224b1c024830b007616ac0018a77003e2bea024c73d0092000c03287cf15f60c0408840658e7a10d4248800300ca2d9c8c38fef099e0eba032c05b001200ec3f886b726b9016e248843521d5012600881bf09ca033c94a800d00871ba4021403b80be000c5ab8b250b924b3452b40278996004200ec4b11539000e0088003003a00ac269801d0b92032c5b386b90ee21fd43f9879d0e72009c00485ad0d2e106c25f80990ae60f342fb930522be141438c83830c2e187406f822902861df416d88d0804f000c00e84d316ce1fc47c180f5004e00b62698b03022229145af81931581009e559807d05dd007600185c90b56134c260821b024600243ce84cd01aa009c01d84e5003a1304016806b002900ee269821b0012133426081bf1ed23d04016800d0652039c78c402d8c860bf401d402780060be400ec4c10a1200b400487f101ea1adc969908f14da076c3d083c68007016c00e800300f60204024830b099a05840e24003803a0204041805b09a6000c07a80fc8007) (ReplayFast.packedGroup 3 0x44006801b008a01fc0ca80130cd20014248800f01a60c2c17c800b012e000403180d70012169c26282e7002a001c00683cb1e9e3c6475c8f331ece05041be80b28037000c002803d02c1004e001800b000a003404b80130179006625780890011002e00880030002133400485b7000a132425e8491001e1224006800b0cb2195c01982f9061610640758015825a04d402081328017000c00580050932003400a809f00d100560018005001a025c0198669002700f400c400b8006132400284910932003404b8061020a00c4009800b07f20dcc32c80328027003c00681a70cae15ea005c003000a124400784c9020a)) (q (ReplayFast.packedGroup 1 0x1244007800b0022004c06980cd000200cc05683d50cb206a41b984630161000600180050912003400084190036011400384cf0122005c00c40078006) (ReplayFast.packedGroup 0 0x18057000601840068005012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25204 : (runProg 6 (evenMask 217) (s25204,get4 s25204 0) p25204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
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
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h74 h78 h91 h94 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4054 u15 15),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R Z5035 u15 15),Z941,Z941⟩,⟨(R u103 Z2013 103),Z6050,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2905,(R Z7122 u74 74),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z171 68),Z4234,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R Z5221 u91 91),Z1160,Z1160⟩,⟨Z2238,Z6294,Z2238,Z2238⟩,⟨(R Z3179 u64 64),(R Z7410 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4416 u93 93) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1571,(R (R Z5427 u91 91) u93 93),Z1571,Z1571⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6530 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3470,(R Z7631 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4732 u126 126),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u4 Z1833 4),Z5686,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),Z6793,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4105 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z5079 u86 86) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2057 103),(R Z6118 u74 74),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2935 121),Z7182,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4284 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),Z5302,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2306,Z6342,Z2306,Z2306⟩,⟨Z3259,Z7462,Z3259,Z3259⟩⟩,⟨⟨Z517,Z4512,Z517,Z517⟩,⟨(R u96 Z1639 96),(R Z5483 u91 91),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2582,Z6622,Z2582,Z2582⟩,⟨Z3533,Z7702,Z3533,Z3533⟩⟩,⟨⟨Z747,(R Z4928 u15 15),Z747,Z747⟩,⟨(R u53 Z1879 53),Z5810,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R Z6895 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4141 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R (R Z5109 u86 86) u93 93),Z1018,Z1018⟩,⟨(R u121 Z2125 121),(R (R Z6168 u64 64) u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7242,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4340 u91 91),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z5338 u90 90) u93 93) u126 126),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u48 Z2351 48),(R Z6400 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z563 4),Z4628,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R Z5527 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6670 u64 64),Z2658,Z2658⟩,⟨Z3582,Z7791,Z3582,Z3582⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4954 u15 15) u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1937,(R Z5862 u126 126),Z1937,Z1937⟩,⟨(R u117 Z2785 117),(R Z6970 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4187 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R (R Z5185 u86 86) u126 126),Z1129,Z1129⟩,⟨Z2200,Z6234,Z2200,Z2200⟩,⟨(R u124 Z3096 124),Z7294,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4386 u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),(R (R Z5395 u90 90) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2443,Z6462,Z2443,Z2443⟩,⟨Z3413,(R Z7565 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z626 78),(R Z4686 u126 126),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1787 u39 39),(R Z5576 u93 93),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2700 124),Z6716,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3641,(R Z7845 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z875,(R Z4993 u15 15),Z875,Z875⟩,⟨Z1965,Z5994,Z1965,Z1965⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7061 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4063 u15 15) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z950,(R Z5046 u15 15),Z950,Z950⟩,⟨(R u103 Z2022 103),Z6074,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2909,(R (R Z7144 u64 64) u74 74),Z2909,Z2909⟩⟩,⟨⟨Z175,Z4240,Z175,Z175⟩,⟨Z1167,(R Z5230 u93 93),Z1167,Z1167⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨(R Z3183 u30 30),(R Z7422 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z424 65),Z4478,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5446 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2507,Z6582,Z2507,Z2507⟩,⟨Z3489,Z7657,Z3489,Z3489⟩⟩,⟨⟨Z733,(R (R (R Z4907 u15 15) u86 86) u93 93),Z733,Z733⟩,⟨(R u4 Z1838 4),(R Z5703 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6825,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4114 u15 15) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2066 103),(R Z6136 u74 74),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2939 121),Z7191,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z225,(R Z4300 u90 90),Z225,Z225⟩,⟨(R u96 Z1216 96),Z5309,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2320,Z6350,Z2320,Z2320⟩,⟨(R u124 Z3295 124),Z7474,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4602,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5494 u91 91),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2599,Z6634,Z2599,Z2599⟩,⟨Z3547,(R Z7717 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z751,(R Z4933 u15 15),Z751,Z751⟩,⟨(R u117 Z1903 117),Z5824,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z6910,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4158 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5129 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2164 106),Z6186,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3015 57),Z7269,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z321,(R Z4355 u91 91),Z321,Z321⟩,⟨(R Z1310 u30 30),(R Z5357 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6418,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3372,Z7510,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z581 68),(R Z4641 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R Z5551 u93 93),Z1712,Z1712⟩,⟨Z2662,Z6680,Z2662,Z2662⟩,⟨Z3589,(R Z7816 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z811,(R (R Z4961 u15 15) u91 91),Z811,Z811⟩,⟨Z1945,(R Z5871 u126 126),Z1945,Z1945⟩,⟨(R u53 Z2808 53),(R Z6991 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4196 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1137,(R (R Z5192 u86 86) u126 126),Z1137,Z1137⟩,⟨Z2210,Z6258,Z2210,Z2210⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7329,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4397 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5406 u90 90) u126 126),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u103 Z2447 103),Z6482,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3420,Z7586,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z634 78),Z4692,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u103 Z1796 103),(R (R Z5582 u93 93) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2707 124),(R Z6732 u74 74),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3649,(R Z7850 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z894,(R (R Z5000 u15 15) u126 126),Z894,Z894⟩,⟨Z1971,Z6008,Z1971,Z1971⟩,⟨Z2875,(R Z7071 u74 74),Z2875,Z2875⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4068 u15 15) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R (R Z5052 u15 15) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2026 103),Z6090,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2916 57),(R (R Z7157 u64 64) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z188 1),Z4251,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1178,Z5249,Z1178,Z1178⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6322,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3232 u64 64),Z7431,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4491,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1599,(R Z5453 u91 91),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6598 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7672 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z739,(R (R Z4915 u15 15) u86 86),Z739,Z739⟩,⟨(R u68 Z1854 68),Z5792,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z6860,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4120 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R (R Z5093 u86 86) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2095 57),(R Z6146 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z7202,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4310 u90 90),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1228 96),(R (R Z5323 u90 90) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2336,Z6366,Z2336,Z2336⟩,⟨Z3317,(R Z7478 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u91 91),Z4608,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1649 96),(R (R Z5501 u91 91) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2610 u122 122),(R Z6650 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3568,Z7724,Z3568,Z3568⟩⟩,⟨⟨Z755,(R (R (R Z4938 u15 15) u90 90) u93 93),Z755,Z755⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5830 u126 126),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2758 53),Z6932,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4171 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5157 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6210,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 Z3036 121),(R Z7282 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z328,(R (R Z4363 u91 91) u126 126),Z328,Z328⟩,⟨Z1347,(R Z5382 u90 90),Z1347,Z1347⟩,⟨(R u48 Z2402 48),Z6438,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3378,Z7536,Z3378,Z3378⟩⟩,⟨⟨(R Z595 u74 74),Z4646,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1736 u42 42),(R Z5558 u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z6692,Z2667,Z2667⟩,⟨Z3596,(R Z7829 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4967 u15 15) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1950,Z5962,Z1950,Z1950⟩,⟨(R u53 Z2821 53),Z7018,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4206,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1150,(R (R Z5208 u91 91) u93 93),Z1150,Z1150⟩,⟨Z2221,Z6272,Z2221,Z2221⟩,⟨Z3105,(R Z7352 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z371 68),(R Z4402 u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1470 u30 30),(R Z5411 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2458 48),Z6498,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z680 78),Z4708,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z1808 103),Z5674,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2721 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3677⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5024 u15 15),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨(R Z2883 u64 64),(R Z7079 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4091 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R Z5059 u86 86) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2030,(R Z6102 u74 74),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R (R Z7171 u64 64) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4257 u90 90) u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5284,Z1182,Z1182⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6332,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3237,Z7441,Z3237,Z3237⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4505 u126 126),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5477 u91 91),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2560,Z6610,Z2560,Z2560⟩,⟨Z3506,Z7682,Z3506,Z3506⟩⟩,⟨⟨Z743,(R (R Z4921 u15 15) u90 90),Z743,Z743⟩,⟨(R u68 Z1862 68),(R Z5805 u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z6886 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4127 u86 86) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5098 u86 86) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6158 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2953 57),Z7224,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4315 u91 91) u93 93),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1242 57),(R (R Z5332 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z6382,Z2346,Z2346⟩,⟨Z3337,Z7483,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),Z4618,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1657 96),(R (R Z5508 u91 91) u126 126),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2634,Z6660,Z2634,Z2634⟩,⟨Z3575,Z7779,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4948 u15 15) u90 90),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1924,(R Z5837 u126 126),Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R Z6945 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4181 u86 86) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1098 u30 30),(R Z5171 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R u124 Z3086 124),(R Z7289 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4368 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1364,(R Z5389 u90 90),Z1364,Z1364⟩,⟨(R u103 Z2438 103),(R Z6446 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3386,Z7549,Z3386,Z3386⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4676,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u106 Z1755 106),(R Z5565 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2692 u60 60),Z6702,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3620,Z7837,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4974 u15 15) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1961,Z5974,Z1961,Z1961⟩,⟨(R u117 Z2836 117),(R Z7038 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4222,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1154,(R Z5216 u91 91),Z1154,Z1154⟩,⟨Z2233,Z6284,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7385,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4407 u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1553,(R (R Z5422 u91 91) u93 93),Z1553,Z1553⟩,⟨(R u48 Z2465 48),Z6514,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3443,Z7624,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z687 78),Z4718,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1825 4),Z5679,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3722⟩,⟨⟨Z928,(R Z5030 u15 15),Z928,Z928⟩,⟨(R u103 Z2008 103),(R Z6030 u74 74),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2901,(R Z7089 u74 74),Z2901,Z2901⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4055 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z5042 u15 15),Z942,Z942⟩,⟨(R u103 Z2016 103),Z6054,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2906,(R Z7123 u74 74),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z172 68),Z4236,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,(R Z5226 u93 93),Z1161,Z1161⟩,⟨Z2239,Z6298,Z2239,Z2239⟩,⟨(R (R Z3180 u30 30) u64 64),Z7411,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4418 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5429 u91 91) u93 93) u126 126),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6532 u64 64),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3471,Z7637,Z3471,Z3471⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z4904 u15 15) u86 86),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u4 Z1834 4),(R Z5696 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z6803,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4106 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z5080 u86 86) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2059 103),(R Z6122 u74 74),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2936 121),Z7188,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4290 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),Z5303,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2316,Z6344,Z2316,Z2316⟩,⟨Z3260,Z7466,Z3260,Z3260⟩⟩,⟨⟨(R Z518 u15 15),Z4590,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1640 96),(R Z5484 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2583,(R Z6626 u64 64),Z2583,Z2583⟩,⟨Z3534,(R Z7704 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z748,(R Z4929 u15 15),Z748,Z748⟩,⟨(R u53 Z1888 53),Z5813,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4142 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R Z5111 u86 86) u93 93),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6170,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7247 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z315,(R Z4346 u91 91),Z315,Z315⟩,⟨Z1290,(R (R Z5339 u90 90) u93 93),Z1290,Z1290⟩,⟨Z2356,Z6402,Z2356,Z2356⟩,⟨Z3355,(R Z7500 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z564 4),Z4630,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),(R Z5528 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z6672 u64 64),Z2659,Z2659⟩,⟨Z3583,(R Z7793 u64 64),Z3583,Z3583⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4957 u15 15) u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1939,(R Z5864 u126 126),Z1939,Z1939⟩,⟨(R (R Z2805 u86 86) u126 126),Z6971,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4190 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1132,(R Z5186 u86 86),Z1132,Z1132⟩,⟨Z2202,Z6238,Z2202,Z2202⟩,⟨(R u124 Z3097 124),Z7296,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4388 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1418 u60 60),(R Z5396 u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u103 Z2444 103),Z6466,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3415,Z7567,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z627 78),(R Z4688 u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1788 u39 39),(R Z5577 u93 93),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2701 124),Z6719,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3642,(R Z7847 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z882,(R Z4994 u15 15),Z882,Z882⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨(R u117 Z2847 117),(R Z7062 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4064 u15 15) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R Z5047 u15 15),Z956,Z956⟩,⟨(R u103 Z2023 103),Z6078,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2910,(R Z7148 u74 74),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z176 1),(R Z4246 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,(R Z5231 u93 93),Z1172,Z1172⟩,⟨(R u48 Z2247 48),Z6314,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,Z7423,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),Z4482,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1587 96),(R Z5448 u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6592,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,(R Z7659 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z734,(R (R Z4909 u15 15) u86 86),Z734,Z734⟩,⟨(R u68 Z1848 68),Z5704,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z6828 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4115 u15 15) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R (R Z5087 u86 86) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2072,(R Z6138 u74 74),Z2072,Z2072⟩,⟨(R u121 Z2940 121),Z7196,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z228,(R (R Z4305 u90 90) u126 126),Z228,Z228⟩,⟨(R u96 Z1217 96),(R Z5312 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2321,Z6351,Z2321,Z2321⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7475,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z541,Z4604,Z541,Z541⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5497 u91 91) u126 126),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R Z2607 u122 122),Z6638,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3550,Z7718,Z3550,Z3550⟩⟩,⟨⟨Z752,(R (R Z4935 u15 15) u126 126),Z752,Z752⟩,⟨(R u117 Z1905 117),(R Z5826 u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2755 53),Z6913,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5134 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u106 Z2167 106),Z6200,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7275,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4356 u91 91),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R Z1311 u30 30),(R Z5359 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u78 Z2383 78),Z6422,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3373,(R Z7511 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z589 68),(R Z4642 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1724,(R Z5554 u93 93),Z1724,Z1724⟩,⟨Z2663,Z6682,Z2663,Z2663⟩,⟨Z3591,(R Z7822 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4962 u15 15) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1946,Z5947,Z1946,Z1946⟩,⟨(R u53 Z2810 53),Z7006,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4198 u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1141,(R (R Z5194 u90 90) u93 93),Z1141,Z1141⟩,⟨Z2212,Z6262,Z2212,Z2212⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7331 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4398 u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5407 u90 90),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R Z2450 u112 112),Z6486,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3422,(R Z7587 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z638,(R Z4702 u126 126),Z638,Z638⟩,⟨(R u103 Z1797 103),(R Z5583 u93 93),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2709 124),(R Z6734 u74 74),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3651,(R Z7851 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5001 u15 15),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨Z2878,(R Z7074 u74 74),Z2878,Z2878⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4076 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z5053 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2027 103),Z6094,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2917 57),(R Z7159 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4252,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1179,(R Z5256 u126 126),Z1179,Z1179⟩,⟨(R u124 Z2276 124),Z6326,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3233 u64 64),(R Z7433 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4494,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1605 u91 91) u93 93),(R Z5473 u91 91),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6600 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,Z7675,Z3501,Z3501⟩⟩,⟨⟨Z740,(R (R Z4917 u15 15) u86 86),Z740,Z740⟩,⟨(R u68 Z1857 68),(R Z5794 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),Z6875,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4122 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R Z5094 u86 86) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2102 57),(R Z6148 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z7204,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4311 u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1231 u86 86),(R (R (R Z5325 u90 90) u91 91) u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2342,Z6370,Z2342,Z2342⟩,⟨Z3319,Z7479,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z548 4),(R Z4614 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1650 96),(R Z5502 u91 91),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2611 u122 122),(R Z6652 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3570,Z7727,Z3570,Z3570⟩⟩,⟨⟨Z756,(R (R Z4940 u15 15) u90 90),Z756,Z756⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5831,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2759 53),Z6934,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4173 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5163 u86 86) u126 126),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6214,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z3037 121),Z7284,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z334,(R Z4365 u91 91),Z334,Z334⟩,⟨Z1349,(R Z5384 u90 90),Z1349,Z1349⟩,⟨(R u48 Z2404 48),Z6440,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3382,(R Z7538 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4647,Z599,Z599⟩,⟨(R u106 Z1743 106),(R Z5561 u93 93),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2678,Z6694,Z2678,Z2678⟩,⟨Z3606,Z7833,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4970 u15 15) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,Z5966,Z1951,Z1951⟩,⟨(R u117 Z2833 117),Z7019,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4208,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R Z5210 u91 91),Z1151,Z1151⟩,⟨Z2222,Z6274,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7367,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4403 u93 93),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1471 u30 30),(R Z5414 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2459 48),Z6502,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3428,(R Z7617 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4713 u126 126),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6757,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5025 u15 15),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1976,Z6022,Z1976,Z1976⟩,⟨Z2892,(R (R Z7081 u64 64) u74 74),Z2892,Z2892⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4092 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z5071 u86 86) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u48 Z2044 48),(R Z6110 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2926 57),Z7173,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4258 u90 90) u93 93),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1185,Z5288,Z1185,Z1185⟩,⟨Z2295,Z6336,Z2295,Z2295⟩,⟨Z3247,(R Z7443 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z493,(R Z4506 u126 126),Z493,Z493⟩,⟨(R u96 (R u94 Z1636 94) 96),(R (R Z5479 u91 91) u126 126),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨Z2576,Z6614,Z2576,Z2576⟩,⟨Z3527,(R Z7684 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z744,(R (R Z4922 u15 15) u91 91),Z744,Z744⟩,⟨(R u68 Z1863 68),Z5806,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6889 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4130 u86 86) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6160 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2955 57),(R Z7226 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z281,(R Z4322 u91 91),Z281,Z281⟩,⟨(R u57 Z1244 57),(R (R Z5334 u90 90) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2347,Z6390,Z2347,Z2347⟩,⟨Z3341,(R Z7485 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z557 4),Z4619,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),(R Z5523 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6662,Z2635,Z2635⟩,⟨Z3577,(R Z7781 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z4950 u15 15) u90 90) u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1929,(R Z5855 u126 126),Z1929,Z1929⟩,⟨(R u53 Z2763 53),Z6947,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4182 u86 86) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1100 u30 30),(R (R Z5181 u86 86) u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2194,Z6226,Z2194,Z2194⟩,⟨(R u124 Z3087 124),Z7290,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4373 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1367,(R Z5391 u90 90),Z1367,Z1367⟩,⟨Z2440,(R Z6448 u64 64),Z2440,Z2440⟩,⟨Z3388,Z7558,Z3388,Z3388⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4678,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1761,(R Z5572 u93 93),Z1761,Z1761⟩,⟨Z2693,(R Z6706 u64 64),Z2693,Z2693⟩,⟨Z3632,(R Z7839 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z859,(R (R Z4975 u15 15) u93 93),Z859,Z859⟩,⟨Z1962,Z5978,Z1962,Z1962⟩,⟨(R u117 Z2843 117),(R Z7042 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4224,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,(R Z5217 u91 91),Z1155,Z1155⟩,⟨Z2235,Z6286,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7398,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4408 u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1564,(R (R Z5423 u91 91) u93 93),Z1564,Z1564⟩,⟨(R u48 Z2467 48),Z6518,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3445,(R Z7626 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4719,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u4 Z1827 4),Z5681,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2727 53),Z6787,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3726⟩,⟨⟨Z935,(R Z5031 u15 15),Z935,Z935⟩,⟨(R u103 Z2010 103),Z6034,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2902,(R (R Z7106 u64 64) u74 74),Z2902,Z2902⟩,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4056 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z944,(R Z5043 u15 15),Z944,Z944⟩,⟨(R u103 Z2018 103),Z6058,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2907,(R (R Z7127 u64 64) u74 74),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z173 68),Z4238,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R Z5227 u93 93),Z1163,Z1163⟩,⟨Z2240,Z6302,Z2240,Z2240⟩,⟨(R (R Z3181 u30 30) u64 64),Z7417,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4419 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5430 u91 91) u93 93),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6570,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3472,Z7641,Z3472,Z3472⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u4 Z1836 4),Z5697,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z6805 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4107 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z5082 u86 86) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2060 103),(R Z6126 u74 74),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2937 121),Z7189,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4294 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),Z5306,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2318,(R Z6346 u64 64),Z2318,Z2318⟩,⟨Z3261,Z7471,Z3261,Z3261⟩⟩,⟨⟨Z526,Z4592,Z526,Z526⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5486 u91 91) u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2585,(R Z6628 u64 64),Z2585,Z2585⟩,⟨Z3538,Z7709,Z3538,Z3538⟩⟩,⟨⟨Z749,(R Z4931 u15 15),Z749,Z749⟩,⟨(R u53 Z1891 53),(R Z5816 u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2752 117),Z6901,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3786⟩⟩,⟨⟨⟨Z88,(R Z4143 u86 86),Z88,Z88⟩,⟨(R u53 Z1027 53),(R (R (R Z5113 u86 86) u93 93) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2128 121),Z6174,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7262,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4350 u91 91),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1296,(R Z5354 u90 90),Z1296,Z1296⟩,⟨(R u48 Z2362 48),Z6406,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,Z7501,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z577 68),Z4632,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),(R (R Z5530 u93 93) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6676,Z2660,Z2660⟩,⟨Z3585,Z7794,Z3585,Z3585⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4958 u15 15) u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1942,Z5865,Z1942,Z1942⟩,⟨Z2806,Z6976,Z2806,Z2806⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4194 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R (R Z5188 u86 86) u126 126),Z1134,Z1134⟩,⟨Z2204,Z6242,Z2204,Z2204⟩,⟨(R u124 Z3098 124),(R Z7306 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4390 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5403 u90 90),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u103 Z2445 103),Z6470,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3417,Z7576,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z629 78),Z4690,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1789,(R (R Z5579 u93 93) u126 126),Z1789,Z1789⟩,⟨(R u124 Z2703 124),Z6725,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3644,(R Z7848 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z885,(R Z4996 u15 15),Z885,Z885⟩,⟨Z1968,Z6002,Z1968,Z1968⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7067 u64 64) u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4066 u15 15) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R (R Z5049 u15 15) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2024 103),Z6082,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2911,(R Z7149 u74 74),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z180 1),(R Z4248 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z5233 u93 93) u126 126),Z1176,Z1176⟩,⟨(R u48 Z2249 48),Z6318,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3230,Z7426,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z428 65),Z4484,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1588 96),(R Z5449 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6594,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,Z7664,Z3493,Z3493⟩⟩,⟨⟨Z735,(R (R Z4912 u15 15) u86 86),Z735,Z735⟩,⟨(R u68 Z1851 68),(R Z5707 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z6853,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u15 15) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5088 u86 86) u91 91) u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2082 u112 112),(R Z6140 u74 74),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2941 121),Z7199,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4306 u90 90) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1218,(R (R Z5315 u90 90) u91 91),Z1218,Z1218⟩,⟨Z2325,Z6354,Z2325,Z2325⟩,⟨(R u96 Z3299 96),Z7476,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R Z543 u91 91),Z4606,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u94 Z1647 94) 96),(R Z5498 u91 91),(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨(R Z2608 u122 122),Z6642,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3563,Z7720,Z3563,Z3563⟩⟩,⟨⟨Z753,(R Z4936 u15 15),Z753,Z753⟩,⟨(R u117 Z1907 117),Z5827,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),Z6914,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4167 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5136 u86 86) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2173 106),Z6202,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7277 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4361 u91 91) u126 126),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1313 u30 30),(R (R Z5361 u90 90) u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6426,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3375,Z7520,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z590 68),(R Z4643 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1734 u42 42),(R Z5555 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,(R Z6686 u64 64),Z2665,Z2665⟩,⟨Z3593,(R Z7826 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z833,(R (R (R Z4964 u15 15) u91 91) u126 126),Z833,Z833⟩,⟨Z1948,Z5954,Z1948,Z1948⟩,⟨(R u53 Z2817 53),(R Z7008 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4199 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R Z5202 u90 90),Z1146,Z1146⟩,⟨Z2215,Z6266,Z2215,Z2215⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7337,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4400 u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1459,(R Z5408 u90 90),Z1459,Z1459⟩,⟨(R u48 Z2455 48),(R Z6490 u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3424,Z7602,Z3424,Z3424⟩⟩,⟨⟨Z640,(R Z4704 u126 126),Z640,Z640⟩,⟨(R u103 Z1802 103),(R (R Z5586 u93 93) u126 126),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2710 124),(R Z6740 u74 74),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3671⟩,⟨⟨(R Z913 u86 86),(R Z5021 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1973,Z6014,Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R Z7075 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4086 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R (R Z5056 u15 15) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2028 103),(R Z6098 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2918 57),(R Z7160 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4254 u90 90) u91 91),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨(R u124 Z2278 124),Z6328,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3234 u64 64),Z7438,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4496,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5475 u91 91),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,(R Z7677 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z741,(R (R (R Z4919 u15 15) u86 86) u126 126),Z741,Z741⟩,⟨(R u68 Z1859 68),Z5795,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R Z6882 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R (R Z4125 u86 86) u90 90),Z35,Z35⟩,⟨(R u68 Z1008 68),(R (R Z5096 u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6150 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7209,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4312 u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1235,(R (R Z5326 u90 90) u91 91),Z1235,Z1235⟩,⟨Z2344,Z6374,Z2344,Z2344⟩,⟨Z3327,Z7480,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z551 4),(R Z4616 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1651 96),(R (R Z5504 u91 91) u126 126),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2613,Z6654,Z2613,Z2613⟩,⟨Z3572,(R Z7729 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z757,(R (R Z4944 u15 15) u90 90),Z757,Z757⟩,⟨(R u117 Z1914 117),(R Z5833 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6935,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4174 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5164 u86 86),Z1088,Z1088⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6218,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u121 Z3039 121),(R Z7286 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4366 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,(R Z5386 u90 90),Z1358,Z1358⟩,⟨(R u48 Z2407 48),Z6442,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,Z7543,Z3384,Z3384⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨(R u106 Z1749 106),(R Z5562 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2690 u60 60),(R Z6698 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3611,Z7834,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4971 u15 15) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z5970,Z1954,Z1954⟩,⟨(R u117 Z2834 117),(R Z7026 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4218,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1152,(R Z5213 u91 91),Z1152,Z1152⟩,⟨Z2224,Z6278,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4404 u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1472 u30 30),(R (R Z5417 u90 90) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2461 48),Z6506,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3430,Z7620,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z682 78),(R Z4714 u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1818,Z5676,Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z6761,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3718⟩,⟨⟨Z917,(R (R Z5027 u15 15) u126 126),Z917,Z917⟩,⟨(R u103 Z2005 103),(R Z6026 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2897,(R Z7082 u74 74),Z2897,Z2897⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z5072 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u48 Z2047 48),(R Z6112 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2928 57),Z7179,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4266 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R Z5290 u126 126),Z1186,Z1186⟩,⟨Z2299,Z6338,Z2299,Z2299⟩,⟨Z3257,Z7458,Z3257,Z3257⟩⟩,⟨⟨(R Z514 u15 15),(R Z4508 u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1637 96),(R Z5480 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2580,Z6618,Z2580,Z2580⟩,⟨Z3530,(R Z7686 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z745,(R (R Z4923 u15 15) u93 93),Z745,Z745⟩,⟨(R u68 Z1864 68),Z5807,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R Z6893 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4133 u86 86) u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5101 u86 86) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2121 121),(R Z6162 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,Z7235,Z2999,Z2999⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4334 u91 91),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1245 57),(R (R Z5335 u90 90) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2348,Z6394,Z2348,Z2348⟩,⟨Z3351,(R Z7487 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u1 Z1672 1),(R Z5524 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2639,Z6664,Z2639,Z2639⟩,⟨Z3579,(R Z7786 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4951 u15 15) u90 90),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1931,Z5856,Z1931,Z1931⟩,⟨(R u117 Z2780 117),Z6956,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4184 u86 86) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1101 u30 30),(R Z5182 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2196,(R Z6230 u64 64),Z2196,Z2196⟩,⟨(R u124 Z3088 124),(R Z7291 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4374 u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1394,(R Z5392 u90 90),Z1394,Z1394⟩,⟨(R u103 Z2441 103),Z6450,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3390,Z7561,Z3390,Z3390⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4679,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1765,(R Z5573 u93 93),Z1765,Z1765⟩,⟨(R u124 Z2694 124),(R Z6708 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3633,(R Z7841 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z864,(R (R (R Z4977 u15 15) u93 93) u126 126),Z864,Z864⟩,⟨Z1963,Z5982,Z1963,Z1963⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7046 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4230,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,(R Z5218 u91 91),Z1156,Z1156⟩,⟨Z2236,(R Z6290 u64 64),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7399,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z384,(R (R Z4413 u93 93) u126 126),Z384,Z384⟩,⟨Z1566,(R (R Z5425 u91 91) u93 93),Z1566,Z1566⟩,⟨(R u48 Z2469 48),Z6524,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3446,Z7627,Z3446,Z3446⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4720,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u4 Z1828 4),Z5683,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z6790,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩,⟨⟨Z938,(R Z5032 u15 15),Z938,Z938⟩,⟨(R u103 Z2011 103),Z6042,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2903,(R Z7112 u74 74),Z2903,Z2903⟩,(R Z3915 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4058 u15 15) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z947,(R (R Z5045 u15 15) u126 126),Z947,Z947⟩,⟨(R u103 Z2021 103),Z6070,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2908,(R Z7142 u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z174 68),Z4239,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R Z5229 u93 93),Z1165,Z1165⟩,⟨Z2241,Z6306,Z2241,Z2241⟩,⟨(R (R Z3182 u30 30) u64 64),Z7420,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4420 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5445 u91 91),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6578,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3486,(R Z7642 u64 64),Z3486,Z3486⟩⟩,⟨⟨Z732,(R (R (R Z4906 u15 15) u86 86) u91 91),Z732,Z732⟩,⟨(R u4 Z1837 4),(R Z5700 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z6823,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R (R Z5084 u86 86) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2062 103),(R Z6134 u74 74),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2938 121),Z7190,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4298 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1215,(R Z5308 u126 126),Z1215,Z1215⟩,⟨Z2319,(R Z6348 u64 64),Z2319,Z2319⟩,⟨Z3263,(R Z7473 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z532,Z4598,Z532,Z532⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5487 u91 91),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2598,Z6630,Z2598,Z2598⟩,⟨Z3540,Z7715,Z3540,Z3540⟩⟩,⟨⟨Z750,(R Z4932 u15 15),Z750,Z750⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5823,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2753,Z6904,Z2753,Z2753⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4154 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5114 u86 86) u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2163 106),Z6178,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3014 57),(R Z7264 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4354 u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1302,(R Z5355 u90 90),Z1302,Z1302⟩,⟨(R u106 Z2379 106),Z6414,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z580 68),Z4636,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1706,(R Z5531 u93 93),Z1706,Z1706⟩,⟨Z2661,Z6678,Z2661,Z2661⟩,⟨Z3586,(R Z7795 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4960 u15 15) u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1943,(R Z5868 u126 126),Z1943,Z1943⟩,⟨(R u53 Z2807 53),(R Z6981 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4195 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R Z5189 u86 86),Z1135,Z1135⟩,⟨Z2207,Z6246,Z2207,Z2207⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7319 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4392 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5404 u90 90),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2446,Z6478,Z2446,Z2446⟩,⟨Z3418,(R Z7577 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z632 78),Z4691,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1790 u39 39),(R Z5580 u93 93),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2706 124),(R Z6730 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3647,Z7849,Z3647,Z3647⟩⟩,⟨⟨Z888,(R Z4998 u15 15),Z888,Z888⟩,⟨Z1970,Z6006,Z1970,Z1970⟩,⟨Z2859,(R Z7070 u74 74),Z2859,Z2859⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4067 u15 15) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R Z5050 u15 15),Z966,Z966⟩,⟨(R u103 Z2025 103),Z6086,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2914 57),(R Z7155 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4250,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,(R Z5234 u93 93),Z1177,Z1177⟩,⟨(R (R Z2266 u42 42) u60 60),Z6320,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3231,Z7428,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1589 96),(R (R Z5452 u91 91) u126 126),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6597 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R Z7666 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z736,(R (R Z4913 u15 15) u86 86),Z736,Z736⟩,⟨(R u68 Z1853 68),Z5790,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R Z6855 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R (R Z5090 u86 86) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,(R Z6142 u74 74),Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R Z7201 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4308 u90 90) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1226 96),(R (R Z5321 u90 90) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2334,Z6358,Z2334,Z2334⟩,⟨(R u124 (R u96 Z3308 96) 124),Z7477,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4607,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z5499 u91 91),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2609,Z6646,Z2609,Z2609⟩,⟨Z3566,(R Z7722 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z754,(R (R (R Z4937 u15 15) u90 90) u91 91),Z754,Z754⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5828,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2757 53),(R Z6916 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4170 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5137 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6206,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7280,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z4362 u91 91) u126 126),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1346,(R Z5362 u90 90),Z1346,Z1346⟩,⟨Z2401,Z6434,Z2401,Z2401⟩,⟨Z3376,(R Z7521 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z592 68),(R Z4644 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1735,(R (R Z5557 u93 93) u126 126),Z1735,Z1735⟩,⟨Z2666,(R Z6688 u64 64),Z2666,Z2666⟩,⟨Z3594,Z7827,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4965 u15 15) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z5958 u74 74),Z1949,Z1949⟩,⟨(R u53 Z2819 53),(R Z7015 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4200 u93 93),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1148,(R Z5207 u90 90),Z1148,Z1148⟩,⟨Z2220,Z6270,Z2220,Z2220⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7342 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4401 u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1469 u30 30),(R (R Z5410 u90 90) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2456 48),(R Z6492 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3425,(R Z7604 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z651 u93 93),Z4706,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1805,Z5672,Z1805,Z1805⟩,⟨Z2715,(R Z6742 u74 74),Z2715,Z2715⟩,Z3675⟩,⟨⟨(R Z914 u90 90),(R Z5023 u15 15),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1974,Z6018,Z1974,Z1974⟩,⟨(R Z2881 u64 64),(R Z7076 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4088 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z5058 u86 86) u91 91),Z970,Z970⟩,⟨(R u103 Z2029 103),(R Z6100 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2921 57),(R Z7164 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4255 u90 90) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,Z5277,Z1181,Z1181⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6330,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R Z3235 u64 64),Z7439,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4499,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5476 u91 91),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7681 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z742,(R (R Z4920 u15 15) u86 86),Z742,Z742⟩,⟨(R u68 Z1860 68),Z5802,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R Z6885 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4126 u86 86) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5097 u86 86) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6154 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2951 57),Z7212,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4314 u91 91) u93 93),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1239 57),(R (R Z5328 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,Z6378,Z2345,Z2345⟩,⟨Z3331,(R Z7482 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z554 4),Z4617,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1652 96),(R Z5505 u91 91),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2623,Z6658,Z2623,Z2623⟩,⟨Z3574,(R Z7731 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R Z4946 u15 15) u90 90),Z758,Z758⟩,⟨(R u117 Z1917 117),Z5834,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6940,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4175 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1097 u30 30),(R (R Z5170 u86 86) u126 126),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6222,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u124 Z3084 124),Z7287,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4367 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1363,(R (R Z5388 u90 90) u126 126),Z1363,Z1363⟩,⟨Z2413,(R Z6445 u64 64),Z2413,Z2413⟩,⟨Z3385,(R Z7545 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z619,Z4674,Z619,Z619⟩,⟨(R u106 Z1752 106),(R (R Z5564 u93 93) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2691 u60 60),(R Z6700 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3613,(R Z7836 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4973 u15 15) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1959,Z5972,Z1959,Z1959⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7035 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4220,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z5214 u91 91),Z1153,Z1153⟩,⟨Z2225,Z6282,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7384,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4406 u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1473,(R (R Z5419 u91 91) u93 93),Z1473,Z1473⟩,⟨(R u48 Z2463 48),Z6510,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3441,(R Z7622 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4716 u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u4 Z1822 4),(R Z5678 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6767,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩,⟨⟨Z922,(R Z5028 u15 15),Z922,Z922⟩,⟨(R u103 Z2007 103),(R Z6028 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2898,(R Z7084 u74 74),Z2898,Z2898⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5073 u86 86) u90 90) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2053 u39 39),(R Z6114 u74 74),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2929 57),Z7181,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4268 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1189,Z5291,Z1189,Z1189⟩,⟨Z2302,Z6340,Z2302,Z2302⟩,⟨Z3258,(R Z7460 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z515 u15 15),Z4510,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1638 96),(R Z5482 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2581,Z6620,Z2581,Z2581⟩,⟨Z3531,(R Z7687 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z746,(R Z4925 u15 15),Z746,Z746⟩,⟨Z1871,(R Z5809 u126 126),Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R Z6894 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4134 u86 86) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5107 u86 86) u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2123 121),(R (R Z6166 u64 64) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z7237 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4338 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1248 57),(R (R Z5336 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2350 48),(R Z6398 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z561 4),Z4626,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1677 1),(R Z5526 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,Z6666,Z2649,Z2649⟩,⟨Z3581,(R Z7790 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R (R Z4952 u15 15) u91 91) u93 93),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1933,Z5859,Z1933,Z1933⟩,⟨(R u117 Z2782 117),(R Z6958 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4186 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1102 u30 30),(R Z5183 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2198,(R Z6232 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3095 124),Z7293,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4376 u93 93),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1396,(R Z5393 u90 90),Z1396,Z1396⟩,⟨(R u103 Z2442 103),Z6458,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3412,(R Z7563 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4685 u126 126),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1773,(R (R Z5575 u93 93) u126 126),Z1773,Z1773⟩,⟨(R u124 Z2697 124),(R Z6710 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3635,Z7843,Z3635,Z3635⟩⟩,⟨⟨Z869,(R (R Z4978 u15 15) u93 93),Z869,Z869⟩,⟨Z1964,Z5986,Z1964,Z1964⟩,⟨(R u117 Z2845 117),(R (R Z7052 u64 64) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4232,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R (R Z5220 u91 91) u126 126),Z1158,Z1158⟩,⟨Z2237,(R Z6292 u64 64),Z2237,Z2237⟩,⟨Z3175,Z7408,Z3175,Z3175⟩⟩,⟨⟨Z387,(R (R Z4414 u93 93) u126 126),Z387,Z387⟩,⟨Z1568,(R (R Z5426 u91 91) u93 93),Z1568,Z1568⟩,⟨(R u48 Z2472 48),Z6526,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3469,(R Z7629 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z693 78),(R Z4730 u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1831 4),(R Z5685 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z6792 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩,⟨⟨Z940,(R (R Z5034 u15 15) u126 126),Z940,Z940⟩,⟨(R u103 Z2012 103),Z6046,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2904,(R (R Z7117 u64 64) u74 74),Z2904,Z2904⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25204 ok25204)
