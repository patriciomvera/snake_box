import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s42412 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 693631313797922828) (lf 155653)) (node (lf 12013854883) (lf 119855827861558) (lf 7969849227131725791292) (lf 12013854883)) (node (lf 4228309039) (lf 9297969756748374245422) (lf 4228309039) (lf 4228309039)) (node (lf 1794255) (lf 1022405085738827788) (lf 1794255) (lf 1794255))) (node (node (lf 1646737) (lf 3375413) (lf 7010609502809062080526) (lf 1646737)) (node (lf 3959808043) (lf 1144034160575987717) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 8265123228703135580212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 1130524462681915412) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 3375457) (lf 828744800177422358) (lf 10805715085)) (node (lf 3288719405) (lf 1008901980485435420) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 7896134307331279798330) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 1022418281489170468) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698111123) (lf 117656804573212) (lf 7305793446681575456800) (lf 14698111123)) (node (lf 3825639465) (lf 1035947767908483100) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769431) (lf 8412724217184495861838) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 138001326407740) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204359) (lf 3178773) (lf 6789149493632830849036) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1026922978682372154) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228325425) (lf 9371783754641110941742) (lf 4228325425) (lf 4228325425)) (node (lf 6510223393) (lf 1022435872064864268) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624270987) (lf 3506491) (lf 693635711844433940) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 1144037459110920197) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 16712016073) (lf 124804636737558) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 6789194537325686030362) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 1135006070465789980) (lf 3691405347) (lf 3691405347)) (node (lf 6107586579) (lf 8412724206189379584058) (lf 6107586579) (lf 6107586579)) (node (lf 15973843176) (lf 1130507971215212582) (lf 15973843176) (lf 15973843176))) (node (node (lf 51131384569883) (lf 139646432673797) (lf 6936804524210208047140) (lf 51131384569883)) (node (lf 94905178124557991190806554) (lf 1144050653250650140) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930329) (lf 8486511197877514797142) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905708339416) (lf 1130512371275055172) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1220741) (lf 3473693) (lf 7969840193544191967244) (lf 1220741)) (node (lf 127005338427555) (lf 1144026464464650316) (lf 127005338427555) (lf 127005338427555)) (node (lf 11806195463340117327904) (lf 8486511175887282241582) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1876069) (lf 1130504671069667342) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3227975) (lf 6789194534027151147028) (lf 918813498284261508)) (node (lf 103915460010125) (lf 1135033558861054054) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 1135020364117164086) (lf 14698537163) (lf 14698537163)) (node (lf 1941731) (lf 1130507970409906202) (lf 1941731) (lf 1941731))) (node (node (lf 14429659287) (lf 3219847) (lf 972862187813601306) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 1008908577555300380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836757) (lf 9298086866831360507980) (lf 14832836757) (lf 14832836757)) (node (lf 2056439) (lf 1130507971886301232) (lf 2056439) (lf 2056439))) (node (node (lf 12819112091) (lf 1144008872278605868) (lf 7231979452087373643814) (lf 12819112091)) (node (lf 4094124077) (lf 9371783753541599313964) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 9298185953719744233562) (lf 1810525) (lf 1810525)) (node (lf 8389369917) (lf 124809334456400) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 598033) (lf 3227943) (lf 6936651389728249266190) (lf 598033)) (node (lf 7046897705) (lf 1135024762163740677) (lf 7046897705) (lf 7046897705)) (node (lf 13758931139) (lf 8264979113515059462196) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1130491477332590612) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13892968591) (lf 3342673) (lf 990873288056635412) (lf 13892968591)) (node (lf 97318524510375) (lf 94561624227868) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 1135030259721961526) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 846764697520144416) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393367) (lf 3342721) (lf 7231952427191074488352) (lf 12416393367)) (node (lf 31339772796967) (lf 981897974504865820) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384979) (lf 9371972922318135263308) (lf 14564384979) (lf 14564384979)) (node (lf 7852564533) (lf 124806918438968) (lf 7852564533) (lf 7852564533))) (node (node (lf 1564815) (lf 1144009971924451374) (lf 8560136023695180660784) (lf 1564815)) (node (lf 68723570810925) (lf 9371927868729675431980) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766861) (lf 9298194966416557129828) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523817057) (lf 7010429357724455305228) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 548871) (lf 3260681) (lf 6493974566855176880140) (lf 548871)) (node (lf 29140078370853) (lf 126450682740741) (lf 891816085681651772) (lf 29140078370853)) (node (lf 69823216705591) (lf 1008901980485500974) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089167) (lf 792710506875322380) (lf 2089167) (lf 2089167))) (node (node (lf 7379454317793767374980) (lf 3522869) (lf 7305766415188206534670) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 1026943869269082208) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 8412724202890844700724) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1130491477466808342) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1543675923) (lf 3424613) (lf 8117414151631694954518) (lf 1543675923)) (node (lf 97318524526761) (lf 1135002771930857500) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071970524325265550) (lf 9298086856935755857978) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449731119) (lf 1130507971080994852) (lf 7449731119) (lf 7449731119))) (node (node (lf 120409073868947) (lf 123154228576284) (lf 891800692518862880) (lf 120409073868947)) (node (lf 136901614280857) (lf 1026943867054456860) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900407449987383320) (lf 9371954909019137376334) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121131113) (lf 990895278759051324) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1335435) (lf 3326229) (lf 6936768482219049484300) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1135009369739460666) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 516145) (lf 9298077843139431333934) (lf 516145) (lf 516145)) (node (lf 15101272225) (lf 1022398488803180558) (lf 15101272225) (lf 15101272225))) (node (node (lf 1155085) (lf 3473729) (lf 6493974571253223391252) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 1035953265466703877) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 1035930175722176566) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1022438071759241238) (lf 893027) (lf 893027))) (node (node (lf 10182836929063844724740) (lf 3539307) (lf 6936804518712649908250) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 117653515976732) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 9371954898024021098554) (lf 1728659) (lf 1728659)) (node (lf 15973810352) (lf 124805710479398) (lf 15973810352) (lf 15973810352))) (node (node (lf 33537319477261) (lf 810742499852582956) (lf 8117423166527531106340) (lf 33537319477261)) (node (lf 103916399648939) (lf 8412499018511429255212) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374874) (lf 9298185951520720978006) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136904768684216) (lf 1130522266879852612) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 122887) (lf 3211553) (lf 7969849200743446724620) (lf 122887)) (node (lf 1035923583082487942) (lf 1008919575289135182) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13356277955) (lf 9298185929530488422446) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 1130507969604599822) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1171471) (lf 3457357) (lf 6936804515414115024916) (lf 1171471)) (node (lf 8707709976289488486564) (lf 1144040758250029158) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 1035945568885194806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958115) (lf 1022435873004388378) (lf 1958115) (lf 1958115))) (node (node (lf 1677910037) (lf 3473789) (lf 8117306070738196004896) (lf 1677910037)) (node (lf 103915996995749) (lf 1135009369000722460) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960776290452) (lf 9150548943038434689100) (lf 120960776290452) (lf 120960776290452)) (node (lf 2056419) (lf 1022435874480783408) (lf 2056419) (lf 2056419))) (node (node (lf 1319063) (lf 837765197128482862) (lf 7305793449980110340134) (lf 1319063)) (node (lf 33539064504349) (lf 9371864818334892130348) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 9298276025712291807322) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105000063164) (lf 1044959922884509788) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 79791760605869320014184452) (lf 3375405) (lf 6493974567954688507918) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 1144031962022789206) (lf 12416524455) (lf 12416524455)) (node (lf 125907840344261) (lf 9371783757939645825076) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288167) (lf 846758100450377748) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731791) (lf 3178841) (lf 7010456384819777716246) (lf 2214731791)) (node (lf 97318524477583) (lf 981879282806915100) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 1144039658134208566) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 1130507970812559392) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877013) (lf 95666437472284) (lf 8117396142730743578656) (lf 14563877013)) (node (lf 30239992635415) (lf 1117005965339246620) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 9372062994310682837068) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 1130524465097834552) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830097) (lf 981883683739484212) (lf 7010609525898806263864) (lf 2214830097)) (node (lf 139100906021045) (lf 9298167914032467279916) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 9372081021903331885156) (lf 16980353229) (lf 16980353229)) (node (lf 1024121) (lf 5903633720499123699724) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 7231844329804901122060) (lf 286739)) (node (lf 88255274378863047984037892) (lf 138546787041285) (lf 8117540273311982485564) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 7527109347266800336942) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321753) (lf 1022420478901846028) (lf 6510321753) (lf 6510321753))) (node (node (lf 1812062219) (lf 3522871) (lf 7969669061156398088212) (lf 1812062219)) (node (lf 12550758563) (lf 1035951068523839584) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 9371954894725486215220) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 1022418280549646358) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403094675) (lf 3408231) (lf 6493974574551758274586) (lf 10403094675)) (node (lf 11879702673) (lf 918833285130780700) (lf 11879702673) (lf 11879702673)) (node (lf 12396576851988690042896) (lf 9150548933142830039098) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958063) (lf 1022438072698765348) (lf 1958063) (lf 1958063))) (node (node (lf 18143888236557) (lf 126450682527749) (lf 8117540257918819696672) (lf 18143888236557)) (node (lf 1116994424494424216) (lf 1144037459110920220) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 9371981930616901648462) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121032761) (lf 1044959920737026108) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597603) (lf 3277079) (lf 8117360102938608271372) (lf 1597603)) (node (lf 56628540153895) (lf 1008918475643289676) (lf 56628540153895) (lf 56628540153895)) (node (lf 499769) (lf 9371873826633658515502) (lf 499769) (lf 499769)) (node (lf 827491) (lf 1022401787338113038) (lf 827491) (lf 827491))) (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 720657309608706068) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1135032459349426276) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996995) (lf 963882476215304246) (lf 5167996995) (lf 5167996995)) (node (lf 909411) (lf 1022408385213284378) (lf 909411) (lf 909411))) (node (node (lf 12147957909) (lf 3391859) (lf 7010609509406131847194) (lf 12147957909)) (node (lf 1482805) (lf 126450682740764) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 9298194943326812946490) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 1044959919260631078) (lf 958547) (lf 958547))) (node (node (lf 51129237020685) (lf 963864887183458348) (lf 7010591501604692099110) (lf 51129237020685)) (node (lf 105015911211163) (lf 1008900880973873196) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853203) (lf 9298276023513268551766) (lf 14832853203) (lf 14832853203)) (node (lf 1007707) (lf 138001997496390) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1171591) (lf 3178789) (lf 990868890010124300) (lf 1171591)) (node (lf 3288670247) (lf 1135020364855738446) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 9298276001523035996206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040516) (lf 124804099866638) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370723237347941498886) (lf 3440975) (lf 846758099175309332) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 1144050653250650117) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140421) (lf 1008926169741606966) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 1044959918455324698) (lf 1859787) (lf 1859787))) (node (node (lf 2214797333) (lf 3383707) (lf 8117315077937450762272) (lf 2214797333)) (node (lf 103916265447573) (lf 981896874993221660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 9298140910026889052236) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 846777891659677752) (lf 1859763) (lf 1859763))) (node (node (lf 12819062935) (lf 1008901983103090734) (lf 8117396151526836600880) (lf 12819062935)) (node (lf 68723570860061) (lf 9371873825534146887724) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555702301) (lf 9298185957018279116896) (lf 53332555702301) (lf 53332555702301)) (node (lf 14093884496544902529086) (lf 7969633027961332547596) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384583) (lf 3506477) (lf 8117288046444081840142) (lf 1384583)) (node (lf 15637749925) (lf 1026940568519524357) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 8486430114392524308532) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1130507970007253012) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3342681) (lf 7010483406417541988374) (lf 3288473613)) (node (lf 131403384938639) (lf 1144008871808172060) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 1135043453861691446) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941677) (lf 124805307826208) (lf 1941677) (lf 1941677))) (node (node (lf 7969822190145161576596) (lf 8925921308) (lf 7305757417884556427296) (lf 7969822190145161576596)) (node (lf 93696104703966975552176150) (lf 1008923970718318620) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134423) (lf 8486466157483194499150) (lf 14430134423) (lf 14430134423)) (node (lf 8523800631) (lf 1130507972691607612) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813465) (lf 1035926879402246196) (lf 7305766438277950718008) (lf 15100813465)) (node (lf 1135011022429913260) (lf 9298185928430976794668) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843419) (lf 9372081032898448162936) (lf 1843419) (lf 1843419)) (node (lf 3162371) (lf 7010438364923710062604) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 6789140486433576091660) (lf 1204357)) (node (lf 125906229436579) (lf 139647037456438) (lf 990896377800818750) (lf 125906229436579)) (node (lf 4228358201) (lf 8264979110216524578862) (lf 4228358201) (lf 4228358201)) (node (lf 6510321697) (lf 1022425976460066828) (lf 6510321697) (lf 6510321697))) (node (node (lf 11476770955) (lf 3359035) (lf 6493947549655459119124) (lf 11476770955)) (node (lf 33538393350181) (lf 1117015860944044039) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 9298194940028278063156) (lf 5973352521) (lf 5973352521)) (node (lf 16712016101) (lf 1130507970141470742) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013723795) (lf 3539303) (lf 720660608143589402) (lf 12013723795)) (node (lf 1466419) (lf 1008905279020367900) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8486484160886587736122) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 846767996055027750) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025429) (lf 136348502523932) (lf 7305658340891777351716) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 1117019159478976540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272217) (lf 8265123247394833252438) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456473) (lf 138001460625470) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 172037) (lf 3195163) (lf 828739302619283468) (lf 172037)) (node (lf 88858040197222780681601030) (lf 1135019264605519877) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 3825606689) (lf 8265123225404600696878) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 1130493675953225742) (lf 1876195) (lf 1876195))) (node (node (lf 112709673787531) (lf 3293509) (lf 6494001592850987663380) (lf 112709673787531)) (node (lf 130304007577765) (lf 1144039658738401380) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 1135019264605519926) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 846761398985261082) (lf 811051) (lf 811051))) (node (node (lf 10256632912558071889926) (lf 3252619) (lf 855768596964950042) (lf 10256632912558071889926)) (node (lf 31339638464533) (lf 918836583665713180) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352149) (lf 9372080998813587701818) (lf 14564352149) (lf 14564352149)) (node (lf 811091) (lf 846773493613166640) (lf 811091) (lf 811091))) (node (node (lf 85837127663780156267462668) (lf 1035922481221517356) (lf 8117396146029278461990) (lf 85837127663780156267462668)) (node (lf 9224218816401005428890) (lf 8264979109117012951084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14698569931) (lf 8486511200076538052698) (lf 14698569931) (lf 14698569931)) (node (lf 2056411) (lf 1130524466037358662) (lf 2056411) (lf 2056411)))) (node (node (node (lf 204807) (lf 3309861) (lf 7969660050658608447502) (lf 204807)) (node (lf 3825541157) (lf 1008923973201428566) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 1008905279020384308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 1130524462279262222) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13892722831) (lf 3211601) (lf 7969849205141493235732) (lf 13892722831)) (node (lf 34637904994319) (lf 1144052852273938439) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 1144034160575987766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 1022413883174158368) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3506559) (lf 792721500716531744) (lf 5972959257)) (node (lf 846777897163571348) (lf 1117004865827602460) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 47834326425623) (lf 9150593979034708475980) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131109) (lf 1130507972423172152) (lf 8121131109) (lf 8121131109))) (node (node (lf 1564827) (lf 1135002771930857477) (lf 7305757426680649449520) (lf 1564827)) (node (lf 4094009373) (lf 9371909854331165917228) (lf 4094009373) (lf 4094009373)) (node (lf 123709890977997) (lf 9371981940512506298464) (lf 123709890977997) (lf 123709890977997)) (node (lf 1148555360443678910) (lf 6124985642184786214924) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1384581) (lf 3440943) (lf 792711605111881742) (lf 1384581)) (node (lf 1400875) (lf 1117012563415990362) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 124804502519828) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3473755) (lf 747680006884605974) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 918829986595848220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523106831) (lf 8265060181606887161914) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 1022438072430329888) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707987) (lf 112159246352412) (lf 7231979448788838760480) (lf 50031738707987)) (node (lf 31339772813353) (lf 1135024762163740700) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577650839) (lf 8265123242996786741326) (lf 16577650839) (lf 16577650839)) (node (lf 17114800375) (lf 1022425979681292348) (lf 17114800375) (lf 17114800375))) (node (node (lf 11208532131) (lf 1144013270459334708) (lf 972878680488017976) (lf 11208532131)) (node (lf 1564735) (lf 9298276000423524368428) (lf 1564735) (lf 1564735)) (node (lf 1843407) (lf 1022398488668962828) (lf 1843407) (lf 1843407)) (node (lf 3416479) (lf 6493947545257412608012) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 7969687071156861091852) (lf 286725)) (node (lf 8338730055520019054755) (lf 123154228576310) (lf 8117423179721670639676) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 9371756733043346669614) (lf 8523341879) (lf 8523341879)) (node (lf 2089179) (lf 1130491476795719692) (lf 2089179) (lf 2089179))) (node (node (lf 1384601) (lf 3391797) (lf 7305757407988951777294) (lf 1384601)) (node (lf 11745468587) (lf 1144034161046044762) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 9150566944242804670516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 1044959918052671508) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 3514795) (lf 8117396137233185439766) (lf 11879456909)) (node (lf 3288719401) (lf 1026916379263352860) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 8265069188806141919290) (lf 16040714439) (lf 16040714439)) (node (lf 7449927727) (lf 846766896543399972) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627467) (lf 119852807454725) (lf 882793493264105504) (lf 12550627467)) (node (lf 8120639541) (lf 1117012562409111580) (lf 8120639541) (lf 8120639541)) (node (lf 12691792317210438467608) (lf 8486511193479468286030) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 972880880249536572) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3195157) (lf 7010510422517748121612) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1035930177802911802) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228325409) (lf 7896125293534955274286) (lf 4228325409) (lf 4228325409)) (node (lf 12986944727638820388896) (lf 1022438071088152588) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 11476885643) (lf 3522875) (lf 7969687075554907602964) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 1144037459580928096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 981886979388424246) (lf 15638012103) (lf 15638012103)) (node (lf 16712016041) (lf 137998776270870) (lf 16712016041) (lf 16712016041))) (node (node (lf 1220629) (lf 3391851) (lf 6936768489915630878746) (lf 1220629)) (node (lf 3691405331) (lf 1144013269854748700) (lf 3691405331) (lf 3691405331)) (node (lf 1761491) (lf 8486511182484352008250) (lf 1761491) (lf 1761491)) (node (lf 130857723297968) (lf 1022424878693253158) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 18143888187405) (lf 139646903238684) (lf 7305739405685070168100) (lf 18143888187405)) (node (lf 105016045559987) (lf 1144052852273938460) (lf 105016045559987) (lf 105016045559987)) (node (lf 9150593986187843141784) (lf 9150593984532266614870) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905708339384) (lf 124807723745348) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1351813) (lf 3490077) (lf 8117414146134136815628) (lf 1351813)) (node (lf 783718705347707014) (lf 963883579015348302) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1597507) (lf 9150593962542034059310) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 846754801915494414) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3342663) (lf 6936768486617095995412) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1135033558995271782) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 1144027563506122806) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 1022424877887946778) (lf 2056429) (lf 2056429))) (node (node (lf 14429642899) (lf 3375485) (lf 990876586591518746) (lf 14429642899)) (node (lf 103916265447603) (lf 1026922976333217820) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564237461) (lf 9371873843126332932172) (lf 14564237461) (lf 14564237461)) (node (lf 2023651) (lf 1022424879364341808) (lf 2023651) (lf 2023651))) (node (node (lf 1319067) (lf 1144008872412823596) (lf 7305766428382346068006) (lf 1319067)) (node (lf 4094124061) (lf 8265060173910305767468) (lf 4094124061) (lf 4094124061)) (node (lf 53332555817037) (lf 9371972930014716657754) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 127558583386192) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 335897) (lf 3260711) (lf 7305586271203111387150) (lf 335897)) (node (lf 89464347826477860678582308) (lf 1135024762768031830) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907840311491) (lf 8486340042399976734772) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 1022407285298987028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7600842263877932630150) (lf 3424599) (lf 5903651740395191353366) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 837764092583575580) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793849485) (lf 1144037459110920246) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 1022420480244023328) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877015) (lf 138547525812229) (lf 7305739403486046912544) (lf 14563877015)) (node (lf 34638441930791) (lf 1008919572671741980) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384967) (lf 9298194953222417596492) (lf 14564384967) (lf 14564384967)) (node (lf 2023543) (lf 138001057972280) (lf 2023543) (lf 2023543))) (node (node (lf 855771900466610318) (lf 98964972421172) (lf 7305766433879904206896) (lf 855771900466610318)) (node (lf 68723570810909) (lf 8412724198492798189612) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305037) (lf 9371981942711529554020) (lf 15101305037) (lf 15101305037)) (node (lf 1040505) (lf 666609716033650700) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 6789122472035066576908) (lf 155659)) (node (lf 55528357437477) (lf 126452763508790) (lf 8117459208518689669180) (lf 55528357437477)) (node (lf 69823216705583) (lf 1116988373153005614) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465285902542) (lf 792710508485935116) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 1138699) (lf 3408183) (lf 8117423154432903200782) (lf 1138699)) (node (lf 11745452195) (lf 1026943867054456839) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 8486511179185817124916) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757367775272) (lf 1022407285433204758) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812111379) (lf 3457381) (lf 855766397941694486) (lf 1812111379)) (node (lf 97318524526737) (lf 1144009971319816220) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412365) (lf 9371873833230728282170) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 1022424878559035428) (lf 1958119) (lf 1958119))) (node (node (lf 120409073868939) (lf 123154362794012) (lf 7969885240535582031904) (lf 120409073868939)) (node (lf 101716906541208) (lf 1035951066443415580) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272279) (lf 9298185947122674466894) (lf 15101272279) (lf 15101272279)) (node (lf 8121131097) (lf 1022438074309378108) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1597579) (lf 3162391) (lf 7010555458514021908492) (lf 1597579)) (node (lf 1368103) (lf 1144016568860000314) (lf 1368103) (lf 1368103)) (node (lf 516129) (lf 9371864819434403758126) (lf 516129) (lf 516129)) (node (lf 123709890961569) (lf 1130484879860072462) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 24740957888523) (lf 3522881) (lf 6789122476433113088020) (lf 24740957888523)) (node (lf 97318390292645) (lf 1035953267547095140) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296258756) (lf 1116994970222805046) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007725) (lf 1022405086678351898) (lf 1007725) (lf 1007725))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 7010591495007622332442) (lf 10182836931263069331460)) (node (lf 12550824099) (lf 119852807667740) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 9298185936127558189114) (lf 14698602707) (lf 14698602707)) (node (lf 15839592624) (lf 137999850012710) (lf 15839592624) (lf 15839592624))) (node (node (lf 51129505521677) (lf 94566925910060) (lf 6936768496512700645414) (lf 51129505521677)) (node (lf 103916399648923) (lf 9371729710346070769708) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191309338) (lf 9371972927815693402198) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056315) (lf 1022438074846249028) (lf 2056315) (lf 2056315)))) (node (node (node (lf 188423) (lf 3244321) (lf 8117423153333391573004) (lf 188423)) (node (lf 1035923583015338118) (lf 1035941170838618117) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624713411) (lf 9371972905825460846638) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1022424877082640398) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 43433863553039) (lf 3490125) (lf 7010591491709087449108) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 1135043453861691397) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1117010363385823286) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 1130522264061280282) (lf 2056431) (lf 2056431))) (node (node (lf 2214797335) (lf 3506557) (lf 6494001599448057430048) (lf 2214797335)) (node (lf 103915996995733) (lf 1144016568389681180) (lf 103915996995733) (lf 103915996995733)) (node (lf 118761350267028) (lf 9298122895628379537484) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056403) (lf 1022438073504071728) (lf 2056403) (lf 2056403))) (node (node (lf 12819112079) (lf 963865986695086126) (lf 6936804530807277813808) (lf 12819112079)) (node (lf 68723570860085) (lf 8265069181109560524844) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398229021) (lf 9372063002007264231514) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104999932092) (lf 5903597691702104670220) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1106053) (lf 3391789) (lf 6789122473134578204686) (lf 1106053)) (node (lf 15637749927) (lf 1144031962157006934) (lf 15637749927) (lf 15637749927)) (node (lf 15369576645) (lf 8265060178308352278580) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1022420479438716948) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3211609) (lf 6125039690877872898070) (lf 3288473615)) (node (lf 105015240155279) (lf 1008900880973791260) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062970472097464516) (lf 1117019159478976566) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941733) (lf 1022424878290599968) (lf 1941733) (lf 1941733))) (node (node (lf 12416458905) (lf 95666571690012) (lf 8560118000500578123808) (lf 12416458905)) (node (lf 34638307581975) (lf 1135020364117164060) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 9372081008709192351820) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 1044959920468590648) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509830173) (lf 1008905281503756340) (lf 846777890384609336) (lf 6509830173)) (node (lf 139100906021037) (lf 9371954890327439704108) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520908) (lf 9298276032309361573990) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1024097) (lf 6124994649384040972300) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 548899) (lf 3260685) (lf 720652911562194956) (lf 548899)) (node (lf 88255274414891845003001860) (lf 138547391594550) (lf 8560280145480326545468) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 7600896323561772761134) (lf 17114325179) (lf 17114325179)) (node (lf 53332555800609) (lf 1022421578413490188) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 2885804043) (lf 3178809) (lf 8117243013746342936596) (lf 2885804043)) (node (lf 12550758539) (lf 1035951068658057312) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 9298185932829023305780) (lf 5436416069) (lf 5436416069)) (node (lf 16712016103) (lf 846759199962005526) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013707411) (lf 3424615) (lf 6789122479731647971354) (lf 12013707411)) (node (lf 11879686313) (lf 927840484519739420) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502292496) (lf 9298122885732774887482) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114718439) (lf 1044959919126413348) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537319477275) (lf 126452763508764) (lf 8560280130087163756576) (lf 33537319477275)) (node (lf 136351858360472) (lf 1117018059967332380) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043033) (lf 9298276019115222040654) (lf 136903762043033) (lf 136903762043033)) (node (lf 8120901689) (lf 1022424880303865918) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 6936804511016068513804) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 1008918475777507404) (lf 30239724199971) (lf 30239724199971)) (node (lf 4094042145) (lf 8265105211006091182126) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 1022405085873045518) (lf 843875) (lf 843875))) (node (node (lf 81000833945388945089052676) (lf 3195205) (lf 7969714097152671875092) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 1135032459483644004) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 1008918473160097846) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 1022413882771505178) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 3424627) (lf 846761397710192666) (lf 810731505810817156)) (node (lf 29140480991253) (lf 136347495350300) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 9371981919621785370682) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 828759095103651888) (lf 958515) (lf 958515))) (node (node (lf 51131384569877) (lf 1008900883457245228) (lf 7231952430489609371686) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 1026915279751790636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853195) (lf 9372062999808240975958) (lf 14832853195) (lf 14832853195)) (node (lf 1007675) (lf 1022435875957178438) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1237127) (lf 3195173) (lf 5903624714399380570126) (lf 1237127)) (node (lf 3825541159) (lf 1144027563976278094) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 9372062977818008420398) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040484) (lf 1022435872199081998) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9961593105863934074886) (lf 3457359) (lf 8117414150532183326740) (lf 9961593105863934074886)) (node (lf 1433647) (lf 1144050653720461432) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1026940568519524406) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 1022407286104293408) (lf 1859755) (lf 1859755))) (node (node (lf 3825410069) (lf 3408255) (lf 6789194540624220913696) (lf 3825410069)) (node (lf 101716973625493) (lf 1008918473160097820) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 9371927886321861476428) (lf 48934106587159) (lf 48934106587159)) (node (lf 1728691) (lf 1022420481854636088) (lf 1728691) (lf 1728691))) (node (node (lf 1269911) (lf 1026916381478387758) (lf 8560118009296671146032) (lf 1269911)) (node (lf 4094074925) (lf 8265105209906579554348) (lf 4094074925) (lf 4094074925)) (node (lf 68725987057693) (lf 9371972933313251541088) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114783983) (lf 8117206980551277395980) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1646727) (lf 3522861) (lf 6936723447322287325198) (lf 1646727)) (node (lf 12416589993) (lf 1035947767908483077) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 9150512901047276126260) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 1022424877485293588) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 3359067) (lf 7969714098252183502870) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 810743593928343580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1144050653250650166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 137999447359520) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 9060139036) (lf 846764696245076000) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 1026938369496236060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 9150548944137946316878) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 882808887701962812) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813457) (lf 1116991672560844852) (lf 855785089639366712) (lf 15100813457)) (node (lf 138551150198964) (lf 9371972904725949218860) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114603735) (lf 138001326563388) (lf 17114603735) (lf 17114603735)) (node (lf 3195139) (lf 8117243009348296425484) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 6936714439023520940044) (lf 1335429)) (node (lf 99517413531813) (lf 1008908580038639674) (lf 8117540274411494113342) (lf 99517413531813)) (node (lf 4228358193) (lf 8486340039101441851438) (lf 4228358193) (lf 4228358193)) (node (lf 6510288977) (lf 1130512367516958732) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3391803) (lf 6789095454835348815892) (lf 13624254603)) (node (lf 26941055082509) (lf 1117015861950873696) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 9371981916323250487348) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 1022424877619511318) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161207443) (lf 3178857) (lf 7969714100451206758426) (lf 14161207443)) (node (lf 3691421747) (lf 1026919677798285340) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 9150566947541339553850) (lf 6107619411) (lf 6107619411)) (node (lf 16040714415) (lf 1022420480646676518) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129237069845) (lf 138546786828293) (lf 6789194542823244169252) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 1135033558256893980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 9298140915524447191126) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 1130522266477199422) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 303109) (lf 3244315) (lf 8117396131735627300876) (lf 303109)) (node (lf 88859811084653856798556166) (lf 1135019265209892940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 466993) (lf 9298140893534214635566) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 1022408384407977998) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835723) (lf 3342661) (lf 6789149498030877360148) (lf 112711552835723)) (node (lf 103915728511117) (lf 1117019159478976517) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 1144026463994478646) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 1022420479841370138) (lf 614443) (lf 614443))) (node (node (lf 10256777027746147745798) (lf 3424633) (lf 7969849208440028119066) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 927843783054671900) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832787653) (lf 8043708269816829296716) (lf 14832787653) (lf 14832787653)) (node (lf 811059) (lf 1022420481317765168) (lf 811059) (lf 811059))) (node (node (lf 85837127663781805736230924) (lf 1116987274514333740) (lf 8560118003799113007142) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 8412553061706957799468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698569883) (lf 9150593986731289870426) (lf 14698569883) (lf 14698569883)) (node (lf 2056379) (lf 1044959921408114758) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204805) (lf 3326245) (lf 8117234003248553295886) (lf 204805)) (node (lf 7046766629) (lf 1008923973335646294) (lf 7046766629) (lf 7046766629)) (node (lf 11953940559313576148996) (lf 1116991671687888948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1022399588717477908) (lf 1892455) (lf 1892455))) (node (node (lf 113811198713999) (lf 3244369) (lf 8117423157731438084116) (lf 113811198713999)) (node (lf 25841409253391) (lf 1144052852877934716) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 1026943867054456886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 828750299010629664) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3539327) (lf 8117360113933724549152) (lf 5973155865)) (node (lf 828761849185206420) (lf 1135019264605519900) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419557713788998) (lf 9298167931624653324364) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131061) (lf 1022424879901212728) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819030159) (lf 1135002772535476270) (lf 846773492338098224) (lf 12819030159)) (node (lf 8389107757) (lf 8265123224305089069100) (lf 8389107757) (lf 8389107757)) (node (lf 139103322218715) (lf 9298276029010826690656) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849849) (lf 6493920523659648335884) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1646725) (lf 3457327) (lf 8117360104038119899150) (lf 1646725)) (node (lf 3154485291) (lf 1135026961187028997) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9150548929844295155764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 137998642053140) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956877) (lf 3490139) (lf 8117315072439892623382) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 927837185984806940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758551622) (lf 8486421110491804434490) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484269) (lf 1130524463487221792) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404224881745549475850) (lf 113254932381701) (lf 855771895499833376) (lf 10404224881745549475850)) (node (lf 66524279136309) (lf 1144031961552699420) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 8486484171881704013902) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 1130512370738184252) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476967587) (lf 102263507337270) (lf 7231979464182001549372) (lf 11476967587)) (node (lf 4228341815) (lf 9372062976718496792620) (lf 4228341815) (lf 4228341815)) (node (lf 2089185) (lf 1022399588180606988) (lf 2089185) (lf 2089185)) (node (lf 3449251) (lf 6789095450437302304780) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 8117261023746805940236) (lf 548869)) (node (lf 1351717) (lf 123154362794038) (lf 8560145037491505184828) (lf 1351717)) (node (lf 8523341871) (lf 837765192095285294) (lf 8523341871) (lf 8523341871)) (node (lf 1761487) (lf 1022407284762116108) (lf 1761487) (lf 1761487))) (node (node (lf 1646745) (lf 3424565) (lf 7969840194643703595022) (lf 1646745)) (node (lf 11611234467) (lf 1144034161180262490) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 9298140896832749518900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 1022401787874983958) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3375461) (lf 7010609507207108591638) (lf 11879587985)) (node (lf 3288702993) (lf 1035923578652311580) (lf 3288702993) (lf 3288702993)) (node (lf 13893165199) (lf 8486430117691059191866) (lf 13893165199) (lf 13893165199)) (node (lf 8523735119) (lf 1022420480512458788) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111115) (lf 119855827861532) (lf 7969876233336327274528) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 1135026961187029020) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691900403601495359512) (lf 9150593980134220103758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1144050661371723990) (lf 1022435875286089788) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1597575) (lf 3227925) (lf 8117315066942334484492) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1116994971095728186) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516153) (lf 8043699246124900122670) (lf 516153) (lf 516153)) (node (lf 15101305049) (lf 1130524462145044492) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624369291) (lf 3350935) (lf 8117261028144852451348) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 1144037459110920199) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 1008908577555300406) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 1022435872735952918) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83417800140907063963435012) (lf 3457387) (lf 7010555466210603302938) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 102258474139676) (lf 12550840499) (lf 12550840499)) (node (lf 1794259) (lf 9150593969139103825978) (lf 1794259) (lf 1794259)) (node (lf 130857723297968) (lf 1022425978204897318) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 33537319477269) (lf 139647037456412) (lf 7010609514903689986084) (lf 33537319477269)) (node (lf 105016045559979) (lf 783720896786710572) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 9298167937122211463254) (lf 1794139) (lf 1794139)) (node (lf 136905708208312) (lf 138001863278660) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1613957) (lf 3522845) (lf 7231979437793722482700) (lf 1613957)) (node (lf 8486285992611741450374) (lf 981897974504865797) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294659) (lf 9298167915131978907694) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1022420479036063758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918828891447050372) (lf 3375437) (lf 7010555462912068419604) (lf 918828891447050372)) (node (lf 130304812884109) (lf 1144040757645852677) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 1008923970718318646) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 1022425977399590938) (lf 1941707) (lf 1941707))) (node (node (lf 963853893275631750) (lf 3416479) (lf 6789140497428692369440) (lf 963853893275631750)) (node (lf 101716973740197) (lf 1035930175722176540) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832672917) (lf 8265105227498765598796) (lf 14832672917) (lf 14832672917)) (node (lf 2023635) (lf 1022425978875985968) (lf 2023635) (lf 2023635))) (node (node (lf 10805764239) (lf 810743599364210734) (lf 855775194034716710) (lf 10805764239)) (node (lf 8389107771) (lf 8412634126500250615852) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057755) (lf 9298194960918998990938) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 1022438076188426328) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598041) (lf 3309863) (lf 5903651735997144842254) (lf 598041)) (node (lf 11342766245) (lf 1135024762163740679) (lf 11342766245) (lf 11342766245)) (node (lf 15369543875) (lf 9150422829054728552500) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777063) (lf 1022408384810631188) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 3473751) (lf 6125012669280108625942) (lf 1187857)) (node (lf 97318524510351) (lf 918828887084204060) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 1117018059967332406) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 1130506871300915232) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780629) (lf 139647037456389) (lf 828750297735561248) (lf 10805780629)) (node (lf 34638441930775) (lf 1026933971449659420) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577667287) (lf 9371981929517390020684) (lf 16577667287) (lf 16577667287)) (node (lf 8523817079) (lf 1022435875017654328) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 837768495663366196) (lf 8117423173124600873008) (lf 1318945)) (node (lf 68723570745373) (lf 8486511174787770613804) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980386013) (lf 9298276031209849946212) (lf 16980386013) (lf 16980386013)) (node (lf 1040481) (lf 7969660049559096819724) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 286731) (lf 3326217) (lf 6936696424625011425292) (lf 286731)) (node (lf 55528894341157) (lf 126452897726518) (lf 972880879511273532) (lf 55528894341157)) (node (lf 69823216672815) (lf 1135002771930923054) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1022418279878557708) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3424567) (lf 5903633724897170210836) (lf 1006739467)) (node (lf 12550791339) (lf 1026943869403299936) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 9150593965840568942644) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757233557544) (lf 1022408384944848918) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1812127763) (lf 3506533) (lf 8117423158830949711894) (lf 1812127763)) (node (lf 11879702701) (lf 98959670804508) (lf 11879702701) (lf 11879702701)) (node (lf 44535523155985) (lf 8265105217603160948794) (lf 44535523155985) (lf 44535523155985)) (node (lf 2089199) (lf 1130512369127571492) (lf 2089199) (lf 2089199))) (node (node (lf 981886983751221386) (lf 125351036682245) (lf 972865486348484640) (lf 981886983751221386)) (node (lf 136351858458792) (lf 1117015860944044060) (lf 136351858458792) (lf 136351858458792)) (node (lf 14564384969) (lf 9371972923417646891086) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077785) (lf 1130524465366270012) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1335443) (lf 3211543) (lf 7231916387398939181068) (lf 1335443)) (node (lf 30239724216359) (lf 1144016568994218042) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094107697) (lf 8265069182209072152622) (lf 4094107697) (lf 4094107697)) (node (lf 123709823844512) (lf 1022399588314824718) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 24740957921293) (lf 3547567) (lf 6936696429023057936404) (lf 24740957921293)) (node (lf 103915728511147) (lf 1117018060839911524) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1135009369000722486) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1130491477735243802) (lf 893003) (lf 893003))) (node (node (lf 10268876947) (lf 3482023) (lf 828746999200677914) (lf 10268876947)) (node (lf 12550824083) (lf 123151745204252) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 9371972912422530613306) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 1022435873809694758) (lf 974965) (lf 974965))) (node (node (lf 51131384602653) (lf 918828890909671468) (lf 8117360117232259432486) (lf 51131384602653)) (node (lf 103916399583387) (lf 8264952087519248678956) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 9298194958719975735382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 1044959921273897028) (lf 1024123) (lf 1024123)))) (node (node (node (lf 319495) (lf 3277089) (lf 8117450174931155845132) (lf 319495)) (node (lf 1384489) (lf 1135020364117164037) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 9298194936729743179822) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 1130511268139532302) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961448974183116652550) (lf 3539277) (lf 828743700665794580) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 1135043454465704056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 1135024762163740726) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958091) (lf 1022438072027676698) (lf 1958091) (lf 1958091))) (node (node (lf 3825410071) (lf 3539325) (lf 6789149504627947126816) (lf 3825410071)) (node (lf 99517816152213) (lf 927853678659469340) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960373522580) (lf 9371909871923351961676) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056371) (lf 1130524464560963632) (lf 2056371) (lf 2056371))) (node (node (lf 1319055) (lf 981880385204600878) (lf 7010591507102250238000) (lf 1319055)) (node (lf 33539064438813) (lf 8412643133699505373228) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 9372081016405773746266) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548160517701820) (lf 7010402336126691033100) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1187975) (lf 3440941) (lf 720654011073822734) (lf 1187975)) (node (lf 11879653541) (lf 1008926172224684122) (lf 11879653541) (lf 11879653541)) (node (lf 15369609413) (lf 9298077846437966217268) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 1130506870495608852) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957263) (lf 3227993) (lf 6789122477532624715798) (lf 5435957263)) (node (lf 131403519221903) (lf 1116987273641295900) (lf 131403519221903) (lf 131403519221903)) (node (lf 990904631520952460) (lf 1135033558256894006) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2072813) (lf 1022425977802244128) (lf 2072813) (lf 2072813))) (node (node (lf 14563942553) (lf 98964972404764) (lf 7010609512704666730528) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 1144027563506122780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 8265105228598277226574) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 855787289937690684) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830161) (lf 1026919680013271092) (lf 7969840217733447778360) (lf 6509830161)) (node (lf 139100905971885) (lf 8486529189186280128556) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101288655) (lf 9372063008604333998182) (lf 15101288655) (lf 15101288655)) (node (lf 991329) (lf 6789077436038792790028) (lf 991329) (lf 991329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 7969714092754625363980) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 138547525812278) (lf 8117459209618201296958) (lf 99517413499043)) (node (lf 17114325167) (lf 7896044228741662457902) (lf 17114325167) (lf 17114325167)) (node (lf 6510321745) (lf 1130507969470382092) (lf 6510321745) (lf 6510321745))) (node (node (lf 9597722763) (lf 3277113) (lf 5903651739295679725588) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 1117015860944044037) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 9371972909123995729972) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 1022420479572934678) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 3457383) (lf 6936696432321592819738) (lf 14161191059)) (node (lf 11879686289) (lf 963869282075574300) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 9371909862027747311674) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911055) (lf 1022413883576811558) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129505521691) (lf 126452897726492) (lf 6789149506826970382372) (lf 51129505521691)) (node (lf 1116994424494424216) (lf 1135032458745249820) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101272265) (lf 9372062995410194464846) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 1022425979815510078) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1089541) (lf 3326231) (lf 7010591487311040937996) (lf 1089541)) (node (lf 56628003266595) (lf 1035940071326973957) (lf 56628003266595) (lf 56628003266595)) (node (lf 499761) (lf 9298122879135705120814) (lf 499761) (lf 499761)) (node (lf 811075) (lf 1130491476929937422) (lf 811075) (lf 811075))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 8117288049742616723476) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1144039658134208517) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1026932871938015286) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 828747000475746330) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 3506547) (lf 7969840201240773361690) (lf 1237015)) (node (lf 33538930286629) (lf 138546787041308) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832836819) (lf 9298276008120105762874) (lf 14832836819) (lf 14832836819)) (node (lf 974947) (lf 1022418282294476848) (lf 974947) (lf 974947))) (node (node (lf 51131384569869) (lf 1026915281966759980) (lf 828753596270444582) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 1135001672419295276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 9372081014206750490710) (lf 14832853147) (lf 14832853147)) (node (lf 2072827) (lf 1130522267014070342) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1368199) (lf 3227941) (lf 6124985643284297842702) (lf 1368199)) (node (lf 7046766631) (lf 1144027564110495822) (lf 7046766631) (lf 7046766631)) (node (lf 55530505150531) (lf 9372080992216517935150) (lf 55530505150531) (lf 55530505150531)) (node (lf 8707908163813707907236) (lf 1130522263255973902) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9961593105863866925062) (lf 3490127) (lf 7231979442191768993812) (lf 9961593105863866925062)) (node (lf 34637904994343) (lf 1144052852273938437) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 1117012562409111606) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 1022408385615937568) (lf 2056395) (lf 2056395))) (node (node (lf 5972893717) (lf 3441023) (lf 6936768493214165762080) (lf 5972893717)) (node (lf 103915996881045) (lf 1026932871938015260) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126035161941164210) (lf 1130506872911527992) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12819062927) (lf 1035923580733145134) (lf 7010609521500759752752) (lf 12819062927)) (node (lf 4094074909) (lf 8412679162496524402732) (lf 4094074909) (lf 4094074909)) (node (lf 68725718491165) (lf 9150621011627589025888) (lf 68725718491165) (lf 68725718491165)) (node (lf 17114783935) (lf 5682263784414951669772) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1187973) (lf 3359023) (lf 8117315068041846112270) (lf 1187973)) (node (lf 15637815465) (lf 1035947769988956250) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 9298086853637220974644) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 1022425976996937748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3391835) (lf 8117288050842128351254) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 95661135872028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472097415308) (lf 1144052852273938486) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 1022435873407041568) (lf 15906676941) (lf 15906676941))) (node (node (lf 50029725442059) (lf 102263507337244) (lf 7969840204539308245024) (lf 50029725442059)) (node (lf 1515577) (lf 1035945568885194780) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 9298122896727891165262) (lf 16577650887) (lf 16577650887)) (node (lf 7986798647) (lf 1022424880169648188) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108083344) (lf 1135006071070359604) (lf 7969849224932702535736) (lf 123156108083344)) (node (lf 138551150198956) (lf 9298194935630231552044) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843415) (lf 124807858315334) (lf 1843415) (lf 1843415)) (node (lf 3260675) (lf 5903651734897633214476) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 7010501415318493364236) (lf 1597573)) (node (lf 125905692598437) (lf 1008908580172857402) (lf 8560280146579838173246) (lf 125905692598437)) (node (lf 4228358177) (lf 9150422825756193669166) (lf 4228358177) (lf 4228358177)) (node (lf 53332287299617) (lf 124803965648908) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3440955) (lf 6936669407425293664276) (lf 10403045515)) (node (lf 33538124849165) (lf 1135030260326170720) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 9298276004821570879540) (lf 7047159881) (lf 7047159881)) (node (lf 15638241449) (lf 1022425977131155478) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013756563) (lf 3211625) (lf 8117288053041151606810) (lf 12013756563)) (node (lf 3959857203) (lf 1035926877187244060) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 9298140900131284402234) (lf 5839151171) (lf 5839151171)) (node (lf 16040927409) (lf 1130506871703568422) (lf 16040927409) (lf 16040927409))) (node (node (lf 33537051025421) (lf 138547391594524) (lf 6936768495413189017636) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 1144040757645852700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 9371927891819419615318) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 1130524465500487742) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 565253) (lf 3277083) (lf 7010609501709550452748) (lf 565253)) (node (lf 88859811120682653817520134) (lf 1135019265344110668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 466977) (lf 9371927869829187059758) (lf 466977) (lf 466977)) (node (lf 1859779) (lf 1130494775464869902) (lf 1859779) (lf 1859779))) (node (node (lf 112711552868493) (lf 3162439) (lf 7010510426915794632724) (lf 112711552868493)) (node (lf 130304812916909) (lf 1117019160351539302) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 1008919572671742006) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 1130506870898262042) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546404981246148614) (lf 3449251) (lf 8117423161029972967450) (lf 84023517546404981246148614)) (node (lf 64324987297813) (lf 963872580610506780) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832787605) (lf 8265069198701746569292) (lf 14832787605) (lf 14832787605)) (node (lf 679987) (lf 1130506872374657072) (lf 679987) (lf 679987))) (node (node (lf 10805797015) (lf 1135001672419213317) (lf 7010609516003201613862) (lf 10805797015)) (node (lf 1548349) (lf 8486340038001930223660) (lf 1548349) (lf 1548349)) (node (lf 14698504347) (lf 9298167939321234718810) (lf 14698504347) (lf 14698504347)) (node (lf 2072701) (lf 124809065988176) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204817) (lf 3162407) (lf 5682272792713718054926) (lf 204817)) (node (lf 3825606697) (lf 1035945568885194757) (lf 3825606697) (lf 3825606697)) (node (lf 11953940561512800755716) (lf 1135006070465806388) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273252903) (lf 1022401787740766228) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11745222795) (lf 3260753) (lf 8117450179329202356244) (lf 11745222795)) (node (lf 34637770711055) (lf 783720896249823260) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 1035951066443415606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1022418281220735008) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3244417) (lf 6936804522011184791584) (lf 10268893333)) (node (lf 846776247694688404) (lf 1144026463994478620) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104419557713788950) (lf 9371954907919625748556) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566565) (lf 1022425979412856888) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237135) (lf 1135002772669693998) (lf 7969840213335401267248) (lf 1237135)) (node (lf 8389107741) (lf 8412697176895033917484) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 9372063005305799114848) (lf 14832853197) (lf 14832853197)) (node (lf 8523849825) (lf 6789068428839538032652) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1253521) (lf 3522863) (lf 6936804512115580141582) (lf 1253521)) (node (lf 3959791659) (lf 1135026961791287386) (lf 3959791659) (lf 3959791659)) (node (lf 118211393151171) (lf 9298122882434240004148) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 1022435872601735188) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715087) (lf 3539291) (lf 6936768487716607623190) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 963865983540641820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551566) (lf 9298077849736501100602) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906480301) (lf 1044959918857977888) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404368996933625331722) (lf 113258757996572) (lf 7969849211738563002400) (lf 10404368996933625331722)) (node (lf 3825655849) (lf 1008926169741606940) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 9298140911126400680014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 103360737443900) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013838499) (lf 113258757996598) (lf 7305766440476973973564) (lf 12013838499)) (node (lf 4228341807) (lf 9372080991117006307372) (lf 4228341807) (lf 4228341807)) (node (lf 14698602703) (lf 1022401787203895308) (lf 14698602703) (lf 14698602703)) (node (lf 3514795) (lf 6936669403027247153164) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 6125039685380314759180) (lf 90119)) (node (lf 29140078338083) (lf 125353251864630) (lf 8117450201319434911804) (lf 29140078338083)) (node (lf 34638576148527) (lf 918829986595913774) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089175) (lf 1022408384273760268) (lf 2089175) (lf 2089175))) (node (node (lf 1646761) (lf 3473717) (lf 8117414147233648443406) (lf 1646761)) (node (lf 12550774955) (lf 1026943867054456837) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 9371927873127721943092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 1022405086409916438) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 3391845) (lf 846759198686937110) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1116988373152940060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714383) (lf 9150512904345811009594) (lf 16040714383) (lf 16040714383)) (node (lf 8523735087) (lf 1130506871569350692) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698373275) (lf 123151744991237) (lf 8117450185926272122912) (lf 14698373275)) (node (lf 136901614280873) (lf 1144034160575987740) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297584074776) (lf 9298167932724164952142) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2039929) (lf 1130522266342981692) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3277077) (lf 6789194529629104635916) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1135009369605242938) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228259873) (lf 8265060175009817395246) (lf 4228259873) (lf 4228259873)) (node (lf 15101304993) (lf 1044959917515800588) (lf 15101304993) (lf 15101304993))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 6125039689778361270292) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 1144037459715145824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 1026922976333217846) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1130522263792844822) (lf 909421) (lf 909421))) (node (node (lf 10182728842672787832836) (lf 3506539) (lf 8117360110635189665818) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 113254932594716) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 15973843120) (lf 1130512369261789222) (lf 15973843120) (lf 15973843120))) (node (node (lf 51129505521685) (lf 783720902088310828) (lf 8117414159328276348964) (lf 51129505521685)) (node (lf 105016045559963) (lf 8264925065921484406828) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388745191374922) (lf 9371954913417183887446) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1121531562716496056) (lf 1022435875822960708) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1105927) (lf 3178785) (lf 855760900383555596) (lf 1105927)) (node (lf 1035920284480454790) (lf 1008919575154917454) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97322144410151951708749891) (lf 9371954891426951331886) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 1130506870092955662) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918828891648401540) (lf 3440973) (lf 8117360107336654782484) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 1144040758115811430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 1026938369496236086) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 124804905173018) (lf 1941675) (lf 1941675))) (node (node (lf 1253401) (lf 3441021) (lf 7010501426313609642016) (lf 1253401)) (node (lf 101716973740181) (lf 1116994970222805020) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960776290500) (lf 8486466156383682871372) (lf 120960776290500) (lf 120960776290500)) (node (lf 2023603) (lf 124806381568048) (lf 2023603) (lf 2023603))) (node (node (lf 12819112087) (lf 95666437537838) (lf 8117423167627042734118) (lf 12819112087)) (node (lf 33539064504365) (lf 9298077842039919706156) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555816989) (lf 9371981937213971415130) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105000063196) (lf 1044959922616074328) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 598057) (lf 3506473) (lf 7010456380421731205134) (lf 598057)) (node (lf 11879653543) (lf 1135024762902249558) (lf 11879653543) (lf 11879653543)) (node (lf 13758963909) (lf 9297996781644673400884) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288199) (lf 1022418280415428628) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140973581) (lf 3490135) (lf 6789095455934860443670) (lf 1140973581)) (node (lf 105015240155303) (lf 963864884028997660) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 1135032458745249846) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 1022421579755667488) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393365) (lf 94567060045852) (lf 7969822190140798730272) (lf 12416393365)) (node (lf 31339772698647) (lf 1035941170838618140) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384919) (lf 9298276018015710412876) (lf 14564384919) (lf 14564384919)) (node (lf 8121147495) (lf 1022438074040942648) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830105) (lf 927840488345157684) (lf 7969876242132420296752) (lf 2214830105)) (node (lf 103916399665325) (lf 9150593961442522431532) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218701) (lf 9372063007504822370404) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389599329) (lf 8117234002149041668108) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 7010483400919983849484) (lf 548875)) (node (lf 88253503491431971867082756) (lf 136348368306230) (lf 990895278289190972) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 1144009971319881774) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800657) (lf 846753702403866636) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1812045835) (lf 3473719) (lf 6789077440436839301140) (lf 1812045835)) (node (lf 11745452171) (lf 1035951066443415557) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9298167918430513791028) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 1022413882503069718) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 3359079) (lf 6125039693076896153626) (lf 10134659219)) (node (lf 11879702697) (lf 837768490630152220) (lf 11879702697) (lf 11879702697)) (node (lf 101553310987325458780586000) (lf 8486466146488078221370) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958095) (lf 124805576261668) (lf 1958095) (lf 1958095))) (node (node (lf 18143888236565) (lf 125353251864604) (lf 990879885126402080) (lf 18143888236565)) (node (lf 136351858458776) (lf 1135030259721961500) (lf 136351858458776) (lf 136351858458776)) (node (lf 16711885015) (lf 9298194954321929224270) (lf 16711885015) (lf 16711885015)) (node (lf 8121032793) (lf 1044938474623098940) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597587) (lf 3227927) (lf 792710505600253964) (lf 1597587)) (node (lf 56628003282983) (lf 981896874993221637) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094107681) (lf 9298086850338686091310) (lf 4094107681) (lf 4094107681)) (node (lf 1859683) (lf 1130485979371716622) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 3424579) (lf 7010483405318030360596) (lf 42334217805837)) (node (lf 97318390292621) (lf 1135032458745249797) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1144016568389681206) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1022407285701640218) (lf 892971) (lf 892971))) (node (node (lf 12147925139) (lf 3359091) (lf 8117396139432208695322) (lf 12147925139)) (node (lf 837768498751226002) (lf 125351036895260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 9150620990736868098106) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 1022438072832983078) (lf 958563) (lf 958563))) (node (node (lf 33537050976269) (lf 927836090164428844) (lf 6936804525309719674918) (lf 33537050976269)) (node (lf 105015911276715) (lf 9371756731943835041836) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388194831515674) (lf 9371981935014948159574) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1040507) (lf 124807857963078) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3326241) (lf 972854491232206860) (lf 581639)) (node (lf 2751782949) (lf 1135020364721520718) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 9371981913024715604014) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 1022425976594284558) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593089371192508422) (lf 3408207) (lf 7010609506107596963860) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 1135043454599921784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1144031961552699446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 1130524463084568602) (lf 1958059) (lf 1958059))) (node (node (lf 5972893719) (lf 3359103) (lf 7010510433512864399392) (lf 5972893719)) (node (lf 103916265447589) (lf 963882476215304220) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960776175764) (lf 8265123241897275113548) (lf 120960776175764) (lf 120960776175764)) (node (lf 1859795) (lf 1044959919931719728) (lf 1859795) (lf 1859795))) (node (node (lf 1564833) (lf 1008901982968873006) (lf 7231952435987167510576) (lf 1564833)) (node (lf 68723570860077) (lf 9298086849239174463532) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057741) (lf 9150612004428334268512) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089087) (lf 639588118269378572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253511) (lf 3457325) (lf 7969714093854136991758) (lf 1253511)) (node (lf 12416524453) (lf 1008926172358901850) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 9371864822732938641460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1022421578950361108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3277145) (lf 6936696430122569564182) (lf 2214731789)) (node (lf 105015105872015) (lf 1135001672419213340) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062962225558880396) (lf 1144040757645852726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 1130512368859136032) (lf 1941709) (lf 1941709))) (node (node (lf 14564139161) (lf 98965106622492) (lf 7231970441589584003104) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 981902372551442460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 8412679181188222074958) (lf 14430134471) (lf 14430134471)) (node (lf 8523800663) (lf 1022421581634715708) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625756950164750401552) (lf 1035926877187244037) (lf 8117414170323392626744) (lf 10625756950164750401552)) (node (lf 103916332548268) (lf 9150611975841031946284) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114603739) (lf 9372081023002843512934) (lf 17114603739) (lf 17114603739)) (node (lf 1729451534465302624) (lf 6936651388628737638412) (lf 1729451534465302624) (lf 1729451534465302624))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8117288045344570212364) (lf 1138821)) (node (lf 125905692565667) (lf 139646903238710) (lf 972881979022901310) (lf 125905692565667)) (node (lf 139650796044462) (lf 8043618181331607306286) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555735073) (lf 1022424876948422668) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10403029131) (lf 3309881) (lf 6125012668180596998164) (lf 10403029131)) (node (lf 1417261) (lf 1117015861816655968) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 9150620987438333214772) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 1130506870629826582) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3506535) (lf 7010483408616565243930) (lf 10403111059)) (node (lf 797232803100295312) (lf 981883680853491740) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396644407632368042000) (lf 8265123232001670463546) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 1022418281623388198) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944730714125) (lf 136348368306204) (lf 7010510435711887654948) (lf 15944730714125)) (node (lf 1531963) (lf 1144039658134208540) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 9372081009808703979598) (lf 16711950553) (lf 16711950553)) (node (lf 113643491687329514818043960) (lf 124807321092158) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 106501) (lf 3162395) (lf 7305739392490930634764) (lf 106501)) (node (lf 56628540203047) (lf 1117004866700378188) (lf 56628540203047) (lf 56628540203047)) (node (lf 499745) (lf 9371909855430677545006) (lf 499745) (lf 499745)) (node (lf 811043) (lf 1022407284896333838) (lf 811043) (lf 811043))) (node (node (lf 95117487743115) (lf 3260741) (lf 7010501419716539875348) (lf 95117487743115)) (node (lf 97318390243469) (lf 1144039658604183652) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 1117004865827602486) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 1022418280818081818) (lf 811083) (lf 811083))) (node (node (lf 47832446984211) (lf 3539315) (lf 8117414153830718210074) (lf 47832446984211)) (node (lf 33538930286613) (lf 139646432886812) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564352197) (lf 9372062984415078187066) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 1130504673351368752) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736280076) (lf 1035922479140667397) (lf 7969822193439333613606) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 1144008871808253996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 8412724223781565628506) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089211) (lf 1022438074980466758) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1630343) (lf 3260709) (lf 7010429358823966933006) (lf 1630343)) (node (lf 3288670245) (lf 981902372551442437) (lf 3288670245) (lf 3288670245)) (node (lf 11953832472922519257092) (lf 981883680853508148) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1044961022799544484) (lf 1022438071222370318) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 11745239183) (lf 3178833) (lf 855765298430066708) (lf 11745239183)) (node (lf 26941189316623) (lf 1144052852743716988) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 1135026961187029046) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056363) (lf 1130494776672829472) (lf 2056363) (lf 2056363))) (node (node (lf 3825475609) (lf 3473791) (lf 7010555469509138186272) (lf 3825475609)) (node (lf 846777897163571364) (lf 1035940071326973980) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 65426915254295) (lf 8486511192379956658252) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389599349) (lf 1022421581366280248) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269903) (lf 1116988374025961518) (lf 7231970450385677025328) (lf 1269903)) (node (lf 8389107765) (lf 9298122878036193493036) (lf 8389107765) (lf 8389107765)) (node (lf 15101305051) (lf 9298194964217533874272) (lf 15101305051) (lf 15101305051)) (node (lf 17114718399) (lf 5903624713299868942348) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1253509) (lf 3408175) (lf 6936768483318561112078) (lf 1253509)) (node (lf 15637881001) (lf 1117012563281772634) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 9371873829932193398836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1130512368053829652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3440987) (lf 6936723451720333836310) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 837765192095219740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 7896125300132025040954) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1130522264463933472) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738724379) (lf 102263641554972) (lf 8117414157129253093408) (lf 50031738724379)) (node (lf 3825655861) (lf 1117010363385823260) (lf 3825655861) (lf 3825655861)) (node (lf 14430036119) (lf 9371909873022863589454) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 891816086956720188) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 1144013270325116980) (lf 8117423177522647384120) (lf 2617548835)) (node (lf 138551150149804) (lf 9371981911925203976236) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114603727) (lf 1130481581190922252) (lf 17114603727) (lf 17114603727)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 6494001588452941152268) (lf 1138823)) (node (lf 125906229502117) (lf 1026922978548154426) (lf 990910671452045392) (lf 125906229502117)) (node (lf 516157) (lf 9297996778346138517550) (lf 516157) (lf 516157)) (node (lf 6510288929) (lf 137998105182220) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476787339) (lf 3473723) (lf 7010456383720266088468) (lf 11476787339)) (node (lf 59926403915789) (lf 1135030260460388448) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 9372062981116543303732) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 1130512368188047382) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3309929) (lf 7010510430214329516058) (lf 14161240211)) (node (lf 3959873587) (lf 1116991671687872540) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 9371927876426256826426) (lf 6107586627) (lf 6107586627)) (node (lf 15906709681) (lf 1022421580158320678) (lf 15906709681) (lf 15906709681))) (node (node (lf 51129237069837) (lf 138547525812252) (lf 7010555471708161441828) (lf 51129237069837)) (node (lf 94905178115550791936065562) (lf 1135043453861691420) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930377) (lf 8412724221582542372950) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 1022425980218163268) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1155205) (lf 3375389) (lf 7305757406889440149516) (lf 1155205)) (node (lf 127005338443943) (lf 1144026463994478597) (lf 127005338443943) (lf 127005338443943)) (node (lf 401441) (lf 8412724199592309817390) (lf 401441) (lf 401441)) (node (lf 1859747) (lf 1022418280012775438) (lf 1859747) (lf 1859747))) (node (node (lf 774698310208405636) (lf 3211591) (lf 8117315071340380995604) (lf 774698310208405636)) (node (lf 130304007577741) (lf 1135033558256893957) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 1117005965339246646) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 1022421579353014298) (lf 1958125) (lf 1958125))) (node (node (lf 10256777044238889312262) (lf 3187075) (lf 8117450182627737239578) (lf 10256777044238889312262)) (node (lf 93091568025198314593337380) (lf 981886979388424220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836805) (lf 9150512914241415659596) (lf 14832836805) (lf 14832836805)) (node (lf 111830139851395718072385586) (lf 1022421580829409328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797007) (lf 1135001673023848492) (lf 8117414160427787976742) (lf 10805797007)) (node (lf 4094124085) (lf 9297996777246626889772) (lf 4094124085) (lf 4094124085)) (node (lf 9224362949183415074970) (lf 9371954915616207143002) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389501021) (lf 138003205521488) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 335889) (lf 3211559) (lf 5903633721598635327502) (lf 335889)) (node (lf 7046832169) (lf 1035945570965700694) (lf 7046832169) (lf 7046832169)) (node (lf 13490495683) (lf 1144013269854765108) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 1022405086275698708) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113811198697611) (lf 3293521) (lf 972858889278717972) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 810742494416699420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849541) (lf 1117015860944044086) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501029) (lf 1130504672277626912) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780631) (lf 3277185) (lf 7010591498306157215776) (lf 10805780631)) (node (lf 846777897163456660) (lf 963883575726948380) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12618104419007622332438) (lf 9298185946023162839116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 1130512370469748792) (lf 8389566517) (lf 8389566517))) (node (node (lf 1564823) (lf 1144009971790233646) (lf 8117414165925346115632) (lf 1564823)) (node (lf 33538661785629) (lf 9298140892434703007788) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353243) (lf 9372081019704308629600) (lf 16980353243) (lf 16980353243)) (node (lf 1040509) (lf 6936642381429482881036) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1384593) (lf 3309873) (lf 7010591488410552565774) (lf 1384593)) (node (lf 3020251147) (lf 1135026961925505114) (lf 3020251147) (lf 3020251147)) (node (lf 7896134315035445444742) (lf 9371909858729212428340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 1022438071625023508) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456911) (lf 3318163) (lf 6936804516513626652694) (lf 11879456911)) (node (lf 1450033) (lf 981880382318559260) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 9371864826031473524794) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735143) (lf 1022408385884373028) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550627475) (lf 117653515763717) (lf 8117423164328507850784) (lf 12550627475)) (node (lf 8120639543) (lf 1026940568519524380) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 9371927887421373104206) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 124807186874428) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476983971) (lf 117656804573238) (lf 855787288662622268) (lf 11476983971)) (node (lf 8523341883) (lf 8264952088618760306734) (lf 8523341883) (lf 8523341883)) (node (lf 1794263) (lf 1130488178260787212) (lf 1794263) (lf 1794263)) (node (lf 3547567) (lf 7010456379322219577356) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p42412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ac1888c4b19d24d5611b934aa6a74d3499b86a104ee4c9c76087b70d961eec39387df1a5a4cc4674810506220fec20b8ee8a69b1eec9a6534b8f6e1eec20b934aa6a31edc3dd87df1a5a0ff4625534f90a620129a6c38907e54d2e1248f20a69348b444553478b122026034880911dd4d161a883f2a6774cec40353438932056430e93418b124cfe28b933d91da4cee49c88daa6730c5404453378d961c8299ac6d70d9649fc044933380a20bf242ac93910a94cc655b8ab901114c9e3a486cb0f761a6499387230ca60ad41f8532f92ae4c4c984522782de0222760c7bb1a561ee46e087b71bd20ef43d58b9502ee489c2e08ec11b520ffc47d4ec1a65e1ee46e087bb1a562e540bb87b71bd24cc41ff8ec0a6634cbc3dc8dc10f7634ac5ca8177039e17d47568dd10c3e163c765532f83b24cba47dc76f0a3616a447d8903114225641ce86b50fa14cbe9978b950f7634ac3dc8dc10f6e37a41de86d703ae070c77483f526624c942fa8c491b521c1c3b792b6a66337443108f98a65f1eec69587b707fe37a2995c7e51ba1489e3dc8dc10f7634ac5ca81770f6e37a436b86cb2656357c2e58ecf244e4cb4712932f013a4cc40ec8f9ca6630fe4205932518914cbe3dc87bb031a044474081a303863bea996c2bb0e4d489e3dc8dc10f7634ac5ca81771abe172c7678ab117e202bc9138e24a6571b5436587bb0e4e13c4994c2bb07e94c9e3a487410d321e8c1a78652a64b0c34991c71105f14c861ce931b0b5d4c7e22784490a8d4c76196832b259d4b7e3db871925bd4c6e45188ad11f94c663db877f0e261f62959c7b925654ac63da92b0a5e74bcc3ec48e3927a238a46ac90311a949663d981770b96496298bc8ad11454c564479313925a245295cc6bd2572227a95ac7b308124ad2988d24912854c3e3d983fb25694c3696686daa57f18cc95f530b8da21d3c2df530988ea197a983c6ed0f914c162e886e9015e4912981c195034e427a980c27307294bfe4a888a6a5fb436c0d2917ea5a3129c0445225897614942ee85be8a631eec29883b9244a0cac19692d0a5f7146c2d34837927e20da97cc80900d114c63dd86d905220a4c298489791fe225a2aec51b0ab94bde33586a4a5eb1bbc39052f38e8e0eca978c7110e4d4b9649286bc89831bc426092e4a5df1c4417a52ed851a1b6a975c95111e54ba6293852900654b9e13a8316a5cb1c3c36d44bf898612fc01952e38c66198a970c4b725794b7e20887d8a5bb09ac1328652924318ec31f82449003200449086bc92471af416f8923128a21da96dc7c30d7a250c4a88920a5b3232c48188708ffb1ff447d52d78f76103c1dd52d5928a23d2968c4c725a14b4e052818925a3131401952cf897a12e40195247a48e23d2961d2c312a94b3631e863f00654b2e4a488c9925a2322964c17f030600ca95ec6fd25054aa6070828d081e0be243ec28d05f11ffe3ff887c8ff71ebc95e47f98f5e1f444aa87fb111a254c3fc889b05020c7c9548399258f10b41b652c590f24b0e49e8912a5830a0416f52bf88ea198a472c915125a239295ec27b080a0c04954c7d125520b7a95dc6bd11f24ae64968924a56f1ec4140840b02ee490692087d0a56b0c7c1cc52b38bbe1f1a958c5e50f8d4abe2d384db11e6254446252ad82de0e52955c8f312a2250a43dc92d10f54aa643d892d12ad4a9e1218717048d4a9602a82430e2e4992404c92b10114a8e2248480a543010c13281f904494a7e08281f4a53b015413382e7048502fe01f82bb017d4a6e41192999282212294bc11502261d5294ac32507654a4e38880c7017e1bbc04d828f0db515862b085650ea94a460208167011115d633584a30ae94a3e0fc835904414a360fc8222a517015c22684b708fd4a2631c863d08dd46261338265059146068c0848d0916460a8c0d18909264602943ceed091a3bc2280c501089a11fa942d223250a120c22484eaa50b127c27552238a02488a941c7bb050e1b6a940c16f095249fa2bac0550ae949fe02a8269011149f60888132a4f716f436d52798222059c099527785061bf493ac4bb0db515d61238031090515be2ba856f0ea949ce02b84a3011149c631d87b70efe1d52937c2c124cd49b61ae838aa4d704441a98132a4d3499c06086fd0591499e01f80be90a72504429526180aa4982932c26500aa07e4123526385ce497a930c2470036022292fc05504ce092245ec93f117949763d6925b0b560e6c47987331002250c3e1525b8f5a226445088010ffa250c47d85a90b561cc435687c2a47f1ecc2598177247e200444c88f324b30e7c39e85aca47f20fc462923f036d495e3da86f30f91495692987c31286200444c892f07321ae439f52538d521abc39f839924a324cc49e889ca49f48bc3e8524d854e1aec26e524b83020614019524992a22262923c7f912a5491628584af09b5490e3be87a4854f1ba41535241a45e0e7291fc62109b548f6192835ca47718e43285239905e24e440d523785fe0a8a91ac7b9097616fa455c7ff115548ce10f92318c7211b432c522f92a648b64a2889a854f02bc153522b863a0e62914c817127e235a1c7c6bd12a62514491438d871e020c1c6494f92a2253a913c097018948962df8753077114ce1ec80af036d14c62df85310a6600ca911c44d090d4886257847509f5) (q (ReplayFast.packedGroup 6 0x236c4118517099613542698e590c8a3934484846f127a151401889471c56088c3e181a302560cec71c4a018d261a8c3cf8f371c36164c04480ff1402390427c843d1c69386e79b8e1b1ec6390621e8ef29c373cdc27b87b90f6e13e470d8e3501fe182c717c5a10111386e27b87b70c42386c3ef93609c37168404480ff087a280243fc3cb266e2fd44fe86cb0e4e1a8c559887f0f3e3cdc7af843d1ddd27fe98988f890ff3ec41e5933717ea27f436587270eba1b7c35186790c8218c455987ab0e961d043c387a51f6a186c24c8e3d1dde03dc0ac887f0aa215f42c3816111da23ac044893912820c5408188db1046386c28b803709a6132c26a86451f423ee4484846f127a151401889471cee088c3e181a302560cec786487f9f6a2acc99b86a30d961c9c1e58bf513fa1d043d28e3d1dde05647d880f70932186c27b86df0d2619e43dc87b70f761e1c43f862d0b8227fc2c388ed1272212c46d81ef0a2e1f7c21b842b095e367468a817724b927fe3db87bb13fe28347174e3d82d63b02717cf7b0eba1b7c31887ab0e961eec3e19345129224b448586451777114c2a54a0d8fbe0f1469949ff8eba1b7c31887ab0e021dcc984890f12a224144a1864513fe1f0c7dc84f70f721edc3058627086e3bba4ffc4530e9628324fec6cb0eba1b7c34986790c621edc3d5874b0e821b54029805100ae142478e83bd13fa1e7c2be8e3d17761c044ff87732612243c4a88905128619143e18453141b17042a343698e021dd4984891106d224c64a289310e7d27fe3ef8a6a93fb1b5402886cb00ae142402987b90f6e1d043d289fd13fe3a8c7178e9f09f228324ffc6d500a21b2c02b850913fe38f63db8a0d8fbe29524ffc9ff00aa014450083671e5613e471e4a019ec613e472049ff80ae01547af83671e4d27f62bf8a19140228344fe86ff26ce16444ff851b08ea239278ec6d500a21b2c02b850900aa014c9b993751f023d547238f1d1ef63a5c1b3937789f227f29bac3c50f6e1eec9ba53738f6e1eec3cf9373078a4dd63ef8a2ca6e71d2c02980570e8215f436a80510d9614247c08f871c8e3dec74b8a4389f21554521537183de34ae695882ea6d34da4093936f91d64db64a08822a6d71f7c3f58aa6a6d312542c4487f8f721edc305481d90fe23fc40e5367940a1f7450c5365821204ea9b1cdb91af211d46cc53619b12369c94cc4751bb12fd63658bf50e4d203e94c880ea6bf0ffc1fe8c54a6bb0fec67a535b927a22329abc7bb07e94d563b08933927a24cc39f4883928a220a9a8c847266b24fc40b532f8b1207bc995c8ed1a5724e44254c9985ee078417a4bf5a66e1a4c351867907962acc3db87410f764d443d293571a5601f41c4816b02c23c1c5fa830d082e1eec1f9932a97eb1eec7838641062e08a464c8bf49e0f0ffc2018cac99331eec1f8932b05d64cba5fac7bb07e22fd46988f0719314cbe31887ab0e961d0436a86cb0f764d549ad932f26694d563b686ff26aa15f29adc76d0dfe14249aac4710fa24b0c32f53358f760fc46898c7d17ae3c1e1df8f06a65f1db437f87d112ae254c4968945122a226c9848d09179e330413e83c1256934ae35186930e821e949ab86790c621eac3a586d50d9634ac1889335011249cc1fc82eb00a62b0c2be85090dfe1db49978a669a571a8c34987410f4a4d5c3dd925f1a564d6c6988c1f195a10149aa535ba4be34ac0448105062a1edc3dd841707fe3ba421b83f51ee134ae3db87bb082e2b0c4ee8a15080a34aa9acd313113d4d5e9ab87b70f7634e462a83fd1bde2b6c9aa8cf4a6af1edc56d87bb1a721904188830d01122ff41c483c107e208a46508f07841a3c1a9a8d3370d261a8c33c83cb0c622acc3dc87b70daa1b2c2bf93511b9a2b6c6f785970b1e16746da860b0112146c07f83110a123154238870311cb1dcc2ad88e50cbd4d462cb9350a65f1f449978a5091b323649a9c941101d4d4699b86930d462acc3f28dd70b3a2a7c0448311188a0c545f4876d0dfe1fec11b8ce0a56f022418884169e6f05b4760c105011134ae11b8f2087971b2c1e58c938d321c825ddc7df15910f2e55986cb19260f2c13986a30e452ace3658a218d421c821e5c6cb0e4e324c1e58ec10f762acc69583db078a2eec5108a1f267134ae3db86cb0fbe4d3455c93310e420414349879f1dca3e1c2158f7103be17d42fc8e971b5612142aa8f7a95670f2c3dc87b70d961eec6f48dc11a562ac45598089062a0c445f88c490e420f0438386931bc21db495b8b9499270f2c76087b70e821e8c35186a11e6e3d5421d843d1e7a324c7724f3787961d043d186a30d421edc21a843708623cdc76f8c93820a4cc43ef8ab1156602221e5cc930d320f2a649c7410f4205bc3d143cb9d821edc3d586cb0f761c9c6499353071205ac0b7934d0c5a17049a8830d0fbe34b464a8bf319d20f2c18e875f04fa1b9c1fd839926221f0a9a8c16b0f6e1eec20b935126573ba421b8f7099271edc3a08de926561eec69587b91b821edc6f48ec10712324c1df83ff1ee207645ca81771d794cae3d285a126554d4e3a087a50b421edc9a6c7df0fd6374a993c04b105a04ea546ca89151a0222760c741269a1e949938ec10fbe1edc3f585971ba54d369938ec10f6e1b2c99b82770d421a4c9a693530e4e1f7c55c93311bc6) (ReplayFast.packedGroup 6 0x1b8c38886630cf2010c09589131426242c4fa8e4d1d12289c13e83c107f6387c8a3889912a210fc43482a29d13010401f8043064a0d6c3cd899d1d1242dc8a381a32039393602286511562198c33c8879113626fc4898a13121627d40208043081e39341fa835e9c9b1e7c726490b8dc618c43b083d306360ddc323833f121624b44434e7b87ee0eca489c8790e22244c3934e4d8082010c022854b0ea60fd41ae49138cc61a4c56080450ca22ac443c889b137e08344fa8a130eea1b8c38886310082010c0958e7b06b61d1c1928e89144e1ecc70f88a3115a256c72687d912262b5a726c89b137e284c3888e4c9cf701d403c807700f649845098ac10f3639ec744c3f908061f6456b4e7b942608344fa87750dc618c472687d915ae1ebc37f8e7b144e493c70f4e7b864a0a341dd8e7783ae0bf2726c2e3081e105436d8a2715ae12b43d9827d1c3e1bfc95c4e1f84fa0f0498749158f5e244e37f87d0913700fc021830d05060b2a436c7610c621b8c180827b07a6191c1518909127a21b243cc6630d262b044ed87030cf201143288ab10c6204ac70f8a130eea08dc3308911122624544a2893d125a226c43c888f1ce227d473b8e4d137e28061808a009cef276c03a803f008601e417f831705be09e414082cf07ce289a738c31b06ee0db2736c6cf0e4d398643d889e9cb3494439f4e1f880a387c3bc8ad69cab254443a4e4d807e010c16582d104f20a1c1de8a27261e284a331c6631c8f1b243904e418c12293a71cc24f1e6138d617282eb077538ae03a8079062d387e1fc840515ae386e38687d89c2b1b3c1654d2b8bf62b5a5fac043008a46548dd864323652ace38586708cc701143288ab10256198c56b87790e1a1e843ec857f0c6201ac00d801d0086011403c807b0c06181c304841514fa298c527847f13b6090c509851b0e1219bc5608475046e23948cc86432391280613d82de8cc7198c52789fd8e1e1c82331c7e5153a1c143d780450ca22ac431887210e161c4456089db0eda10143e88957125a245433188d18b2e1e82331c8d1142608dc33148d18ef61df4560847514c5194631c865090ff244c49e88d08e831f9454e46518d321942095c12b0e821edc56b8041008a1d2c3f283cb15391d060958041008a1d2c1e587df0f6e144e3f58aa287e324b448543cb8b2e152a095cab3266e1b2c39383cb17ea27f443f812b0c821d0435188231de61a4c3db87bb0fbe1fac2898425083e3b7c772879f1c2a02240b083891d120fc4186925f1dae0dac66185f919c5144e3f587410d46208c3db87bb1dd228043cf8e15011205847448d2b082e012c71a82d301da034c91485129c2b039408180ff0a26380c71a88d7011a205e024893f102e033a500c74110463ba43db87bb0f4a167495b487f87964cdc5fa89fd0d961c9c5598a01087a21fa500c12b0e822acc99b86a30d961c9c1e58bf513fa1a4c50087a49a571edc3dd82eb082d144e28a85130932123424984cb1f6a3ea4224846e94031eec3f58437085628041698311061a02240b0838907e23e047c38e971ee203dc24c804b05d6145472388e101a6229440f4a018f6e1eec50080ff01124a4418b8147082e4d2c7cd8f711f3239c40268499056a03dc01c85151e12236c12788079272201c0344a018f6e1eec50080890712105c1f98f70909f23840f788a5109d28063db87bb00fa34ac50092b71f3134ae03e87b70f764adc7244a01820603940248a011f36385424c808d0a2a48a40674a0180fa1edc3dd92b691db145499d806890ff1a8c3dd879f0b3a022418a843707ea3d52415c069269e083a2c9c909127a251a0bcc161011104ae27b8ab3266e1b2c39383cb17ea27f409581790d264a8c7d287410d46208c77984850aa2120401887b70f761e1c2c987ab1e5601342c787a51f7e056430f84950b0e23a449f882b256e05040b38ea326ca39ea3d5c2e70489164e779842b1f3105e655984f7266e1a4c1e58bf513fa04ac95184850d961c9c351874b0e8205e407f80890b261e94948854a82f32acc1e5933717ea1b2c39389fd02561a8c27b8693090a1204015802f0f5603dc31085510e82208c3dc87b70f761e1c2b185770bea1f7c5528d291b7e21fc0ec88ed1d4e3b2c0a5817702f207bc695813a91db03dc3dc849902b2161c47689391096236c0f785170baa05dc26585eb1d9d21fe3dc87bb031a078a411cf371c7a1e923d5c7410f56158c3d247ab8aa21ee43dd87870f3e38f477b861b093215dc744804b029e161c474893f105604ec086818d1d5904ae1e5933717ea27f436587270d261a8c33c8ab30e821e1c43f804f14021e9471e87ab091a13e40958ef71c6a186c07f8089252207740a38e6110463a226fbc8e9141b24fc415412b8e821e943d584f9091a38f43db87bb0f0e188407b8df7062a040c07f812b08ea28341fa8e469bef37dc72a81e108563e6a6fbc7410f4a02240b08389028e4a443db87bb0f0e37dc2c384750aaa28341f98e969bef013c3dd88e9127e20ac21b83f31cda3a5c2aa93648f5738f402787871f7e3bcc24781590c3e1eac044929102c239ec75188238aaa161c474893f10564d923d5c159091e039418a81031c3e4cbc3dd81a907ea3e02095c75d0dbe190431887ab091a13e472a8e351bee186c0ac80370b0e23b447589391282))) (q (ReplayFast.packedGroup 6 0x186c8ba51498c42187c906510f8da61b4405392cca1ab46ac8e5836721f942ee85d915d0876455285dc43d087e472a85cc02f004e132285bc377121608348d1865d2329429e37f8660a0cb1d0c3d050538c72194c3d1826f1ddd411634c87a0a0431b8c10682a2a03f1ec43d78dcca03b18fc36982250595378631886331bc113f6257850b09f9401e2ce87a49f730c5477b4fb58eda1dbc6d64fb1887a10fc813819122413ea63be858f0f493e968c3864322913d8e717862c9ebf412c86d81a322fd3d560b681f49e63128425284509c5f167c7174f2d831e068c8024f2782c605843d24f098e8e3bbe3d087a31cf705bc1c54e778a761d52703c5250ea92a3680790af036245fa53ac1c30c59297e8328fcb032e414a4d4c59b0f4123ce3878a20913318cc3818775046e198243ac041008a21d2446c6311ddd220631d8f5e8cc71de470d40358cc61f7c331803511362204095888d0f5a0114328804114562adc4e08a17078a1b7c3ae8e1f113225444a187c30fd61704551806b148217245418525079522363bc8a5e9103220401a8663025622343ef828d13521c4402286510082010c4fb8ab7064a0d6c20788f30e8a1e742a548f3851a0c941dd817313461d7436f87ad00ee01d403c807b030e2a0c2e687c3128625444798a750c76498473b4a758db61d5425685190b59291e0579016911b1de496f48818cc60f5c3af803511361eb40228651025622343ef8a470ef22adc36f8880948f1f7c5238a5f882a386a523c89b008a194455b83d70ebe1eb436f87df110328ac4e08881063a083413e84250852288e19f82a3110f221c437c92d10dd220651589c1063a083413e8399113225444348881054610ec19f488d866200d444d812b051a103c44687471cf5223601a8663008a194496f8f09006a4b7c331889b0fbe01dc19880790716285c4e0890b0cf21e8a43ac5970a9d01ae01f804509e900d633180450ca204ac44688750e8618ec01a8e1b0fbe3e9201ac07900ee01d403d83f9082e181c0e781d903be180c2fd80350fd62a3201acfb100d601e4490863b0f5a010401f8035008601143ae8e071446271c4e489d5139627347dc89ce94471eb47d4823714462a4453a8fb514bd21d644687430c76198c0958a470fbe3d8c43a4e8d832e3aaa4d4c03f00860ef41ed8f7b1351381e3c38e651c0e3c8c77f8ed51d1a3ac43f586430296068c21e810d26d23cc478b879f1e5921d679381e510e926a616789a8948f2234331812b0fbe1d0c31d80450ca23d8c7aa488d8cc604ac4468a469f7f1c3c3914f7b8082010c91e4a478fbe3dec03580790036090c7af80450ca23e943bc8e1b07f2181c2fd86090c061eb47d88a4713a6271c4e489d5139a272c4e7875d1f730c7c3ba851b0b8a49527dac31f0a3617143bb9254948f291c7d8c3dd078a25d2523c7ad0fd6286c5238a5914da2624140851b096a05dc9904fa98fd6280a7d2c06b00f2006c1218043008a285c4ef8ab7158e105c51584010c621c0c3ba82372382465c1e282810c864c3c9ac86609ef701ac03c801b04863d7c7d281e51ef621d60208043142e277c4fb8ac708020c94381823706ba0d6c1de83e706ea270413d830105be110497f88749f4b01ac03c801b04863d7c7bd8f269f374444854819720113c9e03580790036090c03a8041007e010c50b89df13ee2b1c192823706ba0f9c18b89c113460c0480f90b90346452a446c6630fbe01ac03c801b04863d7c0228651025622347aa87791e4d3d5603b833100f20e2c035801b0486285c4ef8ab71d3f2b1c5fac40106360ddc31887030eea08dc5fa836d0cf2224433088ad1231223603580790036090c7af807706620e2c33180450ca204ac7aa888d142e105c4ef8ac708023a7a505c237236122363bc8e1b07f217ec0ec806b00f2006c121888d0fd6273a446c3d700ee0cc403c838b0ebe1eb403a8041007e01ec4468f9b07e6282c1bb90c9235e3b0411b8992941725c42e98a02911b250c44689511416288c44c8fa185024c3a7cdc7ad0f861fac36f8a8c911b251c4a1893d12a2223444c8f8713f61dd47ccc2371ce13e1e140922a9f03443c8038197214d3d5603580790036090c7af807706620e2c0958f551ef71de47b1c4131c353d5603580790036090c50b89df13462b1c1bb82371ea93d7e349877b15653d56020803f217645340d190209e571c343934f27839e386a78ec2ad0db53c3634989129e131f7c55b4ef78e1e1c9a779c6930e161c8a777c9051102191c19f867906ea1e8a774c51b0b513b5e76b920491a724b44694edf880a0ffc4e44ed78c8647ea765d0d522f2068c8224ec19d1240340cb91149d13063c0d18ffc9c9b1c3439049138e161c8243cc6cf0e41198e489874f0ea2198c33c80450ca22ac4020804310f2226c4df8a13121627d41ad879f0a95242e106890a90db08344364925808200fc7378e1303463b9a267c6e10ec218c43d98281063a0e6444c889f12a224b448289250c8a1af426784cd1c39244e0228651156221e444d89bf0e223a24331869300ee01d4021807900f604ac4898ecb13ea393450992611d82289c1fd83c107ea4692765c9bf0cf2242c5094ec1851a0c9417e81bf07753a9e19787549d4718ac94f4e9f846e0ddc8d84e97a62a39c2744c0450ca22ac443c889b137e) (q (ReplayFast.packedGroup 6 0x13fa9ddc3ab0ea94ee692385aaa76f12fc36d539787a205dc9cb53b58d6e169a9d2c75f0dce4e929d9c67911314ec60bb88faa66f1d7c99b53af8dca1f0a151c6e707ca0a8a955c6e525554eb619283b8a757087c32953a9846e0b7a9d3c775046e226498ad31506d94e961f087c2a74718cc3ba8932a7430c941da523f8e1248fa9cfc293076d20364068942a73b201c40d539ba63616aa9ccc31f07354e5e92d839aa72b040427748898dea088a39fc8890e7d4e4e1348248a61b062c0c483b126194e460b58392a71f11842a3538d864a0d629c5c21f0dee19629c4c3c1270f09f41ce53858e361b6a9c1c28707654e061928754a6ff0a1c8fd537d85224dee14992e8a6f302649335375842a0b2233ac77b0ce94dce45688daa6d31bcc34887c70f4214fc91d46758d2219d29b3c7fd0b514d8625d86f508da13aa33ac66f0cea1afc38b922b26c2090a9b2c5250a8d4d860fc8652a6b3112423f45e78bce4a9a9a7c7130efe1284254866e8d2f167c34b87a0a69709ac12153438402090a99dd297068e04ca99bc3e30f854cbe22b88a500d111a637a846924754c9614682fca6431ff4433530b8f4612a43d2526b895e49aa984c27307154c1e402886504714bfe17c82fb0516091a97dc55b11c623da979c16702654b9614683b2911b0834446518b8c42186c8c552dda52e04ca96dc5e30c594aae95587c2a56f14942ee92af88da151a954c7f310314a9e37c87c6a54b165c3d452a38b8612cc49352958b8649e2949c6f508da48ea947c6f90bc21f1a49fc50b127d4a3646988f8a5131be43e452858df217a43e3527d8a36172493cc4b30b4d49ae3d6828107a24b6a934c4b50b4d496625985aaa4ab1b7c3e1525385020e8291fc27b123d48862248482911b1d8444643698c660da2853c5cb247d40763d993209f0f1ec495747f988161fe2796c7ad24a93ba631c901c91cb18cc4724e898966496247dc7b311f538f601f92929c6b010c9474e07807e49a2355c6ab24a5258607b934292a31dcc98449458f6e4bca3fdc7070ff5250602b9284927f1c04910493d8c66429a49dc7b91c0d24e60d38f2c926f1eec71a4935834a3a22497c7b31f0d24b602593648f5701543d5492b84e638f2494c7af1dd1249e3d892fa921f05841c5490782ce49aa1cec7b3073919163188644824b00e4092465f8c66197a108c03b0421084e01d8212841f00ec1074459807a116222bc03d08ad116e01e845a816b00dc05a40b1806e02c2059c037016504f6025813c8277012c09d413f809604fa09cc04b027104a601c8128819b012406640d180920342067c049019d035602480d481a70124069423b809a08ea11ec04d047908e6026823888bb00f422e41278072049a23cc04f08f111ee027847a88ef013c23b46618c661982435c94510d5240e4a28906901b254440648dd92a2243a00ac92b002922de49588b690c724ac43148579256215a409c92b1025230649588dc916b24e445a486192722182417c939105d209649c8824915b24e44604891915a2242444c8ad111121ce4568872908b22b442248e79206239a465c9031195210e4818842923f24b49724447927a111a484c93d1275221649e8884917724f448448a5914a22ea478c8a511e1238645288e091ff22944b048c3914a230a459c8ff123d219647f886490b323fc42c47f392821fca457c941116520e64a088388fe324fc3f8485d927e217239fc9370e7d219e49a873e901b24bc39f46bd92521af2405c9270d79111e457844684c7219c1314069901a01a2402c80b00d1200e40280688feb200c03440158fea00523fbc7f700291fce3f98014a483102c38387af02ee0a0492048a3914622b44ad87d091eb254c4a288f50b5d0e663d9839887431ecc1d0439b8f660e6a1cfc7b3073d1f0e3d687c28fa31ebc3e845ab8f6216aa2d7c7b10b5d169e3d885a68b531ec42d445ad8f6216b2323c6310c8d192631886488c9718c43254fb98de23ee2798c63d1e61198e3db86629c371edc70d4ab38c762aca937c6ef1ded01ae377806a82571ed4095526185064c9292ec7b5260d494613292a4a49f015495340bf820602fa915c63925b9489602b92a2a4471c6c95451fb8f764a528e4c0572445140602b8500a383099494651bb808249e22bac26b0ae946ce020927ca347025c937424380aa090a122c0550489091e02a824684970154125448380ae120a243c057090d120602b848088ff015c23f448580ae12123ecc7b70fb1092602a82488447010c11143bb8f760eea2dfc7b90b7d1f2e3da87ca818b00fc06240c1807e0302101c63f0405114631e84508267010409940e380a2038a33bc63b0ced05160298144818700fc06140c7807e031a329c6390ca5195e31c86568ceb18ec33a46738c7619ca338c63b0ce119be31d866e8443010c1104229808608a2112c0430449089e021822688df011423743b38f760eca1dac7bb07690ede3dd83b687731eec1dc46558c72195232cc6390cb11f363da87cc8f931ed43e447c78f6a1f1a80fc7ad203d46663dc92248ca31bac328489b8de2226a8cbc7b92615248602a8920a32b011494447f18fe200528bcc8db0a2d028605086daa1c7120c31e844f0ea93fa67f4908d032e438a8a5c7550242443a7cbcee70c423e5a296c52d0a5e00ca8a4d14922e6) (ReplayFast.packedGroup 6 0x329420b831b06ee0db4186822b05ed18be1f587430d9218bc69487d90c76348c31f863d082a18243038ca50496306468184871a1a08dc23a8f248c5f0fb41de87430d9218bc31c863b0df64cb45c58b8916322e443b087d90f8e177c5be83f9063a1ecc20a8607165a2c045b88775125e146c72c532d8df64cb40bb87430d9218ec31f863d0f8e4d8c9ef87d9082a180c304860719a2092c61c8db9090e08dc79253df8bbe36fa9b1c63b26c637646df85ff0c02369c23a8d88a6c718ec30186090c0e4d8a996c3ed0e861b243a787510df61ed49ef87d903be07840ec81cf1d5610f475b950702ce01dc037932d2295541e364838b2a0a09cc391550584ee0e2a9efc6fb27be1f1aa81ced11f92069c0d58e831c4e540608894ff812e4b32a7ec07f020a040477454f7877a10f421f83411e7e068c15d8e12a7bf17041f68c910df653eca7b93dea9f70fec67154f791421ff495992851b7e49646ae54f391fa4c5c1cd54f187d60fb41de87430d921bec6468b8d1a4a1f1c2e094f11bba1f64a7988a10ffa53dc30186091b763614a7cc4b50b5553de0bb94f58c0636eaa79c3f9125e105462154f18c763754364876d07fe1bfc3e8895712a64c4c91693df125e05dc6218dbb061a17fc30087231b46361433c89508af7128c2bd48099012160aa77c6bf0d8e0be2a76c201065d53ae37b923aa9d3058c2b58144a5ef0d1c7d4457b84d64bda2b9c5730af61d52a73c84926da0492a72c269048d538e0fc8220a9c3040c93354dda9ba0b64a6fc2dd23555376a6e82d503ae41daa6ec1d720e5536e1958291076553660b28132a9af19dc9a5866ea9ab1964138923aa9a717fc0a254d182d246caa67c10309dd533637794cb820213c2a64c3b5076605fc0c186d9052200cc23084eaa98f04147aa54c583b20ee2395c72b161552ee31d87832975530e2a584e50a91530633c890aa97f1bb4a5ec3e90f9152ee2918754a6d31cac58585fb08262c0433193688e5752ec39552aba4fa172495554bba94652e63ef8b08a96f083439f472b8fca2c02394c72b0d7e1ca24a8c63312a152d6a1f80811ea952ce2dd8530a9631d5494b832525e552be25784faa95b025c1db54ab84da0c5a489c68f122552a64008868a94f100c3e8473fa81a0c6c39f54a5a5d6169aa49c6ed0f8d2b7656e8b0129262c0c3ae8b0929471bb495854a18e8a149c3d0949f894e11baa4ec5470a9e1d14a4dc3510f49524e56e8b0129262c2437992b0a9331ff42d3549791a613eaa4ac6eb0d32194c1a987a8a9272b745808757160e1a649df87df16152b7656e87eb16112b763768add26d31fb45834add8f920ef43e385c10fca2c2c399873126d22bcc1f483ed15ee2b7413e866307f20e6445087fd0c122bec93494918c062bfa9b4c7e516164acc57f93690c122bea9b4d28515f21f945858731252a23e446993690c0e2bf29b4c7e516161de43b08b03250a4da457c893f1609523e13e8398a91b09f456e548b88da1942a44c1f904854dee3a9946526f60ee2919c6fd2465521e25d84c508dd52162308450a907193c2a55481843e1bdc164547f8a46168aa3ec2d1059a08541448032a8f7061c8cc53ab8dee4eaaa3cc6a3006a0222a3bc119023651d63cc8754a8e7067ca0b53ef8672083a945c48308fe4a2c9f75471828a51be08d81190ea951b6461881ea8bf517c3fa546b821204a227ac6bf0d9a13ba276c4f50d8a13b2a34c4e909c61b6aa33c0f7109e143aa32c32b05220ee2a20c48b088a049ca208456a8c71bdc329546181ee212c0f7545f941a04e2a2ec03701e61fd2a2dc6670ad2120aa2bc0ef006e012c084880326da515aa2cc6c70db213c2a2bc1a3024d5156085818f024d514e37586a4a8a3111422b544f880a0ff42008caea85750ac428544d8106168aa25c07d0b45004609c8011047151260b581f4a88f128c24254458e8a1522a21c6bf0d9a13c29e1c6fd278551064528828a87f05b42d148178122205aa1ec1011ea950ee2488806a8731b1436c82c8a86f1bec3e6543582aa04242aa813ca867168c3bd8754a86314dc3aa542f823a025c1d5818ca85b0ca41c8542b90ba08eaa14c11d0ea9509e0848126a84b07f41125423869a04caa10c125001602c2a0fc6670d494f869f08126a83b042c0cb8126a837025c0605419941a24b2a0bc08d019e02cca0ad3531031504e09293f10275034604680d0a2af457c21d9156a82309b4112540f84de088aa06c31b06ee0cfaa05c5c90b9a2d4a968c04525a150265dc83db1a4d501e974854aa80b164c322515981d603a48ac540382ce0d441ca54018122033a834c0f701da41a28f3c4990926479a46fc8b311bd4ffe0b3835ca7fb2014459868ca443127c91053fb83ee083a9fcc2b704454fde17580ff062d4fd614383b6a7e7040406353f1a6da20b29f7c7150db54fb638387d0a7d722141a053e987d20c943e486c707714f9e382876f0fa14f96208828d25be1d1c1dd53e3876a0edc3a386cf0fb14f864098826a7bf0c741df839aa7bb0a341dd53db896613729ecd2eb107d4f5e37d93d587d61f229e9c0f30a2e02d646c80b486df0ddc18d836ea7a3087c1ad53cf8df61f229e6c31b12654f2e35d83a0a7931d9c49953c785060b329e2c28305f14f0e14186daa783083419f53bf8ef223429dec4b50e12)))) (q (q (ReplayFast.packedGroup 6 0x6940c98e5ca55b39ac0c78eba9e9f4db4a104ebf96ae19ec5aa4e83807200f47394e3b803e01b40604d2186a608d2645c04d009238ea644c09501c525a62508968987f02347294a8b923e227c1cf480f80fe01f41ca47f9827637dc2c14683a36601bca7844cf82ba133a340c80f03dd133e08781328423084437d92b084230fb431c863b0df6133c3c3951504221a0434187f91dba3bf454586a509521e4c77a4a8b84221bec1f684cf2a2a1a0434187f91dfa09d475f47f98f0e18e431d863f0ff253f40fa80850106059411286a51d063dac543c37f18b11a0e34082112a2a133c1f686fb0cf21a0c76e87f929fa3d547e346838c7218ec341867b07063222341c38319151a0610886fb07da348426787870d061a0477e46838c7218ec13b86a5010a0e52340c7870d921e3ca9192ad1de90846267878707da1b4c37d951b2a6a084411a951f059508d631c863f29ed084626795151e9e54dc0f481e72a6a07941f6863b2a5254747378541056a084464583831c1a068c73342118c7218ec31f82970cf61a043418c8915162a1c4018313061a0e0c4298245187e3c0410882351e2d54de31c863b171619ec5c4552983ca384ca9481ab1c421e5470655299ece1e547e24f4faa6a546c26783ed0df63d3ca9487872a3f09cc1ca808502de18bca8f4f4f8da618e431f82cb29ee3d3aa9ad51b0df60aec3648722aa375454267878707da1b2436886390c761bec33c951b0d4a021425383950e4e0aec18684ef0c7654d46ab8c6b184e3a5c6595535887a54ce7b08f5b09a63832a98c027018154be75b8eaf06723972a96c14b027554ae45b8830aa5310f47b55527809e012c74e551f8f0e1d3c7e394030a953f1e7e3951d8f1e1e447b24fc79ed61e4c7e355158fda133aa85d50b0c3a185c7e2550b9f82184c7de4e47aa52391aa80c6390c7e09c411251958c423d827cbcf271dd5229e28d85a88c5f4a148ca44cf899e540431783eb07da1bec3da88a69e4f18847d14e479de2186c77a49698c7618f42b18482914f1b2445387210d9225a4579c3150e4d25a636489690e4e07ac15d8e011de2186c77a879f1dba10942a08f971cbe065c0ec8eaa92d31fe4a8a48a7877a18ec72386790d421a8ca8f82ff05760c541869527114e2c745868af3063e0fec44c8281122248b41cc48a7aa4e1d0c3a787510c7618f44538969160a2bd44b58b932a2a0ddc1fd8f271f2e105c303950b09062bf430481e115f6452c23a81671eb9229e18e874305020ff41cc889f24924c4c453951d0f4a0dd4a95551d9eaa3e5c20b86072a1618240ef81e12a3a3a5c3818b2912a22c9aa8ec7430e9e1d4431d8993132a54740b4914aaa571104a94c61f0c423ef2a93c63b15ee2c3c5a28b251d2f1dd42008899046e3a5aa8fc6c90e4d54764c98995011154464b6896f01112e4e4b4896b0111133e31783eb07da0ef43a186c90c761beca888b1f168e2e643f28ba10fb20fe4267872305fe0c3458382810e0624bc44f887b05be08dc59944cf8c762e6431c8b93077a1b2436886792a361a94253872705760c342778b0716b21c0c267551b80fe020c189827703ea39baa88c6fb07da0fac31781eb2a22546ca8e87e5193e547c679552588de152aa91c3132a4309dc391551f86ee0e3476e551d8d9218e431d8d210ff253f40fa808501061a94391830d082e1f9464f8cf306ee0fec7ab551b8fca34daa88c7430d921f64a85951118ca073c1c68cab06ee3b72a88c63b0c7e10540e7860303be0e341258eab1d0e3b7476a817706ce3352a87c51b2745542e3a186c92a1307643ec55018df61f1aa78c0412a013a0e7898e8306723daa3fcc07500ee07d2317d4f10ff218baa81d5031c46068c73f5503834e06ac6fc4f4f9ed610e47a74f4b9df23d9c21c8f4a9c27384c77c8e230346064473f94d11d99384e7098e01032a069c6fe94d11bf1384e0d5819f03623aaca688e5e9a43542c0b5807503e924967e481952a051fe61f686fb1a42542449287f905760ffc79f843b087e3d5ca858ee68ff31bec3648a212a1234841f6863b0df6543ca888e1315262744502876d0dfe08dc3fc5511924a01fc18a8ee89c27543c6909509124a0fb436986fb2a2a384ca8883ff2a333b9c21e8f56aa2305bc04482732a21384e49287430c7618fc83287a504ee09141ff8e131e3e2e2c58082371659545e11b8f1e9c270ffc70955158e86542c7aa87a4924b01d403b81f51249543ea8483ed0df60c3436486d30c720b2c95082f4924b26241ff8924aa13543ca8486c90da218ec31e81e10c0a120c28455138b1e15f2a88c26f0595543e31d95090c7a120437d87c70f9e1d0c3a781df2a2215f4a8755118f9e1bec3e3858f2a1f177c30555098df61b245105507830a060496654f784de08929b1c7610c860cfa996cedd1da60ce472f4e6f9cde3afe76e843b1db139be21e843f1e69384ea858ee7087e3cfc15d8e130322068c75f91bb1cdd34861f586fb07da18e46908c610ec2286c5a0932d2a0e255444293632a123d5ca858ee729ee543618d8ca4aa1753f4a24550988063292a83c63b1a461bfc3b687d1080a10ac2148c1924c20c340e68ed8a7bf0c34391536386ee3292996c3eb07da4cb463044558dc2115425884dca65b18ec691876d0dfe0fe43e8895526b607843e786c90da6) (q (ReplayFast.packedGroup 6 0xd62a41c021003200b401392e9218619b48e5826123c209648ce825323560934112864f0a96091c2ca866d239609648ce826123c2193c8eb864100420064016802725d2094c8d580671e763cf432d866b0cd21a448ec8755088a047422d91231162229445e882908f651542a8943f22a919b6a4191e104b64674016824d0cda088411286f704aa46ac1218283059a4a4c01382472b9e574c03e80c0aba70e443bd87a0ab9f093473d866d849a00b4a4191e104aa46ac123825b233a008400c802725d2019c03181071e763cf41988329025e5634a5d90c30cda04a48ec8821104e22dcae791dd02de1654a198081094a475c8ed844508ae132cad195acab9f283433290fd00c6041cab0548380420064016802725d209340178f3b1e7a573c86195d323b2128cae491ab049e4674aeb958d0cce1e6ca2d94830d49575eae594830449573e09795ceaba7008400c802d004e4ba433290fd049a048cae983312b9647742aa854b049a572c8ee812300420064016802725d2019c03181071e763cf41c687870f3616142a4875511d604749b69123024e5154ade9154aba7048c33290fd00c60934083812910422834ae991d7285a55848ee542d894e3cf40b7879f2b82572ca16835d2976575632786a4aba7041c0318129104e22dc33290fd00ce093479e844508ee116c8ee864102de1e7cae084a90d4a50b4a5d44778aaa019c031946b1042209c41488bd116e23c423b8582aba31bac91d55cf82ce4a5cae6c79b0721572e0b7879f072155a623d956908b548a69148514ab9319ac12354e7a9ce07baae3c61d23b557160b7839288ef019c222847708ae142c8ed55c38946120aae0c16f095256fe2ca85a2ab7b065c81495bb820256c627280c08ccb093433291cb02c256c41c555b988ae40a4adac4cb1c6b0404060466584c24784126802d04a646ac1238259233a090c1ba810f023238d433281df03ba4f12ad9c18f22a956c60b095b10236093479d8f3d2b6a46ac12795b3233956d6ada91e12b623cec79e866928dd0bbe1779076ab6f040493355b5ab62046c1268f3b1e7a096c130919d23960584ad9d58d0ef60e4aad8c24d005a56c48f082552b5556c679d8f3d28de043c08c824d06b205843cd8392ab5f132c26995ad818240a2ad5c247235556a607984d301654dc60a593710275569629285beab47135426991df112f14fc8eb4833912e20caaccc4a50111565604680e7019d0bbe17791d4aabf1a643758722a99318840f75189894211fa2cac62922aa476c07b862523be56643068595205206ac26a81ef10924d4c059808d011e41dc0eb91228b2b18a48aa91db01ee18948ef85950b32183401f95a32992448c0ca959520ee014407d80952ada02240ee81e10bf21bf487e91d51912557c141836b231246aaa64d5a3007e18a48aa91db01ee18948ef95990b3218340e9809721fa569c8618111236607642f895a5031a499c19291fb00da1b1ca6455a38c52476cacc85970b32567c83b95952246074cad190fcab4f0424aa855a3a2aa025c06280f70c1a568c8618111236656960ec85f126fe0632acac62922aa476c07b862523be56642ca858b0c1a06540f79595109213dc27c88af23b24d6423f91d70886124c2688456ab474554084929b031e448ca0d95a180fe0e4c85d559f812a03ec060559d881e3222acdc27124e55656acc862922aa18340f788472b2a4cd426880cf23ae002c2a1955121855656acc862922aa1834aca80cf00165544a3390c30926150c8eb55998c5245542c5859902a2052c86190fd2b2f043c0a25595903e4cd447088470a1e01940f75593821205244148128a877013ca1d559180320084044558f83fa0cba00bc017003e0222ac6c3450ea93d3e9a98f4eab17112c23755898efa1dec2415587809e11149975585868a0892ac1c2770d4956061a892f2a8ab0544a2a557f823e14940c6557d86a246eaabdc09901361b6aabcc64f08dd55de16e80cca9c70994a71557589f2033aab9c2d7019954f601c953caae300e40aa84992a7955be222865d08f12bce3788af2aadb03ec933556b807e040404440b5892603b4269808d016a1442ab4c8af117d559e1df83fd125d50de1f69436aacb1bac4fe42e585ca0bb436d556389120204458945109960302ab0c55502750aa6085833902490a8615086af05514cae0f7932b0b05557e0a5810d26e204e2aaec485090e020401580e2aab7141423f5559849e07dc10955578a46163c2a55555a7e2049aaa9c6ef09e5027e04f82e501c555460d3929b83de4a6c093554f893e14149ac554d85d2091401480e2aa9700f424a92f8aa9302440664935926a3f540c98fde84231bec10887c8aa7354e40d481931bf9551e16482cf02060302481c90312215516aa28f3b08723d4aaa2c42f08663cd2aa1c09d259953fe71d94fe866f0cdc7808f530676399aaa0c0e91ca131c632e8c709e27052408481389dff50847d684931f8538e677f8e391e2554fe19d93faaa7b4be4a9dc827024d54e675d81911c2154d67a981a91c1954a6021803f059d547e077951d811e02c2a08c6390c7e5042a8dc5e908dd54560b281f4a9fb073417e4337866e39ac19a8e62866f0cdc19c8f04a7ff0e349ff83929dff096c12a8efea9ef00f401d8f0aa843126c24b8fa2905707dc41552ada55a) (ReplayFast.packedGroup 6 0x51bc3aa90fd023a448cae4808f235602c40fb829f002a12c426c88c7088e147409d466d9e763cf43a386670ade120a335d0c3015a40a424591dd2b46476a2b4cb8f0fd22e32245d42d020e0de4a9e8489024e209c409802f1e763cf4059808f2246047c08e875509164774a2d91d9091a476a245c10706f20bbeab891da85a312a4ae740ad827a467486182ef08ee43f40569155031e068c0d391232052477c08f811d09164774a4182d10292012c01c8379020e4be441388ef02520cc419c91cb2b8e16243c3838c891745540a4803906f2009c79d8f3d28ea14fc8eb866b23b2122c060807d0ad1122e24584cb2906561a335cf3b1e7a51d40a481070ad219ac0b7882d23964db42cac339025115a6ad09590815b430c177847721fa052409e919d00720de479d8f3d0b2a448c08f811d1c0e40a40d891df015a564407291db0cda4774a3a862b0b46568c29f875523ae15a4249958723b119b68ed80e50292012c01c8379020e126497c882711de04a419883392396186c2c48787101d02b6861813d05de11dc87e8e0720520524025919d00720de4083802d02da05ac8ee91cb067204a44138857015a4fec8d5866d2b924762056c379015a4be4168c49923b50b1e16386c705a1381e0a4919d06f2041c0138021005a55ac080926702d6381c14b91cb05060ce4094882710ae4fec12191aa8b2b11dc87e814906f2009c0108197033640a48ef956b0202499c06095bd02da05ac14b84cb23b6475c8e591e7067251ac4138857116e083c009845688ef008408b9123031e065c8aa902902be55aa177c0810912128c25484a723b2476c8ee91d702aa11dc87e811705de56cc8914477895247740aa84a323b21224083866508ed0bbe01c8379004e045c89181972052071406090770996510209ed0c300720de40138021027a43f408b912305de16548aa815f28ae507c0cb819b2052477cab58101038a0304ade84a320ee132c8ed91d723b251060769586a83f430c09e90fd28ae50b42ca915502be0bbc1bc8107004e0064a0f953d23ae039493991d923b6510407984cb2b59515e79d8f3d02aa054ca1ad1dd239651dca37856d2b8150b6016942ca83f04f487e859522aa057c17790c306f2041c0108f3b1e7a507c96891d901ca013ca9e45958b2a476aa16c04f009a4764ae491aa8b2b04f487e81172246430c07b864d23ba058c25485948c9b03dc0c78151020e187494d4595a18604f487e81172246063c0a882ef06f2041c79d8f3d28ee1654a9e85a3009e15ac8ec42ef9e763cf4a1a91d9283e19348eb413d9e763cf417791d9283e475c09e864d8926476a09ec2ef23b2128c8618149009600e41bc802f027a516ca16807d01ca1fd4506864d004e008400c802d1e763cf43cf95c10a5a56341c8542d8292012c01c8379003249cc33588312ac64be2335c16f0c9b128c09a8107005e158c3358482827b3cf479d82ef23b2507c8eb84a3218600b48ee95d90c82576c110942d2396515c326864109460524025803906f2041c013802f1e763cf4ae6845d116222bc4528a0d11d6200c414946b2ba60ac4060928b0aa204f41bd8584aba7575c81455cd804e132c06095d2a8af0524025803906f2041c01080e50fea01a497c8a0d11e22294413845d28d657748aa91db027218741bd8588a85b19042518149009600e41bc8107004250b4034953d114a1174265945700fa57748aa818f2b9a047489155dd80fa55acae955cd9e763cf40c79123023e57343aa545782920de4013801924e603040b5902928ae4552aedd5d90c82430c79e8f3b05de4764a0f91d70292012c01c8379004e00641988329043e51ac1ac8827116e4be422e80e5099649cc061816b205203bc8aa55d985de47648618149009600e41bc802d044a0cc4194946b104e4be4a1683588cd719ac86a8138a85b0064072927302d654aaa03c027004200640169406a83f128c0138021003200b432792e9044a0ca41ac87550f36507a177d0c30292012c01c8379020e009c0108019005a00bca1a82ef23ba50b48eb84a70c9e55e49748225066204a4a61882720524be4aebc0f323b550b60a48107005a1114336946b06620894320845b0cca22c2336c10710421996506956085df50d433290c3005a12a433691d705de575ca16822485df04d40108019005a0394044816f02da472c86a915506ca090c07482eeabaf19042228149009600e41bc8069114a116aa1ac48f0916477433691d68ccb430c0a4804b00720de433291dd095219b48eb84452bae01a445294350c82116aa1ac02d286a0892aebc02100320394044956382da54ae8aa948381ee476aa1ad0c30cca4774a16c3290952009c0108019005a3cec79e92e928ea0d64ae094bb0d4919b6016864f044a0ca4a1683588ccb0524083802d286a20b49b6866523ae193c112833102511996a1a882d26da0524a95946b0c820cc411244778292012c1bc8027094e476c8eb945d2ac640a21bcc02d049a019c33290fd0cda472c12c8261233a4784a4184a30952129c8ec91dd23ae575c861847706620de411286412a55575e33691cb04c2478412991ab049a00b479d8f3d2bad520e33691cb04c2478412991ab049a00b479d8f3d2906575e94b8669048d574e81484d323b554ae22294352a56116aae7c16d2ad5520e33694830652))) (q (ReplayFast.packedGroup 6 0x283441b884d26a604e409d817d02f607bca8f80b30a36387c98d9294853f3cec79e849905a2477209ec013022a044c010802f1e763cf40b291db027a5644ab59029053e126c24c848d23c247748ec82d1a8b61d5214fc1112246043c87e80fd20ee023c01b80e500960de416891d909f255d414f881b23be201c0a7854123b90b460889123021e43f401b804b06f2041c01782d123ba053c3fa9335141a500409d84f70aa211fa168c115022600bc79d8f3d08890a7e26a9472827b02040098165027a07d20afc79d252d04f609e862923b904f62448013021e43f4025811122460de4016814f027a476424f91d7007a215c3fa9335039a073c83b91d52a920b4c12180912aee46aa09ec013021e43f40a791db020e04f40028665021e43f40a7848902bd04f600991db053e475c25391e1021e43f42aa814f091202040258379004e04f4474945d205256c48ef860f0e290a7e08790fd029e12240838665007a043c87e814f02bf012c1bc829f0fe904f601688bd0cb611ea069c12f0449004e8ed864d26de034c08b91230026478416891dd093a04f4861803906f2041c013802d02be11dc0cb819b010240a48ef8e35038a56c4265907723ae012497c8803104e22bc336812882bf034c326815f26de004c8f082d123ba127409e90c306f2041c0138021003254f4093804f0092001c004882723b241dc40988b701fa022424f91d72b5256e2326c0d3022e448c16891dd2186455432691daa8331e3c2c4536f81a6479e0ee90771cf703a4703c1c922a9215e42b91da9187049c9b785848cd7230c034465b8cb61974ad540d3a1fa0b448ee80d323b215548ed801323c20b448ee813d218612741bc866a8e2b1e3c2c340d3a1fa009c0698081093e476c8eb95af0e2a215e07b829f22a91c5616891dd2186012c00991e1093a04f401c8379005a4be44018827115e51ac336c45d066219043218225233919ae02580390cd619b48aa466b81ee19aa336c04b00720a7c28ed4190fe90a7e076829e81a743f4025801323c20b448ee849d027a430c06985510cda14748aa466d80720de48ed94830cd71874404451d81a6154487e804b0026478416891dd093a04f4861803906f2041c0108019027620c441a92f911e20394044816b23961e542c240d3a1fa034c017804b0026478416891dd093a04f4861803906f220c497c955b23b603b483b40d3805e11fc27b90fd0096004c8f082d123ba127409e90c300720de4083802d0272556c8ed907701da1fd499a940101a6448c169824323560dac245c1d923a90b4609e801323c2430c01c8379020e00b401782d122aa122c8ec84a123b603dc24d851d08ee43f402587f5266a283409d81390aa211fc24184f70e2a19ac12182d301a6038483b466ba1aa19c40b7879d2b7d147600991e123b6126c168915501ee122c8ec84a1027a430c01c8379005e158c23f84f70a3a43f408b91230a0a15ee83b8049273a500228ec0f706f2041c025953c89b34be442681ee8917476c1bc801323c204f4861803905a2455407b943b1096122c87e81172246063ca64448b809e004c8f08491218600e409e837905a2455407b87f5141a50ec40d8107005a04e4245818f2246075c0ec907723aa13e406982d304865372245c04f06f2004c8f08491027a430c01c92f9104e041c092833106ee39ec8e542d1827a004c8f090c300720de48ed82d123b2070c0e6912320ee03b404884f92876206c06742d185a243f4025801323c2476c24d816d027a430c01c8379004200640178f3b1e7a1284ab580892052039497c8827283a448c08f811d088b12840b6856308890b460b6802f1e763cf408d811905a24764250856b088b120c314943285a3004c8f091db027a430c056c117224600e41bc80ad038a41dc076943b1036500209ed0c3028e01940a4815502a643f48ee91cb022e448c09e9029032e023c24591d709b2476422282d123b5136679d8f3d09420bbe177946e8917046479d8f3d094a50c4177c79d0ada56fa168c4d32b52204445a8456827b430c0a490fd02aa47740a8915500ba01940a3801323c2009c010802d2ad6128425291d923ae476c05695b5027a22f446b8510827b1114ab784792356196c12340ad89f2077483b4013a186008409e801302a205548aa82d123b9004e09e942d015a430c01c8379020e008400c848b0026477425482ef011256fc07280fb0aa241dc8ed9555125a43f408b856b22464764048848d273a55d2177c02105a205bc85d4013891604f4a1680ad21860de40838019024e2084413885d116e0bbc28e84cb09b2475c24a954b28a2117422b91d90c82004c25192730af61a948d5865b047a54ac0af816b21a9147686180ad285a04f4a9882ef86f2041c07282ee89b3041c093882911e250b41bc802109ca477c8ed9571093203b430780e501ee41dc2c192d122aa15440af90fd09631554aa791d8891704f4010848b23ba0b443cf90ba891750b405690c306f2041c177857f027a03940138021003200b406092e92985111e2b595be827b430c79d8f3d027a05240aa8153286a43f209ed0292bae04f214fc1cd20ed04f681480ad020e430c093882710262084506942d027a467401c8379004e008400c802d005e3ce479d8f3d2a7a1224245866b0afe55c424a848f23b24ba42a485c10cda) (q (ReplayFast.packedGroup 6 0x9f42048398a0531dfca6b471586521c5234dc30d278d11a634d84689e7b05dc2d54f3b82ee4e6c1ce4e7ba6360e7a703d2470fa1261e139922691871c5c33948b784da0882445c93111160db2456c4a72ba9225e025814f100d215e04380810e220c5a050c0ff01c6027c050484d8e36142222bc6f10e49002601e88b5100e002422b483782060de2419c6bf0d9e0b22409c0a501461b6a406c0b900651c5619380328d0300c4111466d8e1e12dc37786da86e70c7c1b993490731196e3c08e1a8c9b1eec9c045958e3210543ec4585864e0ca425f457ba66e0c6c406456d8e8a1e9217dc08128950bce17d86cf05e513a62fd86071ad9122e36387cc853f0a7c27543c9842e080a1cdc3c90735111e0808379812e499a177c6ef04ea4b4427542a981760a24053429f8dfa499c276415f8e8a1e8208dc1c30b7d034e0a49426815b4be44778586800b0a7c0af80d321fa043c8618379020e00148ec804f015a479ca9e40ad81a643f408790c3022e448c0c78e06800b02b42a8815f01a643f408790c30072045c8918005010e0de4017847f09ee215c2bd802f000a021c05685512ab502b60af80d321fa043c8618005020e02b48ec829f023647841388277055246748e591dd067204a441488f10f26161208dc11b23ae111c17791dd053e057c06990fd021e430c01c800506f2041c09388c3104e1e548e582692356013442b92f8888f034c87e810f2186045c891800500fe009c0cd819723be56c4814411b85de034c87e810f08a6046c2a542ef815a476406990fd000a020c043802f1e763cf42b595bf2b1251ba14fc02f01a643f408d8119053e476a154c0d321fa046408d80050106021c79d8f3d28ea111a056c0d321fa046408d80050106021c79d8f3d015a123c24891dd23c251d4adf856d28dd02b60af80d321fa043c86181172246001417791ab04d64784154818f22aa02b48ed42a981a643f408790c300720de4027815f000a0bbc8d58265233a09a48e5811722460aa441391e725f10bbe177907701a6077487e42ef81a643f473d80d321fa045c8918091009e057c08790c300720de4403881b2aee077c8ea415f81a643f408790c3000a020c0438f3b1e7a05540a991dd05de472a069c0050106021c79d8f3d01a615442458149029a053c86191cb23ba057cadf448b800a122c8ee84e92176020c03f862903e9140e1c28833027113a600282770e51047e08f94288917034c2a88005010e00bc2aa91d908fe140c24184e922460474088848b04d209bc13b86712b120d741c6451d89aa06c408ac08d0229122e8e591db09320de4025885709d2448c08890c300724be4418810702720d9424544e981a615548ec802f000a021c2a8847f23b61264aad907709ee215c025813506f2041ca00881b105e201c09c803b233a09bc13290d485a31bd4918413d810601fc0fa411581ce02ca069d1db01a605240a6814f2186472c8ee8005010e020c79e8f3b02be56fc089856081a7012c002807f06f2041c013802f05a2430c0898115053e034c09d8831106a283409e88f128ba475c81495b123be150c8ee860f0b0512c615886da85a300e4025800506f2041c16880d3125a4be4416849b26da47841388277233a16548e540d381da41dc06981cd22a9034e0258379005e052c0699123023e047408890c30072476c07b829f0a390b46418892c81a7476c025814b020e54b441880d306f203dc9b8861d0c2e47748ef8897027b00f424992f881a7001403f8379004e00bc0c78191218640a408981150c9a475c01e91db01ee0a7c97c4005800a476a009c6810165001609e91550026043c87e8111224604540898379020e009c01780f7053e0b4481484e9007a475c00280fb01a6477430e864d26e21544258464d832a56c48ef40d3804200640b49598800b13a400280d323c200bc0098113022a0a7c09e915501ee0444891802d20ee19348ec847709f2206c456865b08f11936274803d23ae04f48aa80f70026043c87e81112246041c017849f0a8a477c0ca861726e2261c2a885f908fd13a601780130226045414f813d22aa03dc08790fd02960444891804b06f2041c01687f5266a283409c813b0aa219348ec84e920ee5004aa484f705a611fc121808521aa04bc1c544e98026043c87e813d22aa052c025802f0226045414f80f706f21fd432691d9020e044489182d12052008400c80fb09d247740b4866589420222274c10706f2004c0889123021e43f409e9155005e044c08a829f05a240a407d814b009603dc3fa864d23b2283409d855125f221340138f3b1e7a18740f781950a0a030493391df090e3224274828309c61c5c36d464d8026043c87e8107027a45540a581112246283409c933501a603dc01684712ac247740b4847720ee07848ea836506d6472c8d5924f048e19bc3ce839288ef0244aba40d3805e004c0898115053e04f48aa80f7021e43f40a5804b06f2041c79d8f3d01a61fd45068477027647642a8956123ba05a425494752b7d034e009802d007a00ec8eb919d0c9e034a23bc4a3020e0de400981112246043c87e813d22aa00bc0898115053e0b4481480f7029600840169335141a04e409d85512b9211fc86a84f72522500407d9076853f122424d848d23c20a7c8ec42d18322023c01b80f70296012c3fa92f91006) (ReplayFast.packedGroup 6 0x599ab3cc475197959de3d9827d2b3b12bcace567584d60922b39c3e923f61b1ca5e56718dc6202ab37c813031938d604b8e34acdb032417e566b8e0a1f42b34d43b17d1599e3478722accb1c242578800abd712d4af556638de20b2ab30c46308a14f1e13393c6a8bb18cca2e565f830e5612b2dd6292cb62d02a44c2832911597637d83ed0f91596e1e28b8eacb30314a59809b0b7d595eaad8726acab1e043aa565388060ffc652565186921d529d4c27b06024ea2b27c94f10d15936021804106b9592e057903cac930c04623564788062cb2b22c403080a3022b20d64107b60f645c7564388264c62491c6330e0608dc491564197d20f745755631ac6231841eb8d26ac530f741e18d26a81358a4a04563f85061bc4186951eac7b061c7445609ac12587ab19c7072c6558ee1ee8b40a4ef1ee43889276ac73491c9345637880a3062b1ac0dd014d58ce3828c2cac630f141df8c8eac5f1c44976562d8fc61fa46ef543b8e2250eab15c3fd188d58a61e283c117d1062e3db871925d906260c58189259919be2ad84710cdd589e3f48da4ac4b0efcb12501d82ee4072b12c3c31631588e1ee83d716315806b0083baac430eb436d561f8dde10ca274c60909d1113e227847eac3b12dc277561187d25842adcc7b30ed60fec18f95b92ba9572640995c8ac3706bc7fa5619aaea5122b0bc87311f958561e183c115d5104620892e48cdf1c4c33753278fe605249935613808a010c32c56118822523a543c383150d539e0c794e6ac1f1c24af645d98dde1764b06c4bb09e1582e3198701096a247a9e4c63327911d2e3a5874f0cd958268e08508ac0f09ec18095acac0b55ec062560397920c046155601850e0fdaaffc7150ea957f635c873b073157ee1dd83b7064a0fda8e8d5df23a157e60cb9016abef0a3420783b6abeb0c9474455f3840a5032af8c77b0cdd57be3a387a6abdb12bc48f526b8dca1c2493555eb8e12247aaf4c3770681579e02a80570ced579636c82ca90c708e4418c863106120e641c817aabbf577c8f248d991b2143a9a8d35103dd004e04780ef0322004aaf1c421087245faa73c10b02a2539aadec6332b793a9e01780311d4d39663d9831f1c3e1ddc72c55e182ee5772aefc42322b557761fe82810739576e9898950abb31b8c32255d7878609f4ad683c3015e4e2421381b6abab0fec9cc55d38e16115aae6c6330e02247a295c52b0ea91aee35d839cab97025c0c655c9823e0632ae3d1df2ab6410aae0c84310e156fe97585acab7356e444e85ad0d6e24caadec77312654b1616f92c50cc151ce19394728ce31c4c3bf8670ab731ecc47b88fd12664c5c35c83a0a8c3201ca305473850a51caadac28b0482080aad9c22b0ce156c61e183c115dd10ce25b84f0883710cc20d917ea4eb1bbc93a55afa6b639c29e6c76b279956b605786e9054956ae041807d062d569e25784dc8187040c06155a3a18a44940cb902aab43434c82181a322ed5676374891eab3309cc18b558d835e06c48bb558788961322ac2c287064a0f9c1dc537f87ce4dfaabcc4b50b5d55d603f807d072553fea7f8c9d06ee33c2a7fc37f29fd138627084e70db54f7620893dcaae718cc445c775046e222aab8d12f22d2064481d556f896616b2ab6d57b0181558ea068b36aac3551c04b82ceaab7040c063554b84e60e4a245c48b077154fe1ec83d5175d3d7ea9f954b034e3d7aaaac6910ef619c2aa8c40f291d5536abd94e09ebf552c0cd9110951b3d7c54681a703563f82aa5d099032a42a2a9fd15b218e063c8935523aa46327c1bb8cf2aa6333d42008c54aa57029404b84f0aa470e0c1bf8c5eaa3f0b34acf93c4a45748ac12354ff87063172a6ec39306b5535632c94d504414b5e98992e29d130a3496b46bd89661af448f931711f23a22a64c89f114221bc42182a5087e06daa59c097018952b63788726a9430a0418f8237111f0db416f887b111d4dd61429374a91f0a348fd54898e220c343788723059219e41029478a90712ec377930ca8f31b7c3ae8646a8ef00c42279028a8e70854101546f8de20a1c164545d85021c0c545c7b31515516e1e9830104f64082a2bc6e10c62083413d83df100221a4153545186ee10048f4544b846e4c5433d8898a8831c44141830d0de20bd495082c8a8770a0c37886da9e7b12cc79e501b815e0f7c80d5435818a0264a5643c7863a0f1ca4754338d4251e2a16c63b28654c363dd930ca537054494d54298296569a222c9690889140e0a68502a84f0544aa8541f8a6e5282871c05721c53e1e2598f8692271bd44895371821a4dc2a0bc0912ae5502e2d894b2a72f17349cb4ee98d823ba2861c31f218540a6389902888ef03b423b540781da55d29fdc14f2ac14fe6127953ea7df00fca7f53c781fe55329c0c6f12a454dbe0739416a6b309649f753498b8a502a34bc77b0d2d22b613888ac855312f41545295825e501a928c0fb2b3948c61379584a44f09dcae55225894e55e28f3c26b2b91478612793fa92a31c044a851dd8dd6244a068c0e701a1475e13693f8a2b303b48ac506981f241a249ec76d127924b60a4892c8f57099c3d549078082241a57bd36915ed470604a956ca3570994a44409f81fe027a644c0fb1911467624f935882571b0c095512383f2494287ec49f2449435602191c0a187))))) (q (q (q (ReplayFast.packedGroup 6 0xd6aa6ec0790086010403b94dc90570134415570b8e1a4bd2682cd052b095c262098e1aae0f1c2ca6b570589461202986c63126191a6e378869aae070abca705701ab0a07649bf4d059a0a4dfab7ec6d909d5576e33c969aa61b1b8c91f52d38e2249ae18687889f0f477c84382d7237d302e605840918393b5e14095ea9c0f0a343364d33886e1f0a698c6a50e5120ce37888330e4d34be76b91a49a4717549354d19abb623e2687c71124e934161d8930d2ac20854969471f8e3e1b6a67dc6ef2c5d32a6057903499271bbc3788bc498c7381c4944c1b8b2e1e925dec70d12012d16250848292031bac64948618b963e1a311c6231a4634c448092b08c47188c68c87e50c0634ca311c9011a622184687851b2df6188c30f85810c3634bc94287c919f62d141de92a311f223dc47e88d326b622ac7c38bbd2cba318c3f28d330c121de43318ca91a0a16541fc877706ee306c73884410e120b5c27e4f878dd202bc7c356fb8b821f1a480c6ed1a61188e3118cfb250a34c2311c8611a1e4a8c97589012df6188c0f58b44adf7142c68286092df534c669896fd0fd6348ab7fc5cd2b715bf63ef85fb1a65218643096fd2946348ab7ec6072df71f9469956f98efa163c8224861adf2218469156f99a6217cc3ef8d3290c31fac69842e1805200b40c641ff84ce07fc17082429057093c4154011905e218400856f7811a0332b7ad62d1bb61f7c6ee56f3894a011402880ff130d5bc615d8836addf12cc37480af09b6124c34e56ed82ca46cab74d6e90fda528c6485635851a58d2b74c7e919415b9e6f491dd1bdd5a4e1e994b6ad1f12dc2755687818a52cc14983b8a643009c03e8132907b1ec4951851b264105ee00a883d02f559f63778e890ea24c74b1743e1a74a0f841069687128d4e161469384ac4b113426455b98a3649a2a15c1731d114f6e04281f4a55f4bac2d54f3d91421ff42e88f3c918705dc3c1c5c729f11a762e593da867f1a74b16869d067e1e0c3f192370dda1fb494292b317d635746df827d1c3e05dc95747838fc61fb45c8433f8d3a1f8c19f875b0fda5974648433f8df608443da869d06fe0fec3f1831f072e1dac3c387ed250a1f1cb2e92b3172258942e0838d192236fc1cd8177113a56e4442935b0a360cfc1b68da7040a08ac3c58417188e44acb4787831bb11e2e3888283061a230a355c71105060c34b4982cc8d3b0dfc1fd87e3063e0e5c3b587870fd2528cb648ba32cfa1cc43ad87590f1632846f486eb2dce0fd45fe827d1c3e227c44e886f26264d6ca15836d0d1e1a746f7968318aa1c443558d6b2cae02bc82090330b320e4a355c5e30d554abe37480af0b965322355d2af0bf21aaab73c6eb27561a3c6f7968318aa5b6638896ceacfb1f8c3f494a3063e1dacb748bfd1c3e1fa4b6c889f10de227413e87e917465b243d996e71bd21baca15868f1bde59f49e456e98fc6528cb64837f07f60e5c3c396e9071a0fcc8f496eb882e5b4638896d0add31fa43f194a32db21f8c3f494a317460fecb50889d11421ff40bb87e3063e1ecc3b596e71bd248cc6b585cb24b15b9e31889332cfb146c2fa8db4a857194c9498205054e35aa91dc7f90002202291bc3c307822bc23c1c70b0f065722461d67d05ed1e2637787268d57365c1158db505a61aac3ac87891bd21bac4a88def0d1e48ec8ce88c28d5709f43d989330d564f243188def285637a491b9666adcb0424a9e56e38966247aa15c24f285558b63f6962cac5f1eecb1756e187b2581aac6c1a32b1956c61e295b0a4eb1ee493a541781d6505ab0ec6390c9948c6377961c83fb07f4918545f809a517a2bdc75f0af54abe291858b255d5b7e61a8c4d08ea30ba545c6330e022a2ab47c76b1f425a0c44f87912d1d5a0e18f96831f415b7614092b91f415236140948cadb723dc47e8933262e1ae41cf56d98be23732b6bc6ef0e420bbc393466f8efe19bab09c6f32c255b5603c8043008201dc1c9835e8cab1a3c32a56d3815e412ab68c6f12d9f0c3439354138212504ab66c2371bdd5b2e1408398ad930f0c1e28ba2ad8f0c3420b56c58d8a1f32b57c2052d5d5a861e196a0ad870f0c1df8b20ad83112423753cba45a4b549e556bf904a034aa7ec1cf29f94f7e378871127bd5af63888722ad771c3c284559d8e0a5672b5cc68f1b1d52be28594aea76f1c3c9db47f9829e1fe2b58c5470a92119cb58439b82ee0e6a9e5d3cb0b5d57b637295ecad6f1ecc3838281123d5ad6b5a81b5035a403ab5ad17f0352412ab59c4a50a9958e6b1c966aad6304c4044551f8506547ab57c6792d5b1d643708646a7734ee4b3556aba1fa15f2b54c2830e220c3417a56a7a62e256c45087fd0a361f4435985aead4b1c4417b56a3a1fa152aa15c1f72856084ab50c17727315a7e0bb956f8b9655bab4ed677113d5a6e38792f4ad231c1cb485699a06645740c89128ad2f0a0c17b56958d8a1b343915693ab3e0bda15cc2ab05721b6ab48c705185d19ce3858672ad1f4c4c44c568da15e06b4867415d82ba0512b45c287062d5a263888720a6230e6498887c2accf1c2cb3355b38e261dfcad95687910a0cfab42c05300a2078a9f5d3eb128d430e1e690c2ad0708dc44e935b06d95a0603f967f81ae4bfa9dac947128624cc97593b4acfb567c165567b85e609ac97f56678dd6) (q (ReplayFast.packedGroup 6 0x1c82a28c6932be1239e28d8911122e4b5447395b90c22156a9ecc0432b354f2e3b884031ce14aa695480cea70f030406386f12af54c061a394baa58f0d9c11e466580ae1992960c709063e0fec3bb82370886244448c922d0ffe22447d092c7258147c6901904b035e436a8e5c3cd270d4686115966ca0fb203ca244e61896a249c4ff844285bf1c0c16f4e598ede5a9a703c6b52b59377637d83eb0f99376e37383e50f85375626884fa9b9f12d4adc928d09fd36ee0d1903c97cf1c0c1408be68743146cb5393cb0742254c35a87d09b47146cabc4d598dda4aca692c68f0ca502ae6928ddb0dda02ac9598dba9a4b02ac6dd860329052f9e16f843b2d05110e3b98442971b1ee436884c72bfd0e6e3ba968281572f9c6ed86ed0f8e02ac6928b8d02ee2f9c6ed839b0ffa5c4a682c76d12291aee1ff876f0a360f0c0bb85af2d4e1aea66fc51b1cb12f9eb8c94830c0e2f9c6d14c8d8e721cbc39a873b1e592f9e1cd87fd2e391cce31d86390d490e6e0558d25171a1ccc6ed8be70de22284b2e8c8d063a4acc6dd971107351cce4508b8d015634943de96f52e22337cb5094f4879f0f3c373827d1142252c2e681770f861ccc1cf4ca98dc21d742e487c2988718c43d9827d2ce1202e31886e1095e202a5f3c8a117ce02ac6928e1f19bd0b7e2038fa1046e398416f4a9ba356090c1348356941709c4111447386560a441dd40ab88e6282c66f8e89064a32341bb838d081e02ac6828be715362a5c9f296f5171a1bb4b3e87111ab2595c6544a99aaf602fa505ca0b1bba310c54c895719be1dc4b8b4a999416377454c907d1bb60fa46468b8d18861c1c7038d0517ce0c0413d80ab10de21eca2d95ad05be373c6ac89131baa08dc66f507da906282e54c8c4314160fa46ed8cdf1a0a2f9c37386031b761ec4209830104f602ac98c8dd50c1258444914a0b991a0e3466f84131a0a2f9c621830101560ddc8e68e1b0efe375492f8a0a9533310c7038d0517ce0c0423980ab19be2a6420983b523aa0c94ad5930128a2323254cc47319be51947038d0517ce0c0454c8c8d071a0ddc8e596f5116e495c8d0820d1b9d2a6654c96f49c0f34145f3847307a60f6c64693e91bb52a6623993e8826f12cc09b447388e65c6a54ac4b919f5112e37594db2c5e112ca6a495f86ba0d64137939088e741f46ee8413171a41f46ee817301561eec54c8a951c0e376c9ec87630e861e043bf8da31baa337cb2f870d0dda4974a5e81c3075a32341c697130db60ddc47b91c922be4d6c8f887ef03d2079c738847312be08c497c565f9c0e524c6ed53d9a0fa386c6ee4e07971a41f46ee85a502e61ef42e693d91ab2386c2e68d0517ce1b9c1ec87bb0e861e043bf8da31baa337cb2f88f90ffa4c4c4a587c30eba373c949867912a222646c28e071885597e3c08da30a3617342d45611896a36129ecc4cb015634145f38b8d296617acb6952df84f60c04491507da0fa2e3295fc4650a9941f63e781732dea41f425992bea0fb1f3cb7a94bf191a1bb46828be720fa4afe9428d58a0fb0f6437485cb015e04dc2d5843f11f2232443784dd0542114c102820d0cb2373a09bc5cb0b564f6429940ab99be100c6ee965f1886181c6d187770c0636ec28d8719051a0fe45c680ab191a0c94b0893dd1bb605cc2e693190c12075c6ea85a91b0a0bf447c870108ea08ac96b40ab99be0cc41c68a971536100c6ee965f18862e340558d0506620fdc09b93dd030605fc966817306ee181c6d187770c0636ec28d8719051a0fe45f386090386075c6c282f905fa12d4a70822b0b5e23e49898207015e356437c818b259e09046ea84438e024afa103c42b201504de2018ddd2cbe4b7c62140abacbe310c14683f91a0a2f9c54d8a9715322a54a6d83b3076e523c1968cdf071a32341bb840307a6377438c86070306074c0e181d71b462e3401990ff22ba0be483e8443026e07a4a7088b72066468405596f7040e4aa2b2fc40119bd50de39787c2a5bf1d1c96f4d05a86e373c6828ddb07d6495aa87c5d50dca4cda682cb8d1a0a32343af8cdf06361eb43de96f50c06104c3038e1b1b76368c304950f0b9a146c6c288f724d1543e3c0877f1b46543c6ea5437a86e0fac6ed86df1a0a32345c6965f1b76173499b894325d65c543038da32e3b56e43048d84ae2b50dc1f596f4acbf50dc1f586032de950dea1b93cf2de95226442940ca86f337c3208d05191a0e345c683d508265144a208c42a773025c0194d05a6fe50dc19287bb2cbe2a6c37883e7152e4ee46828dbb1ab22e342e59585050e558410f8dcf02e65c54259937f07f216ac47c87fd07e225643e88707188652f4a448ddaacbf2e34ac2965f2e37061c6dd565f8e1a37743858dd50eda1c3c6c2937f07f256140b984b52cd6254c96a85ab0b96597c6ac53b9a6fe4ee4a1bc4131bb94ee619287bb2e2a5c6c6ed8211286e17049dc571b8f9e520e3de96f4a7734dfcac28a9b152e520c6dd83f902e60a1c3dd866d257a361425693b8acbf0f9c9448ddb2cbe36ec9bf83f92b0a05cc19287bb0e1a1c3c6ee8d852e2a12d4b35895325aa16acb8cc5cd17195c5e38384050fa15c563b6876f1baa52ec6d157138b8216ac25985e91ab114ae3dc852aa4a71cf439b840b1146494ab88c3fb19bd5c3eb648b4b07ba34e2b86c0430082) (ReplayFast.packedGroup 6 0xd5c93286c90da60bdc17e975b0422103c69c495d86d21d441ac94f107ba0f6c585869b15e10d8631d863f05a6092c4ae84171e3e08dcbbd83611ede0f141e08def04222fda1b0c63b0c7e0b4c125895d082e3c7c11b83691eae5dec1b083bd2d96227c4378ac91bde08445fb8b9d2dc24a146b24ac98c7618fc169824b12ba105c78f83691eae0dfcbbc823715925dea4aec3690da61d4431c863b2efa5e041dc83bd2f0608dc6f18b9d12ba084415d95851bde326c3ae86df06360ddc75b8e0d033e065c9f5495daf025df43a886d307725c84bc182370c7618e46f182d312ba0da4ad58bf72f0a326c1f4835b2f0e0d9c1bf97790c762b1c1b487430da21b043d187a52866150c08180ff299e443c6b2810f1bf55e1e31d82371bde0b4c4ae83690e861b4436087e92ef21e8c3d294330a86040ca6795331ac95e161bb820d1e015e0e3a886d32f020b4c1dd863b0c7e092c1b48f17039e10f476a57818c7618fc169824b06d25e0478b8f1f074e070478d842f1da95e06169863b12ba08dc563890aaefb0b4c31d977d12ba08dc563890b06d21b4c3a883bb2f023cd41b38e8f038e39babc0c7510da60eec31d823706d20b5c1808bf72b0a326c1bb8e3f2eff072c737577d8c7618fc169824b1e2a18ec31f82d304960da421d8f16aa6b3d4c76e81a52a6a53c47335723a9e201b41bc4ac98c762b1c31c8de315920a0418f863f0c7a1d7436f93110b825c8c9259196ae470da43a1863b18365c8abbdc623046e3082a50c7750e06101ca5057799bda33cc11b8c52aeef02140438392aeeb0214043838aaee31b049585517aa2e3bb2bb6c4f721f95dae13986d10e9e1b04278854902064a42a8bced50cba3bf2a80c497093a3e9a7b1cf0b2ab23c8a6fac1672bcd295631d863f29c917f631d863d090617f4240496589023e7a1b4c3692e49257650c8ac9046e2782485c17f03064b321b4c90b0c1a5dac3cf87870c7618fc13b82470cf23d8c3a186c90da21d3c31c863b00a6014402b896514322ae456485090afa295453584751bea3ebc7928e4f1f663a7424c823101da154c44b836912ba1d743f74f639ec65db4a80863b0c7e09dc12386c90da653f2a80d5172ed61a84485879f2a015db6a8b97312ed61a84485879f04ee1d0c4ef88232a0354043165517ae625dac35082770d921b4c3a886c102ce4a44af3831115e61f24bb68c0f175631541d983db18420fec7b74f63ae6209dc369875105a63d8c03e81052a2e579cbb683b3289e3b9c21b8f6eaedb1b4c3a894c5082d545e48597312ed61e7c7b181050c5a1a84a80c74f0c7218f4a804f6385a65cc4bb586a1121609dc3a786390d8218f49488317042250cc01a816b1ec65406b9383caa4a310fc775490baed618ec31f8277048e19e436486d30c721b04a8b976d15462a9c6e98ce32ee25dccacd83892a0232444858beb04220c3416482cb05ee567c1f9926f24a15dce36486c106221c9abb8d76b0d421b24a8b86d30c7618fc13b824705ea0bf407f976d19c618e46e98aa715465dac33c80892d520e245f5890b19215db6bb5879f1c8e5cc4b9fc1052891545eb9f863b0c7e09dc123951704ee5dac3cf977307165dc4bba52c98da61d4431f863d13be303c4f083fb18424b241dd573faed61e7c31d863f04ee091c33c83f9082e5db4bb9838b2eea0704ac2973eaeeb5dac3cf8e46aee705ac723576d8d8218ec6ec8c4719c65db43818899046e52f448c8ddf17221ffc1ee8a011e360f9c5f555179bb2311c67184012a2d5dc636486c10e4e5dac1c486c12e22041410894330fd62b6abb7c2770e86208cb98576d992237646238e9719c55dae31d863904ee1a940428392aed315041ad57678206005c933576589525d7abb1c7ed17413a3674697618346064472e575f84ea1ccabaec4a70e415d6e31c863f2e3d5d667878e0509a63c2ababce1709aa3e8abaad29f1c8d5d4e0818726aea3040cb98574f8da61d44a7883b92e1d5d1e31c863b04ee5d1aba6d4c308dd5d2e7088f7509a63dfaba4c7e91ad12f061e283db17815d1e25386a4ae8b3154ba1c7e918a55d0644d89c0ae7f1b2436097110e4d5cf63f48ba0ae771fa45fd57399d663adc21c8eaaae6f09ac1225733886e5cca746ce8d1cbd5cd679a8f0105363832b99c43d1ea55cc636486c10e4d5cbe3a187a4ae5b3edc30b8faea67318e431f804304da4ce4111572b8c7618f42b58482ae531b243608722ae4f178c23757258d921b0439057239bb217146e34dfb9bf63a842698e9aae0b18ec31e9704aa8b55147718edd085a3b62b90c6390c7e0ad4b8fc26d04455c7632e8b9caa87045caa1571b8fc602aa3f3cad315ae1f9c55157198bba12ec37784eaa43f5c64310861f243d5c668c8861b231d5af618896bcae2b5c543f48deeae2b19ec3f48de8ae27327c64a867b19355bd636386cf0e4558b6b7a87e52c5a1fac6f85711820a5662b69c86b10ed5806b0083b4ad4f1fa4569568391360fdab38c7e5136559b64fb87e513d52a2655b87e51511597e4d183e515ad584656987e915ad57fe3f187df159924f6989893ca7d74fac3e155f18b1e1e8223ec58f0efa148c0b381612aae15f4a8d847d21f9579e1a8838a90ff24fc43f8950ab371a843518088aaf31c3c02b8051096e1422a7ac7130efe579aa41c70f0d8a))) (q (ReplayFast.packedGroup 6 0x1341c28893112a217411c800303ee4be47858eff091a010c13692731f3d03c612980f11e1607dc21d8f43087a072c775885d13863c7c11c41cb90a20c1444980f11e160174129843d1dd6072c72580e71c2e0cd4a7080271e6a0e14198833929b239ca79ac3671e3f0d8c74d81c71f250cd614b82bb23c20cd47ba41cb887a3bac42880f11e1607dc369875100a23c7c14b821123c24d6419883351ce63dd404e83f303960eea78fc051087a3bac4288305112603c4785805d04a61b4c3a881cb1f260d8c20c83851eea0cc419c8e73013a0eec1f74305860a03c67808f4301d603c42168e4b1c2e3dd478bc2c123813c06b9084311ee90c161c18f0b23c20a5c1828f431f4603cc70b8e8f01da392a747c09529c130163c88fac9593025405f49e1ae425d6c7ba8297035202c24e1c25306ce08e249bc2fd1e2a0be240ec40318090da631d863f05a60b741258f2286c31b24369805100aa0bf2175c2eb060e207449b82eb07f24b241b483610da61d441d99683193124de183840105d50da618382eb08020da417583f925910da617583f90d921b4c31d836924ca0bd4186975a86d30bac1fc86c90da60da41868e8f05e90da61b48f1f1e2a5ca21b4c3690ea20d6c1ab836105d60fe436486d305ea0bf4028809d126d0d8618382eb06c220761fd89c286c3084417583f906d21d4431c863f2ce6089c40e83611dce32624e1c2eb084a0c1c17583f906d21b243698401085610a46108edd1e6a3c5417e8f17038a0dac748481d860e0bac200881c86c31b4c3a882eb07f20eec183836906c25e144e189c112150d8631c8ab719310c1e1b08307181e0c3c4f04937926e0fd24f0c9e119ea0d8417583f90d921b4c78a8307181e0bf407f8a1714320da43a187eb0fd2338c5648cf293c30bac1fc86c90da60d8478a8307181e0bf431c8ce906d21d441088bb72eb63cfc780820d0856317c76e835b166e47040b289e11c193cfe21282ea93c302bc94f85e719750d8617583f90d921b4c3608307181e0bd478f8722860f285c50c82eb07f21b4c3a8944f12160eea175c6c90d820bac1b0872685d70bac36083bd0f920c1c67a436185d6285c50c83690e861b041b087c91ea633d43f4843d19e63b8c3d186a30d42208a1b0c2eb0d820d8467a87c713c25dc46718f3f2ebe021425497549e7f0bacbb88ce30d821f1c4f082752e42285c50c83690e861d443d286a11e6e150459b81eb06b64cb462f49e185d618ec677863919d20da43a187a319e619ec7e38f6b0fda10f4671862b1df925763f48cf286c30bac1b487430fd61fa46718c1b19e50c1e1ee8b3685d70c1c4ae82eb1e7e3d5c7c882eb060e1d0c1b487a30d4209d436080351e7e0d844f08417104654627c8cf3f06c23e44610833f18a53e4679f82eb060e25747abc30d07e93cfe17583611e7e58b47ab8c550fd6311a7abc6c1006a326279fc3690e86306c17583611e7e58447ab8c9918a53d5e1b486390c765c541bf8f6a9e7f0bac1b09745060e5d7c03d8c989e2b18ec31f8267048d326664c80550d921b4c207933319313b9eb8689f69933242c3a88e88860f1b4c364830719323a3e78f9728813b010431f863d013a04440194dfb84fa4c42183c6390d921b0431f83071bf6282c3914dfb86c20c1c40e82eb0c7618fc12583690ea20d6c6fd8ee708763cfc78a81c706ce3a3a773c3691cdd37ee5d589df13c20da4b9a97451cde0594080959b2e5120765d5863918960da431f82272f0a300a183cdfb06c20bac62a863918961b7c3ae863b0c7e092c4ae83bd06d20a5c1f38b0b18060c6c1bb8f571e6a3c5c1d382511d6e3b9c76e81cb1c7e03aca0b881d060d3b9e0ca818f27d537ee1b484171eae10ec79f42eb85d625746fd821106c20da43a187510c721b0431f87c71dce1e8c3d28a0b2ed13b9e1f48211077a0da436486d306fe314c69b8bfb174209f470f889f10de5c9478f8f911dce0bd27c8c6391bce1b8c36886c105fe5d7c15295ad094e02a42778d6885d725746fd83690d921b047ab87210d821f1c1f4821106d21d0c3a886390c7e282c1ad82eb0a821e92175cf1f082e0da436486d10da60bac71f82f72ebe3d8425185091eba13e4685833f1b290bae175977e9dcf5dfc17b4dfb8c7208441b4863f044e37ec78083611dce3e447ab895d0422103c1f74f91989608345d54ee79bf60d8460189f713f20da43a196e9193e4c2c3d187a50d465dcc7178089192205b48ca8edc9bf70da46fd837706fe327c3a186c10f8e1e9421d843d1e7e3b9c7b7c16d1d4537ee1b08f6f06ee37ea7b7c95d04220fba78fc63b0c7e2f06135824692bb25745e08f6e9bf7103c6014bc197823a541b48f53038e10f47714bc197820da47a987430ea218e431d863f06ce3c6c123926504d60d5c7c887a32e252f061b483771ea525764ae8bc1042254fc59183d315e12f065e08ca107aa2e8a5e0c3dd07ae2c8a564ce2f0f49257631d83690ea20d5c93283610d921b4c31c863f12ba01c402889e104460c3417b495d86d21d441ac83610da625741dc8ac90f7a0f145e0974f0d363082564c7510da60d844ae83b90c760da41ab92650d9237ec6108d3904225d6caa282f703960bd24aec95d159237ee91b82112d912b261b487512e1a2b244858c2095930da43a8970d06b20444966809d0c76) (q (ReplayFast.packedGroup 6 0xc739868b0a823e9c42ec61b1f451a2e10885911f562f6c3458e17015e17a46a7484b8da21b040b2939503e920c62f493f28d1708442c88fab0d921b042f496568b2316443458b7d0b821b443608dbd0baa13ac6a74823970a173c5a848058ba2174c6a8468b8b82164436886c10d1617442e984eb1aa11a2e2e085910da21b045c285cf09d62d42342c6c10f8d089e574863916fe18fc58b8227041a3c2a2c8c6c12df5161e028809c86d32f4c0578d44866b0594182c10103e908d60ac820f8a823e9a0e8c04d009207420edc63f0c7a00fc9dc41d19c963c8c056c26705d22482001c00303a23baa001c0ad1eb6054c0ed80031e2a3c8a0edcf43015a10ec7ad41d1815a049621e8f5a819f013452a8f22815b033c7a180ad24a10346aa48e4a815b02b40b581230e9e07d4313854c815b033c7a18a551e4602b442980d126a6040407e8e171c96049404680b1032e070c76141258c7218fc14b829b281e3c2a067c0ad10a6295479180d103b64d4c01c81d11c96049470b808d019e3bac0b5820f046a04540589757052e3eacbad97111e160b4c127929f038e18acb7b8e9b1f4e08ee44b881a846b065c0e08ec2841f033c775810502d6074472581251c2e0234056885314aa3c8c06893530d921b4c17e9711052e02c40d881f50c4e3eaa067c1d11c96049470b808d015a214c52a8f2301a201340ed8fa326a600e40a889e103463c2c08a824f100e212c40d80cf0a1607ba092c1d11c9609cc056885314aa3c8c068804d03b600e436486d30c7218fc8eb81031e16093c09282bb2de20c5c76182d305fa02441078eeb02a2201c40d80cc841f05ac0fa93f3081e179c1fa41258c7e18e48eb8f0b04e6295479180ad10a64db409187511eea0d7419d93f9052e538404b8ec3021606640928149121e3a6a0e8c0ad10a6295479180d126da014411a8f0b041e3bac0a881d1007e0254966810715923dd419d81a50249074652a8f23015a214c068823503b6083c775815126da4d4c70b81a303a20a5c058800b024d0746785824f01fe09cc18b93f705a63e4c0e8836b1d360584aa5866308060baa11ac05104e602b49a986390c7e010c11a822323ae0d3c19882971c2e3dd40d78f4f2a3a052476195431d35083e13980ad10a6295479180d103b63c2c127820f27ee3e4c01c81bf038a3b0c74d810b02920daca2f420f9e463c2c12781f702d609cc14b820f06620e2a068cfa30c7218fc07c80ed01e63d0c7258e171592475c7478f751e160a5c9fc40ad94aa048c01c8f23009a034474d8149015a076c4018fa301e6385c3a886390c7e03e407680f71e86392c775827323ae2b240b5926c83b7122431c863b0b0e3e8a068c3691f26034470b868b0d09034640c83691f260cd42c88f4303b6122403d80d102c2552c0298f23009a217c01c86390c7e475c78581f7049e08ecacd8fad0cba3e7c2508fa71f46055418288028d17206419a867d81ce5bda0edc0d104e605840298089038e076c01f8eeb1c96385c41896f681a318ec31e808101fe040c7258fa31c2e034427b84f912c9164617f9730866b0da47c98f23066a3d0c16b86848b0f126477f8fa70f3e560a183c3f908021014aa58663060d0da619a84291e850cd613981611e46013448e803907263e8c18283351f4e055424c80ad10050cd63c389690f3e3e7c7d68eff0cba0954345430581ee03b477581c51c9502b6127825104aa3c2c7a18fad2e4202b20e5c4991f4503c60268255100502b60918fa304e623ac7ba8751086e3bac0b5810524da552c9ec80ad0f0e1e7c7cf8fa70c36161c2aa81c91d3502b631f863904de088c36494211f5a2bcc7d193d910b9000e00180ad06ce03c474d40ad866a02b2078c1c7038a3e4c1b48e4a815b5c9413a8743015a021403b806f10461cca056c3750d921b4405681cb00a2015c7d18e4b0a124ddc7cf40ad86ea03c47808f0b03ee53dc12984a309523e8c7cf8fa70c3602b407681cd1c9502b60268805015a23b443284750479072e13a81050e861b0439987a528663a8c3e340f184ea1d0c31d863d09121ccc3d2816d1f4612347cf95c30b224a7a001c0f103960cd4182843d1dd604140b28002860b051c0ab815b1dd63e9c314929e83a3013478594f703ee4c1a0e5c30501e20104129804d0da21b4c31c863f06ce0d8c74d8f9300a6043c9668f3503b607440538eeb1c963b0c8eb815710625524a7b939c80073e8c1ba87510c7218fc0e58331000603cc0768e171c96475c5648356860b0dd43a186390c760cd41828e9b06ce224c7d687a319ca19f4675489386ea12243a1975f0f4a3e8c24689691f3d0c162448743060a3eb4baf87a52e563e8c42ec48d1f3d20c6074868583b6392a078c0f1087a3baa182c4892a021244b958f9e81e30dd411c8f3501e108e63a8972106b25042078ce7302a63a0c129822b009a3c2c0fb83390472217c42e885311263d8c1c280f1060a1fd43428fac8397094ca088f0b03ee08e442e889329ee013421e8eeb1062270c7398153070a03c43c381cb0fe9270ea088f0b087a3bac418825303ee08e442e8893099e3a6c0a68335070920c619c883102ca39ca418c33128223c2c19c8e7303ee133c0998e9b020e0d9c0a689c3106204e219acc05060b1e1cbaf84a90f263e9a0e5c4892ebe3bfa001cfa304a6) (ReplayFast.packedGroup 6 0x11bc77c92871dda3a1c26584f12a5606cc27c814902123b8c05f8ed90396236c30a850e839700e431c863f104a201c094824d04ae0cc41128ed2813b032400086c90da218ec04e8509024b1814910409d9de23bd4058809d00021d0c3a786390c7643f477684f9024a076c08b857d1d0e15546b78d7102fa3bf4a8b867b1ae629543d3417d8e9e18e431e84a72e990496778863b000243f477684f90162397c31c863d1c0206bc0d88ef9019e546c23785e31c8e5c946c08d870cf21b7c3ae94050f85033e25397248163032400080450e861b2436886390d8218f42a181110a8a070c77a8ef91de2027496694f12a56380423781b509aa129c24f8ee31dfa1424776957d09f23b743d387951a7d02767788ef501921b24368805300ae0744743850914863bb2001d415016100060018e73013a3b0c08880cf00023eac0be86d10d8218a477584eb0f564fbc092409d813a392c067817d0c1a18a44b48eeb1f463e7c074848d08ee13e491441259c2e027472580cf00023eac4b48fa32eae3e7c27c936e813b033c0008fab02fa18340018e7300a2027476181dd1d3618a4775814b024a385cbab8012824b1b0400086d109d6567a068c55526e1033e113800182fa00043138eea8003000c73985411f4e072c0018e73019e3b0c2a0820f000639cc2c38e4b01d23e9c36486c103a63a6c06880031ce6161c725823511d204945068001027508d67d3817d0c1a160a092c0490c7618fc47488ef266a283497c813f027609340058247019a08b479140cf841e05f40018e730c4a3e8c7d3849901ee033c0928f5b046a3a6c26783511d0508d6067817d0c1a16242c1878f0fde3eb2092cfa71f4612640be860d0f261622068c7ef0e41033e09288e9266a23c40018e73019e348478594f700d2093412782571e463d0c49082e905a60342107c003046a39ca0e8c7430e9e014c02b857c82fb000c739863b0c7a07442d2830512ca16d476185fd1dd623fc30081cd0392121c7258e9b1f3e0244086817d107620bc9fd820e91ff17fc0e845fd83a217fc0018e730bfa3a6c0aec10f02b917f65648fa703a20c142ff88ff0bfa3e7c2aa8b710c3a3e8a47fc48915923e9c0e889650b6a3b0c31d863d1f46187447f8601090e12aa564c9650006150473949659f562b247758619000639cc0e8874f0da216fc18280410c7e18f44c5924a8f57000c73981ad03563dd470b96f12afa3d0c21c8f5a860b000c73989651dd6059418281d1180a16d476180031ce6259477587ab1c2e06747ba854102ca4a7c36986c119ca177cb978d2105960fda672c743293530164b28eeb15930744368874f023525960e880031ce61b443a786c112ca3eac2df84eb035604449f78e1692cb3e8c0e880031ce616d476181931eea3c9c10787ab000639cc3a1857f09321e94832835111fe133c74d48ff82b204343f785831bee54b23f7c63b0c7a15442aa95c31f3d1eae3f78eeb0f563c9c05547ab8f562b223f7c7ab03a21fbc0e78f93039a392c0018e7302ca0bac36486d3253e3d0c17c87e10fb60b646ac8c448fdf1eac17581d10da61d4431d863d0c02070c0e785ff090e0eec7c98f9f07fe188c68884751a0d1eae30181d08b2318245b1447d88260fba113c74f0a8d07460018e7303a23e9c4b28541292507467d184990afe164423e87cf044e000c73987430d921b0431d863f0fb21c9c30d81d10f5602ac79187a51a42073c78594f71dd6093c0ac80f700d2238447f85170fde132c3de93490bd63eaa4b2c227000639cc36886c10a823eac27588928b2311f411380031ce61fb46028fad0f1e54dc7d385910a8225947d54c058e861b243ec8787000639cc6728fa70f263d6c13b81cf28063012741c4371ee933960018e7302d212a45bfc6070b4511f623e8ac98fc60baa4f0c10f2599259631c863b0b8e17346eb867b1ba1224e9a489e11125217631c863b1d7d20c630b81ab16a511f60018e730d921b044b28ac916fe17ac2a08fa708fa1c8c41880ab0c3e3bac0b2929e88fb000c73985411f4e11f442e80aa88fb000c73986c10f9218e431d86a30d423ea423e95e696ff2b244b280031ce61d0c36486d10e9e1b0430297252e0a2dfc05586a30d421c9ca6785410afa1e94029929096ff2b2430289652e0a000c73987430e9e3e5c0e485410af92b264b286c90da218ec31e860b16fe49bcb4d92312b86142456481cd180b3dd421b8eea96ff000c73987430c721b0431f85eb04221f242a08fa716fe21740558b8915d620c43d28a0b06a23c2c1068b1896ff3e9c36087c90422217436086c92cae385c7d380031ce61d0c31d863d01560da447987a509060d447cf84cf0aaa3a6a4b2c2270d823eac3e389c3269225944f0c5c70b96356a4e1c6d10d8213aa4b2cb8f0c2a3e8a449d349171e170c5ad484b83a6443a418c7430f42164636085410f8d089e0018e730b223eac2a08fa710623bac30f82271b7a20c477580031ce616447d585411f4e17ac265884b05d61f6c4b08fa2909720c47758227000639cc3a186c90fb210dc21e8f751eb6104c9a24831800639cc2c88fab044e212c2f5468b8fd62e12113c6c10d1620c477587c90422089c0018e7306a20492418c2110d162ba42c88fab000639cc0b288311c2e07d431c863f00fe04141118f4305363c2a345c5911f56)))) (q (q (ReplayFast.packedGroup 6 0xc1a04ec001013a04940ad863b000213dc87e87430d921b443a783610a86151432e81c90236073c2be88248cbb033c1b0854502ca150c183c6c10da218e431e846f09e2040431d84f721fa1d0c36486d30e425b5c393805503a226544c0975f039e53f423a8c1b1f2a0c1c4b54361819201143a1874f0ea21d240e481c310aa19741b0806f229521563a1874f0ea21d24036810122950d8636987510c7613dc87e81c3039e0eec41d874f0e8607242be80c9008a1d2432e914b00e601c44ca897706c226045c9897308ea101c7ca465d8cba20ee314853f0da21b0431c863d094a11bca1e84f0902b1f8c4cc47e1866e25ba3d5c7df16f108d60e787d882b718ec27b90fd1dda13e47784125813a00040ad81251dda18e431e849f08de132c31d922100ae1d3c77889690aee3bd47438499046a1394a618ef929e2183c40b8eaa846b132c36886c11c0213c408a854510225afc72f4125800218ec09286d10d920324284863900025c9425380450e8618ec4be82350d4a5dbc803800112fa1b2436092d10a230414393423581921b24369827504d63d1479282f705ae2bea0adc09d00021b24360815b1de208d4390429982925b9211ac6390c7a129c23784cb08e2032436486d126de142470e84e5041e25f4ab5827504d608d47a382d71e5108d631c863d094e11bc36486d10da6142470e84e512fa083c57d87ab2ad5056e04e86d108e21b24064850902b608d40008ef90a7e11c431c863d0532129c23785e31c8e2d8a14cc63b16ce1b2436095171e2a1c9211ac6d108e21b240648509013a000411a87e10a220a64368874f0236073c2fd883a8a231b4436480c90a12181c14cc2eb0d821f1c3ef8b6a846b02740ad81c3000211c436886c9019214244be8045221e08d423887430e9e150c087857d16be15147e285551d5108d63a1874f0ea21d240e4914a82b711c4246809d000208d40ad851083b71d3c31c863d08de12942a4415b8b821b4436480010c721b0431e815b09e25d74237415b8002170436884710d920324284848d01da01243a78101038616fc5b0829902b617042e281da82b7083c4be84672ad60934265897b0c762d9c31c8b650e9e2d8c28788db100e056c72e854902a6165c75b8b692e8e19ec768415b8a86056c7644299969a031c2e4821116d5056e08080450996119c287956b11b6093442a8807112e056c7428eb7099e3484495927f06620d447578eb31d623aec14c91e08a231b4436480c90a1203b431c863d1d5620540588e8712fa53c472f88ff094a11bc26580d3104e230428848ff8b821d3c2a448158b8203b436886390d8218f42788e0108de023426a80b3094a205477a88e10c1e143a11ac61504691eae13582f6846b1b4423886c90192142411a85c10e9e1b440b985bf0f562dacbb88b628f5717245b04235891a03b447f41db8d821f1c5b5409d80021b443a7809d03b63aac11a8ef101da1f8477c85bf0336397c2a18ef50c1e12643d584cb102e3bb427c88ff8a1e235c417d33508ed205e076863b21fa13dc2fe47ab9de2032436486d10c7218f42378081093e031c2848eed04221eaa3f0c53f0a8a19760be9724846b3aac7008e8d033e151477c41db813a00040ed82350a8a000406482350fc2197436886c90a1201143a1874f0ea21d2431c863d0c4e07248a5807308de073c8cc88248cbb1f8429f87430e9e19723f0c0450e9e1d4431d80572442443c2a28577024108d606782348f5713e418242358da218e4360863d09e211ba107c0450e9e18e431e8085010601bc03e816d0f5611ba0edc0010c76076c092c12521f9076e000809d041e08d47d78ec503b603b426584e51f6e066c73a85431f66126430785fd8a1e205c46b4235813a1b4400086c90192142410781010e8618e431e82350a7e151431384e502fa11bc06382110bd6180c17585fd1b0e1f6c4d48d848bfb1f743f090651b2508d636886c901921424107874f0c721b0431e85bf0bfa150c252862908de072411a81cf01da20ec2a8882f0f8e1fbe3f78d790b9a361a417cecd1cfe3aa4a009239125917f63a786d10b7e1b240648509041e1d0c2fe84cb046a03b424681c90afa23fc306850f11b6235c417933508ee501c7648e8500164fea47fc1cf10771d0c36488258fb2182a3d5d6b10f551fbe2e985c71af91eae3a784670a920594ac881328bfb1d3c36885bf020218e431e846f018e03042a48085010e129c1088027026656141828ecd0e861d3c2fe865d839215f2182c3051a82173469d45fd9f8a17f40bb8d010aaa072475445fd9f9218ec31f8d7b0cba091c79743058b9617546be420f820218e431e85fd1d8e08d423780c7094e083c7bf8199034239e42a28fc0841f1b24360820e846b3b1c080874309ca3f040d0819b1efe39e42a18165046a3f0c25383050f4a1e522fec63b09ee43f407684f91d8a076c2728fb70342066c7bc8e750a863ecc30784670bfa1e1c3ca878f1f751e5636486c12ebe1c9a2fecfb3093205942658101046a3eec1828f5d02b64d02182c2772b22560211ac6790d924bd20edc1010d9218e4360863d08de031c04284a7094a076c2a28fb703423de4107c2bb0e49076e080874f0a92072e31381f48163014c08b81da813b070c058804900021b4431c86c10c7a397c77880ed013a129429f896903a6) (q (ReplayFast.packedGroup 6 0x18e48eb800102fa020c252809d008a083c4c38645025a0984742863f0c72475c00080830a86040c02284a5130e011cb78952f1d8e1d441ad86c90da218ec0b1972b0112142413a82671d623b1476884f918e10986085929a825b02740a880010106129471f8e311ca238dc71682592e56393c027848d0259083e04e815100a6015c14c842f0002020c29f854303b6132c04e8e9d1c5a12341074047820618fc31c91d7000205f404184a50a86027402286c90da21d441ae8261060e5bcc4c3858900a6015c28480470532191474e8e2d1d163a5427c833b13cd191604e842f82124a6a14cc09d0b120004041853f1f8250a475040478da21b2402b850900aa011c029809d0b12054400080830a861d441ae853f0c765cb414c8f0f1efe3a8419d941313e211d44f342998002020c29f809d0c2e12347888ea91e5e093c14c43618a7e18647e041ed83da0272183d7330139098600080830a86040c252809d008a39ac1308053130e0c1a130c09d0002020c2a18e6b1cb60984183c42f1ccd098604e814b0002020c2a18e790a7e39fc30b810302fa076c26584a5008a5bcc4c380571cea1234183417d8002020c29f8543013a540c0be96f104c239fc0d68e6a84c30004041853f013a069c0d28f8a82fb0004041853f0a8623fc04e4083813a000431c863d01065c94253846f0a8a132c272973104ea09840be884f1cfa068c71042618002020cb9284a70c7202740f28e470c7a546c1b086790b822e245c786df0eba191445d89471a6505f670e81a31cf104b60c7810b2a7903463c980aa816309dc9684083810602740f286d10d8213c405880d11f8a388426a862d1061034604e80b1000218e431e86c101061b44278846f093e129c244808703b6542c0ac80d10b0623bc460812d118203dc28b817d006e13547db804f25f2098412d8f671a423c420bec6390c7e3864027817d11b504b604e80f7000218e431e86c10da213c423784a709123f24412851681a302740ac80b1000218e431e86c101061b44278846f093e129c2448087010a01cc0ed950b008a18ec06889251f923eec4128b5708ea519a068c6c10da213c43a180d104c2096c096865d0f4e3d9c0d584d510ba2d6232ec63b0c7e34841238e38825b38146908e0c81a3154409686390c7e034401b865d02fb348411283551c1a10bc708412dab2e549a068c15901ee542c97c88ef283102c600086390c7a1b0404186d109e211bc24f84a7091201cc0ed809d2a1601147e08fbd1c3a3f0c7d78159006e06ac077804f016204b4404855501a2212c750412d84c2096c7b08d211e1d03462aa81dd1d4102c6088810f01a23b1a041c09d000201143a7808301ca03dc07a85891e8e014404a92cd02fa15240288045012a4b3409680b082fb05f413a812d25a1020e041972491ff23fc766818f1cfd23fe0ca81a71cb9235e02989e08163009c02286c90da618e4360863f0e4a02c405f91d729c2119caa340b1804e008436486c10e4a538408183130111020e0008743094e05f4058808302ce401c39940b18c7218f400084a708de132c0be809d2a1618ec46b81590162015c87e922129e213dc2a8880d1f823b1c0ca93710aee3a82406c4990a1e4cf42c140b1813a235c31c863d0002129c23784cb01623ebc427827704ea3d7421c8f448163235c31c863d0002129c23784cb02fa0274a8581e50e861d3c40688ff109e3b1c05894f10afa3a842aa862d14b523fe0f2807104ee09d4a789738901b235c04e86390c7a0004253846f099605f4a8581e5101a06547e0884f04ee09d47a5484f8e661e1c4b0480d82e6027431c863d0002129c23784cb008a18fc42788ff0e661e1c4908053021e203496848ff84ee09d47b084391e8d213e247809d02b218e431e8001094e11bc265884f0a2d235e31c863d0002129c237817d013a542c0f2896529e23b2447f88d71f6523fe04e8fc5032a000431d92210aa24dc42bb8ea491af00040be809d03ca542c25386390c7a11bc4b294f11d923ef426586d1091a145c46b933508ee394c07d92d105de09dc47f8f4892cb3ef402880572af2394c7d984f90c5a2922490c9611d8e3ebc068c0d11d4123fe21c8f6491b719747138e211c4638140ac861304b6202242ac15902963a9241dc04f009a3c92412cfc309aa389a32ec03b006e38122c4c0f72a810c1e7148e751cf2083e27c9466824b00e401d8e62819f01bc0fa409d813a000406781251c65051e13b9290824b5c9402886d10c721b0431e84a70f2a11bc31781250a7e167427880fb2865049631c863d094e11bc26587950f0e18bc77880510e861b243608ef51c8e1e9424c872701fe5daca1984e5028e38042c480f3267d033e00080450e86049418380cf00020494313820e86c318e431e84a72e4d083e183863b041e183453a81cd0bf207247298e511c6243f471684991c9e04342aa87f8841f083c31c863d2e4a129c237836103e90c1e29f854303b6011436886c109e20c1c7148e570336070c71843618da21b04a6543078c7e18f41834125800220ec092430780a20254019874f0ea207140df8120824b000409297250c7218f4253846f008a1d0c3ca87a52ede55e44be415b8c3602aa092c83b008a1d0c09280cf819e5c943ca87a502d65dbc03681f4824b1b24360975d0c7218f423785e3041e) (ReplayFast.packedGroup 6 0x48dcb03496b899a217454192851482528c55180450082555c53492a311fa4c5c47c886f2c262adc13089df2ace516c51593d7138125969188a52924b08dc22146bd8f621af2477c6ed0e1a1c8a266c97111de133449296130fca1f3c3d782610082011492e83bd12d62a244e789890e0e2174aab8a6d14b212cc3b7924128ae286c9eb89b285331b8c14c48ef924a1f8c3f288ee899b24943f187e5099a23bea5180aa899b25c4266892512ca23bcb384965924a49741de86ed0f8e13344b286e10c621f3c3d782612cba4f5c4e2966d12da279438385db05021af44f44965924a584c4f6965d136913364b789252c261f3c130803f052e38ac4b884cd13a6263c4f6830112c925c649287e512d64a14518496ba9462492266c96f12d613324b7c92504c2101476f8589138925ae13089250fca0c04a5189ce899b098414b8e2b124a1f3c03b8075007e01e403d84cd172627144b2c0af297e105c81544cd924a49741de86ed1e1a01dc03a807900f61334a888993297e1db44ba8be712e1133613d87070dc618c413082971c561ebc01f80452dc202bc434902d1002133481749258fc61f7c13089db2bfe1c1c20280350dde1bc451d89bf133a5b844348e55124a280232ac6310c662ac432a8ac092c3102c140901c924b08ac5668881158208dc50945b78b6e063248ac70b28a119563758043008a195247fc2372795226e37786f1135921d6022865111022aaa3a0c31b11651a264df961313690e463a386ed0d261a243d143078086011437a865884c30c1c13087cf00820114aab83912c264a1442e88ef15121f945018a59146229b428d84b3113659c44c480af0b9623fc2d3966d11fa52fc98b8e1f14350e4613087df060e09843a08597008a01041e587450f42146443a85c10bc60e445098a3b14fa100c3b884b30b4e1a4c3fe8ac112b224523a0c7df0e8124863ae92aa91ff01dc01f804300f20cc4106837707164062477c5e510e923063bd86930f41213e44089b88fcf07ac4cb43918082011429288c0860f0c1ca5195ff04c10c1e130830706f71f9405543078fc609864278261060e29041bd806b0bc61f9a1bdc0770082011403d94a30bd2153ca3f854c860f213cba0826115a601dc03c88ef15ae285c19d89f707220dec18348ef909e0984b5348db8086011446cc6eb0cb123062eb854c90bb1494020804510b909864278041008a098429283cb0a9a2a8c2e085df0bba2b5c4d18a410dca5d0432880af2cbe2adc3ae87c312922324922860114a52196918860a84c3213c5418261148221949428ad690cb213c432851284c3213c54180450082555c534886515464a8c3fe894b11ee132c50b87770a361ec44d188c113ee09842a685eb11fa4c5cb2e89c1297e387c5154261909e2a0c3d880450082555c534851b142e1ddc4328aa3254623dc3fe894b134623042e1807500861d4c130854f1dce1e7ca24865703d6191455b48c18636543c56b9613156e22ce318935484c3213c4d18a8310ca132c2f5884f2c262adc29a87450ea60114020955714d2219455192a311fa4c5c42288f910de170c03b803f008601e4459826124da2704773820d203522ce03b80790f4a0e2c1f4965d145627040bb95d690cb213c02280412aae29a428d8875079617042f185e50ea6268c5208ad70dca21943fe894b266e27dcb2683bd10c52196427969f2ade50ac515486380ee01d4022807900f632a43289330909f17ec427881700ee0104022807b16fe152a42ec5df0a99213e3a28594909742cc80a81972235211e02080450a9a18942a5483b907627cc1bb8a0e90770dfc1c189e290631d4c2a6482f878a5b0a412d4f30b51205e3bc8594901342d4afc911c8d130d0c3e4465d8dfa0b2a322cfa5232516261f48f7a8a1f3f7c8568191213912462fd80aa885f287cb098a2686c31b9c6fd4003811a039c00196f686772b4c50b94dd067e0c945154307807e010cb098ab7134608340579018853318c440088692041098614186fb2a5108f602a80510db21b3417e4227822a13e446c420f893e5b020fbc17f065a3a220f6d24f278a090a0edc7b50f760fca0bec5390ea904b61579378824b1f7c5a540ad8fda2d1a041c0830001027615d83f68107114c3a7854c80c30004229822680bf07dc030805f10ca2164459823d2ab20dec344404d8ee20c7c1d0404790c604e2000d7310002020c29f854303b61b4436084f10002020c29f8543013a01340238e7f0c2e39e2023c04d008e5bc400080830a7e027405681250c2e395c766945512d22084417972c824b0274000804d06c2020a056c09d02a2013402396f1020600040be80830a7e12942a180450e9e1d440288095015a4b34083812102c65cac044883b2e5a093413a81252a7a12342488fc2824b07b4026c0472de200040418543013a01143a78751009a16240288095259a0774090404d808e5bc4000817d010614fc2a181db099602740968e791cba01347148125103e4cd4470884703de0194287881709f239d2092c0010106150c31d847728025db473a404d8c7e18e48eb80010106150c0968e631cf2011cb78812502fa129404e80450e9e1d440288095015a5bcc9668e651cce0484026824f02ae5cac73a848d28c104b6000817d013a01140968051012a4b34083929a825b011cb7881030c7e))) (q (q (ReplayFast.packedGroup 6 0xf743444189803206248cb483b8a46163c2a447e78d7e1b1428447bda02e463c269918680a7015c029858f0efa15f23cbc4a708da1a92399d2a3251a24fa38dd69b24de09d4377870f096e587c275810308a60004970962f062d0eae1fa83f707560d6a389c6ef1e191a261eb83db15bd194e53c89990b9a2b3a2e7c7bb064a52ea2acc0e10e36103c9924513807200dc7eb44cd85b20b5c8e34491a0f641d416a908a8677240c4a84307860e377c2e88ba2860f173c2ea8b9084c31df4af841798ab24b8a06fc0190e9a4c74976407b805600bc0c6407987ce0d5a03bc32906b901d614780df014d011600c8089130e09d43d14043a2ca41ac27c916280831bac34c8652807f00640298178806b0d94789401d8dde1c2c34a8720803700f42698493265d00661308043008a006c00c88d913a5006600d826100f6275c00c875d0c62271c02089c9003a00d437886070c06269c4e58cdf1399006e01f801b0de200d403a401b80ee0074130801b00f201ec4dd82431356181c304884f13624b044d7407b8fd2006203bc03f00321fac18083db003a098400d8079048601d444085fb14060b7c548407580321fa43f58491003900fe00c87eb003a01042fd8a1a803b133413089df003a27041808306803b006401f86e5099a09844ef804114560ff41e28281003a01dc03a804500f201ec9c593310eba268c2ea9311063e285a01fc4cd04c2277c01f8043008a290418382ff0602270444d839505950c1e00c8041099a28ac1e2826113be007400d807904860cec50b82df11022b1a020c0190f5a0074266826100ee01d4020803f0086011403c807b247a0ef41f3868913be27044d186e704f6144c54185cd0e26290418393310c621d743e189492bd62592389c01d0082010c91e84cd0d12268c00c851315060f9c4e0826113be0ef4b70886f12921fa44318ad28a27133434480190be2144a344c01d064a25aca6e4019803a00642668261008200fc0218ad713b61c4c51d86890e6648f41f389bf133a1ba413d8301015e5b847048e0b10d2599472047338032289c344803f00861ccc1de83c1058e26fa399c7970032289c509807904c2006c12189db05be2b04399888115991cce00c87328f2f0064513826113b6284c203831f003a01dc020801b008a01ec18089bf11b61bc45588035159a53743b5837f0e8e1d4ca25854b108e2b042d185632e0d1cce3de8019099a34aa344c01d0e66006437880350d122a74a6e8753108d1cce1308e2a8d13006437880350d111c4e00c84cd15ae1c343c48019099a2b5c00e83070dde00d403d80790e261a9498c96d5077a0fe4399870d04c2276c01f80451c560ab427684ef07ce49d42e084ad133a289c53e82811e751c4e00c84cd2e162b5a01ac01900691a263f68acc8cab1afc3ec43958db213ba035d07f05ae46c200ec019099a00744fb89f50fd617ec4f5401d8032133400e806b2c21091628d85ac80d7010c022806b0cae007403c8077072a19543f4806b0d122af400d8261048a275c5568bf5141d1a26130801b00f21dfc1218ab280d7007403c8077072a19543f488db155a20ec13087e913ae0f5c3af807900f6190434486a5137601ac38987e70bf62a5a035c6df0f861fac2e08a9700d617bc51b8ca914ed1c4e378826113ae00fc0218943129a49244559567144a0a1c16582ff08820fe498c46558032010c022865511b22ac232ac01d00322b341c1865504c2276c386807900ee0e5434489bf0de21c4c51387b32ace0a0444f879725ea27f451d8a4f0dc2583a3cbc01d00322b3403c8077072a09844ed8713144e559c44e831d0f6619e43cb886d14c51e5e484875b0706006402080450ed222cc3cb851b0fda15fc53e8a9d0bae153a436c0190be61ef63f68a9c8e27006413089db003601e41218a1317ea590c560468984c2010c14b8301041a38ac8cd401d808a0104aab8651099a098403b80750036007403c807b04860e2c44084830d121c4c50b8e9f26611c4e03c80190ef200d477786f10cf201e4130801b04860114328871310da21d474b8a068e2701e4130801b048626ac74b884e8d1301e4130801b0486220402286510032010c4e989c713aa42dc01a86f1134d16262c4861b0c3e42c22c4d0df0c4242ca00cd25d003209841f68e2b0b121bb4795439b87f60e6a33dc1a3031e3fe2217c7c70df60fba00cc58904c2006c00e807b00321c4c3bf94d70c12181c23f40198d1201e400c83bd0b12528cb0987bd00f61a94376870d0e460bfc4b7896d085e28944f289fb0c4619ec74b496d92da280c3f68a0e92df528c13089cf0fda275a4b6c2df157a1fb454842df85020b7a344d4a300ee01d40fa826107d638ac03c8019072a584c3de803f0086011403d896d0d4a20ec4b7897122a6451480591610536190c344497180f201dc00c839504c20fac71594a300ea07d403d961312da1a9441d896f087e010401f8043008a430481391cf2336068c321898e92df45ac21f91d292db09841f58e2b0b121c4c3768726803300642c4896b8826198a42ec761278100662c4877900f201dc1c587a50036006419787b50dda1f1c29a83ef04221d522c4c4cd29462a8c2c487ed15a5162626694a3154609844ef8041008a217494295571506290453492a311f221bc4b589f72cba16244e08a2b1346) (ReplayFast.packedGroup 6 0x1bb42e08f0d17da08dc7308609179927ce3aa854708a600024f8c32d02fe0ed24f7d0af03523f824dec24304d209ac3d149b7a1aa264493247e78622036c3f3872693671fa405549a1863a22ca4cdc4711229264634795d0931b5acc2a443c9850a0f2240dc2af28d113f63768e4c891f0d5c1938242808f053c24785550b0500461dc94650ea20cb44f0400391a62324922800309f90036128801110360334005800d008d260e28d8e6108ea0dac2af497f88164fb24b1c4b30b96169a486c26d06ad158e2b1860a920b1dec48a869308e21e842bf855a8c5f0fac3dd870f096e5a6c9378275062e020407f94cf10861424317866d075215ba41cc839103123763da870b0dda1b6a466c9c10ea917de1f385f68cd319a493248c7a54605dc73d48c5a492231245dc1771e7a0e7a421c4b7299e03fc91085088def1fb46d946f38fd636d2325c6e910de2324057924c8c931ec4b7145939382114219dc649119a164c19d45f7843e48cc14386f72ac256122c9c5f70bf61f7c01d803d13422ad41ee85cd0dbe1d743258593135517de34c85f7277e4a4c3ef8a3e8d5b1de43d245f78dca1bcc46388bb13e6231497585f707ba49f435647bf8d324eaa356c97f2df226322fbc6e50de623244a488c525d612cc2e487c30e62169a19dc8cd0c9217c44c183dd067617042f185f7145d0cee4c1833b145e260c2ea83dd0bef1efc2fb8bbd148a29c43ae88dc86770f742cb86ad006e00e4a458a710c5a1b7c3ae89f303ca243419d884303751efe3ef8a80867700ec01e87df0f7e2a042f985f7177a5c2c52b8a4514e219e419d864a91bb1b944fd92cb0f85233632487df0bf62b42324d4a30c91210620196388c932b2c2cb8acb0d5a210446e89bd0e7e2abc3718a110e7e2abc2f68a7b006e00f446689571192192433c969b14721a744cd48dd90821ab42fb8ad50dfe1db4378873f13fa3bdc5578679061a276420287d112ae192450848cd8bee2b5437f876d294d21063568a4d108217d45308a11119a2abc31993bf15aa1034201887313b2268c4ab871127be08ac46492f5137a28e4371887513f609e42e094fd0c5923369df8ad5081a2764375968890e7100c9f34649807600f41f893130c92226437086e313b228e496989bc90831a645578679149a1ab4420890511ba25442fa8a60908319e44b1803b007a19243708a390d461a842f1862d107f07c40f980888e7f1a64ab2440d881a26ca379c037007a12cc2e484dc8d5b1ab453989f11ab22afa356c9f1157e1ab44c885cb250a28d2356c9910d5a1bcc1ec89b68de727c455f86ad2cba0f544f746ad806e00e437986af0d5a1cfc3118177037220fc97592490b5a1cf41cf473f8de61cfc4db86e9108228d239fc6f30dba27c49ea8abe8de71cfc39889f1157e00dc01e8039108228d425984dd118a2334975884510e616b4b4f81bb02e6188c4fb89ef0ec22aa437992b103d62a3a4fbc9f1157e00ec1f49585064a26dc1dc8279054d21064f89285157d1cfe4f88abf006e00ec01e80390e7e06e442083f11192192c34e8aa9146a4a242f4846d05a2413486e913f06aa46cc03e91a28e7f27dc525873f0c122b1239fc73f14ba1f942fa8a8e8e7f05cc0bb86231412100c3b887b113e22afc01d851b14061f44358873f27d227ba501c1770c4627c455f8037007600f450149f782ee188c4fb8ac5140e2822507c4050a361dbcb1c4a078ee227c455f8037007600f4201966b1407255c4aa88c9110a1a74a068a3513de0fa494449f793ee56e43038a5c93ef27c455f8037007a00e447c88fd1192211434e81bb146a07ac2f38a8e93eb1d7ca0649f193ee27d44f849fb806e00f4ad349f193f6280c3ef8ac50bde27c24fdc6df13f5280e501894907e227cc4fdcaa913f61fa455d4a038f8626ac3ab8aa9157627ee5de87df158927de3f58a8e93eb0f744c849f3807600f43ae864a93e329cc2e6899091af224c4028dbc8033006446b49ed80323262485c019121527ae00c976e93d30064acd49e780322e32332c0190cc9279600c967c93c70064b5849e180324eda4efc0192495161600c85848e2b006438a49878032261a4edc0192a0d275e00c937c93ab00649bd49d38032502a296c0190a59273e00c8ee8939b00648a549cb803238ba4e4c0191e6d24ae00c892a938f006498e4531803214c225fc019097d271600c92ce9383006497449bf80324a02019c0190065022600c808893770064378947c93731c1c4c749b58e8e1e924d9c237134526c68ed91d909f241da4d7cc0b081a102c65549ad814a13224d5c75d24a926a63db9654934f00643a6832d06560a1c9db49a388864b0c9f3499d84924e4c13587a8932f18c43b0831b1261264e0a68138901b053c2aa84f910190e863b783a0905700ec415498f8ede318a4c4c7b11dad0f863af83e08f171bc43c546ab8de21aaa46dc70f11b525ee3dd9384900b171c40249758e0e494a4b8c1832c69130e2e596ee80f30c9403c4075898601d24b7c101289125b631e8a9492cb1bac64940538a46014a484c3d9299115ee3d6857a92071ec49da48db896e582244dc7ad2bd921d63d7959c90db1ec4af548638eb64f3200dd5e32bbd003e1fd96a08013006425482751e6d001e2698009102202cc003800f0035213e15b8836908f10ac212915c8d13)) (q (ReplayFast.packedGroup 6 0x12842424b8d832e404a5bfc16925b92dce37e84f096df068c0d38fd296cf1c541ad4b65836240225b0c6310c66378a5afd2bf00652d5e25f850896630cb401944b1a1fe47a41b591ae85870b0c2584aab8d8a57922c9c5930065013e0278aaa82a7054c846814d21552b7e56f91f322160d9c8e24adf95be44041b190f895bf0d941b591b495af0d941b591b895a70d941b5914c95a318246444acf8d8e5bf2566c63d1d4d2b2ea7194eb25412ad607a8ab495930d8c8754aaf955e2ad255bc151156d2b1e1d18754955f03e45574ac180962b02562c05504ce0222560c04920bd054e0a98151029243b255fc49308b528de0288a36870b0d9c1c24abd84da09cc1af40e7957a039c07980ed1f95039e80980e720d92af607780f701d23f3a55dd0e30a112ade0ab814b211d2ad68ac906920f12ace136827306b52ac625485a2894f129c224820f0d22120221ac43521752a8e0a88aa2955f03ac836449f80ae127c0444aad94aa49941ae4aa980aa2aa214dc29b0bb52aae024906295531c5401981f906b92a8e0aa814921e52a760a581592121045e08b8144952f0b5416c9054952b1bbcb4740d3925a4fc4069456b894215ac544c1630b45201e68f83fb19b11fd636086d109dd02ce07987f5100e4cd440895950a1602ca540d015033a446a1a6c34d0ea9030e15b80c294fb07e494e493584ce090a493d39f0065226628781a9126921360cc819d1fad143e760850e801b0b5c00646b39b06340c616839b19791abe58092c11659197e81390c1032e44821c8d0e7211e065c7f6437b8ef20d263868234800f124c0034003acba528c1a481250f661d1c001837b165a2bac4c586ed24ba0e44020827d1c3e0d0c5c58b89113e1e8c37193130cf2226458092b3200e2df44f4960b06223bdc5b1437b9ab2000c3a3925d06861e8c33c839106920494193832906f60e6432f87e5166d197e32f87e51739197e020865f0fca2bc232fc775292617043d9827d1c3e227c45093130ffa22643f28b0b172e2694371960b16da12fc070865f0d66249c3028b7a8cbf4c4c32f847110990e663f28b8686f70e44092874706f62cac5c086070c1216545b78b6125822bfa1bdd25d077a0d240208391024a1ecc53e831906f62b845988b2f04fa1b8c3048399164e582c44f437ba4ba0ef40928a7d0e8e0c641bd931707321654a46437b8e8e49741a187a30cf2524c2e083bd069201041c88125123223f43d986070c121654a46930f113e1644adc837b15cd16465b3889915f50dee25a95b916e64c3457e400380062cb43f68b32800704941bd8a810dda1f1c2e08a8900061fb42c840038dda1f1c2e087c9077a049453e8319250a4acc0018a971529000e47c88fd262e0e64b6586af0d6a09f4575800315c92a5eadc87ed0c0e2dc254ac7ed16f92a265768e1f11421ff43048b691512180c5c14a89ab72181c5bb437b824a1f3c544833f06f52a263f28b2c86930d2492e4a81966e0cfc5d04125864a04945a486ed0f8e2a042ef8b3e95030c94592812516922a245a087ed168e0e44311965d15c61bb43e4834900822d0c37187e5169629f4540928516712a063d8866309664b7c5404a918bf62d2a544c325024a528c5a44125864a2a240924a8f88c200ca544c3250bf61fac5a04a81882a2bda526ca4d0c4529f653e8325164a1d1c200840315ee16545a54a7d8e8e2a0453e4a83938a13ba540c3fb07fa165457a4a7d87f60ffc59b4a7b88a200ca53cc51b25f656e24bdc9ed12f529de4e292bc81bf1d4406f4a738f3a07f4a184a718ea6151a340c6d10d92142223bc4f908ee51b423c464f8c9e1a049124a6d82b24caa534c7410bb5298e38b955494bb16d40f14a59a13e445c0d18ffe94af45fc86d818f22790cbe014832e94ab08041234a53a306135c8094a4f863a0c7c62f4a4d846e3982525c08502662632522c5df25661b14ad24a438ada152a520c1e301c2182a51fc31d2a1928ee8278621202928e60cb8191215d28de07f8088946b28d48b3861b22c928d6310861f23f10cbe013832e946303143e2957a84d701541358088945f1c1ca2b4a2b8a362182501d2472cd527be4f7900f22da06bc85749ef940606944f746438dfe190a513c7771079190e1e686428817102cb158d28881758dc20584091811289692f8202943f08ac50dc77106d9285e0bb851b1049284e8af9147067242ba508ca110c3e188490b4a11a2fa186c8bd4a09805e00c41974017802e56440c646bd8e0a1f449f38d050ee23322321c27d0dd21af224bc643092e4ff2503ccaf063631a2245c32507d2122a501cdbb219d27ee64481e293ef1314263803291cb0c9c11145db8bb62fcc3ef87e513f62fc22edc8e50be62f8c3f685da91cb2f544728bdd0bde2f8c4fb85db8bb62fba4fbc8e517ba17bc50148e5940e146c4fb8ba914122fb42ca86090ef22f345f787010e6611d42c08bc511ca19e4b854a0993ee2ea43bf859493ef2ecc2fd86070c062f8c5ee87ed13ed239e3bb823708ea239c22145db8fd6176c5f84a078bf62f8a501c7ed17c50e76140840b073927f625985ae8bb7176c4fdd4a317c5176e2ed8bdd13fa1e1c3bc85fb0c0e16545f18ba913ee2eca2edc5db0c062fca2edd4930bb627ea4fec7e517e527ee3f28be293cf13144f349f797de2f543f58bf12926) (ReplayFast.packedGroup 6 0x338418f8ebe921f3b0476180d5242245dc21f843d0856477c8f78273121e442475b8da51b7a377c9d88b8e9d6f1f7c75b8da71922146c2ab831d0ebe3cb2760cec11d873a146944ec191c236946478dbd1bbe0c741ff8ebf874205dc5c748e18fbe207e75b85cd1721035675f8437083e46448bf860b03b2078420b84f7223a41c4169809101aa207c470918f093203b428a4ebf8f82349c75ec3c3171d3ade3ef8dbe9d67336419f8d1e8d87591c5c844f58d8613d4ae44e259d9e3bec0c88e249d6317ac29f923097e72fcc87a4eaf817627c25b7cb6f20e13aa6694833f19c53a9e81290bf03464542752d0db227a065c8254ea38fc62e8a70ecbdb0b962f0a6b8cd5d0b9636fa680cd5d015e2faa54bca97217a0b5c82b401b803634048b444d7824211cc6b883ba89a3000426b84d11c393a8636486c10f2a1c8274fc70d29593a7655582cb0512164a680c01b1a02474274dc7112cf61c8a74bc4a90e493a5625487289d1f12942764e8d86fe329272fc6ef1cbd3a2e7e086211df13a163ef8d269d0739ec1fb4e8186560cb41d489e09caf395c4cf4e7f861e0c440444e7d87ea39ee1898315011139e625794569ceb1b14739c6cd0e4d21063b888409cd71a648294e679c3e338a732c00f181d398e1fe96ca9cbf13d43934e5d93561b7c4c489489cb70e1c0444e578fba262a72ac6df0bb50e8e1d181e2822b0454a0a867c909b01444264ac7896e2dca0edc1db158e0fca729c719051a099c17e4477891a11da32fc429084a197a36ad139208e065c86b46c38d861b542774dbb887e36ea527c10d2a59269e3a889a6800f03cc0034227891a089a503ca4f140d16de05285b69ca31bb478647e78e221f9a727c14928d524de3648936953b054454e4d258dda3492327c2710c9d237631d88dc8d3f12e4b30421d8d3e0872726c14f2475112e31c844a844f03cc1134e4b88024b7a185ce8106163bea711c1950322388a718d57b1c6130966128c270b9630e2612c5d10b8e309271cc7bb277538de1b2836321f538c671892669b071b6410184be99931d343a88c1a94a7375c2e68db8935f26bc203ca531a6e101c6794a53935e314a40ac81513491ef63de8e3914a50c2e0d3818f1d9d0c26185830901112fc65f88cc91b0642d40c990a49b07360c0d0909499932fc471b81a519912fc65f890ad1b06434a5f8ce3722ee063c89b41ad97e2064c0d68ece97e33e340ca8ebc93ef20dc55b493993ee5692404c80912722fc47fa81b121292fc60cf819b1fad2fbe5f78bf121612fbe5f781a3034e414210ec21d28c539066e98beb19c6376485b8c90845323941144e2b833638aa71fc111031938663cf84349af70fd41f982c106b510d621a8d7a8c5718aca1e442f885e0fca2c8c591164d35ee70c90ba99bf337c0c8818f1fb92e365c690a11af644625c6cb8d1af606447f14b8d971a42c271cc4d509a24042649c4a5041e562c2844b5fa8c6085c5af46bf8d9e1afc1658c932b1d3396672917a9c6f06cc6c1819b222938cead88ae307b62d22718c6fd05661b6a33dc67b1f3538be9608c44927324e4404819503563f525b9c6fd16e638b629f84ee9c5706c40d98ffc956b1bf41664aaf956a2aba714c2a913e1389e93894ed0ced386621b843122a534ee0b48ab0899b133469d4bf5977e2fd48bb4045820601125f3c13302262f9a70bc6c71bed208e46b88229c1b01cc03785a29c17235c4044e098ebe4aaa3b5c3510f451336266876b2161381615d955a9bf71d543d183431ddd13362668d3a9bf300ac01491892051213607f8044901321344044d3ba28643840c7918e899b069c0ca90a0892313342488d3b23c937deafd83f49b7710ac21e91cc9b0b51c40f14d83834e06b40ca909c9b0319345bf4ce5a08e068c86b4c6389aa3fba006c14d00190e563638394980b0c94b434bbf977e318c8218191226d06d60d081b51fe92efe0c981ad180929569328a5506b52d961ee83d9177d2a3e5b28a8f0356069c7ed467b99ca19ec0c88fda9af7063c0d190009ae70a4c0714b6f96de416a547d0310346431a472c8e506b127c64e28a8f0b25249ea6d89f1124d35c6149803291cb23941af4d6f874e0fd269fc9e72b49208e449882316f924de36989369a770b748d64d338b6a17aa46bc80511ae17542e68d4e8847107421191ee9993066488e476b833644623b3c7690ed61d9c66442c386b20d7c3a882c2801b0d9c006404f8096013a695c163022d340621391f691330af478e484d927242940c88fe68a1f2264287884d2c364252672c67b2131337e7fd81a321353266043944c99271afc36786c92ca20b2a638ce8d1c025d846fc818f1bf9318e0d581951ff9306e0be834b16fd302e13a8a36980b06a48024bf5a02e067488e4bf39fe6068c8494bf1a02606c48c744cd899a1242340c9690d012fbe7f181ab21c12d968ad8b6521512fb61aa82ca979b0b1c5ea8bcc84cf099c52a4be7a36658041f942cf8d821b4c1674be3823e0e9cb374831a90e20c25eec2af057e1b6a5eac6c10da60b325e6c169252e508c0be429f853e03025e2d0d1031e44ca5afc9c116bd2ade5e68ab7178a3f5c0da90b4979b2f340d481a5035a3f9a5e6d5a1034e06ac7ef4bc58366563480b4ab7a01a56348564153956e054a5d9c7b7023e2ea6301966e9727)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e64b4a4dd59baa2e3a785c6ed24ba1ed49eb82112cba3c2c17087290f321a8cae482251c293c3e411801a9e1704aca178729295a3c2636494749bf71e8c1c38dfa937b51d435194248403167409588810ef650b410089bc9d2b47042874a0385220cac1014217a96a085c3cf8e948d771dbc50186ba842f073c10b4e2da99a1bbc7164f01863e4e5a075c755286214d4279400d81d6003277fc6c50d9a1c8277ec3591d8f1d1c3d14b738b9a2aee23a8a7885370a6c8ea49bba262433c0cb903c842f085c0e181cd03923d54a63808100fe039417d89bb1d2a1e6492e8e1b1cea04ac70b860b15763bdc7dc86c72bf650245b94e95a98e1ca25b9c40b26863a524ddcf5505f60394036807f287a531c10b81c3039a072430186010a4a2dcc39487991cea5cc434995a512762e4c29f8451124e385c124840b1d2a58c4b20832913753a568de91d523d2441400690809c2f53bc9784d3f8a4a1ee42a08d3f25b92dce2ef8ec69663520cb5d46bfa06643240cb9128842f085c74a94c703861afc305943d16621f1477b4b318a7e17ac25b8b73072a37da524cdbf02ee34a24e8ca6f154e27449208a1c8d7f292410b94c7038607340e487b90b6616c43008f55287a01b417d853f0bbe2a4c3d189cd0d262e4c22886bf08e62f5459846bf87ea0fcc57983290d7d2a4e3cc87289493150410b45bf8d02182a10bc2171d2a531c0e18e170c1614e473a85be842f50f474a81c30392385c10b860a940b2a4c52d8a05154e292420689d0842f531c7aa808100fe01b417d95a52332149452286c50db2131c262854d1bee521c1658217043e48940198f090241385ea6381c31eaa524c77b8fb91c2d3a56a638e1b0ef23a54a1f4ee9953a2a8c8594bbb8e9e2eec00047f58002114c3fa4bd58526029a1a6d1db23fe10848f542c797aa0d3416349f38ea21d3c4f9422184de088220dc41b23ca10748ad4d2f8c3e3ba2138c27104510a6e69791a5053640f20fdc1fb2e3d2aee387869315753bc6a49962c9ddb1e6c3aa4eeb8c3641b2774c61b223136de3dc85b30c02027c36d499386ca264a6aac621228127f66cf8db713fa3552773c9c1271e00ca76fcd8719c231142068dd69c7f025c71f4ed9822200ca76bc51b12c527f628d89fc8aaf155c908404d9b7a36946938ce102ee013240fc81f1bbd3b46806819f22290c1e1838d5c9d9f06ccb464ec98e8a151a763d6c52b493b1629291992cb13b0609789389d7b3b0475e860f0c2645ea72ac6e71ca93b0675e92170c2e45f275fc7e31acd3a8e7518b9e9d7b486c90c861d22fd1c96a4f872481ab018406a4e5b8ede1dc46624e1d97722f6c5e98e1d07fe58549d84e33835645b24d0c7b3134103563e580d4898307648cc44898aa658ea0c0c4c1243d035606a8489030137563ef8b90934f588c5c783d5191d08c66809042830308c476180d50c02060411885532c5a269c3ef8da71b1237548ce93649bab482c48a929896cb085c02049a79b4a377c1ff9203242218049b2919d03be155e90585552211154e1e28ebc830308c47618553134e08c406a85570fbe369c1838d5d0c024664b8c81d9030206140e9919d08c200cc5678c4707fa4804882855523f92b3e1458d0e8aaf36946ef85570c02361a2abcbe907fe1c149f3895712a648b4afe93892cee05cc8cc8d5a8aa708c476180d5134e08c43d98acf16ca369c1838d5d24ee466495b8c4702e607640e98dd307fa57747b69201220a1d7444e85530aae24cc18f8ce296cb1f7c567c0d50c02269c1188da51bbe361c1ff870527ce255c4a988d3245a2e3c5b28acf032a45d48b681df21de15548b8919d22de4664ad28d5b095a37525b2c17303b2075caee926118892b3e9cc8ce0934f08c4b2d490f861a547a470c3891cb521b671995b116c920e64f487a08a63105c0f1423181aa08c4244c1870a6108c624482308c33115c3499264892f096c24b4611850a00ca244c90f0911170e73d87228983185430c861123190b9e3dc84c081ab0b9c06a886d0b86182c27b9177072e10ac21e843f240647bc8ef81df03c2076420795992212421c89b80e502060434a00809117ea20e2436c86d2c8203542e1c5c30c1521b6173921e8b871eec14386f1134e00440ec938285cf170c17380d511c2208c6d28dbd1bbe1dbc75f8279050e0a341488293159e2fa4622846d08c20c04b8b8dd10066255c31886e3000a21b4a70961f1b0d3afe41187bb152b19b430542e781aa170c17348fb8ede23dc3fe88e312b224146828dd685cf1f0441187bb1b4a36f46ef8b8f0a361dbc1ec83d503422fa464782e726fe1fbc1fc88f5896a23d4b3545c389121f0475b85c301aa1f946b5871b0c150b9e3788a950cda587c230846705620a2438a88fb06b9035606a82e70463243c1184eb78fca3732487c7e52e1d0b9e17380d5121e1f9469c490f81aa122406a82e707861f945d148fb825e04c40198e7b26e91226308861922e90b9e3f580d48463484430f917681ab035475b921122ee05641188da51a4e36f46ef876f0a360ffcb1c920311f64ec40f0908701d24d44a00423181aa243c75b921122ee0564b16878708561f7c21f843d24062a9455091df23de338c20b8273061a4fdc18882e70712421c44091bf011203a46ec823109124d1a75bc8e11b4a349c6de8ddf07fe) (q (ReplayFast.packedGroup 6 0x251a1d1c0b705d6087467180c32e0232441bb831b1b4e1ddc4d3853f0b82377c32886f11ba618c436f89ab0af625244a3851b11924c4c4428dbf0c0246642d98d891aba4a0c25784dd0e164d8c4a88dd8843b14fc05b8ddf05d6030c694821d07464664563860a8b87252c4d58dd2843b02dc6ef8d290a7e17042cd859d05d6369c061821d074735742f587b90c0216cc3288d892876348c6e9421d9a520f445539199017a29246df80890a3608742d48dd303b71ff44a589aa816f076ca4980b70a824f5c376925d0186085c2ce859b148a17a429a860b0e1e595c6388ef70e421eec3cc8c0b28ea51c41d1451789361a3446f851683b7076c05b87bb0186170c50286ef2332182c387926f2c3e236ca7089692af528162e181db016e030c10b89bd101228144118bf507ee0d44ab887df087a356c5238be8940b14e48cb95a51062274636286cd1e3d26f676291c12ab6031463c860a90631eec6c045c38b3616740ed80b70186170c8cc860b14663ac22e1c53f0ca2150429a859b0b3a1eec10b85eb0c02170c28783f7064a58f4a1682ef8fbe0bba2e1c2172ab6031439480290f3e282c2e1832506b5170e1fb843483b702dcb8086f10f76030c10b859d0b36076c305870f14b217ac1128e0b1c262dfc9418799290508967dc870f0de23c94793943308ad076e2cd80b72e021bc43dd80c30a4a076c8cb95a50d9a1c843cc869928ea2dfc41841db8a4a030c300859b0b3a02dc1439701042e150429f865103b65194afb83b90a1e08045028747008a20cc39486a30449076e29f8651016e5c042a085b30a4a030c8cc86010b36167414386f10f76085c78681db18e258bc5028e83059626f439441db9c0a567c39387290d921e640ed42ef9dbe36920edc1db1b0902de177925d016e182c3878e510eda170c1f786ed11e6524c2e083bd0f6a030c10b859d0bd214d429f85412cae19446388ef713a21e64605947103c60fe420b8e7f14b629bc9d88a1c93a31c3ca418dfb0db61d1c3ce81fb06b5170e37688f324ba0ef42ce85c3061a274473d45c38e1e52b2177c0b70c1630942ce85c324de55e4b0f84b72d36040c17745c3842e030c05b860b184a170c41183f517ea556c8e080c518f339d4b5d872900561a4c5a245c3816e170a52cc59b0b3a29649374c258bd63ac42ce859b14673c9c937476d8ede1db46d040b78f72030c10b859d2332149452280b7232e569436286cd098a1c843cc8699293e51d42a68cc91a7e2a7c5198e3b0baa2fd205bc0c3148a466410b8541016e0fd4287955b1c321ca205bc53f0ca215042d980c3148a14948cc859b0b3a18043dc821718f202dc638943b184902de37880b698f30fcc2878e3b1cf652b439488330d9226f205bce3b1cf63c343948b9313d2114418a806d016e52b439487151e11309620b840b14712d7e93386812af528be6a296e1186527de74489ed148226c63a394708e5b36643b78f3c87430fac9fa439d9a1a33e476b8d1685af306461c8c25276230ca061c17301862e444c58b7105ae2d040c3890b0c162df428d870f0ede15fc2ce859b1e8a2c042029717137225542e088e32926156c411847125c2236a16bc0c3073a2e445b8817307fe0b5c1d08b7c873b0c7c59642d78b6a524c6ea40c382e616742cd839d1b4e0b5c3058dbf0a36030ca4992850b8214d429f8d5d0b52194447c88fd1e1621bc422931717d65b84aeb8c471e8a34a2061c39d1b4e0b5c6df851b0c161c3c2cd859d02e6085c6ef881f0b5223dc3fe88e3129626c45f58f3507ca0f3c6ed89ab1a521cb46e981831e8a0104328948b2abe24146238ce324be030c2a18dd9046e3a9a4d8c39d1b4e0b5c6df851b02e6207c2d487fd129623f498b8ddf0c162a9c2cd859d03ae076410b92611d0a39ec62389ab24de57746e985eb1a52010434c801b02fe060c4838b5e85af0e741758aa703ae085c2da8601030e524c6c48d291bbe0f4416b8beb07ea2424b8c854308c246744fb89df159e59244d84909860e3404a59904285af0e740c38d290b6a524c6ef83d10c0236246d38aa70b3616740eb81d902e61bc49308e7b188e57741fe889f26263bcc5c98dd908ea110c84482d723c50e762cd859d02e61ebc1ce9493250a17042ef85350a7e182c3288e511e162424a5f8f451e8636646a28bd31866367c63c84b3145d3d16911855900aa39fa7a1c76f1e7a24a43fe89592e2e2e9c6138c411e7f04dc2158d049e7b353c5ed8c391e775c5cb2796e0921338744848d171a1a188c65286ff0806263a484c3ff271209f445093170ffa256c4fe8d050dc624240578d569e174f5c7dc8f0b0626005a742c9a72e0258a21cec39d0c16166c2ce81d9042e3a1479a8f3b106e587c41187df153e2fa46ad8e7f015e3114202904a9e7749bc411801b0f3e1ca279bc8e107ed3cd66998eb1106e49ba742c39d0b87182c2cd859d0de21c3c3ef8fb9153e27a42e1439d830e58a40c38e850b7a18043dc81730fbe0ffc6d28a9f1b0e4f9c4ed8953245a0e748e596691889381e21f842b11f2263c4378e069e5f10144dc4f29a50a3812793c1031e4a27a473d969b2ab53c96abc8e3a94b355e473d4a3994b228e4807818f1fc13c8e1f983f5064e08541ad4f1f8f321c82691c6310eba348c6234f1d8cf63ec421d8f15a156402c0cb91129e23) (ReplayFast.packedGroup 6 0xef41b484152b8a13a431d8727270e0c5c238965d150d11c666f8f1486d302dc06186ed10ca524c2f485410e1a0cac3db82fb1c1a085c70d8743270e28e427e87270952261c212842b1e290cae0ec80b710ca030c64c94930bbe01ecae286ed0f920ef417d85e92836170438681730f6e02ac2bf8e1b26321d8c3a18b450c1226b439386db113209e41958d0d198a0da41fd837f20690cae1958cf91d1a2ee43118d03015e11d481b432b8656146c2d488f711fa238c98b855b001e59e44d3432b9af22f6c6a78cd11b721ba4257831f1515030e43280b705f6326410b832b0186104c238870d0c1257ec363828d052628140718e971512078a238c8650186104c195847311b61edc05b82fb1c1a085c14393f507761d1c3a8832d19921c3453b85eb270e2022061c8db0656219405b82170afe030c1fc841508e20fd440d86090ab9206e38687b705f618ec9a785a302d2143c9bc83c888e321943048865018615fc05b80ab0e1a589c3b48c992b8a10541fc88db06561edc17d82170aba18ec9a785a302d2206c28788091e4617043f490291b7a361c2388a7890374e1c43e843510362fc243ed3870de20aec73a8e308187236c19588650f6e02dc17d82172c52182443e83f5126e168c25280c3137a143c2a08bf509da208a4dec0c71c7a270c7718541255924de0b181691d2a078a43ec0b710ca1bc43868c992b8a030c141830d2d523a5c2d181692632091c9328f230591030e2bf80b70156589cb1488db0656219410b887d0aba030c4de487d85f64d3c2d1816303c637e407143c9818e499ca3484e10dde026c275432b90ca02dc17d8e0d193202ac10b857f126e104c301890b02fe571438681d70c120f241bc93190ece0cac146887d05fa394c93283b30756150c2a084ed1046589c3f48dbd1b0e2aec6eb432b90ca182410b80b7126e104c706860303ae242c0bf83c926322e4c3868c992b8a060c3db82fb062e09244fb86ef13e23a5ca6d82910656080c1fb86db04321a94b4a49f78bd63c3a1e4c70d193234ac17d8e0d0de20a1c9bf92612506534498c824913ee29dc4e394db0792080c15a8e970d4a115a4fbd41b0bd6208c5468ea716de2fcc16e836b181124de0ec8865016e236c386807b05c258a43db82fb1932085c2bf95c503ae18248c489f724c224dc1bc83f52632091c17e86c72cde044442389ee93ef58a4814855d137a030c1fd8cc4937b32942008c18934f575466e48db8c06219643288db134e02dc17d8e0d193226f4b1687b50dda182c4fb83eb062e27b47408e88943b27843054a0b97d2356c6c38c8f188a39e46e849a7934e219692e8864940b0a34b4549a7816e219437689f7134e1f1c3768e0d1216326417d83eb062e0eb40bf87b50a6a38e450289e10ab209043c24a05830e182a4d3c86513ee061c4d349f7816e237e46f80aa93a31c4464449bd91b621944d3c6ed12d33bdc30548df8fc63aa246dcd5910cb02dcb1647ef95621c82100ce8f02d2168a05bc57f016e1de430488650b2a198c92e94930402104c1de85c10fde13a6301860911b613a46cc8d0d198a12d40bb939b001d236e10e8d031a2e329431187771575219605b86030c1215fc33183f908261054100855d8aba1fbe5b88b63165a2d0458092c117151576b14855c8403198c20a89152312166c29382008abb0e8c6868d03194a345c69386230eee2dca1d1c0c31b3236947808cc48187087406187ef14a617347178ce0843b030c28d81770b5223f498b8135abba575460440c399a230e46dc92c11af102de05b821d17222dc43b780c3042e15fca498a45250a17045be8b530a3612cc72885a7171623dc3fe86ff11c625642ae97170fa204d458083f9148108766ea80b7816e087406182170b3a0e8c5f594930f6a369c2e085df0bd236fc6ae851b12c623e447e886f108a4c5cb708c4710ca103c4fb48659a522924aeb43a3816e087437d87c71b4e177c2f48dbf1aba146c4b188fd262e4f5c6df8d29001e338a112c37706361004ab9421d816e377c1758da7154e030c10b821d044a2fac1f283a31012150c3288dd30eba21943058dbf2c3e237a432c59d2b4a274469f43a3816e08945f5821d05d6369c0618ec50c160e8c38787bb137a1bbcaa6926e844b08742cd859d016e377c55380c31cf60894b808c91134e1d7c43289691b4d089610e80b71bbe0bac6d38aa70186085c69483d1044a20242a186511ba61d7446d89698c1636fc52c88dfa556357246dc59b0b3a39ecad28f111a7d08962cd859d016e2a9c73d821d01862194112860a90cb1bc473995a48747377c6df881f0a360e8a346d18f22860644828421d816e377c06182170b8214fc2a0821d17d60f9446d850f0ca2374c4d589490d1a237c8cc886491bf14fc3288dd30c62377c5f586e70f5a35742f586011b120fdc2578325247e58f4623468d9bbe2fac1f2868d1a51236e05b8ddf043a2fac1f2853f0b8216740618217238219446e98631135625243468d290f76236c37791990c161c3c937810316bd236e8e08ddf17d61b9c3d68d5d0bd6031430080271b12534c25781e3247e103c623468d9ba626ac4a192491cce2faa1d1cdbf1a5229249b383ce843b14fc2e0859b0b3a02dc6ef8aa7043a5c041438ce31922269c3af83a3015219443788e7b1ba60b2c4d582052912))) (q (ReplayFast.packedGroup 6 0x232443788450986136c26e96e10a6606e42298c4703d2079c09187112c5e152c29384c909ee1564911872111da08ac17f86790702082413144bf809a4f5c183c2211aba369c02680b71bbe0c1c37284bf17d634041f287071b7e17ac28d86b5064a1c6c7448c4706025b84ae3887111961a74229949d2c591c6e6ef8beb07ca34041838d5d02e652cc484956f074e23f48258845085614ca35ac7070bd6377c5f583e51aba0fdc48486b48e0f377c5f583e51aba1b943d68307030e18046c484af0d6a0c94b1e8c4704f65b84384886910de20044a494368d6b2fac6ef8c9107ee543cafb8949188e21bcb7044bf844235746d38aa7009a02dc25f85eb0d6a56149bf83e70382035235ac2211b4e01346ae84bf1b7e377c1ee8e09192112fe6ef8187114656146238ce319221ddc200950f128e4d6c738822b046e3764440962c887f52944344221809a10fc35a822113da103c67d823d13c90886110871b087e12fc02646b5809a088438d843f24ba1eec1d684bf13da2a5225fc7e3015618bc305443fae3610fc4f9804d0e361bb41108f0d0d6a253c38389ed03ee103cb17823d08e612fc30547078eda1c1c20188fb1e7630cc620851b111923ee61388fb1aad1c1e3d78cb31812337437484b30e0e09ecb8b8633071d253e5e98bc317ca2ec428d8403111b258c396d2471a091ad6110804d0e3627cc3768f0d087e353c5ed8db919a21bfc201860b0f7629bc6dc8cd105ae30e44f6828d03ee103c23989e0887f27cc026871b044252ccb8d81730dda524c92e8f0d0b820ef43b6872d111a253c4f6962f095a16ac47c87fd10de25644fb84030fa2341435a8d572b5a10fc09b49f799663cfc66e494f9e8628bcb0b89a6911b524c2e0817317a62f9437f898f08062ec2396c76d24ba0e9c1de8173297e1bb45378c811a9e2f6c6dc872d12161ba405786ff2c5e3344201837706361f4481a8953129e182ca41879b25aa1a6444689fc93e701349eb871b8442013405b962d13e61c6c4fb83251cb623047448a0693ef0fdcafb8e5b13ee1c4c503c7df17d2375c6708c4511f708dc3fd471b844258b402680b702e6230450387df1b4a36f46eb8ce10a361bfc201898f11f6170438d89bc940f05cc41187df1b4a36f4670851b1252100c47d49f3844258b402689f32b0a396c4fb87130fbe2a7c6478ce11bae27942018c451a0a08dcad7895493ef1f7c6d28dbd1ab6338428d840311f6258a4f9c173050e1eec4fb87df1b4a2a7c3b7890b0cda26f43fe89592e2e27ca231cb650ca2118c01949f790461f7c6d28dbd1e5e27ceb688c4485df12d495d95b8844301340c38a45009a061c8cc804d016e180411083252c7a58b446082ee844301340c386010f5e02dcb1689f307ee57dca32963304421f7c50549f39146396c3ef8da5191e361c6228ce1080a5c5c1bb831b081a25546eb935b143e2202110c699008208843d449bd9b4a36f46d18d86934f366492c8d448c5f1bb492e8f0d0c5d24de28d95b912c634f2262c9ed03ee103c262962e91b727b40fb840f19f6536c11e89c49147061c3dd89ed03ee103ca1d84c588e6131240dc46d29a917f607685fc898f12dc4bd44c5898e131411e803285af5b84b6993a8809b013494282d7016e206c1ce87fd12b234a4b298d050fc6188c46080aa90eb169c0ca85ae90cb081416842d785ae02ac75482d72e35206e6ac804c8c871eccb6d446b987230cc616842f82ee368a1b0c51b2d3d0b5e1e1804d0dda524c95992850b820b5c6d38d5d149236fc28d956f11f223f44378845262e575caee8beb2db2311a16bc04d2926170405b88c10eda594c16b965d1c3a0d846d08d991a8a18cc3214361a76233446dc90c30dfe228a16bc04d2ca6497437683ef2db21db416b8707114621920bcc42f0f950136b148ec32c5a02dc46081791bae377c1b08ce10812013423586790c02377c6d28d871a0a4b0c4a8446b8a4a0c7c20487111182375c3198a9f20ca4f7c3d4881b17d20dd46ad90c304fa227c44e886f10ea4d6cad68d8714360bfc070822b2dea0bda1b0c8c11bae3114670839b1f420dd444f87a926264eca0bcc0b702f224dc3ef8aa71b4e338c1fd846b19c60c7c4608dd90ee61d7446d875d19c60c7c1b0446ba69a1bac34c86512d7a1ea423588e0926f23043ef8dd9188e338c1b9c39b08760b7a0bcc0b7118205e43ef8da71922376418e875f0ee6338c1fd837311b736fc40f851b1e590dce648875f063a0d861758aa70a4a5b4440d8beb060e0d820bcc7df1b4e32446ec875f19c61ddc50387b3188e102c14088650e0608dc44f889d06e64c4c0bc95bc90fb1d0c4f948659f4224bc62c481b8bba4664567938f13bd1576115844286d3522c6e940c38baa173467c84c11a2d02de2bf80b7015621940618b710ed21574209860316fa0da4a4985c109d1157605b80ab01862dc43b488650afe2d041b486ed29261f242e085df0bd20ef45be8b53165a146c25984e9082a2c047d09499114113a698c8b8b0c122aec5b14369818602dc2b442178fd22e3a061c8650f6e02dc17d8c990186085c20986030e1a1bb4a498e1b263252f429f85e927ae1d1c3a1860909fa1c9c25486a5140a53541dd86db065700c44d64217816e030c43287b705f6326405582170afe0cac38686ed292617042a085e90f92) (q (ReplayFast.packedGroup 6 0x2454311863308ea254422193bd09f6095416d80cb1136145a26dc5f107a21f7c26d8c371aee367414087090b9a57841fe889f191a397444d84dd9b56522c6a644db87a2136c26e85cd02ee496caf08e6489bb0f4466c8c3d1f42165c44f88c1262624946e344db87a235fc618851b2bc212fe2e683d111424c5c3fe894d2d3e11ae4d58d432916363222bc7e319e110fe3f18d34873b1f8c628423f8fc636c206bc881047e1a5c46085a1139639fc06b8e1685af1f6c68842a584fa4ae470f41db8fd236ca0c5c2ff08ad04d63f48d948187133c4fd40b799b2330c67485cd03b65bfa026c04d0c1202a45b8804d16c602dc209860316fa1ec428d86630156590c5c5863301861bb4a5f87c7165a04d458c40c38152013405b8413031502de0548b6316e201345a087b301862e2c3b980b70cc602ac152860329262cb45be85c1063e146cadc84e911f223dc98993c90f1a2542152c0b70317198c2b440c3809a02a45b8877f01861bb42ca8603165a2c045be87c929260ef42e08fa1263656e2061c0a9009a2e3c2a982a5082a2cb45808fa1262e25344d980a9009a2ef4389860317122d4c6548b7c816f105435740a9809a030c05484130c061c3437686631c364c64a5f93d701561d0c30494930b8202dc14693e50316075c74d82fd061e091c0189285135902de94280b71b4235b46628c3317a60e746a2870105ad02de543843f0f62146c49b88f911ee21bc2358633016e218c6358bff2dc22eb205bcc0917625b8405b446b9882355cb708be4887f35e46dc8cd11872048c64043e588020b5a1ceccc5080230ca1bac401043b1c0c16b412386360da2054c04d0c1202a205bd285196502a602680c3016e048c6868d030c06345c28d80a9250a0e7447c88f710de4c4c10e862312a20db633c84fc843b221437680ab0f920ef49428cf9194a0dfc3018d170f621c343db863b26321dfc20a82352b923064b708bb92cba0e34630875b147e218c1a08edb031e3ad2054cd171a1a02a47288622826b218c2e088f72b71048e02680c30c06048c6628d99001e05dc94288a129261ff42e089a6824702dc02680c3043a02ac1b686030f6e04d420a85950e86524c2e083750a3605dc2d488f911fa4c5c007928502450dd66bc8db919a21c0494286331a9e098c5ed969d1c3d098e18692612d5250ecacf9265155504d63b383c3026a098c45087fd06ea0e8e2e0949286eb10fcadc837f0d6508761b686030786198ca4984150d5a17041ba821d09b633121b6d319082a180c1e1813511421ff494294930b820db46cc8177134d0db698c83f90e1a394405583c3026a22843fe846b0502524c2e09285113a4d6c44f886f0efe1edc3b483a3126e0c7c1bf8d4f06da5b841158bdb0ce219dcb2e869508fe51dc56643a399a20e8c65e40a98ef212d428d87a1015219e468c43a3896a146c80e40a9873a02a42d342a5a6320132061c04d054a030c6eb83a30c12338402684130cc602ac3018dbd1b4a1dcc3868d87096a11d4380837f07ca311414684bf11f2234c98984ff23424b8a25fcd87009a180c6de8a9f1b4a26f425f95b887cb1c04200823706d2110c18d8919191e1ffc9bf93a917d10e8eb1480c31a4e0a946eb804d0c0636f40bb8ce1063e0e8c05586091b4a36f428d87731b0e26f423a88f911ee190c98988e312a21e342ad43a38cc618241fc84150745030e02680c30ef226ca131cdb919a235e41318c3908ea1c0411b92d7113d048e9898cdd197a32cc3198701088659dc11596a91761030e0269709009a0a9409196290fd202ac331860907f210541d18d0d1a2e030c6818ca507ca27fcadc44db9a1a36841cd8c3287cb188c4928c18854b01343bf970907ca013467086031b7a349c0078177054912fe0b989e5104510fe66295b9197904d6131817702690f9605b88c113650f662e6851b0ed211d49348a7911f24c4c3c7895087031bd440d43698eee08dc200931508850a9645087fd05490c1e0978120854b18244de426398723e8466841238c06013609186ed009a2e445b8876f016e4acc94287c716fa2d4c2e087e30a3612cc05585a711821ff45c589590dfe1b0c3e84221861a557a091c04d1ba902a62e092a6809b048c94281230442369c026826317d60c1c192947b07023a24623827b060258b440f8ddf07ca02a44d583688153207c6df8ddf07ca1b9c4a4894307e221bc97582a5054656e405482051b1248c402084531ba61d74aed95d8870308846d3804d0246098ca3d8dbf0a36207c6ef8beb07ca05cc4d985a90ffa522c2e143078442377c1318beb0dce048c0268c9128f6207c99b8ce31b4e36fc28d881f1bbe32443af87770636240a131c2211bbe048c1758da7009a098c64895850bee05cc0c38dd31b7e207c36f875d07ba1f0c4a192eb048a56e42568d890e1e4af2131c123009a08846ef8da707c61d7ca3d8dbf103e146c67187770636240c4d5962d29164d320f4c75f07c61f0c2bd89430d6e56fa091c04d060e52fc11081e9016e01346d38307097e2fac6808c9102461bb41758aa70f76098c6ae8dbf0966369c28d8d7117d6311c21f96e084c70a340fb840f041311cc50e41e9816e01341108da7060e12fc5f58d0119222914091c3d91aba1ba437682eb154a2a840b98183030e36fc6b8851b096655bc47c88fd0ffa) (ReplayFast.packedGroup 6 0x2dc6d583dd13561a769578942816f1734b7f87fd1296157405b83dd0fd226ac6f3455d98960f744d540b7adfe1ff44a588f711c623e4989851b0b9a16941ee80b713561ddc49289051bc504d62e687b118620f74b808bd10dce04d428b89ab1b1a165c460948b198636442ae8d42826b5c044a4813518622f4443783d910f6330c33987131b2119ce20087032751137626e8c528a2f2f446ca84dd8eae376a235c4b50b9a1ec43738ddb0d3a1cc447c926887c7175402687df07c631fc61b81db0ebe0f742e6846b2a1e26ac26e446b8f62251c9ad8597118236bc319846b199e100418d8377111511ae39b8ccf08023e621f1c5cd009a0f8c6018c772dfe0f7447c87fd2626252c4d58c950fd2327c63b8651233a245433943e388d6145c2e696ff0ffa252c99b86a707c626ac47c931311a61d7c95587e91bce47746f6870718a5145e2e696ff0ffa252c99b86a70ebe0f8c95589ab274a259447b888511f24c4c46984b50f0e1aec78686c3189e11d44a884431b9e13ec12a80ed0a2d1b0e2e696ff0ffa252c1f189ab11f24c4c2d286c28e0f12d423a895108864ef427d82550196145a361d48b016e24946f146bb9ac20104102940d197511ae09a83e30b9a1aeca87846a8d77251c3af851b0f62330c2cb831b118256f46c846738ce6317a2b4c4750ad11aa64a5875f266e1aa4433469d9bb61cbc91f45d5844201342ea85f11b9a35f46cd8a7f0e0a1a744f6828d081e1b0c3888cfb19ae12b435d46c39b9a35f43828a7f1b363544257871119ae1aee43989570fc61acc6e480d71b891a7634e85f11b9a366c6be8c3b0d76335c2068dc50e2615ea35dcdcd0ede30ecb8b895707e229fc6be8d511e762f7c14383e70bee561437895611b82060c48582052356335c2068dc511021c2c6e492830d765ab234ec5f11b3635f434e840f051a32146e6876f19ae100c439895526b639c411587112da20bf40eb95fa8d3b17c46428dcd1b361dbc6be8c3b080a5c5c4aa935b19ae10347388dc504561f8c4408dc88cef2ed46068f3b19711756110804d0cee1f7c2f88d9d0baa36746bf87e90d3a372a278c6ef09e117561ee8d7f064a354c2ea86c3051a103c74481830e0e0bac3f489ab1b96370c37586510e37561cb174707895e2a144a487110fd2372c06b8dc70deb1c0435946c39afe354c25786e50baa1eb461e87090d862f84b70827b10d221bc40089490e5e376a361cc3d1aa617541ee8d7f05d60a1c1f385f72b0a370c05b8183135625241f893130de22494ab08dc7040a1c2ca3c92830d7719e422646b7986e3534b708bd88d6b2edc60796e119751ace23a88d3262613fc8d084428d5f165c8229495288919de110804d0fbe17c46bf8d9d0fd2372c33b869d8dde3c346e384750dde3c346e38a850bc6165c27492db187a33644ce8941039e1a562008237238519de6438d532a1e252498982eb0f76165c4608dc712a219e4468874719b2249461e840f04c60fdc9724673924a326a338d2d307ee236a21fc383087d03263d88701019112fe25f8962854721bc13d83012dc24c341518d4d10ca36aa226c6f12ac213248d5844d0ce50e061c08c488c8731f41ef8bd68abb12cc72544bfac2e5b8221fcc8306ee3352217d4a92dc1088602694a304410f665e896e11a850f46783935c879f3afc6b54221809a17e411042db9ad2372c62995e10a360b6a19fc8e10f490b6e98d969e85af101440e42a58806328a110c04d0bf601342f882d704420a946da8d971a72373421788fd262e003c67a42a5854a0b6c6898a291a12146c65688410b9633f4274843e819311d4319851b24d2373c17788f9019209e4989855d05f90b6e1528f0705b635d46668771001e48bcb3542db9e0e1aec0bb871107860ffc9d88e5927120c149358bce854b366c6be857b1a3a0ffc9f38953245a255c9898cd721862f7c378830d27be3bcc16d42218e2217c411087df1a3e345468585cd2dfe1ff44a5970f13560f6469689011a6d08862f883d10fbe0a942e68177044229ac6bb8ccf096a575419f88a1262e36cc3fe894d09d216b46a68731275d08860bb85cd07a2088492d800f12b9088628d81770b9a0f4438884bf2dfe1ff492d83cf001e02dc1108bb6897f330c25f800e8b871a6446842a58fbe17c480f8d7f150a33647598dcb0b2e23046e386330e0213a46a986e5095e5b441528be089d3165c38886ef0f124b6c510830f107d0b5e02682d709d234e46848c1f0b8610fa061c4b50a361dbc9f3963912a64b542d7887502e6066c0cf90af0186403a2e1cd13195a103431185998d261dec46844e985ae01342f884e918aa36d46cb8dcd085e23f498b970f2bc113a627481770b3235d461a84b512ea0f0c4b045998ede166421787fd12b20ffc9f34599985e0f0c92044e99b3613a461d457b8fc637222a9c59925b513a61e1876f12fe254c9168281256a335a16dc67912a2371216bc04d0be20b6c27482d71a3e34546858d372e1e0f662e695b90ffa252c4d58d2d23ba0f6431142d78aa60b5c2e6876f0a361f6c6838c1d080a58e22b4c44305ba4ef22a9c7db1a3513a63ef84e902ee17341e8925b0fd2578462944e98fbe17c426dc7e91b950b6e02685f10f0e136c3ef8c211a3e345468587090b9a12d4b7f88f90ffa234c989894b2e1e26ac6968651233a)))) (q (q (ReplayFast.packedGroup 6 0x190c5eb83f711b650d466680c31a950276207828d0a36032c2e5809d096a5b441fb95fb11b605cc65c85af248e21ca04ec51b0139032e3b7851b081e0a344f687b10b4a0274adc88f72da20fdcafd92e511b6060c18c8135019622cc4208c5c826b1bac22584c92c5d032e4208ce6813b103c4f687bb18ea0f5404e83f7179e236ca1a8cc11a82030e201964a813b4b4cb5493df061a4984a1d8d41045619e4acf8aab12c64a8447c893d2d71007605b85d50f620884026801d013a36d46cb8c550a3612d406195b912c616bc43a85c11ad605cc0d0970117fa04d467a83012bf610040f88df106fe1104454887b261a19ccb7340c39b2e315425a851b0f62169447c931301862ff425f930d1ad637a48ee8def12a219e494940c391ee238c47c931307e2315456d8d9705d60a1c1f385f72b0a1bc46f4818319ea1ddc4928def0e1624149418df107c21bc46b595472d5e113204ec09d0b82172c0618d4b01965c0409a95fb03e208fa065ca750b2e08fa061c5c10b96146cb808175096a030c6148c0d10e6254c96a85af02e6032c1ce40c38b82172cb808175096a1dbc28d87b12e2e255c4a9886f25aa16bc0b9819f0342030c06581db06024c3415087e3040a0b446f241db8fc62fe209ac6cf05265164a708788819707c42cb95fb25b60a4cadb9458818717045e3930d1abe1abc75f409dad22032c6ba8c35080a04d45eb809d0dba1ba437180c31a9636a428c961d23ba522c3c24135880a12d4ac286f102e6030c2d587370545032eb48851b0ede032c0ba95b92c721ff42028959026905d63b78c2f179e1fecb8b87e30456255c6c9888110f607a2065d37f2b0a0fe40b9898e803b02dc2ea87b1009a00746da8ca11b2e315425a8709019617042e58d6b07aa05d45fe827b06020a6467a8de906ee0c6c8ee83691bdd05d66da8c5515b60f846f7847502ea37c41c1812319e905d66f786ef18aa07c42cb8cf5133a250434a40cb9b2e56e447b851b19421ec40658df10ed21d6c67a831b274622ccb7340cbab7223dc47188f92626234c28d8ad915aa1e1c2cb88c11bde1dcc23a8951088629e49de855f093a08bc065814f268d007605b85d50f620134b48801d18fa35d461a84b502ea172c6a583d503b62f5c13d87e3060236c414c948b1b51076e2028a6707c236b4682895526b623fc6664175896a31f43d883d5080a05d45eb827b0fc60c0404e8db105321ba46d4948b1a9505d620283d514c2299437880c30e621cdc39e851f0a4259ac4aa8953110a4d6c96a94f902ea33341bb93cb06de0d041199326818758e47da87651e1a36c204ec27b096a1ec404e87370e720e3cb35409d896a1ec4934963911f21cd491f401d816e1754110804d0a361dbc0ed85cb003a30bc61484b5013a0fdc0618953026b21cc60640c398021ec496a85af02e651946068997070102760268c2913b22774617969107c23134b6f809d0806303204ec76f27ce268c4ab895511a64c4c47184fb09fe25442af855b01da127412a889722f1007604e840507ee172c2d287b10a361dbc09a8245096a4f9c4a992d50b5e21d40cf81a101860edc20681f107c6113c385801d0f124bd4ad58275107e5d9c80640c38a3612d49f3895325aa16bc0b983f72bf6030c81e82932b6d027620282870b9616943d8851b0ede04d412286ef096a4f9c4a992d50b5e067c0cd809d076e10340f883e307c2113e3f1865287c71f8c6f543e18e1600743c483131cf620fc2a943b788ae07c62cb81cf25b5027628d84b527ce254c96a85af02e60edc23980c303e22f9c7f0809d19121c9c39490c5152e1c2cb9b42a38ffa2564b8b4245896a1dbc28d8c6d07aa5c5c202895312b64b544558875048a2f1c180867706ee1102122c51b096a1dbcb8b895325aa21d44ad88ab080a0f543788cb906ee10342208d631d7e0bfc7794135826a31d20edc5d5016e076a0f4ccc10ce6363a0edc51b03b6283c4208c0c83b71dbc28d87b118ea30bc09ad71712aa254c9ad8cc1279608dc4cb8d8f23ba362a05bc5d50b4a088402685cd016e27b409a83252aa23a241de81830fbe076c12289ab0fd236ac0f48db2848b17341928e891aee05cc25a869c83b70c94744818302e655441de840f26fe27b42e685a503b65bfc3fe894b13561c44122973b0dce376c06487571bce37b4375899112261c6a122c711081e27b42d281e90bb62ae437380d70192378a0edc5cd0b4a076c3fe894b0a2e26ac6c681e98dd61944a45871a83b7146c122956f095a33ec6a14135844202dc20781f7051a17542e687df026a57ec1fb868902e6060c97294db0632076c63f8a6b17b2333c019837707c2112c6d541dba5ca0c64a6d85cd0f62146c0ed96ff0ffa252c4d581e913f23254225803283d3252c35493a50eee2eda0edc51b0b9a31dc5e88cc30dce1ddc0f44135ada202de2ea8221009a0f8c3ef8135016e113c0ed8bd90dce30dc13d870907ba12d42e687b1054625246ed89ab0e5e36ac400948b10d21ada151cc37096a1ec4151444f826a1734b7f87fd1296113cb9d846b09b9113e09a96ff0ffa252c47c85cd089e2eac2ae83dd0082522c32882051856114c325444f826a5bfc3fe894b11f24c4c17585cd08d60f744d585db176e24945fb86970ef619d4227864c816f01341108135096a17342fb958502e6) (q (ReplayFast.packedGroup 6 0x39449eb8daf17b206e46ce87b10bd2353425981f1186e0a3420781f717b2367453582eb026e05cc10441b9a7ae2f647288daf0dda110c61b8ccf036f0c0413d80df8eea037a091c3d505b61f940f581b7024606e4a4985e903761fb46e58d6918a62fec28d84be83770faca91838d22ba070c0e783a08373177c16d8187036e1f943068ddd2b4a3b1436c9523071a09140e783bb08e60cb449c80cf80da033a091c1b707aa0b6c3f282eb0dda1ed40fb840f051a58bc22184ad047a06e422582a1292606ec0ed855913c2538c120847302461e140b98e390a7619645b083e3085e1fb46e541db8fda372c6b48d9507c22fea0ddc2eb2c5e08f4146860d29b628720dcc6ed05b6110c306843f0c1506de16d87e50dda524c72893d71ab20ccc0f482990e1e0e7c0dc92a311f223dc437935b036e1ad40dd8bab17ee076c7cc439f9aca2f2461596030ee609ec65d80df8e06037a14cc5c10882115495188f9119221bc469839f0531115661e8d7f1b8e2f8449f96e110d6233a220cd531a8635946158709076d0d86ad5929e83d31f9416d8d5929260ccc2e093d71ca20f5417586ed03d61ed40fb840f051a58bc11e84ad036e0d842ac89e129c611cc020817316c20f8c2178be103d25704299442f83d6146c3d885a7026e23dc5348bb687c7354c5e48cbb1ac21ec428d8761296d0d86306860a86670b6c6ac93d70c1a0dbc305432386360ddc1b442db8fca4a1421782db18fe31a46438c6f07860d840bb88fd262e57742208c0285b71f9416d86f70fca0b6c942842f06662f6468a8d9d02ee3534259831d07aa497472884411b5e30dcab3945d11421b843fe8dab0f06113c3878d7685b71f941f1845507c60f5421792850fca0c8c3f682da86470f8c3f2842f07aa1fb4b68832287c71f94942842f24ba394422083ef07c633fc68f86230f62146c95187730e6623dc685870f089e34b43a08cae889f010415a955e87c70f54150831d089e0f8c22b870f08d60a044638dc706e63362235cc3d189e146c1b0877311ee26844808c4a87c70c741ea846b2ace0a0444f88c711a60f8a235cc3d0e66313a227c2a11aa6113c61544579afe30c4227c51b02ee113a22ac7ed1a6d113e1fe8824889b1fb464f444b8e221bb41f5890e8887061c26244418e221bb492e96cf07dd10fe37c84c6885f177c0bc43f1a636230a1f1c93f1b8d0f862858a2a87bf12142c943b78ee60eda1ecc6910cea298c8ce8acb0cad0e3e23a8701071d0f362e395b8876f11d41c7439f927e4c145fb438f896a56e453c88f90c36525a1c0c28d081e228cafd42698d2622043bd87a304d23bba05bcb93016d0cf61e6827d015e1ba485343239b96171c191433387be353468a8d9d063a09f445d43239b9634dc1918bfa854317442e38d528377146c2e383df254602bc43088f911fa188443788450e4e06ec17f95ad05421ae4199833d10790dbeb4d86a30dde3c34387926f108612dc4bd8316854f1c3c25b87b524ba084444c926e80231bbcabc870f0f760a1c970890b0fea004415d926e83d32f846a981e906de0a9c150827b05fe488c61e436f840a08340208dc2868334e45fe8323863a09f40bb839f2636229a0f4c1e917c10c86843910923de477c00691be8633174c2e38dcc860b0134168d4a300390a8e27c85fc85330f64618427f818a4c84063425584aa09fc0d581951ff109fe893819120610956888915b033e4022122d571048a06ac0ca8ffa848b444c0cf900a845f2a3c214822e847f4b9c3904233aa0a1e8210ec6e904f610ba0dccbe1187a371c66c81b9043a354a117c809074e2a320f8c6e90c6609ec381842e83d302bc6a941e78c661c0c32441db88022eda0dccc3d080233620dbc7730eee33ba0bac59f130d04d621f8c5706fe320a091c7730ed237b200ec04d0bf2007206fc23708020c6c1bb888e81af1ddc3a0401d809a17ec00e40b7a63e121a04ecdb1193a364c6288deb19e253fc091401d844201342ea80b7003a07dc207809d1b6a365c56d851b096a037c192955126fe3a241de8bfd02e6060c2d788f907e24c4c38880d71ad625b497a80330cf225446f787130d1e56d46f881751bd1035e3888db50a36365c25a85af11fa211447c886f119223dc1988adb15b22b543d885cb015e1ba44308137098603240dc850d03ce37bc8ee80d71bd233d46f886310eb211543bb893306460c840948821104e1fc497c827f04160a9a06fcdb5081e27b433880cb99420f5428d828d0f7635ac2e5896311fa21140658bfd07ee57ec057943502e640f421581b681975aa418692612876567c1318aab2cce4a82061c6fd1b6a365c25a851b15b6103c0fb95b90b5e17040b98e8908e61d4c4e380df14961c5c2428eaf12e227c204ec221003a103c05b85d5009a02741928e8902e6030c5338d750196254c96a94f90b96352c274823e819735d453387e31b62035c66684030d79030e00e82210baa02dc04e8711064a3a240b9840f051a146c06184b50e0a16bc47c88f70ffa1acc4718959019604d20bac2050dc61d64323413590e6115a065c76f120a21cc67640c38ede146c1928e8902e655441de840f26fe27b45e780c319f612b466085af080623dc3fe88e312b21f8c6828d93120a363a061c5a5060a35044948e07026d027605b85d504420074207809d2da2) (ReplayFast.packedGroup 6 0x1b2438583bb0e8e15f40f496a2867343148e68339233d112e7e690231fe2003481a44438e4e1ca438596748883188430f818f228109fe942827e885f040c217420f8afa083c2a341af888206740d7909a88833f740cc8ffa887f12c41b2836321ed10be096956c87cb4bf490143e38aca2dfa1f0cad71c6e440a1ecd34b2ba6092a1cec39d18a90f368f7912f033a40ea1e3ca8701550b561e382d520150f1e0c981a91ff50b560ce911285330b5414c42a1a3d20a848ea43c38f7658821b4ca9d06d10c6618c8f80876f0acc16286da874314bc1968120826b410c09a913686930a0c1a482ca873f012c7264391a3ca422c8fb910d001a471a1c5c141071506d65fa8bbf036a3b421c7d117033642ba1c0c6fb0df252ca1b7d07122a243d48b4800d22b50da65518ee9029e42321a6c34d1fca0644851434d8346063c801431986323f640c890968633068c0c78ff6847b08f418c4349a78a448c17942d7a2ea0b5c89a4341944a0b2a195cfd1065641ba199c04b00924182197d16d2262063c867432b8346416218ccbc522e50b6e56490ec85b354e477142d783224102150d081220a00348de429985b241ca134c19d2025099e1ff82d6847b08f40c981a5214108f688c8199216108d68df920305ba421a05ad4db05c1004604093da801f480c8f7842123bd001600886030022035c00780050022182411a83f9082602d43f68c8318f6316c63285c7063e0f0c50b40b5801e4a1405a4235a632386c3318763292617043f68c8318f631cc1c78c96801f00743f58005190a31f400e80110c1231d41e68c5d11fa4c5c00787ed18ce25ac64e4209863e285a0f8d4df20ed04b6081812d28d104d60cb90d28247152426f854a8187059494f8726813b11c42128a38800b001400885fb015207ac304812301860f5411a813503ae07c498c928504120fdc3f687eb24c2027211ac413250a0fcc1c6915d0fd653fa09ac005002217ec05481eb01860f54b4281f1250a04d4104c84722d907c6091838c826b1c3409a4005802217ec09e80cf039e070c091907d296a02a406183d504121d143bf87d3250a04d411a816503ea04cc0828005069a186c0f842358a961e5cb854209869200420f8d1ed084248020f4c16525b904d61f983f72c0211cc3a8832d14ed048e00887790b2a030c1ea87b70bf602a40f5870d0cc608d420981d902460fcc771813525ba05a48a441358e1a1bbc3db8bf10a1e138c272970b0e4e1a8ca678bdd062d048e94280c38022030c06bc5fb0151030e0088603002218240918011071a1c3406b86ed0fda183409a94b5046a070c0e681c9039e1d1c3a2877f09fa1c9c92e80c3027a4a7c702808500de05941c886a50a96119426b83ef24c2497c0f4912d219a065c81c41e98c3607c48fa836b236d04d630681230022035c0f5820903d208f2061c377026a32dc65f8ceb0e66030a11ec011071a1fb40f59165231a0ddc212813522f6104c0ec8cab02ee34ba0f4c1e9292508261c687ed0c1a18540f8837722d207a451a41f1996e142c65f41e98dda1f2427e870d0e4e09d417d853f0a6a12a4bb281e90b2a0c343a3877f07de1a949ee962f065653520f4c2750e1a1edc18b83eb11320ad485c850111b21a943bf8e268247035c05ac01102460dec3bc860903d61edc376925d1ca21c343318e6b082607840ec83ef042202d480387a525ba14d45668755065e132436d889905663c720dcc43b08e102d614b977527021c842428df507161e7c03e93870e4e2e3452f88990c36462cac58a3b09f202d48c241238ef205e43e384130ca9035e1ea80110c0600743f587ed03d6004440286090c1a17ac0918db101ae198a091c60d0bd6032c06bc41307e6073c8bb40cb8cc64c646e48d931ace1ccc6f540c386ee0e0c6654011824600740f880110fd63282008c1f10246007437981e9024600740f881b90c1a58b43f58dcd0a3600446b592a311ee4d6c47180c318aa33d4a9887771ce22414b6640c383e2048c6e682eb081e032a008c1b903e2048c00e87eb1b9a1834b1681e90632407c0618c5501ae00441b740d78c1a58b46cb870904d20edc6f740c38dde146c56d82eb03ee236c67d84c707ee12f423180c319ea37a406b88f683d3048c1f9801d03e206e418c83d50c1a58b43f58dcd1a72146c1a0831d02ee20941fc935f28821c4448041b983e2048c00e86f3024600743f581b883771c44b1f41b983e2048c00e860d03d235acb1681b90c02365c1048c55047a2ff40dd96e0847b365c3788cf506360ddc1b48f0d1bdd08260c383808373048c00e860d03d258b430081f1024634e46b5801d1b2e06e462a95670e12227c469893f295e266c6f741b983e2048c6cb8d3907e635ac00e83d103722ff498288c5078d07a6a3d83d503e2048c00e81eb07e607a469c83f309761704ad284c103860f448b641f182461f9400e41e9897614942ee811b22ed076e2e985d1197106e63788283061a1aac16481f925420f649154123860a1f94091844d0fca048c0dc8c8718fe146c16d81eb1ca24f5c64d8baf250a31bc39984bf026e31dc6018173244615641338e8883731f9409182db089a1bb42218c030c0231dc38494931ca24f5c2f08c9b175e317c1f28c6e82471f9409181b90ded06ee96c930483731f9409182db0dda07ac30687b52926))) (q (ReplayFast.packedGroup 6 0x146406ec0cb04020602065c7eb0fda032c6d8407b800a010c088962d07d23bc42da87c50c161c3cb3740438142154c30380430a2a52ca021c553045e028400283c307d21f142da860900f6076498c8487250a26b405481d303ae0b8400283310e1a204cb3786db020e0a541698e9b061e07fc27e81eb00860da42c480dd0252208499a867d1476186c809404383d61fb429f95c509521a94320845d084a13940218cbe88bb3394765845d0c42134c80743c38aa608bc050800507ea35bc69981d726320eb4192846b0e1a386c3778ab30e8a0f0c25e81228aa708bc2da80052c5a0fa4050852e8a671f943f68cf307f634da297d285067b237c3f287ed17f635a469b833d1b95101e3f287ed080d147e9f88e4e845f028400281d91de2075c303851929260fd41d6822e8a330af41bc422f87ea0c9498c870d1c3608bc5599445097b0becae2831714aa0bf2236c71d0e3d0af615e80a888d71c343c4445d9d963394249845d0c422294857959321e1113623694ce858b0d2c46640a181420aec1628f2b0a650af617d8180814300141f383ed0a66113428c82b50142070c94f80cf00225cfc0e681cf0c06181c30481651e460d6c98c85eb0652121471440a18a320af422685330f6e00141f383ed0a3e0d2c29e875524e226a43ea87d302ba22642d991c90bd612dc25e812f08d6078cb4280a105d251cc4f8451f8a320ab415e82b5089a14cc3db800507ce0fb43018607015217ac28f870d062622645c684bd0972186c1a68e0d2b8a2d9a28fc603000a17ac3db870d062a1484390852f06b5146674f8532889b14cc002844d056a146494f973f039e05941ad87471c35146600283e70a66113415a82bd055a14643db870d061a154c3038609015202840ae81e30faa306c0c04519800a202438683131766147c290835b2b8a5112226c533000a11340e78519027a004498c870d0de2386c39193910e8e4f44352444d8a6600141f3844d06a2156c12ac255087609122adc00507ce14cc226855382221edc38686f1175111364048a8f0e1a1bc45d987d5089914ce00283ed2c5914be36d966f09be008494a84a9130d14863a6811d2cdd147e3dc927a8a331bc41aa8e150185145e376870d2c0a145638686ef15321c9a286c6ef0e1e2a6493744e98e4e52b437794b286c713a41b283631fd643940c890ea89d313a41b39023229e064488f4501a4ba58b216ac2d52d3113a68788ff1032243a2272cad321d9131651a84251421130e246847926e614521d0d15f06ce453a1a4c029003e009c14489e0847b08f48a483a10b12186c1a444638de21c34579956c889b10a4546426985ae45242318d2f0c3609a2220c50f0b6a2ada1f8c72928a61c9a0adc197043a056c36a4197a27641240cb90d882b71e4c0ad43e39c563f7c0cf909c87ab1bbcb0643c78e521c2c35243a18882162216bc2d7150206a40c9900286570cac2f543498332446a0d7c1af0d7d0cae91885452c3d0b967a08e491eb23c840068e988533249c0c1803283e30a640f840dd9dd60caa002c00501ba0d240a082e507190d26002860501ba0e341a482610d261df429195570b1e5aaa1a4c38d02ce0b96a828260843b432c81a81972255044e89590cb033247a206ec4c3000a181c2fa85ff1f5203740e781c9039a070c3028113040e08740e182e5074211cc37680cf0a464a149f987c70e4e39d42268bd50ac614fc53d42e58dda070c1f1844d0185081e376820682274f5c930811311bd0876239813d020a531c18b8a050dda1c4474482fd0e421d1c3a991e70af9081e1f787c882271fb43f28407193e0f541f840dd843a00142fa85ff0c0e130c06e817303b20d2408993d7106e0b9405587e3250a3404103903485cb1fb43f281eb1b962fec09b92851ad1044e46f87ed0fca07ac6798d3707f6457a06ec21d000a17d42ff8607098614049eb82e5069211c430385f506924f5c37686050bfe1ed41f180dd081e56ac09992850f9200b408990b90f8e0e9445b929d11ba151432c8a3501561f8c175856f1c810d261e387e52a450b96942955a81bb4f5c30285ff0f6a133c29183e303c6027c1dd87470ea24b742be92852b560b9406e9624843b130c00286070bea1bb426284350c0a17fc10e81d903ae0d249eb84e486930ef41f788df06921fb44d783f0843b130c00286070bea1bb430285ff0a024f5c274821c8a03237c3f687e503d6548c69b8dcb02ee444a274c9ed1cea58ba262c0050c0a17d42ff8607098613149eb91c109cb087420784e2843b139405583c70fc64a146238d891b7e2fac6ae87090f6212d41808f33043913963f687e503d6548c6298bfb0602454a271c28d26450fc63f687e51b2a314c64f8d371b960fc449744c5898610d41f786fb0566001430385f5098a0b042ff84e303b238fc27244e3886a0fbc15982c109861bec00285f50c0e131427184cf03be139699188df0fda1f940f589af1426327a271c4c503c6105c38894ac89bb53141d944c3800a17d426144d7a19e44c40cd9202898f262444f44c3800a3ea426144c5ab3e49bc4e8872689870014258c6072c5910fe21f84b1220a0d9c8de44bf88da152a235c545022216dc277434d869a212a231c6210c3e413c0c88d5487c71ed42a0868507c5115e5c6861b0c42212a22ac6c71cd911363dd85230d9e) (q (ReplayFast.packedGroup 6 0x1f6430589db1d1613442e98a3c85af02e43cf8fa885ab02e4160816909521e7c00084530e8615044e18e3b008a39ba160c0b90f3e1b243a886c1000a0d6c11cc2390e4d02e63a187a505821d0c3d28bbb01720af43a4957d10fa0a3c36087c9058b1fd469942bd8e921a0cb91887d0b6a5c0471f40b98e861e945dd80b9051609fe1a8800483a31d0c3d0835125e600840b386c107ee0af4a1940b98e9221f45dd827f0e861e840b3828f0d8218fc31e8e47015200140e885ff025e17ac01980b9286509fe360821104fe0d443e442c18582020403689eb20c90b061479448857b1b2457942b79dea053c743428f851e055e3128156851f07c43a186d30ea21e94150828f2afa1372147c7430f4a0a840b387a104ee0a3c0f886c90da61d4436083b906a24ac41fb92f3139e00845108e7a85430004229874f07950a3e00084530e861b24360828f0c4a16842cf89c31c760114393428f8d921b0414785e70422595a147c28f0da607c43a883b90e861e9436486c10e4e1b2436080bf02060aec00f8a211e6d0a3e0f886d30ea2137436486c12de21c9a145d53905b238040ce8eaa814302847008ef9033e3aaa0f8c60d0bea08820abc7490b2e21f2068c3810f9901e6068815700f2010c92e870d0f6e180c30380a905160a3c0f88bf12e1634ec0c0428f82ae0344386804324ba180c303878905171c343db93870bd60af203cc005008601dc192870d09d220dc427831327fe01e203bc70d0c0638fcae58077109e13a2117c2b729550876644853083ff1c44a1d960483e3040c09693868247012c02483331582064c82e40dd835a3bec75681a11dc9034606e8043024600140da850f0262552c16a854101a1048e02180dd036a143c002812302ae1c3492e85eb0dde04c40f89521072507c602184348247180c0ab40dd808600140ec80dd0b6a055c3db870d24ba34cc37781f1024604442a2966f072a47ea091c0b5157a048c9bf91fb247a2814b8f86d90899048e55e87b710260634290957f00ee0d64ae284bf02460ae4b8f41f182ae0374021925d0e1a1e246994197854210fc0f88267181d055e021850081bb076402181570c06182430380a90086055ca4980dd156d055e3e5962c820f150413440d185ae09a4068407bad6a38cc81e404380f6072403d8043000a041c080951512de1d4431c863f06b60b0409e8222820f010c03d81c30d921b0406187430e9e1d443a480cf039a273203dc1570086041c03d8f290da21b4c0e98c710033065c00c410782ae010c369807b020e0aecb7881fe820f010c0ab86d10da6041c00c81d3032d080600c800108a61b4436986c109de34cc0cbc1dd014d041e0cb810683ff077c6fb410783a6041a0cbc00108a61b4436084ef1a6631c20abc0430e861b243a786c100f61c847509765094615f472380a8820f000422986c10da213cc8cb80a111ae3be2050ce231d9a06ac6fe407bae62010a03ac0751dba053474340758296055c7484043814201ec02181cf0386028403a810127e64de49428df680eb001405080430386073c03a86070bfe07fc09e8107298e041494f831702ca57d42998196820f010c03a85ff0c0e073c0e180a1020e00120ffc13d020e041418b95f511bd041e22a81071bed065e36a81298c36065a04ecea50daa183c0cb40758142001402181c3013a041409e83172bea0fd43768711253e05949c881cf039a072400880cf00ea182498c8e1b14aa12143a3874505fa0d6c09086d905160a3c0198451115a1c8203ac0a1000a010c0e1809d020a04f418b95f507ea027c05080050086070c04e8105027a0c5cafa83f51c7a4a7c0b29391296a073c0e680cf00ea4a1437687110e4204a41ad864f136e152c17e828b138104a63a9832706521c542a5844916ad027602181cf039a04f400880cf03860284002812902ca55ac1aa834b1c2e11543948e751bee23740539675013a1e1410182c48253010c0e78129027a004498c809c8253010c0e781c3014204a408093f30a1a4de4305928f1bed04a6021813d2722073c0e1865f043a10ecad1409f948a182a04ec70d07e1010e050804300f71ed49ab4043813a17fc03d860700860284002810703c258b4304809e813b028403d8043015247040f08005013a115c065c3510989027e6fb870d0d8e027c393409d83c2032c30491c1000a326417d812929261504ae2809c82530fd46fb83251d1235ca065c0a903ba0784002962d07d22914376860b1482141c20387210e4e284425495ab181501ee05080050252032c03d86070bfe14bc1fa40cb815204a402180cb250a58b428a870d0dde0802065c0a90252077c02180a103fe180c30480cb0dda145c386820182ba115c0b187ee83ff04a402180a12c5a3bc43e2815d2c5a291430581ff0e1e581422b80a883ff058c2b58ab1166104a60ff804303c60284942812883ff010c0f180a1000a04a40ff8607082a1f543eb80a9045e524c5188200845f0d2c3aa853d292508065c6861b069a326417d95c5062e3c720ffc0a10086078c094800507d2291419e412987ea104cb16407b8af215c432640438142001402186070bfe01ec083c3e90a5d01ee258804380860444002834b00f6180c08383e9292614f43e287550fa659ba083c07b0c12180c0ec80a9000a010c1a880a1020e150426241078152) (ReplayFast.packedGroup 6 0xd6a049c5fb0125085e3f48b82812717c40ab85c10126011675180452e79084637386e515c9024e09580930a461df4aab8fa902660982049c093118219441088ba31bc22d6c5c28b9517362de45a4851b09661b8437f85a711f21ff4b5b8c4316125b4457742118126194410087df2e1d024e000812b0126148c3be955729623ea2049c78711820cec328901f04222e8c7da8de116b62e145ca8b9b16f212cc37086ff0a36169c47c88f70ffa234c989891f11c6256468285f916d611d427f89510ad229e427d855f01da024c066867f093a08ea108c6510bf208041de82110d120a1c26e8753136a0cb497983ca84230e5c4608125252a137436386cf0db20a441498a2107bd082e1ed83d715e25c0459142018fbe07ee5ae8b87172e24845bd41d1a9b60a620c4c6f105060c345f6869a82e304c40b841578c1a17d400e41338002059c99d8eec81732aa4a3940b38c1a0072050c3ff1649027e15f955a810724d41ec4007829a001a03ac2ab03f5018602480b280a31ddc4c140218076125a00cc0ed1019001e129838480030004b9280070d921b04bb287268003000403040138b6a005a000c007000201cc7504001ae4a5cc400c80072ebe021494f9731000e1b0400087c92ebe128c0429765051e006436987511c8e2eec01083b9002650247bf8f791d76014414582b680a3556c8e084cb05463912009c6d30ea20ee436087c91c8e2eec0288083059e0a2c1008d21171e01d4244801281071d4431c863f23ae0282028c0070156001410b4001ae62001cbaf80852eca0064000845300864a7c72380ab1776020c0288f290bd22d4ca99837f16590146b988019000e5d7c042929f2eca010c7238b8f000e26ca010c01929e20b1200cc6250bca189c01080190c1a1b2436080511776027c39097312eb6001c3a880b881cf552c1ab40b98f2a02148d980a186ae001caa5409f8b0e044436486c1059e348404f8721000e1e542518227086210dc76e409faa6a0a5c31f863d0066022c14784310002114c7bf8e112e964f4a028c02100320a2c2fd805105d5008600c8bbb29e2001c05086d30ea20ee40f840198c1a00640ec81d30e861b243ec82eb000e1d3c36087211d42128c2be801d008900660038021177618343a186c90e9e1b0400c87211d42128c2be85fb003a027a050c5fb013f011417540198da21b4c00c408384e6500a028c007008b1f8c3ef8b9e8043178c36486c11c0a1c9a003c0070002114c4e1802100a20114340806d003e02843688157053e262c4be89790a1613447e04007808a001c36486c11ede1c9a022c0070e920114313887c808b0084067800680435c9401080070d921b04004872680431d0c3d280072e6204143a1816b1071001e0e8820b0106001c05087430ea218e431d863f0f4619e402280510d0200841ab91d70fea08442c78979131626044ca887f12f90086022806f004204cc105941103a2011404180a10fc10116105874303a21e8c00384a9010601143a8835906ae05a499c4045800e167410594110e8607443d180070952020c36087c9014239ec02280b9066e2c8434482d881070004229809f1386082c041800702d21d0c07387a30ed64c22073c0070422027c36087c70416020c702816901421e7c25480e709a2208c4bc81891cf9039e0738ef88423165c0034083813e020a073c43d1ecd027e003854103a21d0c3d181d10e861b24108809f2a12001c0e884a90ea208441ad820b01ce163c3a182eb047216742ef884d0b7d08e614e800684231b243608238813f07443a8835b0e861b2404f87d90542084423e42a18e861b243ec841307e5027e00380e70b1e082c13a81d10ea20d6c36982eb054208441f783bb27ee1a0404f42a189520a76050859d1cae3a0a105ce6f03a3001c3cf972481cf1894003d72f177607442c3863b0c7e539464581112afa348415e80e71c8e0b3c00084530da21b042778007014218e431f863d16a62e244c58aeb2eb25d2c019820b053a022c7008e2102b20b5a0e8c0a1000e0a8472381d10da61d441dc86c10f922eec69082cf056f000422986d10d8213bc5a994092e950746723800108a61b4436082a109de2eec6908007014218e41a88b1916a62e24bac820d15d608440e842a19776001c72387432ea2059c050898b1071093e209860a800f1d0c00387a4844f0004229974b1efe384472282271ef1004e00084531dc65d2c70880131d7502e616786d30ea246cc16c83b910d9001e16a82a11a4202e4306863b0c7e001c2c391bb0662539412781d3056d093e64580e7051e1e1c000803d049e4d1c16b8c3f1c41093e14780a1058210dc769824f1da90b0600084530da21b0427786392e963c14160820b16a90b5e14780a10f0e000401e8803268e4d4c7de95a91c41001e36080b90f920a8469082d5059e000422986d109de028436987510c720ee4436974b1efe384478282d716aa2b94105800685b30b3c00084530da21b0427786392e963c145aa8b11041a2b9216bcee302b23e1216ac2a102ce18b43a187a12ea21b0405c87c90bc638eca1942c19e0a20ac78d42b790aa0ada147c001092612547de40b98e861e9431682a10bca0742050c0a101720a3ca63973081435c9405c828f0002114c3a186c90da21b0416082d701520b542a084ef01421f1c2c381d90d02))))) (q (q (q (ReplayFast.packedGroup 6 0x7340e181cf098a0014008813d019e009c378808301360e24057409b8042073c00281c3039213140e68027027a020c37880cf0022026c1ac8165015f55ac22a82cc813700840e78663000a070c9d081c9098a073401381bb00f604f404186f126ea07b417280cf00221d1c3a9809b02ca55ac163409b898a008409e80050106073c0e181cd0392009c378937503da198c9d081bb032e01ec06780110226026cab5842d2b45026e0b689b48107531cb9f929f02ca1172013c13d004e531cb9f929f02ca01de47283590d3257ba013d3a124ba21b49f9813d0cc601dc013807b207a26ec7b89131068e0d4c0cf8041240617ac2d8854507b20a6a03dd44f08c501de09e871126464bfc34996f4804f009c8d5848e804f21b40cb40218042131492e807b00ee52cc0138ec511ae02bc436808322ee483c303862101ad0086262807924ba01ec03b94b3004e3b1446b80dd018e01fc04080c50132026c014802b2b3e556c55780af0f0e1c440ff932305ee1bac0ef90d5048e11bc43681230d26481c8bb9109234e484c0a58020804f01ec03b80c700fa01fc04080c50132009c014802b2966556c057959f098a01e492e85eb0c0217fc301847f028a245410e82472d4901de03d80af098a01e492e80050f7e01dc2f58d330b6216cc06087b90c0217fc30182bd0056009c10e815d028a02140b1952480ef01ecacf84c500f201dc06e8107057a1c4418696970c3250e2083c07b00ee0374217808380f602bcacf841701ba2fc42628079000a078c0ae85790ae24bdc0fd4077800a131403c87bf0de201ec057959f1c7649740ec81d3283601dc0dd8081062a4dd404188810352065c11a88d7020e3e1c23142358f7218042ff89df0b7616f424280d508a20ccc41941a9a83602040ec80af1c765c3c13381070c0217fc4ef85bb0b7a121406a84510a863b3c1f2410791ae38fc1f240af800a5c04602407b898a497403d8107046a02bc2f581b503b21074b5a410780f6131403c925d020e17ac46b8269036a06a40ec904b0cc621b4b87869b04cd041e03d84c524ba17fc3018441044221b4b87869b05ba34cc08342dd836a076413396b484d302bc03d84c500f249742f588d7036a2adc77d81d90222198c8bf818d10da5c3c05282bd04cd02be262925d000a0c9426e95512e020a4411a85eb11ae06d480b81d903ae074c8bf907121ea2a6c8a8836b05ba2e940578c06846b13142ff8441030e02a408381b480f7131492e807b0bd634cc2ff84410a8209a4054407b85fa131403c925d036a45dc0ec81d703a6208c03d8663046a17fc11085d109450bf62628079097a06d455b81d903ae074c11a84b10cc6044492e800511ae0b840c68f8d2406028c0f5804d08161c4421182fd2602539211ac0050cc6497419283b3051a536c0c38a9b11ae08d48df920322120dac6078c0d0fba3022262c00503e252fc0ab44bda4ba17ac258c5f10bfe07ac05444a38ba60f4467e40c18be201e43dc85b1000a17fc2da86030b661804b8082bd09460874060815d00fa0c54203835907b21ca2251c5f10bfe02a42da8107088112766dd849d084a10a48a9449d9b76455a245c0050916088224bd4b91615118e133846285130a24308448988aa0bda243cab3062d11f65a583fb166d11b6312843e88cb1f7c59142018de20802073d5ab2e3e039a231cc0f07f6308222ec9b506b10a961ff82a4889b1df429682aa887f179404944378bf22db221ac70d085e595a1f9c3bd0f910d2658487e9160d06261f9818907e90b563be87a506860b52000c001069107fe00081fe88630004236442f8002118a203c001136101e60008078825b000409643f1800210ba1dbc001076d07a600081e887df000441843c980020f22075c00101d50f7e0008dfa84c7000413143d980023bb21e5c0011b6d0f0e0008d0e875700045ee42e780020b9a1cac00109e90e160008c1a870300047184369800238e21a6c0012ad90cf60009470867700045f1433780025722199c00114e50cb600084e0861f000467d42b980020ae2175c001135105f6000817c85b300049c342d780022a6216ac0010a550b3e00089e0858b0004b1742c1800249da15fc00124e90af6000943a856f000433642ab80021932151c0012af5047e000811e854300042b9429d80024a2a14cc00127850a3e00094748517000449d423b800239da11cc001252d0866000856e841700042b0420180024a0a0fec0010db507ee00087548127178c04941d195e24e94591417f8432236205ac9030f85024e2fd85f50126175c0ab85c1016a05fc5ad8b8516f22d2428d92790ffa256459a876f081259ac2fc8b6a82ff055c2eb80930fbe02d65d18b5d16962e1c5bd927d11fa5c3c59b93171f42387c58596d115e1024e0ab8045012602d42eb81570b8217e42fa919d04761f7c5bd8b5d170e082c59b8b6d24fa07ec95588f90cea1d7c9898b9d16462494afa9368816b055c02285c10126055c2eb85450a7617e42fa81d9030605fc11d80b503a20ef41fb820108ca2d9401941d18bea074423282010d120a1c37893832a8e07f44da40b583b217d43dd83972e02049405a83bd047208043d4834f008108ee5d18b8516f22dac59a851b1081088e3638878816b05fc9bf923d271a074405a826f08ca088a11cc0010c9e3bb41d542278c9e) (q (ReplayFast.packedGroup 6 0x4c019406f80260222036c06d15a60e82036c2db21e1015e0098545025e2a0a029c7eb16f1008e01183e70e1a1bbc393872104ea014c082831703864f92029c3250f6e015c1058057004617ec02980130e1a1bbc39084a90e4e09d401187b705ae0f9c331931915621a943cb95ab02fe13bc0fb89c480af104c00994bf0046024c0cb86ef0e1a1c9c39082750cc6386c98c87450f2e032c2a540558cc6010a029c70d0f6e0e9415f82b7049d008e2358607004500963ea81fa8047104c386894527c6028c70d874529b64c649bf8663064a1044304801301ce56ac234954b090a0d6434f8ed8803f0a2c2f5401782ae4fa40f840138026131400f936b002d007e2fd80170fd6065a00bc013003e033c00b805700f224545618a15004a008c20986090c0e10545148a5114ce4b044ee4023803e005c0114025802e004c00f80cf00f22a7c33181f48047015454f401f898a004a00bcd59292601b40378071071601cc00b81cb2d0a17a4009838b098a49740218053015200141f683bd003e170401183f9004a0a5420a8208804b004c92e84c50086014c37687b5003e00941d584c90c161c340fe43ab80260e2c262925d0086014c05483bd0b821824104c3ab0fca004c5168a85041229aa1d5c7e51431072e037806d03950e2e00994bf00090dce1e28372843b255c9f341f5a6d601563f28ada8027004c10e925d133d004e02a8977077a004c10e899f00de01b4038807312e607d44b383ed2a220ddcb75801329ea10544ca839b010507d64b9805512ee004c70f889f262e21ec4ad81f529ea10544ca8673010507d600983f900ae269440a89151a0a265202ac013043a267c037806d00ae01c40398413081e0fac1f489a5010625cc4b39511060209ec3f180df07562662009c3b300aa01bc036807100e6004c0e5968480ab08744cf806f00da0154a5181f480ab5a140b98187130a0ecc2e0838b1332015433189a480ab01544be870529f21ff44ac83cd0ee225ca1e6c7d1080625ca1c5c3cd0715015602a85590c0a020c7978980879b53d42fd86070c1226544c5898112fa1dcc2c08aba87670874a49899e87171f8c4d2421d871608721d5c91513290e2e2fd87eb13150dfe3ef974883170c7ca50818b274d0d266b38db125463722133c37f06ee0b52017c025005600bc018829504cd0cce002808285fb1c540fd42eb8dfa0a72172c30101bd0b765c994470f410b560028b1e858f1f94b8d41bb800606ea107c523041d09a6134804c8537163c16a42698c0e2e44b8d92850a461ed43be858f01363ea4130813304ee555c30284a70afa000c1c542678f6a1bb4167418b8cf2062a058c59b131a153c0af80b10ad9091e0ca93708487047cae541b183624f8428e421fab3e0a648e040018de20002096c775025905d62fa85fb043e05d435086a30e26179c09580b30b2e08d4121883f0125090e00f806d12e626544be89a51302499c20696d1010508d637784b70e1e49bc15183ab29c1087e2fd85e30b2e5164a2186ef08664b6c38985e7043e015402980b329fa25cc4ca897d134a020c2068980843f165c96d81750d421a8c41f41ff966a2e8c5bc8b6b081a2e6a049c0930c5905d612187291dfe178c27881030dde1c84388821f045e05d40ff831313961ea40b59308845f040c11741758e521bbc39087111dfe178c2788103043e05d43a38235057607fe2cb81fe82eb1e840ba87a2846b087c39486ef1dfe178c27584f102060d5c23388e0843f1bbc39087112d365c2c38985e700a6087c11a42438bc6165c316423594ce277456d8a511586103450a421f816608763ef89a483ff1ea4b88862c827304341b5813880c3023402480ef006e018426c41eda20e318c884412d8e0608dc962409f87e204b404f41c18a3e24b20ddc52305d506a61e9945b110e21720cbc6070099048e31884b50e121eccb6e401d89160072089c3310009041e0898cf7020e048c6a641138226352ca5f8005169d041e2fd81971a92041c3f28d44832f1fb46a2415b83825612091c3970fca08845a741138fd235243ef81079a9a1de42fd8d450b2a308c3318413196233dc3f58d4b24ba39441de83731a8d0306021800c815f1a3cad9409b8efa148c0fd40838e56524404d8b0701062c043038afd0b022bd43bb8af7063e2b7428d80af250a2be441e92a30c6218cc47b8b03160a238c347866e815f0d2404dcaf50c0e2bf43bb8af7063e020c58087b315ba182457d860315fe146c5de8b030c62289c4998af911ee56e42e292851611020ea5185fb092d009e179807a80430fcc436400d800a131401081cf038607340e48027001e00343db860324ba1c3446b85eb1d3e0c54b9f929f05b20f340b291f108320302006c0af0de2041c9ba813d002206ec9d0939100f6090c172800d02020b64367870b290234c2006c0830136067489290e920ce003488f410783764e84a63973f253e05941af821f042a475c03d815a815f06ec9d080af2e7e4a7c0b2835f043e08548eb80d780f626ea057c13d03761bc49d093752722090c0cb400f80421314007816b004e04f41c9400f80424fcc0138005039e070c9d084c524ba21b40608165253e02bc2f588d7001d03060138021038613141f181350bd602be301962c813740ac7f88fcd001a408a041d035033a44aa013c0210392) (ReplayFast.packedGroup 6 0x18e31a863301d100d601e88a500923b840308f831162283445e80151d26012c02c86370c6a18cc08487f10116038c034806500c6390c79c808d1c1e040c01a8f5103963df42508f7701d313e423c4035802a3a4c12c8253006a3c0c78c8a7d1ed9038e024805d1dc1019600a8e931052012c02c806900c63ce40328f6d03aa515475c406581fe00547498f130212264c1b58f511e320ba44df91ab1f1e096c78140639be60974128825f04ae3d4478c8f8f1e06489c0fc8669068a01c40fd4061807a22c445280491dc2018475c88af11d6212422980631c1e038c02e806481c7025c2bf8a710a8e01c4abf829109b901962bf8ee100b210fc7be861d00c9018e0248ee1115e212402c80631f1201242bf843f00b23b8407788af11d6212430f80658b0607bc2a880a880c703bc30981ab03dd018650680151d26012c02c86370c6a293c08685510aaa1fc47bb808b0122023c7218e0f0a0a03ec07181e11eda04e478c82e90aea3ce47c780f504be01a202fc8a511720054749804b00b218cc31884a10cca093403480ed01f2390c79c8c0b158a072c1368f8f1e323d4402f8f02809300f4458803f802a3a4c02586370c6a070c0e68eb91c86043401f4015839200547b9803d0c6e18d477080611cd207740ef81d31c863db475c804901d20244085818f02f61fcc40c83fd2a91018600a8f730c6a18cc318815d0aa2159c2bb8f831eee1254ab44015802a3ce40e48ee103be109c7b6403f81221fc200ac0151ea2072421e8ee0802b3df431a863302c209cc00a803f093e12947bb80611dc206f475c8477038d01867c18f7d0c3a03dc31a863303ba390c27c84c2802b3df402c80e5020a03fc0818ee11c86383c04680151f06126403180651cd2068c0304015802a019e2a18e68802b00dc046804900b218dc31a81a303a63ae4085801480cb019c0818e0f01fe390c04681051dc203940b08f7d0c3a018c73493090662074ca738eb880c718746f986350c6605742a88063068e0a847bb847b28da501a031c00514d9017607b8f7c80b7124c7be405980b23b840a58e9302a239a408781591f06019431a86330c620574a7485510a863ddcab48f7280b3019403186350c6201640de8e93029205347348f510736216c45283be80b301647a8814d03923a4a02cceb900b6016431b8635029e39a40aa814902163e0c749805d07d6246c3f88091038f0714721405d82923a4c085805d00b6016403186370c6a18c419881c7038a3db472180910fe61fdc40c88592a9255dc10982d31e3246ac781414f80ca37cc31a8633078e22fc0a78e9302ba133c2a8834708f60a847bb414f80b6016403280630c6e18d4318814f021a3e0c1f9830910a2216c3f888a50122023c7218e0f2b3e132c22c83ba87e70f1c48e83eb80ca018c3198631244e1a1c7c743c780ca018c31a863110a622bc18484cf1d260efe0a7845b1f060eee2a18f72861318dc318833106a60c221cdc6370c625bb448383310613084c78141a7ad1a069c0d9916c834b11340c981a5213d09a64d982688593065c5c887df04d1086e0ec8ebc817b0c2414186fd156a0b2405e821b00dd0b1e1639762870717ec026426984d22e3a029c39b16f6014c2fd8b7080a7014c59e839b16f60e0c1dd8b770736205c5bd43838706020a1ddd4a30fda2dc21cdc7ab0fca528c5b8438387762c541df8b2906ee0e6c5ba8e5107050eee376965d15ce0fcc1808b2905be2dd478683838bf611b45bb42e588c20a22090c121006508fe38786ef047e49ba13cc175078e1e2200ac0152a7506a692e83e9000a06a40dbd4a308fd06a6a5183e9000a09a41f581a901061c442078e890e8e386c5788b23166e06dc480846329822e5a0dbc0052ec506a61f4800507d60ef40db841315e22c8c59b830104f60ddc18d80df03522e745cb8e511a4a244c5d0820516ba1d6c3748a22836f0fa400283eb04f239443318b9d166e2bc40db8b2284f3528c1f4800504d20fac2448e1b26321d1c1dd82790fda0b545768b3305ca2e62133c2671666099c1c18b0c89130fa4002976304d111fe3f2826888df1524a0f854e81b70b3c06d87e70aea1222042c33f010a0fb2236c7ed032d11a633c869310fe188a231c7a30f4205bc984872888a31c04ae682790d6508861108c190fda1142110c4630c1a0882231c4630c0e3082231c7e308a3118c60c8c1d08a21f9461044638c1a17d4110c2210105114622886091825114622885fb183111462288603182e4a147288c110c461ccc3038c1488a31fac60f438f94ae4c0c1c7444da22e066485742fdacba0012130c77d05fa098214cc07305310bf62918fa9026620ea009c01305f902c600980b08127004c049428980260a22220c013089910fe009843e8867004c236433f80260cfa216c0131d81108e0098b56883b004c41f43f180263b9a1f6c01310710f4e00988e081ab004c06a43cd802639fa1d9c0131d390eae0098e7a8613004c18443a18026360a1c5c0130b250b6e00989f085af004cae74009802600220a3c013028d0b3e00989e8857f004c4f342958026278a13ac013059d082600989de83ef004c2c241f580261c520e5c013130d05fe009956a82af004c4eb40e780262752067c01313a5032e009852c8147004c4e44089802624aa039c013138901c600989c08067))) (q (ReplayFast.packedGroup 6 0x3740688607174503862f1809081bb178c05840d18bc6033204ac0950591032e04a82c90196528c5904095817a0252066c7e50591032e23280bd8c0e2c54586877700ba182458980bd010616543bc877f0c060b5458e8b170b022aec2e085c529262c8205ec05d0c0e2c543048b13161a02f458e8237124a245c46a893f16224a143018b21162e171473040bd8c122c4c384805d161a4c642098603161e2c5c14080bd16221c4c16a87e9250a2c8205ec7b30c0e2c5495188fd0ffa4c5c405930f16360ef492b882e81631fac16440958fca2c8a048c7ed0591023e04080b0811b1edc21a408b8fbe15ea043c7b7085d01a60d2832e80cf069c1f24065872e0f42031c53907dd01862198d3280bf12e4a42405d8bf6065a02dc74d080d0166142834080970e145e64049820238b2023c7b105dd00fe1c0834c807b0edc161403b91ca1a6477e40378b3616740374009936a1d1c00487a2806b0464a76401d87c200d200dd3790791005e1f18134802b07740f08015238200149bf803705763c5c0e681f10086006c302858f003a44f47ce910d071e46a48f2803f24360d441a58257002e47da00ec015191200dc021858f0efa47040f082bb0566025407d959f003a3ea41c4834307a600f410c82f1065a0b3c255401d802a470401b82bb06160d4401d401b803a073401f8015238200dc00281cd0576006c1a884291ebd006e0e68015238200dc15d81e1003500fe0f081eb22fd00f6a3982f501961b2c0fd403b9e9a10847b4403980f63e7201bc037002a47040f093f5039a45fc8bb803b00720bb420d4039a382567c37e800527ea00ec01e81cd17e203740978298806f001400a91c103c24fd4acf86fd012a07940d68bf1006e07c401d80e100721c6410f84b9007a04bc019403da6ea0ba4a394039802a47040f093f5006e00ec0f28bf12b3e00e430580d50a7248d201cd1c12b3e03ec0988523007202f201dcad100f500e6043858d052900de89e8193240500660f88078802b005400c8005039a44740da8351087a44ba00cc1e10031005e086814d0aa204ec41a88f1002e08641b28047242900d68e383e1221a0d9c8fb4017866204342818787002e010a00cc00500320054825819122fe0714886819d24060d2c1a891f7006e0d9c8e380151f3a059401a929f05d2183492f94bb003900de00c8015209606448bf81c5221a0674901835123ee0d548d482590662043428187930f22486c90e8009006b10ec8f24019800a07340da801506a210941224015839a2022005c0371cd2002c00a8f888017002c7c180350a7e3dca00ac0151d26042400c8ee11efa03dc30b9426806f002c7c180350775006601a8f7300163e0c2528f7d002a3a4c02580590c6e18d40b680191d72043401c8e0f006e023c3f88821007a390c07e806f00765074734403d802a3a4c086805c807718d431b80151d26006475c810d0072383c01b804b011e1fcc42f8f7d01e600d47b9800b1f06129402c807f049a200c01e849b1f1d00e60058f83006a3dcc033800b1f0618ac7c480151d26006475c810d00b200e40cd8127007e208200cc00b1f060064707803b0b1650f200cc00b1f0600d47b9853f1f12005474985431cd204247be80590362006201dc00b1f0600d47b985370a8639a401c84a51efa0054749804b00b237cc16b81bf1c6a111c1268e4308c203b401d8f77091a19ac031403b894a0bac144811d088900660df8e428017002c7708f7d006a3dcc02d8e690a8a002c77080151d260064086805e80333df47c4860f0932005474980191c8601243fc40199efa3e24307800b1dc2016c7348499002a3a4c00c805d0ff2002c77080371c1e040401d8f0302ca00d47b980151d2615547bb849f27b209b4394405d81da00d47b980151d26012c02c86370c6a1fcc02e882d09ee13e409d8f770aa2467200ccf890c1e016c73484990afe00d47b980151d2637cc045808d0122383c75c81111c6a111c1f884cb08ce118427387f900320a142a8829d1eed016e01a8f73002a3a4c02580390212016c2a8855500923ddc721919d01da13dc02e809100bf070c75c405d8c6e18d4954405b802a3a4c0848039093200d47b9804b0c6e18d4496882d106a1fcc478808b00b6183c7c495bb1c1e02340478e4303ae3ae202dc0590b05002e7be849901ee18740058e690afe016c2a880151d260424a13929b1f1210fc054405b802a3a4c496883500b223c42c14049806a3dcc00a8e930aa21554aa78f7680173df4024861d01ee126401a8f73002a3a4c2a28f89001615442aa8f770bf24672005c0151d26016439d87350d621ae412387f90b060e7c75c800b11d24cd450681d7027e390c1be80cd060608b4200888e8093187401a8f730a8a3e2431982c9009a065400281ab0bfe3ae40978e0f2b9603442e78a52806b3df431a8631157e016c01a403d802a3a4c31b863302d2051c1358f51258e3c6201ac0491dc2017401a8e69007a22940308f83002a3a4c025805900d2017c79c825d04a2097c12b8f511e323e3c781879f137e0d4c407405f802a3a4c0258059114a00f4034824d00c23e0c01a8e6902d222bc7be805f1c8628dc2548f8f01e2096c78c8f0305d246aa02fc0611f0600d4734816900923b8445a8811116222f401e80631eee017c0818e0f011a56a42a081ab1f11) (q (ReplayFast.packedGroup 6 0x497472883bd1702104c59f82df165501ae6ac803515d201ac5c18415010609ec1808e5111de2e0433c812d165501aea518090804300840a7806b004202bc0b9803515e2020c180827b1ca22e7420b93e90196037c59b40af806a008457894a30592103c5a58b371c3e22843fe92a302d1008620a8413006a1bb4010870d01061824a4985c101f6394448080af017a2c945268b3a81f7170428d94a3059200d43f68094817b020ca4695fd1f422b8459380610e121b8c02340af9ca20db407d4095968e2ccc5768b6904fa4c3c98d926880d70e8c28d80350b5223f498b806b012a2bc49c48b4a812b146c2d488fd262e23e43048415010621ec3d880350dda0084aee8ae3164a2cec33984b50e12188c9868a01015e2d0a035c41329460b2428d85a9081e020c47c887b006a2bc459b8673173a39441634035a9460bf416487e505fa356405e94a3006a182c03580bd1ab22e1c01a8b7b29460b2404a93d7279e2d2c72882a7063a2e745ae87730c6620f4399876116da2e5c387844e80d70bf4a51806a817b59740028609012a198c1fc96d10106394438694a32cba032c01a93d700a60b240bc85c11ab202f427e85e90cf203ecab38b3908d22cea07dc89f11424c4c3fe95b90b2102f659f8b2b17020ddc0c540959ab20bf404a80fb017a2e0a07dd4a305fa01aca5182fd05924a1401a811327ae2ddc5ac8b47254623f498b95670106025420a92850f6a4c6413140bd8226597405e4095a9460532035d65d012900d6a51965d000a0b2430382c70c0a00d49eb965d02d628247d497751ca2120201ac03502d61d1c3a99512806b181c9eb965d000a028407d816b0e8e050c0a084cf03be159c0e481dd006a563c0b782f3010608cc5098339087201aa0b7d3091f5105b63f28b4a82d7181c0b5414d85fa05320b5d65d0f6a026c002814e82d34a145ae4167868626d20b1d73f0e5105863a3879d06b1057e0b1833c82b30a944034157821257d40504155866225ac14b820682a31ba40f3414fa946053616382c88227528c3f681130591052e3f68b828293183402e413f84ee571209dc44b205504e61a1809a824f0d3c9c98202823b0c944af4119ab6e4fcc0148889054504360b7879f156103b61a181fa81cf03442f54061965e131466d806101ce181c66340e781da339c3f580e681db03b4b2e85db0dda52f465380e7165e07ac6ac928519a632d40bb813681db001459740e78aa20c1459740618fca33a2012c02508aa0462012c0e7044647ec01281d900c1039e01280610d32039c0ec91fa81cf0c943dd815700ea0f641ab4061864a1eec1dc80e70d9e088c1ec890100ea0d5a012c127004a150401283250f76082c0308127004a05a4192810d297e0bec5588eff2c5a1c342088201062d0186093802500c20c9408684dd064a1eec10581110db20a4c1488a05044600cc0408527021e07ec33385f9090901860128127064a0434a5f87bb076a0ee45028103036a05f43ea8044804b03b4012818100f209a2012c0ed297e047401185eb00c20c943dd83b50b62009208ec0ed0239049e09d870d064a104409c810d06b204fc093414784f604b209fca050762198caba4139864a0d741ac810d2b0a0ee4ad5813882770c941ae94bf02760ee4367828d00ea08bc480850f008904ee192835d06b2043409a937f23f6523cad586cf027301d44808392826b0ec408c4127882647ea08ed4bf2c59046619284dc822b182c1278662821f04bc2a1838a821b09cc486410b86b20d7413783d32b89028623e840301410426041810908022cda084c4050105041e167872881ff023c3d440fb800a032a069c1c10226034a07cc7a70ef62952045c08b09b6373207bc1fb0a721e9a07ac43300f100760368adf0c2e0072079c37f079d02ce3ef8b6c81271834168408f811e05d421f80930d3211ba047c43f011e024e076809302ce02cc0f983ec81671e6c394409382ce17d41398105059e0fb49df82231bea057421994a30bea02cc3a3859901123b2426e85f92442014c2ab886d2e1e0c3404187df03fd02262e0949301260734044408f82be1522044c0f301ea09cc2cb85990b82524c09581750bea0414044816b059e0fb404793bf0e8e3b246fa8eff04460574984922108be04bc1a996bb0166073c0e184dd00a603dc16c8711133a020c03d81ff0f8246f43ef92052e3a47f207bc5c12926029c0198203133a0b4cb68886d01ee03ec07c81ed022a418207cc555241203e484140fba10a483407cc4d5022903de7f7903f0aaa410207ac0f50e521a84351841c81eb165c2e0862c81e74a942e086a10d46524c20e809281e3041c6a08d6b197230a42068d6281df1f7c5ae40ed887e18b2049c597012503a69428aef0fd60b240ba87e915d9037606e919909761494068860301d24a1407685ff0236061c1fa80d481db466406885250976046c26085ff07aa20dc1bc872905f61e7c24e40e981ba5c6423380d126c246642ec883706f201fc13c40e381360d2c41d40e1825608d206ec0d101ba0b24a49868a81bb1bbc9588175042e2e12068c5e90bba034406e8b8481a3037407185e901c22e7c2f480d112d62e8a071c5e3059217a406e80e30fda2e7a071c0d10bd203745d1877901c6014c57787b10b8218245b584b52b7223e4a458b950b2a4c3404140e38bd2) (ReplayFast.packedGroup 6 0x1bc418680d31de60112069c6f1061a034c77b81e681a70c345ce87750c660a1c0a787ad12222464441889103d20b045c388db081e0ef41f392ef019608ac3af831b06ee04e449883710a36034a0f4c91911222444441830d173a1dd43dd814f04c60fe40f4822b24ca39c4a3783e7019507a6355878b077a0f9c10289f50195079e5ce877516da1c041868287081e4bbc11586610cf24f7a0adc329060d036606c8b8682730c6caf4411b82b64dfa06cc0d90fd636fc2fa8304809704e40408165009618a42d1404b83ce0594095823903d205140f6853902721504080854309da165c095828f0f3e079c1c281050096018c19381ad01fa041473a869302362f040d4832083db04e4082872883cf04e40828a92827318a4a8a40e581ca35743ef813881cb1fac3f280e483cb1edc3bc838481bb0b242e280dc83bb181c01740b9a98602ba016c029005a02e2073c5b9057d000e00180e681e7000c079401f8006007a0edc0030691075600181fe8313000c0c441cb80064ca2022c0030089071e001832a838b000c0ed41c180060e720dfc00326bd06f6001953080cb000c03241bb80063c8a0dcc0031d6106de0018d7a8363000c6fb41ad800621b20d4c0031045069e00188d6834b000c44941a3800657ea0cfc003203d06760018de88337000c1fa419580062e7a0c9c00317f106460018d92831f000c6d8418b800634d20bec003170905ee0018aee82f3000c59a417780062de20b7c003169105b60018b9a82d7000c5b5416980062d6a0aac0031b91054e0018ce082a3000c6ef414f80062e8a0a6c00319e9052e0018d26828f000c6f54143800633c20a0c00318a104e60018d5a825b000c622411380063152084c0031b6903ee0018d3881e3000c6f740e98006365a072c0031ad5037e0018bfc81b3000c6e640d180060fda05ec00317d102d60018b94815f000c2f54099800602fc15d80991bed023622a80992e05011e28d8709008e1cbc39d80b48117022c756819f1c05022e0ca81ab1bfd01f6001808a80df000c0378bb70fbe2ed2037c06f0bf62ec2037c0030fd62ed2017c0032c59008619280212c7a0c94145877b0f76026cac29199009a180400187eb0fca03c45d18bfd18aa33d41ba8dee8043000c3dd8325013656142f595f5009a0084389802e806b1bbc38780d0805f000c3f587e518aa2ff467a95311bde365c18095db028d0086001901f29161fac3f280070e2631545fe8de919ea54c425a8def04f60c043718922800f000c3f58eb68007001c3c386ed0006528c0104007a946001c37680030043010c3e44007800e00bc0108035059e13f201ac035102e56aa010c7b5000600d4003802f0e1a006c1bd80210ef2021492e94930a8235643768663067623bc33d879f037100be010800700b63564a51802f01be182a02dc77d0b1e0212017c021000e3564a51860b006a01bc05795aa800f008492e83e91ca2524c01a8d5929461ed4040807d000e17a4046804d00b6013c07283cd253e105c50885350c1607ec05e802f2b11013e03e808107f2013a02dc02124ba02343da800700fa02041f487470ea6016c1ef80e50dda3564a5187b50e3a4a7c19b80d881cb008492e94a30dda02340038d5912d102363da81391f51013e03d8711079a5a02003c07d0cc6078401086070f6a1de419e8e510c120b74027807f102e092492e8d5900061bb4386833b2946065c1bd9493066213f42f4808d03d6001c3d2835108ad001e07280030a8214fc3cf847106323fa4289815304a6001c44a918125f1037e92e803500de49bc05640d9879a302c29840d1a4de210c11f40bd8e1e4974a4986ed006a528c3da80ad00de3bdc1b08721142214d406c96bb0f3207dc0fd406f8dda23cc387949307a601bc16787a90e463b1c2a08ab2815f49743768035015e23cc38783cd01b63efa056c389015902be1c49285015b167409881670f52089c5214021800a000e0568003006a00845734091898e398a001c0910006032c0898021015a05545bb40ad8c0e02460db802116f602b45a580030196044c0488ba0815b000c01a8397040d000e05681b70f6a00845bd94a30592000c04d82c6815b00840dd94bf00a502463be852324ba0da40d4402180420fe4a5182c90aa21fb421584250dda02b4163931917320244599967308020e3404182c527ca18248e481c316d211d48b140ad80420fe4331810929460b243f2802107f235643318b870a3639445ce87730c661c444808b971ab22e1c3d8803515e20fe40508b372ce6032c04ac7612d2502465a383fb16650086a5182c91ab202441cc8d5901220084a5182c90cc6052a048d4a305921fb405680910a36528c16482c7006a2bb41e08397292617043048094815b024401094a3059200d4a4986630fca2bc459b8e1f11421ff495180d116b90246a518091059202b404894a305920084331816c81230244a4980cb022649740d485c10a36528c16481730b5223e43f283ad0dda00842a881c3015e1c4416284ad017a198c98c8b990c121bd45b440bd8dda528c1648d591742182c4798f450b3a2842057c87b006a3564a518083015e2bc45d0860b04f639443178b9d02a22d72057c0350cc64c645768b990ce62cca048c0212ce501ae0748ae4804306dc6ac8021170e528c164806b02960bfc6ac84150106)))) (q (q (ReplayFast.packedGroup 6 0x53a035c06b0bf20332035c00302fa1f3c035816b019a17d40bb876f0a3658e41fc841f001d01ae14380a10f76170404481a5056e09843054047819a053a001c7df01620524022814902ea17c45c385f516f6022400580032e0201bc3738b37008e020c20787112aa216642cb80ad173a03fc06480db0165011e0a485f516f61ddc2f88b870112002c001970100de1b9c035827b008e10da001c00301a617d4058400380d6002c06880ab0292180c4b580dd00060e3413391ee8157032c3af806b15e202c4022810d0156251c0918885172e0104af98b368247251c442820d2ac5034e00580a112d6032c3af87ad166e002c050896b01a6020c5bd86f10196048c7868b9c82470c8c1128b6d0a3618045c341138d261ca206dc0db0d420f32059c0b302d5043604480448213042403982151555042627782e503f90286b80800500a60524022407d814201f207dc3e70049033e910848501020a7a05ec0cf017903ce29c856c81d31e641c2409381e625ac07487eb0fbe311c2fa8093010503ce079812481e303c400240f381d217ecba187df01d303a407981090cc603ea084c0e9082603ee0898123010503ce1998083038203c601180c081d3181c08985f50fca04b2060c4c501810266b78809880ab17ec02a40df8a52056a06cc79f027d017e293805e804f0fe401340ab83a2053a051c79b02650256318809480cb04e42a6405d800a002a028c1d90cc50066b3a93930f45003e028800f0fbe100c2628178801f014400c800f0bf613142fa8175029e2dec5ae85f101b24aac3af81570195014600c800f0cc6014402e8065021a1f7ca7d8d2880bb57d414680050592068c3f280d280a3006433180de80330064028802e803317ec2628044801f003c0b9801900a201740c885f5011205d405580d9029e2dec5ae851b096616b43fe8597129603fc4d580a281571f7c201817880bb014400c804480a317ec01a866300a21fb43f5818b07f6050a028c0ab00ba1fa41fd814a8033014401a866303860062028c051098a037e06f87e52c89037e0de87eb188e1004671405181e6060c0078173098a0014017814101520014017937f033e10ac3f280070b8e1fac06f814d021203ec453877b026e23dc07880e511c6014418784b701d1050638895511f52110402d834f14060904188968081f700149bf87e50fd6037c01787111202067437182ab0b8e0a3408488a7026e23e4072830f0e961c4c25680e908a203c2079c00f01e65b440a080658fca1fac03280fa82831314017812b033603cc38883050efa090c19b8159021a1bbc3ef85cd015e08c2079c0f30fd60c142fa840a801f061c00786032da201ea007c42b038610a40c3819b22aa20dc005800f0b6a0f5209ac4d721b6066489e4125805e00d601a970882471f94182410982121f941828176821b052c0a8840902a503be31480ee81e706fc110840501f503be0b1879f021a073c32d802e8143172c079406f80de1f7c2fd84c515e101be3ef87e90fd601ac5f580ab014218243018779177a181c5e5859500de045472a85db174e048c5dc40cf8fbe2faa050c6030fd617ec5ed406b87ba01ac02285fb028101ae06780a107ae0f6c1ee83c5077a032c092806b01de04d41dc40ef87ba02841ed80cf07ae032c0358413050e03ba035c3bd2aa2020c8fd94db27424dfc149817315d201ac037844108022b9c4dc866315e105061ee80b0819f02841eb83dd078a0ef40658125019e561409a9382819f0f741eb80a101960f6c06780ef8fbe2bc2067c3bd006a033c15540a187ba002a048c053039e01e2029c18f0591002e0c980450016024400582c90142051a005c1750142014c005814e80a702840b481410f9e17d4029815502d603bc3bd81d502da020c319816e82ab02840b485f502aa17b40be415580a605041ff80a10966146c07780890ef6169c396816c814305543f582c901420504077800b0ef61f7c59b8b9d2da20dcc0414155808a1fac0aa82c8832717ec04840a1814202443f581558be60e0a050c141078a1fac02287df059205d40448af1042209f40508b37063e165c98880ff0eba028e34c8b9681230b240c7800b8ef2050407782c90146020c0c981ad03361fac0aa800b02f62ef405a86e30c1205e40b58603063e02440be41938146020c07782c902821bc40c987eb0c1205e40b5860700a64b04786816c832703bc0c8c2c902ab1fac0a3c7e5029d028e05180ef0161028e07782c90fca16540a7408f811e1e7c1c3859f01461ca2077c5f90b8617d40298175011205040a38b5502d22d3436f875d078a1f0c4a192eb2b722d442f780ee828f170c2fa80530282051c0b584af016a18c43708155010605bc2fd814e82df1c141ff93e712ae59dcb68817a82ab1ecc140870907fa17ec48f821d029d051e3ef85fb0b862e5c2fd87df02820f142fa80530eba4aac2f88b86828305041648a910fbe05ba0a0c7eb02dd01ae574817b0b9201aa09cc329064e07d422482da806b17ec01a40dd81ba06a201ac781006a013202ec7e902a500d63ea81390ef201743bf87810fd61fb40a181470326180c0aa81e70282239c339819110ee00d496a81da83cf1de43a3841100aa063a09cc7790e8e04e420993830086063e3f587ed032904e63c0804c80bb01743bc87810fd61fb40c740d3966e) (q (ReplayFast.packedGroup 6 0x6403d84171912078c095872914221e640af400f9d3e002e003800b001e005400284c5033625ac00b80211011005e0058009002d00560058009002a005e0e781b0802b005c007800b002a25ac0cd4017800a002c003810303960c947448486802b003c0118fa9002a00a400b8015000e3d7c26283010179008e00a84c50152008c014c18101b21ca2011c4c501520014005801703360c9400481b105a6005400391c106b646ac00384cd0c2a18840ef836e802f0014005819b2bea024a00ac00b001e1314002819b12d60082007c00b033603c4262802e8017002400293ad098a01bc003800b0a1e2fc48e08009000a4eb4262800f070e0e2409580150e52041c06c8693047a2ab40cb96a5009e105c0344015813e215cbb3400f800e00141af8efd0d3209c2005c4c5000a001c09e800f00160404a1e944900ed002e007837b001200149d6800b0e22003c262813d000a0024003803b01de5cfca2488c101fa2ab417b400f898a04f40048005275a06b4003802f2c32257c3db86030e1a0d7c4728329064e0464375801703fa01cc0574009800e0024007808d0a1d003e0468009000e0ef400a819b074a003c51c401580121b6436786d704020af400a82b3055a3a7c00cc007082e01ec51c40158012001c28782af056220ca005c007082e06b406b4009802a001c36c86cf0dae1b1c00c820100ba002c01184552e7e00241ac4023855a115200cc6d90d9e1b5c3638005001600640cd828d06c2115200cc6d90d9e1b5c363800b00325cfc22a4019827a00ea005c727011e18a400540158db21b3c36b800700320054011802b01420af402e807b0292180cb0c803d006a257c1af81af057200a420c8016806b0524021402b80461b3c3638511000e00ac068819b07520a3424384548057008c015810508a900ae0118007000a257c3a984c501823d54b0c813d06be12fc1144023811a001c07a88088033006401180f100dd00a619486cf0dae1b1c08480ae804700bc00cc0070292006401183af000a4e3408e97772aea2fc4085843e8047052436786c7082e0b8c3934019874a105c141819a802b001c00a801900d25864002938d00dd006600a80188037001c055801980aa00ba00ac007086602ac1c781490db21b3c36b86c70be207cc01f8ea509e201f2003c0070866001c0028019002a0d442ee800c802b00642ff815d000e16cc30086030f72005407a8005003600341aa834b025e15042a280210162066c02986f1057a078c64480592aba0ecc1e5871d0f51006e8cc8019800e005407a8005015e1504377813100361ab42a087a91f520b3c305801902063bda00dc007015e03d429e8347025607ec04d80a30ef25a6c3054019838e182a00ac015066a059494f80070a8a397a00ac33502ca4a7c0028007015e030400687b90c0618042ff827f06aa0d2c09785450162008400880470336121437880590765001e0038023098a0cd2003c4c50046006400d815d00f2001c0f180150c16038400d8019000e0574011807903c60054305870f000a003470294ad06a20d2c387819b018a031c3dd812f016200ac01480810906108a00ac00500463b14b8096ea800f008cacf80150032006c8cc804d0b8e001a00dc0790256098200cc6070e1a1edc0118005006a01e4331841500320a8c37886ef0336003200cc7790e1a1edc00c808701890066377871312820064ba98239003651cc16d40238082001402581b506a213140458023016601aa045c4c5000a012c0da83510082587c045860b246a03cc021408b9f520772025c4c500821bbca2180c2808313140028041036a0d44045804b008602cc023834b0162497c05640b383ca1ab2058c6930ef603da056c0b100820014098808b036a02b4025804301c604bc0a281e3008e105c1d2835106aa0d2c059860b009a0e8421887a90d1a150c05ac6210f7a0392059c603085a0a2c20b877b24c6280a056c0ad0be2180c2ff804d0ba20392025c041000a06d41a88254808313140204047808e0012020c165253e02cc05880050182073c0e4800d0cc60d5402080bb0c16012c05c80b5263e5aea05dc77d0b1e083a05cc00506a2073c3318165253e182c025870f016a004428484832b121a4c3d340b58d8a3bda059c165000a17c42ff929f009603040068355008210b4ad2936500621b1436687248163073400a8005036a0d541a88245015a17c430085ff009a057421695a5038a03040f084730db2039c1b1819b2cc61dec9e340ad898a06a2055c4d7026a06840d9909e8117022c7124095839a0aa2048c13d002205fc0b2808280e302bc05c80bb00e100b6018802c81132fc41218ab6810725bc0db4075825601be017806b80ba1c3403c80430122003470d86ef0e8e030c4af4053800a0f9c15e8416808f57d40c4404587860f34b7a400b936a1ea41ad869900ea10c2001c00b0006014c0a780cd0bea000c023832500a6053c035817b02ee1dbc03784030112020c3fd822b046e05b444080448113000c2f8817d02ee146c029814f0ede3a240b988f50bf205aa037c00302f1011e00180cb008e17c40be806f02ee05e428d800300a6053c3b787af00d605ec3f18095032a02d4044873f108205aa037c5f5008f000c02380538292002c4b5805280d7002c001806b0c06053c06685f100d7000c050806b12d6) (ReplayFast.packedGroup 5 0x3aa009c015098a001c0e981d703b2070c02e80090022003c3dc81850b7629742de80190f3a0364076801300ce0034798804500f5006626285ff0152001c0e181d903a6075c52e8180802b002402880068023002400a8019136a0174008819b06b1006600c81d7000d006600a800b003202a4010801b004e2842010c1d9000d006e004805d00361a8c13295ef06b5006e004805d14aa1a4c07c4019a486002200ac0070386002400c858f0152001c007811703361bc40dd805d002a025cb7881b7285e0acc3a687470ea60ca40fa8275057e3cc415e83b700f6105c644870b14ba1214125805f072200740e240158012163c00d80070b6a005200dc0190336001c0ec81d7151a498403d4019800e006400d81c3156d006e02e83590ea6001c04b80650019006602e8359001a005e004858f0e9a01740b080070bba090c00ac1b90c1500461ad82b506b1003e004859d0016002402e8389000e074c0b8400b8386001a004c4c500dd001e262800b0de2001c0078011001212e42308527272a3d542a5400980420044007800b012a003c002800b002e04f43788009002a006400884df03fa1c2c12494730a76001c0e4801a80430044005800f000a046c0048007005207d4010802d042a02440dd973f0cb900a6008800f012a002a010c011001e00140199295298e3d5473a8048803707d409040198022466400c8011000a002c0048021003619741a780288037008400c80110016003c002811b002e001c2358083082e01ec00d943d02cd00a6004801500220adc00780050016046c037837b00473ea430540218032002c007800502361bc40048007059a0404a1e806f2892117200cc00b001e001408d80072e7e531c00c8359136a01ba00cc00f298e5cfc00580050236001c15a835b02ce01ba008c00d0016003c0028011000e0064b9f8105298e0ad41ad8747067e030200cc0070016003c002811b002e00840578603082e006403d800905ce1b5400880150de20b2c10a8e7503fa17fc38580a9039a072424280a701be0e2c29f812880430064005800f000a046c01081a700460dec03540238016003c002811b002e001c20b807b1d49008600c800b001e001408d8017000e180c2ff841700f602a404e94c71cea569200cc00b001e001408d8007020250f4a2480c1001a26d40414017801e0024388800b061a07340e782f8802b1eec03a400f80f2005c007800500160c4c18a9585002a1de401b8084802b002c00396c7003201ec04c8068801f01e400b800b0de2001c77b800f08860014ac29473003201ec20b8069071e005414d858f00e1005eb68800a802b02a4007800b2b0a))) (q (q (ReplayFast.packedGroup 4 0x4400380011c7e005426285ff0b6a002400680d50a865c62006c00700220004abe8097017e076424e4009898a00540088007000238fc2ff80a90c0216f42da87b9012e002402e941b2966003403f82bd069655f403d80b10436033c1249473021d000600380110222003c00a84c50012017400087b9030a004c0e181d903ae074c2ff85b50b7a02a400b819b03120d2c1aa957d0de201ec05880b700b20e2c16d82090496117c1d5813b072206ac03681c4802f001c00085bd0b6a005426285ff0386004406a800d0a86554a009c6010003001c0088111031a029400a84c5002613c40d3801703b200340cd81890072000200bc017098a00540118008802f001c0088111031a029400984f12afa0032009c00705c20044262805d015e1bbc02b4011801200542628011000e070c0ec8013002e0034377801900361c44387807b0c1627bc3be82428037002400383370f361c8200cc12b0011005e004812b002a131400381d903ae066c930807b002e070c00480190efa28440544019802a131400381d903ae066c930807b0de2017400883430026070c1218a8d003e08ec1ca40178026005426280110012001c3ce812b023e063400b819b0b1e00043054017800e004c0048015098a0044095879d023e063405282430386003404486ef002e) (ReplayFast.packedGroup 2 0x1272004c00b0002131400381870f7600941d68115056e02bc18281810016000400484c5000e061c3dd8025075a045415b81a7296602bc38781d303ae0c141d389011926003403183552afa03a4098877b1662166c5a283cd006224d400e806103d61912006c00b098a02d45f7400992d603c2000c0070386)) (q (ReplayFast.packedGroup 1 0x24220805b1f52163c03f88c1024e1c44188967e80130004003800b004a0e9c1d684c5030e1eec0eb8115056e02bc0d3800909c6044c04984912726) (ReplayFast.packedGroup 0 0xc002800b000203ec00084c5024a00040038183064a002c01283ad074e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42412 : (runProg 6 (evenMask 217) (s42412,get4 s42412 0) p42412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h91 h96 h104 h106 h111 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42412 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z6773 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4340 u91 91),Z7736,(R u65 Z851 65)⟩,⟨(R u32 Z1558 32),Z5206,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z5970,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3563,Z6992,(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z4645,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,Z5390,Z1814,Z1814⟩,⟨Z2674,Z6156,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z371 68),Z3758,(R Z7242 u104 104),(R u68 Z371 68)⟩,⟨(R u32 Z1184 32),(R Z4777 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2014 111),Z5533,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2818 53),Z6358,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4016 u78 78),Z7461,(R u79 Z638 79)⟩,⟨(R u32 Z1405 32),(R Z4878 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2248,Z5732,Z2248,Z2248⟩,⟨(R u121 Z3037 121),(R Z6548 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3412,Z6807,(R u65 Z25 65)⟩,⟨Z911,Z4400,Z911,Z911⟩,⟨(R u32 Z1611 32),Z5234,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2474 64),Z6010,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3595,(R Z7062 u104 104),(R u65 Z214 65)⟩,⟨Z1097,Z4669,Z1097,Z1097⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2709 120),(R Z6210 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z436,Z3801,Z7332,Z436⟩,⟨(R u57 Z1250 57),(R Z4797 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2102 57),Z5566,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6416,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z662,(R Z4045 u78 78),Z7512,Z662⟩,⟨Z1473,(R Z4902 u78 78),Z1473,Z1473⟩,⟨Z2287,Z5797,Z2287,Z2287⟩,⟨(R (R Z3099 u122 122) u128 128),Z6604,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3455,Z6843,(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,Z4510,Z956,Z956⟩,⟨(R u32 Z1627 32),Z5293,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2560,Z6060,Z2560,Z2560⟩⟩,⟨⟨(R Z276 u78 78),Z3645,Z7107,(R Z276 u78 78)⟩,⟨Z1119,Z4702,Z1119,Z1119⟩,⟨(R u117 Z1911 117),(R Z5462 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2738 117),Z6260,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3868,(R Z7383 u104 104),(R u79 Z526 79)⟩,⟨Z1311,(R Z4819 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2175 106),Z5661,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2935 121),Z6460,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4186,Z7597,(R u79 Z734 79)⟩,⟨(R u32 Z1502 32),Z5114,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2348,Z5826,Z2348,Z2348⟩,⟨(R u64 Z3174 64),(R Z6658 u104 104),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3501,Z6907,(R u4 Z154 4)⟩,⟨(R u4 Z990 4),Z4613,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z1743 106),Z5333,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z6112,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z327 79),Z3696,(R Z7159 u104 104),(R u79 Z327 79)⟩,⟨Z1156,(R (R Z4753 u78 78) u91 91),Z1156,Z1156⟩,⟨Z1957,(R Z5492 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6309,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3892,Z7436,(R u68 Z580 68)⟩,⟨Z1343,(R Z4851 u78 78),Z1343,Z1343⟩,⟨(R u111 Z2216 111),Z5697,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2955 57),(R Z6510 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4252,Z7650,(R u111 (R u79 Z751 79) 111)⟩,⟨Z1518,Z5171,Z1518,Z1518⟩,⟨Z2382,Z5855,Z2382,Z2382⟩,⟨(R u64 Z3270 64),Z6739,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3355,Z6781,(R u1 Z11 1)⟩,⟨Z875,(R Z4349 u91 91),(R Z7748 u104 104),Z875⟩,⟨Z1566,(R Z5215 u91 91),Z1566,Z1566⟩,⟨(R u111 (R u79 Z2447 79) 111),Z5981,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3570,Z7002,(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),Z4650,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨Z2690,Z6176,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z389 1),Z3778,Z7253,(R u1 Z389 1)⟩,⟨Z1209,(R Z4782 u78 78),Z1209,Z1209⟩,⟨(R Z2026 u104 104),Z5540,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2822 53),Z6368,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z644,(R Z4022 u78 78),(R Z7468 u104 104),Z644⟩,⟨Z1436,(R Z4883 u78 78),Z1436,Z1436⟩,⟨(R Z2268 u42 42),Z5737,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3063 64),Z6553,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,Z6819,(R u65 Z29 65)⟩,⟨Z916,Z4416,Z916,Z916⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5256,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2487 111),Z6030,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z228,Z3617,Z7070,Z228⟩,⟨Z1102,Z4673,Z1102,Z1102⟩,⟨(R u68 Z1864 68),(R Z5426 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6218,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3809,Z7343,(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),(R (R Z4804 u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5571,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z6426 u104 104),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨Z666,Z4126,Z7535,Z666⟩,⟨Z1478,Z5067,Z1478,Z1478⟩,⟨(R Z2318 u47 47),Z5805,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3104 u122 122) u128 128),Z6612,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3470,Z6851,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),Z4528,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,Z6068,Z2583,Z2583⟩⟩,⟨⟨Z281,Z3675,Z7118,Z281⟩,⟨Z1124,Z4708,Z1124,Z1124⟩,⟨Z1919,(R Z5476 u91 91),Z1919,Z1919⟩,⟨(R u117 Z2742 117),Z6274,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3877,Z7407,(R u4 Z548 4)⟩,⟨Z1319,(R Z4824 u78 78),Z1319,Z1319⟩,⟨(R (R u106 Z2185 106) u122 122),Z5677,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z2939 121),Z6474,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4198,Z7605,(R u111 (R u79 Z738 79) 111)⟩,⟨Z1506,Z5137,Z1506,Z1506⟩,⟨Z2356,Z5835,Z2356,Z2356⟩,⟨(R (R Z3206 u122 122) u128 128),Z6694,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3527,Z6934,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),Z4618,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1750,Z5339,Z1750,Z1750⟩,⟨Z2648,Z6129,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z339 4),Z3725,Z7179,(R u4 Z339 4)⟩,⟨Z1161,(R Z4760 u78 78),Z1161,Z1161⟩,⟨Z1970,(R Z5498 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z6316,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3982 u78 78),Z7440,(R u68 Z587 68)⟩,⟨Z1355,(R Z4856 u78 78),Z1355,Z1355⟩,⟨Z2223,Z5706,Z2223,Z2223⟩,⟨(R u57 Z3002 57),Z6520,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u32 Z772 32),Z4282,Z7688,(R u32 Z772 32)⟩,⟨Z1533,Z5176,Z1533,Z1533⟩,⟨(R u106 Z2391 106),Z5862,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6749,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z6785,(R u1 Z15 1)⟩,⟨Z887,(R Z4361 u91 91),Z7759,Z887⟩,⟨Z1594,Z5223,Z1594,Z1594⟩,⟨(R u64 Z2466 64),Z5990,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3579,Z7048,(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4654,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5402,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,Z6190,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z418 65),Z3786,Z7295,(R u65 Z418 65)⟩,⟨(R u120 Z1218 120),(R Z4787 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2053 u56 56),Z5556,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6386,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z654,(R Z4029 u78 78),Z7479,Z654⟩,⟨(R Z1444 u91 91),(R Z4888 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2274,Z5746,Z2274,Z2274⟩,⟨(R u64 Z3070 64),Z6562,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,Z6825,(R u65 Z33 65)⟩,⟨Z926,Z4486,Z926,Z926⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5267,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6038,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z249,Z3632,(R Z7076 u104 104),Z249⟩,⟨Z1108,Z4686,Z1108,Z1108⟩,⟨(R u53 Z1877 53),(R Z5445 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2726 53),Z6242,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3835,Z7353,(R u106 Z482 106)⟩,⟨Z1288,(R (R Z4808 u78 78) u91 91),Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z5579,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z6442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z670,Z4154,Z7579,Z670⟩,⟨Z1487,(R Z5095 u91 91),Z1487,Z1487⟩,⟨(R u111 Z2322 111),Z5814,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6632 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3488,(R Z6870 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z4548,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,Z5310,Z1706,Z1706⟩,⟨(R Z2607 u122 122),(R Z6078 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z304,Z3683,(R Z7131 u104 104),Z304⟩,⟨Z1128,Z4725,Z1128,Z1128⟩,⟨Z1935,(R Z5481 u91 91),Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6286,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3881,Z7419,(R u4 Z557 4)⟩,⟨Z1326,(R Z4841 u78 78),Z1326,Z1326⟩,⟨Z2189,Z5685,Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z6493,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4228,Z7639,(R u79 Z743 79)⟩,⟨Z1510,Z5147,Z1510,Z1510⟩,⟨Z2363,Z5841,Z2363,Z2363⟩,⟨(R Z3237 u47 47),Z6726,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3533,Z6942,(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),Z4625,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z5368,Z1765,Z1765⟩,⟨Z2661,Z6136,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3732,Z7193,(R u4 Z346 4)⟩,⟨Z1174,(R Z4767 u78 78),Z1174,Z1174⟩,⟨(R Z1974 u104 104),(R Z5506 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6326 u104 104),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z595,(R (R Z3990 u78 78) u91 91),Z7446,Z595⟩,⟨Z1365,(R Z4869 u78 78),Z1365,Z1365⟩,⟨(R u111 Z2228 111),Z5720,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3012 57),Z6536,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4296,Z7698,(R u79 Z791 79)⟩,⟨(R Z1548 u96 96),Z5181,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5872,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z6795,(R u65 Z21 65)⟩,⟨Z899,(R Z4368 u91 91),(R Z7783 u104 104),Z899⟩,⟨(R u32 Z1607 32),Z5228,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u64 Z2470 64),Z6002,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3589,Z7056,(R u65 Z207 65)⟩,⟨Z1087,Z4663,Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z5410,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2703 120),Z6200,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3792,(R Z7301 u104 104),(R u65 Z427 65)⟩,⟨Z1235,(R Z4792 u78 78),Z1235,Z1235⟩,⟨Z2083,Z5561,Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z6409,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z658,(R Z4040 u78 78),Z7494,Z658⟩,⟨Z1469,(R Z4895 u78 78),Z1469,Z1469⟩,⟨(R u106 Z2281 106),Z5789,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3086,(R Z6580 u104 104),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3443,(R Z6833 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,Z4505,Z938,Z938⟩,⟨(R u32 Z1623 32),Z5285,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6048,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z258,Z3639,Z7095,Z258⟩,⟨Z1115,Z4692,Z1115,Z1115⟩,⟨(R u117 Z1903 117),(R Z5452 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z6253,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3854,(R Z7364 u104 104),(R Z514 u15 15)⟩,⟨Z1302,(R Z4814 u78 78),Z1302,Z1302⟩,⟨(R u106 Z2166 106),Z5586,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2926 57),Z6453,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z677,Z4170,Z7584,Z677⟩,⟨Z1498,Z5108,Z1498,Z1498⟩,⟨(R u111 Z2332 111),Z5818,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6640,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3495,Z6896,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),Z4594,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R Z5320 u91 91),Z1735,Z1735⟩,⟨(R Z2611 u122 122),Z6088,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u79 Z316 79),Z3690,Z7140,(R u79 Z316 79)⟩,⟨Z1137,Z4731,Z1137,Z1137⟩,⟨Z1945,(R Z5487 u91 91),Z1945,Z1945⟩,⟨(R u117 Z2751 117),Z6302,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3885,(R Z7428 u104 104),(R u4 Z564 4)⟩,⟨(R Z1337 u122 122),(R Z4846 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2204,Z5690,Z2204,Z2204⟩,⟨(R u57 Z2948 57),Z6500,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4245,Z7645,(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1514 32),Z5164,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2376,Z5846,Z2376,Z2376⟩,⟨(R Z3259 u128 128),Z6735,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3539,(R Z6976 u104 104),(R u68 Z166 68)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z1788,Z5383,Z1788,Z1788⟩,⟨Z2666,(R Z6146 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3738,(R Z7221 u104 104),(R u4 Z353 4)⟩,⟨Z1179,(R Z4772 u78 78),Z1179,Z1179⟩,⟨Z1984,Z5525,Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6334,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z618,(R Z4004 u78 78),Z7453,Z618⟩,⟨Z1396,(R Z4874 u78 78),Z1396,Z1396⟩,⟨(R u111 Z2234 111),Z5725,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3026 121),Z6542,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4312,(R Z7718 u104 104),(R u65 Z840 65)⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5958,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3331,Z6767,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,Z6774,(R u1 Z6 1)⟩,⟨Z859,(R Z4342 u91 91),Z7737,Z859⟩,⟨(R u32 Z1560 32),Z5207,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z5972,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3564,Z6994,(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),Z4646,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,Z5394,Z1815,Z1815⟩,⟨Z2675,Z6162,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z372 68),Z3763,Z7244,(R u68 Z372 68)⟩,⟨(R u32 Z1187 32),(R Z4778 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2020 111),Z5535,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2819 53),Z6361,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4017 u78 78),(R Z7462 u104 104),(R u79 Z639 79)⟩,⟨(R u32 Z1407 32),(R Z4880 u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2264 u42 42),Z5733,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3039 121),Z6549,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3413,Z6809,(R u65 Z26 65)⟩,⟨Z913,Z4402,Z913,Z913⟩,⟨(R u32 Z1612 32),Z5249,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2476 u47 47),Z6014,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3596,Z7063,(R u65 Z218 65)⟩,⟨Z1098,Z4670,Z1098,Z1098⟩,⟨(R u68 Z1854 68),(R Z5423 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2710 120),(R Z6212 u104 104),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z440,Z3803,Z7333,Z440⟩,⟨(R u57 Z1251 57),(R Z4798 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5567,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6418,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z663,(R Z4046 u78 78),Z7515,Z663⟩,⟨Z1474,(R Z4903 u78 78),Z1474,Z1474⟩,⟨Z2293,Z5799,Z2293,Z2293⟩,⟨(R (R Z3100 u122 122) u128 128),(R Z6606 u104 104),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3456,Z6844,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u91 91),Z4520,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1659,Z5295,Z1659,Z1659⟩,⟨Z2576,Z6061,Z2576,Z2576⟩⟩,⟨⟨Z277,Z3651,Z7108,Z277⟩,⟨Z1121,Z4704,Z1121,Z1121⟩,⟨(R u117 Z1913 117),(R Z5463 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),Z6262,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3873,(R Z7384 u104 104),(R u79 Z532 79)⟩,⟨Z1315,(R Z4820 u78 78),Z1315,Z1315⟩,⟨(R u106 Z2177 106),Z5662,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2936 121),Z6462,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4188,Z7598,(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1503 32),Z5131,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2350,Z5827,Z2350,Z2350⟩,⟨Z3183,(R Z6666 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3503,Z6910,(R u4 Z155 4)⟩,⟨Z992,Z4614,Z992,Z992⟩,⟨Z1744,Z5335,Z1744,Z1744⟩,⟨Z2639,Z6114,Z2639,Z2639⟩⟩,⟨⟨Z330,Z3719,Z7173,Z330⟩,⟨Z1157,(R Z4754 u78 78),Z1157,Z1157⟩,⟨Z1959,(R Z5493 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2760 53),Z6310,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3966,Z7437,(R u68 Z581 68)⟩,⟨Z1346,(R Z4852 u78 78),Z1346,Z1346⟩,⟨(R u111 Z2220 111),Z5700,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z2999,(R Z6512 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z752 79),(R Z4254 u91 91),Z7653,(R u79 Z752 79)⟩,⟨Z1519,Z5172,Z1519,Z1519⟩,⟨(R u106 Z2385 106),Z5856,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u64 (R u32 Z3271 32) 64),(R Z6742 u104 104),(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,Z6782,(R u1 Z12 1)⟩,⟨Z877,(R Z4350 u91 91),Z7750,Z877⟩,⟨Z1568,(R Z5219 u91 91),Z1568,Z1568⟩,⟨(R u111 Z2448 111),Z5983,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨Z175,Z3574,Z7005,Z175⟩,⟨(R u117 Z1062 117),Z4651,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5398,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2691 u56 56),Z6178,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z3780,(R Z7259 u104 104),(R u1 Z392 1)⟩,⟨Z1211,(R Z4783 u78 78),Z1211,Z1211⟩,⟨Z2032,Z5541,Z2032,Z2032⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6370,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z645,(R Z4024 u78 78),Z7469,Z645⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4884 u78 78),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u106 Z2269 106),Z5741,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u64 Z3064 64),Z6554,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,Z6820,(R u65 Z30 65)⟩,⟨Z917,Z4418,Z917,Z917⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5257,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2493,Z6032,Z2493,Z2493⟩⟩,⟨⟨Z236,Z3619,Z7071,Z236⟩,⟨Z1103,Z4674,Z1103,Z1103⟩,⟨(R Z1865 u104 104),(R Z5428 u91 91),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2723 53),Z6234,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3823,Z7344,(R Z466 u42 42)⟩,⟨(R u121 Z1279 121),(R (R Z4805 u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z5575,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z6428 u104 104),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z667,(R Z4130 u91 91),Z7568,Z667⟩,⟨Z1479,Z5072,Z1479,Z1479⟩,⟨(R Z2319 u47 47),Z5806,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3105,Z6614,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3471,Z6852,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),Z4533,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u65 Z1692 65),Z5302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6070,Z2585,Z2585⟩⟩,⟨⟨Z291,Z3677,Z7119,Z291⟩,⟨Z1125,Z4721,Z1125,Z1125⟩,⟨Z1924,(R Z5478 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6276,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3878,Z7411,(R u4 Z551 4)⟩,⟨Z1320,(R Z4825 u78 78),Z1320,Z1320⟩,⟨(R (R u106 Z2186 106) u122 122),Z5678,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z2940 121),Z6478,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4218,Z7633,(R u79 Z739 79)⟩,⟨Z1507,Z5141,Z1507,Z1507⟩,⟨Z2357,Z5836,Z2357,Z2357⟩,⟨(R (R Z3207 u122 122) u128 128),Z6716,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3528,Z6935,(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),Z4620,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z1752 106),Z5356,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,Z6130,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3726,Z7189,(R u4 Z340 4)⟩,⟨Z1163,(R Z4761 u78 78),Z1163,Z1163⟩,⟨(R Z1971 u104 104),(R Z5500 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6318,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3984 u78 78),Z7442,(R u68 Z589 68)⟩,⟨Z1358,(R Z4857 u78 78),Z1358,Z1358⟩,⟨Z2224,Z5707,Z2224,Z2224⟩,⟨(R u57 Z3003 57),Z6526,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u32 Z774 32),Z4286,(R Z7691 u104 104),(R u32 Z774 32)⟩,⟨Z1535,Z5177,Z1535,Z1535⟩,⟨(R Z2398 u78 78),Z5866,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6751,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R Z6787 u104 104),(R u1 Z17 1)⟩,⟨Z888,(R Z4362 u91 91),Z7764,Z888⟩,⟨(R u79 Z1595 79),Z5224,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2467,Z5994,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z187 1),Z3581,Z7049,(R u1 Z187 1)⟩,⟨(R u117 Z1069 117),Z4656,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5406,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2697 120),Z6193,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3787,Z7296,(R u65 Z421 65)⟩,⟨(R u120 Z1221 120),(R Z4788 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2054 u56 56),Z5557,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2843 117),Z6394,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z655,(R Z4030 u78 78),Z7484,Z655⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z4891 u78 78),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2278,Z5750,Z2278,Z2278⟩,⟨(R u64 Z3071 64),Z6570,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,Z6829,(R u65 Z34 65)⟩,⟨Z928,Z4488,Z928,Z928⟩,⟨(R u32 Z1620 32),Z5278,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6042,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z250,Z3633,Z7077,Z250⟩,⟨Z1110,Z4688,Z1110,Z1110⟩,⟨(R u53 Z1879 53),(R Z5447 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z6246,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3837,(R Z7356 u104 104),(R Z487 u78 78)⟩,⟨Z1296,(R (R Z4810 u78 78) u91 91),Z1296,Z1296⟩,⟨(R u121 Z2128 121),Z5580,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6449,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z671,Z4162,Z7580,Z671⟩,⟨Z1495,(R Z5096 u91 91),Z1495,Z1495⟩,⟨(R u111 Z2323 111),Z5815,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6634,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3489,Z6886,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4550,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z5311,Z1712,Z1712⟩,⟨(R Z2608 u122 122),Z6082,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z306 u15 15),Z3684,Z7133,(R Z306 u15 15)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨Z1937,(R Z5482 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6294,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3882,Z7423,(R u4 Z560 4)⟩,⟨Z1328,(R Z4842 u78 78),Z1328,Z1328⟩,⟨Z2193,Z5686,Z2193,Z2193⟩,⟨(R u121 Z2944 121),Z6494,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4230,Z7641,(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 Z1511 32),Z5158,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2364,Z5842,Z2364,Z2364⟩,⟨(R u111 Z3254 111),Z6727,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3534,Z6961,(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),Z4629,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1773,Z5370,Z1773,Z1773⟩,⟨Z2662,Z6138,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z347 4),Z3733,Z7197,(R u4 Z347 4)⟩,⟨Z1176,(R Z4768 u78 78),Z1176,Z1176⟩,⟨Z1975,(R Z5507 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2784 117),(R Z6328 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,(R (R Z3992 u78 78) u91 91),(R Z7447 u104 104),Z599⟩,⟨Z1367,(R Z4870 u78 78),Z1367,Z1367⟩,⟨Z2230,Z5722,Z2230,Z2230⟩,⟨(R u57 Z3013 57),Z6537,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z793 79),Z4302,(R Z7699 u104 104),(R u79 Z793 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5182,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2433 111),Z5914,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3319,Z6760,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z6796,(R u65 Z22 65)⟩,⟨Z901,Z4394,Z7787,Z901⟩,⟨(R u32 Z1608 32),Z5230,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2471 64),Z6004,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3591,Z7057,(R u65 Z208 65)⟩,⟨Z1088,Z4664,Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z5411,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2704 120),Z6202,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3793,Z7302,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z4793 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5563,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2848 117),Z6410,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z659,(R Z4041 u78 78),Z7501,Z659⟩,⟨Z1470,(R Z4896 u78 78),Z1470,Z1470⟩,⟨(R u106 Z2282 106),Z5794,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3087,Z6584,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,Z6835,(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,Z4506,Z940,Z940⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5290,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6050,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z264,Z3641,Z7096,Z264⟩,⟨Z1116,Z4697,Z1116,Z1116⟩,⟨(R u117 Z1905 117),(R Z5453 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z6254,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3860,Z7365,(R Z515 u15 15)⟩,⟨Z1305,(R Z4815 u78 78),Z1305,Z1305⟩,⟨(R u106 Z2167 106),Z5655,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2927 57),Z6454,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z678,Z4178,Z7586,Z678⟩,⟨Z1499,Z5109,Z1499,Z1499⟩,⟨(R u111 Z2334 111),Z5820,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6646,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3496,Z6897,(R u4 Z149 4)⟩,⟨(R u4 Z986 4),Z4596,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1736 u42 42),(R Z5324 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z6102,Z2613,Z2613⟩⟩,⟨⟨Z317,Z3691,Z7141,Z317⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨Z1948,(R Z5488 u91 91),Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z6305,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3886,Z7430,(R u4 Z566 4)⟩,⟨(R Z1338 u122 122),(R Z4847 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2210 u47 47),Z5691,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2950 57),Z6502,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4246,(R Z7646 u104 104),(R u79 Z748 79)⟩,⟨(R u32 Z1515 32),Z5165,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2377,Z5850,Z2377,Z2377⟩,⟨(R u64 Z3265 64),Z6736,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3540,Z6978,(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),Z4641,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z5387,Z1789,Z1789⟩,⟨Z2668,(R Z6148 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z361 68),Z3739,Z7223,(R u68 Z361 68)⟩,⟨Z1180,(R Z4773 u78 78),Z1180,Z1180⟩,⟨(R Z1998 u47 47),Z5527,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2788 117),Z6336,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4005 u78 78),(R Z7455 u104 104),(R Z620 u15 15)⟩,⟨Z1398,(R Z4875 u78 78),Z1398,Z1398⟩,⟨Z2235,Z5727,Z2235,Z2235⟩,⟨(R u121 Z3027 121),Z6544,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4314 u91 91),Z7733,(R u65 Z843 65)⟩,⟨(R u32 Z1554 32),Z5191,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z5962,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3333,Z6768,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,Z6775,(R u1 Z7 1)⟩,⟨Z864,(R Z4344 u91 91),Z7739,Z864⟩,⟨(R u32 Z1562 32),(R Z5208 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z5974,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3566,Z6996,(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),Z4648,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,Z5395,Z1816,Z1816⟩,⟨Z2680,Z6170,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z377 68),Z3775,Z7248,(R u68 Z377 68)⟩,⟨(R u32 Z1196 32),(R Z4779 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2021 111),Z5537,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2820 53),Z6362,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4020 u78 78),Z7463,(R u79 Z640 79)⟩,⟨Z1418,(R Z4881 u78 78),Z1418,Z1418⟩,⟨(R Z2266 u42 42),Z5735,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3050 u91 91),Z6550,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3415,Z6814,(R u65 Z27 65)⟩,⟨Z914,Z4410,Z914,Z914⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5250,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 Z2481 111),Z6016,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3613,Z7064,(R u65 Z219 65)⟩,⟨Z1100,Z4671,Z1100,Z1100⟩,⟨(R u68 Z1859 68),(R Z5424 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z6214,Z2716,Z2716⟩⟩,⟨⟨Z461,Z3806,Z7334,Z461⟩,⟨(R u121 Z1268 121),(R (R Z4799 u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5569,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6422,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z664,(R Z4048 u78 78),Z7522,Z664⟩,⟨Z1475,(R Z5058 u91 91),Z1475,Z1475⟩,⟨Z2295,Z5800,Z2295,Z2295⟩,⟨(R (R Z3101 u122 122) u128 128),(R Z6608 u104 104),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3458,Z6848,(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,Z4521,Z966,Z966⟩,⟨(R u1 Z1663 1),Z5296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6062,Z2581,Z2581⟩⟩,⟨⟨(R Z279 u78 78),Z3671,Z7109,(R Z279 u78 78)⟩,⟨Z1122,Z4705,Z1122,Z1122⟩,⟨(R u117 Z1914 117),(R Z5474 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6266,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3875,Z7400,(R Z543 u91 91)⟩,⟨Z1316,(R Z4821 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2180 106),Z5673,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2937 121),Z6466,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4190,(R Z7599 u104 104),(R u79 Z736 79)⟩,⟨(R u32 Z1504 32),Z5132,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2351,Z5830,Z2351,Z2351⟩,⟨Z3204,Z6674,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3505,Z6917,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),Z4615,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z1746 106),Z5337,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2646,Z6118,Z2646,Z2646⟩⟩,⟨⟨Z334,Z3721,Z7175,Z334⟩,⟨Z1158,(R Z4756 u78 78),Z1158,Z1158⟩,⟨Z1968,(R Z5496 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z6312,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3970,(R Z7438 u104 104),(R u68 Z583 68)⟩,⟨Z1347,(R Z4853 u78 78),Z1347,Z1347⟩,⟨(R u111 Z2221 111),Z5701,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3000 57),Z6514,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,Z4258,Z7656,Z758⟩,⟨Z1520,Z5173,Z1520,Z1520⟩,⟨(R u106 Z2386 106),Z5860,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6743,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3359,Z6783,(R u1 Z13 1)⟩,⟨Z882,(R Z4352 u91 91),(R Z7754 u104 104),Z882⟩,⟨Z1571,(R Z5220 u91 91),Z1571,Z1571⟩,⟨Z2454,Z5986,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z176 1),Z3575,Z7038,(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),Z4652,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5400,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u56 56),Z6182,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3782,Z7261,(R u1 Z398 1)⟩,⟨(R u120 Z1212 120),(R (R Z4784 u78 78) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2034,Z5552,Z2034,Z2034⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6376,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4025 u78 78),(R Z7474 u104 104),(R Z650 u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z4886 u78 78),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u106 Z2270 106),Z5742,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3066,Z6556,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z6821,(R u65 Z31 65)⟩,⟨Z922,Z4420,Z922,Z922⟩,⟨(R u32 Z1617 32),Z5261,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6034,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨Z242,Z3620,Z7072,Z242⟩,⟨Z1104,Z4682,Z1104,Z1104⟩,⟨Z1871,(R Z5429 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6236,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3830,(R Z7347 u104 104),(R u106 Z470 106)⟩,⟨(R u121 Z1280 121),(R (R Z4806 u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z5576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6430,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z668,Z4142,Z7574,Z668⟩,⟨Z1481,Z5081,Z1481,Z1481⟩,⟨Z2320,Z5809,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6622,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3472,Z6859,(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,Z4545,Z970,Z970⟩,⟨(R u65 Z1698 65),Z5305,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,Z6072,Z2599,Z2599⟩⟩,⟨⟨(R Z302 u15 15),Z3679,(R Z7122 u104 104),(R Z302 u15 15)⟩,⟨Z1126,Z4722,Z1126,Z1126⟩,⟨Z1925,(R Z5479 u91 91),Z1925,Z1925⟩,⟨(R u117 Z2744 117),Z6278,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3879,Z7412,(R u4 Z554 4)⟩,⟨Z1322,(R Z4838 u78 78),Z1322,Z1322⟩,⟨(R (R u106 Z2187 106) u122 122),Z5679,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z2941 121),Z6480,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4222,Z7634,(R u111 (R u79 Z740 79) 111)⟩,⟨Z1508,Z5142,Z1508,Z1508⟩,⟨Z2358,Z5837,Z2358,Z2358⟩,⟨(R Z3208 u128 128),Z6722,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3530,(R Z6940 u104 104),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),Z4622,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z1755 106),Z5361,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2659,Z6132,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z341 4),Z3727,Z7191,(R u4 Z341 4)⟩,⟨Z1165,(R Z4765 u78 78),Z1165,Z1165⟩,⟨(R Z1972 u104 104),(R Z5501 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6322,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3986 u78 78),Z7444,(R u68 Z590 68)⟩,⟨Z1363,(R Z4858 u78 78),Z1363,Z1363⟩,⟨Z2225,Z5718,Z2225,Z2225⟩,⟨(R u57 Z3010 57),Z6533,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4290,Z7692,(R u32 Z778 32)⟩,⟨Z1544,Z5178,Z1544,Z1544⟩,⟨(R u111 Z2429 111),Z5867,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z6753,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z6788,(R u1 Z18 1)⟩,⟨Z895,(R Z4364 u91 91),Z7778,Z895⟩,⟨(R u79 Z1599 79),Z5226,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2468 64),Z5996,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3585,Z7053,(R u65 Z202 65)⟩,⟨Z1070,Z4661,Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z5407,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2698 120),Z6194,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3789,Z7297,(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),(R Z4790 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),Z5558,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2844 117),Z6402,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z656,(R Z4032 u78 78),Z7490,Z656⟩,⟨(R Z1446 u96 96),(R Z4892 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2279 106),Z5751,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3072,Z6574,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z35,Z3430,Z6830,Z35⟩,⟨Z930,Z4493,Z930,Z930⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5283,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6044,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z251,Z3635,Z7078,Z251⟩,⟨Z1113,Z4689,Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R Z5448 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z6249,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,Z3840,Z7357,Z493⟩,⟨Z1299,(R (R Z4811 u78 78) u91 91),Z1299,Z1299⟩,⟨(R u106 Z2163 106),Z5584,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2920 57),Z6450,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z672,Z4166,(R Z7582 u104 104),Z672⟩,⟨Z1496,(R Z5100 u91 91),Z1496,Z1496⟩,⟨(R u111 Z2325 111),Z5816,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6636,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3491,Z6888,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),Z4552,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1718,Z5312,Z1718,Z1718⟩,⟨Z2609,Z6084,Z2609,Z2609⟩⟩,⟨⟨(R Z307 u15 15),Z3686,Z7137,(R Z307 u15 15)⟩,⟨Z1134,Z4729,Z1134,Z1134⟩,⟨Z1939,(R Z5485 u91 91),Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z6298,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3883,Z7424,(R u4 Z561 4)⟩,⟨Z1331,(R Z4843 u78 78),Z1331,Z1331⟩,⟨Z2198,Z5687,Z2198,Z2198⟩,⟨(R (R u121 Z2945 121) u122 122),Z6496,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u79 Z745 79),Z4234,Z7643,(R u79 Z745 79)⟩,⟨(R u32 Z1512 32),Z5159,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2368,Z5844,Z2368,Z2368⟩,⟨(R u111 Z3256 111),Z6732,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3536,Z6967,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),Z4630,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5371,Z1782,Z1782⟩,⟨Z2663,Z6142,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z351 4),Z3735,Z7198,(R u4 Z351 4)⟩,⟨Z1177,(R (R Z4769 u78 78) u91 91),Z1177,Z1177⟩,⟨(R Z1976 u104 104),(R Z5508 u91 91),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2785 117),Z6330,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z608,(R Z3994 u78 78),Z7448,Z608⟩,⟨Z1394,(R Z4871 u78 78),Z1394,Z1394⟩,⟨(R u111 Z2232 111),Z5723,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3014 57),Z6538,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4306,Z7700,(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5185,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z5927,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3323,Z6764,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z6797,(R u65 Z23 65)⟩,⟨Z903,Z4396,Z7792,Z903⟩,⟨(R u32 Z1609 32),Z5232,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2472,(R Z6006 u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3593,Z7058,(R u65 Z212 65)⟩,⟨Z1093,Z4666,Z1093,Z1093⟩,⟨(R u4 Z1838 4),Z5415,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2705 120),Z6206,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3794,Z7303,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z4794 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),Z5564,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 Z2892 120),Z6412,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z660,(R Z4042 u78 78),Z7502,Z660⟩,⟨Z1471,(R Z4897 u78 78),Z1471,Z1471⟩,⟨(R u106 Z2284 106),Z5795,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3088,Z6588,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3446,Z6839,(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,Z4508,Z941,Z941⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5291,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6052,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z270,Z3642,Z7098,Z270⟩,⟨Z1117,Z4698,Z1117,Z1117⟩,⟨(R u117 Z1907 117),(R Z5457 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z6256,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z517,Z3861,Z7366,Z517⟩,⟨Z1308,(R Z4817 u78 78),Z1308,Z1308⟩,⟨(R u106 Z2169 106),Z5656,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2928 57),Z6456,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4181,Z7588,(R u79 Z732 79)⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R u111 Z2336 111),Z5821,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3158,(R Z6654 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,Z6901,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),Z4601,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1738 u42 42),(R Z5325 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2623,Z6106,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z321 79),Z3692,Z7148,(R u79 Z321 79)⟩,⟨Z1146,(R Z4751 u78 78),Z1146,Z1146⟩,⟨Z1949,(R Z5489 u91 91),Z1949,Z1949⟩,⟨Z2753,Z6306,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3889,Z7434,(R u68 Z574 68)⟩,⟨(R Z1339 u122 122),(R Z4848 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2212 u47 47),Z5692,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2951 57),Z6506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4248,Z7647,(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1516 32),Z5166,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u106 Z2379 106),Z5851,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3267 64),Z6737,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3543,Z6982,(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),Z4642,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1802,Z5388,Z1802,Z1802⟩,⟨Z2669,Z6150,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z365 68),Z3741,Z7228,(R u68 Z365 68)⟩,⟨Z1181,(R Z4775 u78 78),Z1181,Z1181⟩,⟨(R Z2001 u47 47),Z5530,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2789 117),Z6342,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4008 u78 78),Z7456,(R Z621 u15 15)⟩,⟨(R u32 Z1399 32),(R Z4876 u78 78),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2239,Z5730,Z2239,Z2239⟩,⟨(R u121 Z3028 121),(R Z6545 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4328 u91 91),Z7734,(R u65 Z845 65)⟩,⟨(R u32 Z1555 32),Z5192,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2438 111),Z5966,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3337,Z6769,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,Z6780,(R u1 Z8 1)⟩,⟨Z869,(R Z4346 u91 91),Z7744,Z869⟩,⟨Z1564,(R Z5210 u91 91),Z1564,Z1564⟩,⟨(R u111 (R u79 Z2446 79) 111),Z5978,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3568,Z6997,(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z4649,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,Z5396,Z1817,Z1817⟩,⟨(R Z2689 u56 56),Z6174,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z387,Z3776,(R Z7251 u104 104),Z387⟩,⟨(R Z1205 u56 56),(R Z4781 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u111 Z2023 111),Z5539,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2821 53),Z6364,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4021 u78 78),Z7464,(R u79 Z641 79)⟩,⟨Z1435,(R Z4882 u78 78),Z1435,Z1435⟩,⟨Z2267,Z5736,Z2267,Z2267⟩,⟨Z3052,Z6552,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z6818,(R u65 Z28 65)⟩,⟨Z915,Z4414,Z915,Z915⟩,⟨(R u32 Z1614 32),Z5251,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2484 111),Z6022,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z225,Z3614,Z7069,Z225⟩,⟨Z1101,Z4672,Z1101,Z1101⟩,⟨(R u68 Z1860 68),(R Z5425 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6216,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3808,Z7339,(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),(R (R Z4802 u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5570,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6424,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨Z665,Z4122,Z7527,Z665⟩,⟨Z1476,Z5066,Z1476,Z1476⟩,⟨(R Z2316 u47 47),Z5801,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3102 u122 122),Z6610,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨Z88,Z3469,(R Z6850 u104 104),Z88⟩,⟨(R Z967 u91 91),Z4526,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1680,Z5297,Z1680,Z1680⟩,⟨Z2582,Z6064,Z2582,Z2582⟩⟩,⟨⟨(R Z280 u78 78),Z3674,Z7114,(R Z280 u78 78)⟩,⟨Z1123,Z4706,Z1123,Z1123⟩,⟨(R u117 Z1917 117),(R Z5475 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z6270 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z546,Z3876,Z7402,Z546⟩,⟨Z1317,(R Z4823 u78 78),Z1317,Z1317⟩,⟨(R (R u106 Z2183 106) u122 122),Z5675,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z2938 121),(R Z6470 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4194 u91 91),Z7601,(R u79 Z737 79)⟩,⟨Z1505,Z5136,Z1505,Z1505⟩,⟨Z2352,Z5831,Z2352,Z2352⟩,⟨(R (R Z3205 u122 122) u128 128),Z6682,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3514,Z6923,(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),Z4616,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1749 106),Z5338,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2647,Z6126,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z335 4),Z3722,Z7177,(R u4 Z335 4)⟩,⟨Z1160,(R Z4759 u78 78),Z1160,Z1160⟩,⟨Z1969,(R Z5497 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2762 53),Z6314,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3980 u78 78),Z7439,(R u68 Z586 68)⟩,⟨Z1349,(R Z4854 u78 78),Z1349,Z1349⟩,⟨(R u111 Z2222 111),Z5705,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3001 57),Z6518,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u32 Z770 32),Z4272,Z7662,(R u32 Z770 32)⟩,⟨Z1531,Z5175,Z1531,Z1531⟩,⟨Z2388,Z5861,Z2388,Z2388⟩,⟨(R u64 Z3276 64),Z6744,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,Z6784,(R u1 Z14 1)⟩,⟨Z885,(R Z4358 u91 91),(R Z7755 u104 104),Z885⟩,⟨(R u79 Z1593 79),(R Z5221 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2465,Z5989,Z2465,Z2465⟩⟩,⟨⟨(R u1 Z180 1),Z3577,Z7042,(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z4653,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5401,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2693 120),Z6186,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3784,Z7294,(R u65 Z415 65)⟩,⟨(R u120 Z1215 120),(R Z4785 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2052,Z5554,Z2052,Z2052⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6378 u104 104),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z653,(R Z4026 u78 78),(R Z7475 u104 104),Z653⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z4887 u78 78),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u106 Z2271 106),Z5745,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 Z3069 64),Z6561,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,(R Z6823 u104 104),(R u65 Z32 65)⟩,⟨Z924,Z4481,Z924,Z924⟩,⟨(R u32 Z1618 32),Z5266,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2507,Z6036,Z2507,Z2507⟩⟩,⟨⟨Z248,Z3625,Z7073,Z248⟩,⟨Z1105,Z4685,Z1105,Z1105⟩,⟨(R u53 Z1874 53),(R Z5430 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6238,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3833,Z7349,(R u106 Z476 106)⟩,⟨(R Z1282 u91 91),(R (R Z4807 u78 78) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),Z5578,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z6434,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z669,Z4146,Z7578,Z669⟩,⟨Z1484,Z5087,Z1484,Z1484⟩,⟨(R Z2321 u47 47),Z5810,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6630 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3475,(R Z6869 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),Z4546,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),Z5306,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6074,Z2602,Z2602⟩⟩,⟨⟨(R Z303 u15 15),Z3682,Z7128,(R Z303 u15 15)⟩,⟨Z1127,Z4724,Z1127,Z1127⟩,⟨Z1931,(R Z5480 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2745 117),Z6280,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3880,Z7414,(R u4 Z555 4)⟩,⟨Z1325,(R Z4840 u78 78),Z1325,Z1325⟩,⟨(R (R u106 Z2188 106) u122 122),Z5680,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 Z2942 121),Z6486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4226,Z7635,(R u111 (R u79 Z741 79) 111)⟩,⟨Z1509,Z5146,Z1509,Z1509⟩,⟨Z2362,Z5840,Z2362,Z2362⟩,⟨Z3211,(R Z6725 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3531,Z6941,(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),Z4624,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,Z5362,Z1761,Z1761⟩,⟨Z2660,Z6134,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3729,Z7192,(R u4 Z345 4)⟩,⟨Z1172,(R Z4766 u78 78),Z1172,Z1172⟩,⟨(R Z1973 u104 104),(R Z5502 u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6324,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3988 u78 78),Z7445,(R u68 Z592 68)⟩,⟨Z1364,(R Z4868 u78 78),Z1364,Z1364⟩,⟨(R u111 Z2226 111),Z5719,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3011 57),Z6534,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4293,Z7693,(R Z780 u15 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5180,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2430 111),Z5868,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6754,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z6789,(R u65 Z20 65)⟩,⟨Z897,(R Z4366 u91 91),(R Z7782 u104 104),Z897⟩,⟨(R (R Z1601 u91 91) u96 96),Z5227,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2469,Z5998,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z206 65),Z3586,Z7055,(R u65 Z206 65)⟩,⟨Z1076,Z4662,Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5409,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,Z6196,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z424 65),Z3791,Z7298,(R u65 Z424 65)⟩,⟨(R Z1229 u96 96),(R Z4791 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2056 u56 56),Z5559,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2845 117),Z6406,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z657,(R Z4038 u78 78),Z7492,Z657⟩,⟨Z1447,(R Z4893 u78 78),Z1447,Z1447⟩,⟨(R u106 Z2280 106),Z5752,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3076,(R Z6578 u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3441,Z6832,(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,Z4502,Z935,Z935⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5284,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6046,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z257,Z3637,Z7086,Z257⟩,⟨Z1114,Z4690,Z1114,Z1114⟩,⟨(R u117 Z1900 117),(R Z5451 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z6250,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z509,Z3841,Z7358,Z509⟩,⟨Z1300,(R (R Z4812 u78 78) u91 91),Z1300,Z1300⟩,⟨(R u106 Z2164 106),Z5585,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z6452,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z676,Z4169,Z7583,Z676⟩,⟨Z1497,(R Z5101 u91 91),Z1497,Z1497⟩,⟨Z2330,Z5817,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6638,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,Z6892,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z4589,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1734 u42 42),(R Z5319 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2610 u122 122),Z6086,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u79 Z315 79),Z3689,(R Z7139 u104 104),(R u79 Z315 79)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨Z1942,(R Z5486 u91 91),Z1942,Z1942⟩,⟨(R u117 Z2750 117),Z6300,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3884,Z7425,(R u4 Z563 4)⟩,⟨(R Z1336 u122 122),(R Z4844 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2199,Z5688,Z2199,Z2199⟩,⟨(R u57 Z2947 57),Z6498,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4242,Z7644,(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1513 32),Z5163,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2375 106),Z5845,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u111 Z3257 111),Z6733,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3538,Z6972,(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),Z4638,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5372,Z1787,Z1787⟩,⟨Z2665,Z6144,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3737,Z7217,(R u4 Z352 4)⟩,⟨Z1178,(R Z4770 u78 78),Z1178,Z1178⟩,⟨Z1977,Z5523,Z1977,Z1977⟩,⟨(R u117 Z2786 117),Z6332,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z609,(R Z3996 u78 78),Z7449,Z609⟩,⟨(R u32 Z1395 32),(R Z4873 u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2233 111),Z5724,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3015 57),Z6541,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4310,Z7701,(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5186,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2435 111),Z5956,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3325,Z6766,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,Z6806,(R u65 Z24 65)⟩,⟨Z908,Z4398,(R Z7833 u104 104),Z908⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5233,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u64 Z2473 64),(R Z6008 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3594,Z7059,(R u65 Z213 65)⟩,⟨Z1095,Z4668,Z1095,Z1095⟩,⟨(R u68 Z1848 68),Z5416,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,Z6208,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z431 65),Z3799,Z7323,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z4796 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5565,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2898 120),Z6414,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z661,(R Z4044 u78 78),Z7503,Z661⟩,⟨Z1472,(R Z4901 u78 78),Z1472,Z1472⟩,⟨Z2285,Z5796,Z2285,Z2285⟩,⟨Z3098,Z6602,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3451,Z6841,(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,Z4509,Z950,Z950⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5292,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6058,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3644,Z7103,(R Z275 u78 78)⟩,⟨Z1118,Z4701,Z1118,Z1118⟩,⟨(R u117 Z1909 117),(R Z5461 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6258,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3866,Z7373,(R Z518 u15 15)⟩,⟨Z1310,(R Z4818 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2173 106),Z5660,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2929 57),Z6458,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4182,Z7593,(R u79 Z733 79)⟩,⟨(R u32 Z1501 32),Z5113,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2346,Z5822,Z2346,Z2346⟩,⟨(R u64 Z3172 64),(R Z6656 u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3500,Z6902,(R u4 Z153 4)⟩,⟨(R u4 Z989 4),Z4602,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1740 106),(R Z5326 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2634,Z6110,Z2634,Z2634⟩⟩,⟨⟨Z323,Z3694,(R Z7158 u104 104),Z323⟩,⟨Z1151,(R Z4752 u78 78),Z1151,Z1151⟩,⟨Z1955,(R Z5491 u91 91),Z1955,Z1955⟩,⟨(R u53 Z2758 53),Z6308,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3890,Z7435,(R u68 Z577 68)⟩,⟨(R Z1340 u122 122),(R Z4850 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2215 u47 47),Z5696,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2953 57),Z6508,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4250,Z7648,(R u111 (R u79 Z750 79) 111)⟩,⟨Z1517,Z5170,Z1517,Z1517⟩,⟨(R u106 Z2380 106),Z5852,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6738,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,Z6983,(R u68 Z169 68)⟩,⟨(R u53 Z1033 53),Z4644,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1813,Z5389,Z1813,Z1813⟩,⟨Z2670,Z6154,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z366 68),Z3756,Z7238,(R u68 Z366 68)⟩,⟨Z1182,(R Z4776 u78 78),Z1182,Z1182⟩,⟨(R Z2003 u47 47),Z5531,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2817 53),Z6350,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4013 u78 78),Z7457,(R u79 Z637 79)⟩,⟨(R u32 Z1401 32),(R Z4877 u78 78),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2242,Z5731,Z2242,Z2242⟩,⟨(R u121 Z3036 121),(R Z6546 u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4336 u91 91),(R Z7735 u104 104),(R u65 Z849 65)⟩,⟨(R u32 Z1557 32),Z5201,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z5968,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3339,Z6770,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42412 ok42412)
