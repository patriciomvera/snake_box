import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s38641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 7674692301558441803812) (lf 155653)) (node (lf 1433647) (lf 918829986730311726) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 8486511200076538052698) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 7674737324360576057356) (lf 8389501029) (lf 8389501029))) (node (node (lf 11678113930) (lf 3375457) (lf 8191237175415384080440) (lf 11678113930)) (node (lf 93091568025198314593337380) (lf 116560447045686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 846758100450377748) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899))) (node (node (lf 12617777292) (lf 1035922479140667399) (lf 1153049062854688862) (lf 12617777292)) (node (lf 94905178124558541550665770) (lf 125358016593996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 1022424878559035428) (lf 69825498701915) (lf 69825498701915)) (node (lf 17248887001) (lf 936831191234068502) (lf 17248887001) (lf 17248887001))) (node (node (lf 127005875364007) (lf 7822230229749414133804) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182403) (lf 8486466156383682871372) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 1022425980218163268) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 140749836845082) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3309885) (lf 7674674288259443916838) (lf 1597587)) (node (lf 131404458762415) (lf 9371900848231422787630) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226540220432) (lf 124805576613924) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 6936651389728249266190) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3228009) (lf 1153029269363392572) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 981884780365332534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1022413882503069718) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 6493992585651732906004) (lf 1859795) (lf 1859795))) (node (node (lf 122058542678158) (lf 12214255623) (lf 122058542678158) (lf 122058542678158)) (node (lf 12685107381) (lf 123159530176596) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 1022439172344627238) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056411) (lf 1153012774138593302) (lf 2056411) (lf 2056411))) (node (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 1630405) (lf 1035944469373550670) (lf 1630405) (lf 1630405)) (node (lf 9076870068535266394278) (lf 999913473130086480) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 8191102054232423186464) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3342663) (lf 1153049059096592422) (lf 204817)) (node (lf 62125695672361) (lf 7822257255745224917044) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 1022424876948422668) (lf 14295916739) (lf 14295916739)) (node (lf 17114718383) (lf 1153012773601722382) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256632912558071889926) (lf 3539313) (lf 1153030369009254462) (lf 10256632912558071889926)) (node (lf 105015777091751) (lf 9298239977124063477814) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 103360737280026) (lf 14564384981) (lf 14564384981)) (node (lf 16980549813) (lf 8191183112428646236180) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013838499) (lf 14630469639) (lf 12013838499) (lf 12013838499)) (node (lf 1432213954964701230) (lf 131956025983066) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 12986944728738332016672) (lf 1022420481854636088) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 141304358953183) (lf 1153025968278323222) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1417261) (lf 1135001672419491884) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1080987063388209230) (lf 6107553867) (lf 6107553867)) (node (lf 16175145189) (lf 6493920523659648335884) (lf 16175145189) (lf 16175145189)) (node (lf 3244321) (lf 7969840204539308245024) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9887797105876965343236) (lf 3473751) (lf 8191246178216592326704) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 8412634130898297126964) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1022421578547707918) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419314385) (lf 7305793436785970806798) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825475609) (lf 3539325) (lf 1153040265016705092) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 1026922976333381690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453652033738) (lf 855771896774901792) (lf 137453652033738) (lf 137453652033738)) (node (lf 17114783959) (lf 7674737328758622568468) (lf 17114783959) (lf 17114783959))) (node (node (lf 125355869642914) (lf 1026943867054456839) (lf 125355869642914) (lf 125355869642914)) (node (lf 14161584323) (lf 139654083887216) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 972880880249536572) (lf 827491) (lf 827491)) (node (lf 17249050865) (lf 936836688792256538) (lf 17249050865) (lf 17249050865))) (node (node (lf 103915728511141) (lf 8486313017503677579310) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315529805) (lf 8855446078252865290324) (lf 7315529805) (lf 7315529805)) (node (lf 2056429) (lf 8560027917512914272268) (lf 2056429) (lf 2056429)) (node (lf 3326247) (lf 8191327234213792120864) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3178809) (lf 8191210142822503530532) (lf 286727)) (node (lf 34637904994319) (lf 963865983540903982) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104501263) (lf 8486529214475047567450) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 8560226075896518934540) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 3391845) (lf 7969930289725995352120) (lf 5435957263)) (node (lf 101716973740181) (lf 125356540198966) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 1022424877485293588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 891794094777647124) (lf 2023669) (lf 2023669))) (node (node (lf 12819112087) (lf 1144008871808172039) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150620029098) (lf 139651667968076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1022439172210409508) (lf 52232909938767) (lf 52232909938767)) (node (lf 1153056760913527000) (lf 6789122477532624715798) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 126456052433063) (lf 7527091331768779194412) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 999906876060319812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 999903577189629978) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3547567) (lf 7674701309857208188966) (lf 172037)) (node (lf 131404458746023) (lf 8486484154289517969454) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 1022398488668962828) (lf 16174948557) (lf 16174948557)) (node (lf 7584210991) (lf 8559964868217642598414) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3359083) (lf 7969930291925018607676) (lf 14161207443)) (node (lf 34638441930791) (lf 8486457137089800208438) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 882787996981035030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 8191093040436098662420) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297089471455625232) (lf 12482723847) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091067) (lf 138552693194836) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621479638) (lf 1022421580829409328) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675347516) (lf 1153018271696814102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3959775267) (lf 918828887218683948) (lf 3959775267) (lf 3959775267)) (node (lf 1712325) (lf 1026938369496236110) (lf 1712325) (lf 1712325)) (node (lf 1908841) (lf 140752723771472) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 7305703374689027883040) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3408207) (lf 8560118009296671146032) (lf 1138699)) (node (lf 11216124826914795094032) (lf 117659824472116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 1022439170599796748) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 7674638246268285353998) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282159251) (lf 3473779) (lf 1153035866567475262) (lf 12282159251)) (node (lf 135802102669479) (lf 116560715481146) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 124807723647002) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 7231970434992514236436) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 126458870415456) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 1022431476971077688) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358756543) (lf 8191246163922941165590) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 1135033558256894030) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 8559955859918876213260) (lf 909421) (lf 909421)) (node (lf 3359011) (lf 7969849211738563002400) (lf 3359011) (lf 3359011)))) (node (node (node (lf 11610988683) (lf 3227993) (lf 8560226095687728234544) (lf 11610988683)) (node (lf 12550856883) (lf 1135006070466002996) (lf 12550856883) (lf 12550856883)) (node (lf 134704470204565) (lf 1022431474152505358) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 7674737325460087685134) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738707979) (lf 3441023) (lf 1153035867104346182) (lf 50031738707979)) (node (lf 11511025036863824265240) (lf 9298113878533520130106) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389402715) (lf 1022425977802244128) (lf 8389402715) (lf 8389402715)) (node (lf 16577650871) (lf 8191291198819703324692) (lf 16577650871) (lf 16577650871))) (node (node (lf 1368103) (lf 1144037459110920197) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1026932871938031692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1044938474623098940) (lf 1876195) (lf 1876195)) (node (lf 1157564759124345056) (lf 999890383049900058) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 130304812916909) (lf 102266258800686) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 9298239993616737894484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 7969786150348663422988) (lf 1958091) (lf 1958091)) (node (lf 3522861) (lf 1153043561135718432) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 1153035864822644772) (lf 548875)) (node (lf 91277957943849737030778894) (lf 1080959575597367342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 8855464099248444571744) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 1153043559793541132) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 3539301) (lf 8191327247407931654200) (lf 3288604689)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 1022439171136667668) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 140747420680212) (lf 2007219) (lf 2007219))) (node (node (lf 14966841505) (lf 11677319175) (lf 14966841505) (lf 14966841505)) (node (lf 1126004372998078634) (lf 15033172046) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913153249393756520526) (lf 846767996055027750) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1153056760108089528) (lf 8560009908611962896406) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 3825541159) (lf 8855274919476792344620) (lf 3825541159) (lf 3825541159)) (node (lf 12027664488512300269574) (lf 9371954907919625748556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 1044959921273897028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 1044949469739221018) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3260741) (lf 8191246172719034187814) (lf 188423)) (node (lf 8781442908838841073806) (lf 8855446057362144362542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 7969714093854136991758) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981044251920580612) (lf 3506539) (lf 8191327249606954909756) (lf 10182981044251920580612)) (node (lf 34638307680279) (lf 8265123229802647207990) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 1022435872735952918) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 1153012774004375572) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297089471455625232) (lf 13690830855) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1135011022429913260) (lf 125358687682646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338081) (lf 1022435874480783408) (lf 6510338081) (lf 6510338081)) (node (lf 1139548161054703804) (lf 1153022669743390742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550774955) (lf 8855355984270085161004) (lf 12550774955) (lf 12550774955)) (node (lf 1908945) (lf 1008926169741606990) (lf 1908945) (lf 1908945)) (node (lf 62129454227497) (lf 1130525566756962392) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326231) (lf 8560081971703559094304) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597722763) (lf 3178833) (lf 1153024870511509552) (lf 9597722763)) (node (lf 131953275027628) (lf 126455917625396) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 1022399588314824718) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 7674674275065304383502) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117659959222418) (lf 3187075) (lf 1153049060707205182) (lf 117659959222418)) (node (lf 105015642742935) (lf 125356808634426) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 138003608223770) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 1153024868632461332) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551833775) (lf 126459138850916) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345441441) (lf 855787289937690684) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099733975230) (lf 8560226081394077073430) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 90673421238059478307651620) (lf 8855446056262632734764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 981896882577490058) (lf 8043744303011894837332) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909411) (lf 8559964867118130970636) (lf 909411) (lf 909411)) (node (lf 3227941) (lf 7969876233336327274528) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112161729912970) (lf 3359067) (lf 1153043562209460272) (lf 112161729912970)) (node (lf 12550824083) (lf 8855446060660679245876) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 140752723230734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818463007429755056) (lf 1153035863346249742) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1270064576834265098) (lf 11543085061) (lf 1153049061244076102) (lf 1270064576834265098)) (node (lf 12416630964) (lf 9298140900131284402234) (lf 12416630964) (lf 12416630964)) (node (lf 6510256205) (lf 1044959918857977888) (lf 6510256205) (lf 6510256205)) (node (lf 16577798361) (lf 8560262109091584475156) (lf 16577798361) (lf 16577798361))) (node (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512599404548) (lf 1144026463994495052) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1022425979815510078) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 846773490995822618) (lf 3416479) (lf 3416479))) (node (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9371927891819419615318) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056395) (lf 8191183108030599725068) (lf 2056395) (lf 2056395)) (node (lf 3211569) (lf 6936768495413189017636) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 6789194543922755797030) (lf 1204363)) (node (lf 105015240155303) (lf 8265096203806836424750) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434513) (lf 9298240000213807661152) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 8559955861018387841038) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 3457383) (lf 7969849227131725791292) (lf 1543675923)) (node (lf 103915996881045) (lf 8412634131997808754742) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 124804636295190) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 7674566191972782178324) (lf 2023603) (lf 2023603))) (node (node (lf 14966841487) (lf 954862082686615559) (lf 14966841487) (lf 14966841487)) (node (lf 68723570860077) (lf 16912449614) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321435) (lf 1022424878693253158) (lf 15101321435) (lf 15101321435)) (node (lf 1007707) (lf 7305658333195195957270) (lf 1007707) (lf 1007707))) (node (node (lf 7046766629) (lf 117659287601196) (lf 7046766629) (lf 7046766629)) (node (lf 15503777987) (lf 9298239989218691383372) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 1022439174492110918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326223) (lf 6493992592248802672672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 139271) (lf 3211591) (lf 1153035864956862502) (lf 139271)) (node (lf 1450033) (lf 9298194936729743179822) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 846753702403866636) (lf 6107586627) (lf 6107586627)) (node (lf 17114734831) (lf 1153011674090078222) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408787) (lf 3408241) (lf 1153043563014766652) (lf 14295408787)) (node (lf 93696104730988573316399126) (lf 9298167919530025418806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205854937112) (lf 124805307432986) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2007253) (lf 7969786154746709934100) (lf 2007253) (lf 2007253))) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (node (lf 69823216705583) (lf 139652339056726) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 140752723509296) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544902529086) (lf 1153024868766679062) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745452171) (lf 1008900880974069804) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1135026961187029070) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 140752723886174) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277083) (lf 8191183119025716002848) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13624270987) (lf 3342673) (lf 7674728336952530599984) (lf 13624270987)) (node (lf 3691421747) (lf 918833285265195060) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1022408384407977998) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 8191201123528620867598) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972893719) (lf 3416479) (lf 8191291225207982391364) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 139650460008506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 1022413883174158368) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023655) (lf 7674728321559367811092) (lf 2023655) (lf 2023655))) (node (node (lf 125905692565667) (lf 1026932871938015239) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 131956831289446) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909216) (lf 891816086956720188) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304359002337) (lf 8560289131788860375062) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 103915728511147) (lf 9298239971626505338924) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996997) (lf 8486484175180238897236) (lf 5167996997) (lf 5167996997)) (node (lf 614443) (lf 7231844329804901122060) (lf 614443) (lf 614443)) (node (lf 3211559) (lf 7969930276531855818784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9961593089371192508422) (lf 3162463) (lf 7674701319752812838968) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 102266795671606) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 1022405086275698708) (lf 48934106587207) (lf 48934106587207)) (node (lf 958515) (lf 5903633724897170210836) (lf 958515) (lf 958515))) (node (node (lf 12684796045) (lf 963864884028997637) (lf 1153043564356943952) (lf 12684796045)) (node (lf 33539064422427) (lf 116561923440716) (lf 33539064422427) (lf 33539064422427)) (node (lf 1567320846488993868) (lf 1022418281489170468) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 17248985273) (lf 1153049057888632852) (lf 17248985273) (lf 17248985273))) (node (node (lf 88859811120685952352403462) (lf 8486285994806401679404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931139) (lf 8855392030659290234956) (lf 13758931139) (lf 13758931139)) (node (lf 107598382910851810972958756) (lf 1044959920871243838) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211529) (lf 140749299908634) (lf 3211529) (lf 3211529))) (node (node (lf 8707655931444491223180) (lf 126455514972206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 9298194958719975735382) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194661) (lf 8191210129628363997196) (lf 7584194661) (lf 7584194661)) (node (lf 3326257) (lf 8560081973902582349860) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 7969840206738331500580) (lf 548869)) (node (lf 26941189349391) (lf 8043699246124900122670) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 8855446081551400173658) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 8191246158425383026700) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3490145) (lf 8560172056890246201400) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 117659958689846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470535) (lf 1022420479438716948) (lf 52232641470535) (lf 52232641470535)) (node (lf 811059) (lf 8191029990041315360788) (lf 811059) (lf 811059))) (node (node (lf 12617678988) (lf 1080958476085460997) (lf 12617678988) (lf 12617678988)) (node (lf 94905178124558541550600218) (lf 126457528238156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690001999) (lf 1022425978070679588) (lf 53332690001999) (lf 53332690001999)) (node (lf 17248886969) (lf 999881586956779542) (lf 17248886969) (lf 17248886969))) (node (node (lf 100067236438178) (lf 8264952087519248678956) (lf 100067236438178) (lf 100067236438178)) (node (lf 14295867589) (lf 8265123241897275113548) (lf 14295867589) (lf 14295867589)) (node (lf 9003074085041039229124) (lf 1022431477776384068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 999902477677985818) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3162431) (lf 8560118003799113007142) (lf 1597603)) (node (lf 131403519221903) (lf 8043744282121173909550) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078771728) (lf 124805710831654) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211047) (lf 7305586271203111387150) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 3260777) (lf 7969885255928744820796) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1008906378532208694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1022418280549646358) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 6936714443421567451156) (lf 1859763) (lf 1859763))) (node (node (lf 122058542596238) (lf 1080963973643681799) (lf 122058542596238) (lf 122058542596238)) (node (lf 139100906021045) (lf 125358553464916) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070935) (lf 1044959919260631078) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 7674638250666331865110) (lf 2056379) (lf 2056379))) (node (node (lf 3154485291) (lf 131952938975276) (lf 3154485291) (lf 3154485291)) (node (lf 1712327) (lf 1080980466318344270) (lf 1712327) (lf 1712327)) (node (lf 8781695141208057757862) (lf 1022439175163199568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293461) (lf 8560036935707285307424) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3457357) (lf 6936804530807277813808) (lf 335889)) (node (lf 62125695672337) (lf 112162266251316) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 1022425976460066828) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 6789194530728616263694) (lf 1974385) (lf 1974385))) (node (node (lf 10256777027746147745798) (lf 3359091) (lf 7969930293024530235454) (lf 10256777027746147745798)) (node (lf 105015777091735) (lf 9372080996614564446262) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384981) (lf 124807186710554) (lf 14564384981) (lf 14564384981)) (node (lf 16443547861) (lf 8560117993903508357140) (lf 16443547861) (lf 16443547861))) (node (node (lf 11476983971) (lf 15033171973) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 138553095848026) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 1022421581366280248) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358953151) (lf 7674728322658879438870) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 26941055131685) (lf 8043735273822407524396) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521091) (lf 1135030259721961550) (lf 6107521091) (lf 6107521091)) (node (lf 16175145189) (lf 7231790286609372577804) (lf 16175145189) (lf 16175145189)) (node (lf 3277089) (lf 8191201133424225517600) (lf 3277089) (lf 3277089)))) (node (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 1153030368069730352) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 8855355988668131672116) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 882783598934523918) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314353) (lf 7674728318260832927758) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972959257) (lf 3359103) (lf 1153049061109858372) (lf 5972959257)) (node (lf 1515577) (lf 1080966172667134010) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 1022421579755667488) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783927) (lf 8191246162823429537812) (lf 17114783927) (lf 17114783927))) (node (node (lf 125356406513826) (lf 1035951066443415559) (lf 125356406513826) (lf 125356406513826)) (node (lf 13624729795) (lf 139654889193596) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1022435875286089788) (lf 843875) (lf 843875)) (node (lf 17249050849) (lf 1044923081459761178) (lf 17249050849) (lf 17249050849))) (node (node (lf 97318390243469) (lf 8855247898978539700270) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 9298167936022699835476) (lf 5436448781) (lf 5436448781)) (node (lf 1941707) (lf 7231916387398939181068) (lf 1941707) (lf 1941707)) (node (lf 3375405) (lf 8560262115688654241824) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 8191237164420267802660) (lf 548871)) (node (lf 34637770711055) (lf 981880382318821422) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 9298194960918998990938) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 1153035863212032012) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 3424613) (lf 8191291218610912624696) (lf 2214731789)) (node (lf 103915996995749) (lf 126456051843126) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 1022425976996937748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 936830091722440724) (lf 2056437) (lf 2056437))) (node (node (lf 14966595735) (lf 819750793317302279) (lf 14966595735) (lf 14966595735)) (node (lf 1126004373065261234) (lf 14227767374) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364451415) (lf 1044959919126413348) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153056760913526968) (lf 7674566193072293806102) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1035927981531652258) (lf 102266124582956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276964839618) (lf 8486511192379956658252) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 1022439174357893188) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1044939574134423578) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3178821) (lf 8560145025396877279270) (lf 303109)) (node (lf 131403384938639) (lf 9298140893534214635566) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 1022399588180606988) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735143) (lf 1153003977508569102) (lf 8523735143) (lf 8523735143))) (node (node (lf 945853788350218387) (lf 3391851) (lf 8191291220809935880252) (lf 945853788350218387)) (node (lf 34638441930775) (lf 8855392018564662329398) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 1022424877619511318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 8560027921910960783380) (lf 8389566549) (lf 8389566549))) (node (node (lf 158336117121048) (lf 1080966172666970119) (lf 158336117121048) (lf 158336117121048)) (node (lf 12685058221) (lf 139652204838996) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1022424879364341808) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 7674674279463350894614) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3959775243) (lf 8043699245025388494892) (lf 3959775243) (lf 3959775243)) (node (lf 1777861) (lf 1080981565829988430) (lf 1777861) (lf 1777861)) (node (lf 62129454243941) (lf 140751448006736) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227927) (lf 7674638256163890004000) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006739467) (lf 3440975) (lf 1153022671488221232) (lf 1006739467)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1044959917515800588) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 7969786151448175050766) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429642899) (lf 3539315) (lf 8191327250706466537534) (lf 14429642899)) (node (lf 135802102669463) (lf 117660227125306) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 124807857881114) (lf 15101272277) (lf 15101272277)) (node (lf 8523800679) (lf 7674692292762348781588) (lf 8523800679) (lf 8523800679))) (node (node (lf 29140078370853) (lf 15435874311) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551866543) (lf 131956428636256) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345490593) (lf 1130517868027969592) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 1153030366324899862) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33538393350157) (lf 8265123224305089069100) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1135039055815114830) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 6493929530858903093260) (lf 893027) (lf 893027)) (node (lf 3522851) (lf 8191210140623480274976) (lf 3522851) (lf 3522851)))) (node (node (node (lf 13758472331) (lf 3277145) (lf 1153035865627951152) (lf 13758472331)) (node (lf 12282388643) (lf 8412670159695316156468) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070630109380) (lf 1022435872199081998) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8892402629997261095088) (lf 1153030365788028942) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270046982567772170) (lf 3473791) (lf 8191327255104513048646) (lf 1270046982567772170)) (node (lf 1405154423445192728) (lf 8043744288718243676218) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6107603021) (lf 1022431475360464928) (lf 6107603021) (lf 6107603021)) (node (lf 17249001705) (lf 8560226080294565445652) (lf 17249001705) (lf 17249001705))) (node (node (lf 30239724216359) (lf 1080990361923141639) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1035940071326990412) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1044959920737026108) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 1044926379994693658) (lf 3162371) (lf 3162371))) (node (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 8191147079233580695564) (lf 1958059) (lf 1958059)) (node (lf 3408175) (lf 1153049058693939232) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3326265) (lf 8191327236412815376420) (lf 286739)) (node (lf 97318524510375) (lf 1135002771931119662) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412365) (lf 9298185957018279116896) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177901) (lf 1153049057351761932) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 3359079) (lf 8560289150480558047288) (lf 5436088337)) (node (lf 103916265447573) (lf 918834384776822838) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1130525562193559572) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 6493974571253223391252) (lf 2056439) (lf 2056439))) (node (node (lf 12819030159) (lf 1144009971319816199) (lf 12819030159) (lf 12819030159)) (node (lf 1548349) (lf 15301640270) (lf 1548349) (lf 1548349)) (node (lf 12913288357932669026382) (lf 1022420480646676518) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 1153055660596461752) (lf 7674584207470803320854) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7046766631) (lf 112161729380396) (lf 7046766631) (lf 7046766631)) (node (lf 12027736546106338197510) (lf 8855464088253328293964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563297027211302) (lf 140752723673156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 140751447654426) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3293509) (lf 8560181054193896308774) (lf 319495)) (node (lf 8781505959783715651726) (lf 9298167915131978907694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 1022408384273760268) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 8560009904213916385294) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981059645083369476) (lf 3539307) (lf 8560262131081817030716) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 8486484158687564480566) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1022439171270885398) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 6936768486617095995412) (lf 7852433461) (lf 7852433461))) (node (node (lf 1843361) (lf 638981) (lf 1843361) (lf 1843361)) (node (lf 1564735) (lf 126458199326806) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1022439173015715888) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089087) (lf 7674692293861860409366) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 9298077842039919706156) (lf 11611234443) (lf 11611234443)) (node (lf 1908953) (lf 1026940568519524430) (lf 1908953) (lf 1908953)) (node (lf 1621353597059760168) (lf 1044959922616074328) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3162395) (lf 1153018272367902752) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11476770955) (lf 3211601) (lf 7674701315354766327856) (lf 11476770955)) (node (lf 16107577518) (lf 131953475846196) (lf 16107577518) (lf 16107577518)) (node (lf 5973385299) (lf 124804099424270) (lf 5973385299) (lf 5973385299)) (node (lf 141303419363537) (lf 8560117990604973473806) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677910037) (lf 3219847) (lf 7674737355146901635140) (lf 1677910037)) (node (lf 135802505322647) (lf 126456320278586) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087579) (lf 127558583386138) (lf 6376087579) (lf 6376087579)) (node (lf 7986798647) (lf 7674701299961603538964) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274414891845003001860) (lf 16912449543) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 131956697071716) (lf 17114325175) (lf 17114325175)) (node (lf 141302345375905) (lf 1022421581634715708) (lf 141302345375905) (lf 141302345375905)) (node (lf 9408965512754617893054) (lf 1153035863883120662) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 90673421238059478307651596) (lf 9298167914032467279916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8412679184486756958292) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 1153003977374351372) (lf 909355) (lf 909355)) (node (lf 3260709) (lf 8191237162221244547104) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171471) (lf 3391835) (lf 1153049059767681072) (lf 1171471)) (node (lf 6863008549520194945170) (lf 9298167918430513791028) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 140754333843470) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974965) (lf 1153040261392826382) (lf 974965) (lf 974965))) (node (node (lf 10805747853) (lf 11543085063) (lf 8191327260602071187536) (lf 10805747853)) (node (lf 1531963) (lf 9298185936127558189114) (lf 1531963) (lf 1531963)) (node (lf 8389402709) (lf 140752723378208) (lf 8389402709) (lf 8389402709)) (node (lf 16577667257) (lf 1153040261795479572) (lf 16577667257) (lf 16577667257))) (node (node (lf 88859811084653856798556166) (lf 7527055302971760164908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565910645915652) (lf 7896161338824648720460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731139018789) (lf 1022431477373730878) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 855780690384781338) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884109) (lf 119858445107246) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697860) (lf 9298167937122211463254) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1663147) (lf 8560117989505461846028) (lf 1663147) (lf 1663147)) (node (lf 3244337) (lf 7674638258362913259556) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 6936768496512700645414) (lf 1335435)) (node (lf 97318524477583) (lf 8412670156396781273134) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 9372026976508780085344) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484301) (lf 1153002877996924942) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 3506535) (lf 8191210156016643063868) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 8486421108292781178934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1022405086409916438) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 7969714097152671875092) (lf 2056419) (lf 2056419))) (node (node (lf 104464343285902) (lf 1026919677798285319) (lf 104464343285902) (lf 104464343285902)) (node (lf 68723570810925) (lf 17046683726) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 1022425978204897318) (lf 140202833862871) (lf 140202833862871)) (node (lf 1007675) (lf 7674593214670058078230) (lf 1007675) (lf 1007675))) (node (node (lf 3825606697) (lf 119858310889516) (lf 3825606697) (lf 3825606697)) (node (lf 15503909063) (lf 9372026965513663807564) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 1130525565549002822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 7674584212968361459744) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3227975) (lf 8560262118987189125158) (lf 204807)) (node (lf 62125695688749) (lf 100067638165556) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 1022420478901846028) (lf 6107586579) (lf 6107586579)) (node (lf 16175194287) (lf 6936723447322287325198) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295670933) (lf 3441009) (lf 1153049060572987452) (lf 14295670933)) (node (lf 105015777091763) (lf 9371954895824997842998) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549291054346977304) (lf 124805575901210) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2007221) (lf 8191147083631627206676) (lf 2007221) (lf 2007221))) (node (node (lf 87650737709102135901454371) (lf 14362001413) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216672815) (lf 123159932829786) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 140749300523056) (lf 6510288929) (lf 6510288929)) (node (lf 14093884496544902398014) (lf 7674701301061115166742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550758563) (lf 1026915279751987244) (lf 12550758563) (lf 12550758563)) (node (lf 5167996995) (lf 1144034160575987790) (lf 5167996995) (lf 5167996995)) (node (lf 15638257893) (lf 140753059471464) (lf 15638257893) (lf 15638257893)) (node (lf 3293467) (lf 8560118000500578123808) (lf 3293467) (lf 3293467)))) (node (node (node (lf 909820592747806859) (lf 3490133) (lf 8191237171017337569328) (lf 909820592747806859)) (node (lf 3959857203) (lf 7822338320538517733428) (lf 3959857203) (lf 3959857203)) (node (lf 5704818709) (lf 1022413881966198798) (lf 5704818709) (lf 5704818709)) (node (lf 132507057856689) (lf 1153024868229808142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797333) (lf 3441021) (lf 1153035866970128452) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 9298077849736501100602) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 1022418281220735008) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023639) (lf 8191237155624174780436) (lf 2023639) (lf 2023639))) (node (node (lf 125906229436579) (lf 1080976068271767559) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570650179) (lf 138553901154406) (lf 5570650179) (lf 5570650179)) (node (lf 1153045214564843680) (lf 1022425979681292348) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249067249) (lf 1153043560464629782) (lf 17249067249) (lf 17249067249))) (node (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9298140914424935563348) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 7674566187574735667212) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227943) (lf 8191291205416773091360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 81605370723237347941498886) (lf 3244383) (lf 8191210153817619808312) (lf 81605370723237347941498886)) (node (lf 33538930286613) (lf 7896044233139708969014) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 1022407285298987028) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007735) (lf 6493929535256949604372) (lf 1007735) (lf 1007735))) (node (node (lf 103364831641740) (lf 981879282806915077) (lf 1153049061915164752) (lf 103364831641740)) (node (lf 34638576115739) (lf 117661435084876) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 846766896543399972) (lf 1826911) (lf 1826911)) (node (lf 16443580633) (lf 738672804676976662) (lf 16443580633) (lf 16443580633))) (node (node (lf 100617059360931) (lf 8855220876281263800364) (lf 100617059360931) (lf 100617059360931)) (node (lf 15369543875) (lf 9298113888429124780108) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 140750239850558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 936849882931986458) (lf 3227913) (lf 3227913))) (node (node (lf 8707709976289488486540) (lf 131953073193006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 9372026971011221946454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389533805) (lf 7674728317161321299980) (lf 8389533805) (lf 8389533805)) (node (lf 3375413) (lf 1153018272636338212) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 8191201135623248773156) (lf 90119)) (node (lf 34637904994343) (lf 8265060175009817395246) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 9298167939321234718810) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 1153030365653811212) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3514795) (lf 7674737348549831868472) (lf 2214731791)) (node (lf 103916265447603) (lf 119858981978166) (lf 103916265447603) (lf 103916265447603)) (node (lf 47834326425623) (lf 1022421578950361108) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 8559964871516177481748) (lf 679987) (lf 679987))) (node (node (lf 103364831641740) (lf 1080958476085460999) (lf 103364831641740) (lf 103364831641740)) (node (lf 94905178115550791936065562) (lf 131955086458956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 1022431475628900388) (lf 69825498701911) (lf 69825498701911)) (node (lf 17248755897) (lf 1044917583901573142) (lf 17248755897) (lf 17248755897))) (node (node (lf 126455515504802) (lf 8855247897879028072492) (lf 126455515504802) (lf 126455515504802)) (node (lf 15369609413) (lf 9298140910026889052236) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041039229092) (lf 972885278296047684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 140750105313306) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106663500726410) (lf 3309887) (lf 8191201136722760400934) (lf 106663500726410)) (node (lf 96218744414351) (lf 9298122879135705120814) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078755344) (lf 138001326563388) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8523751535) (lf 7674521152677973508110) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 3309929) (lf 8191246184813662093372) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1080963973643878454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 846759199962005526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 7231862348601457147924) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1144014369366392839) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 126458065109076) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 846773493613166640) (lf 17114587355) (lf 17114587355)) (node (lf 2072701) (lf 7969786155846221561878) (lf 2072701) (lf 2072701))) (node (node (lf 3959791659) (lf 138550008840236) (lf 3959791659) (lf 3959791659)) (node (lf 1777863) (lf 1135023662652096590) (lf 1777863) (lf 1777863)) (node (lf 9076843046387410583718) (lf 1044959922079203408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 6789194540624220913696) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335897) (lf 3490125) (lf 7674674293757002055728) (lf 335897)) (node (lf 11215841098488869093392) (lf 12080234548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1022431474018287628) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913457) (lf 6936768483318561112078) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546404981246148614) (lf 3391859) (lf 8191291221909447508030) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 112162668904506) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272279) (lf 124807320944666) (lf 15101272279) (lf 15101272279)) (node (lf 16443547829) (lf 1153022669609173012) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013854883) (lf 15033171975) (lf 12013854883) (lf 12013854883)) (node (lf 12819325111) (lf 139652607492186) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490649) (lf 882806688678707256) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358887647) (lf 8191237156723686408214) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 33538124898341) (lf 8265096202707324796972) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107521035) (lf 1144037459110920270) (lf 6107521035) (lf 6107521035)) (node (lf 1908965) (lf 7674512144379207122956) (lf 1908965) (lf 1908965)) (node (lf 3293473) (lf 1153024869437767712) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9887797121270128132100) (lf 3178841) (lf 7969930285327948841008) (lf 9887797121270128132100)) (node (lf 12148170915) (lf 9298077846437966217268) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1022424877082640398) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419117745) (lf 8191237152325639897102) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5973155865) (lf 3383707) (lf 7969930297422576746566) (lf 5973155865)) (node (lf 31339772813337) (lf 1135009369000886330) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510305365) (lf 882793494539173920) (lf 6510305365) (lf 6510305365)) (node (lf 16577781975) (lf 1153030366190682132) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026919682631049378) (lf 1080987063388209157) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14161600707) (lf 981896874993238092) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 999902478013808700) (lf 811075) (lf 811075)) (node (lf 141304224686305) (lf 999889283538255898) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 130304007577765) (lf 9297969756748374245422) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167947789) (lf 9371954912317672259668) (lf 5167947789) (lf 5167947789)) (node (lf 1941675) (lf 7305703363693911605260) (lf 1941675) (lf 1941675)) (node (lf 3440941) (lf 1153040262600785952) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 8191246171619522560036) (lf 155659)) (node (lf 91277957943850287122169894) (lf 1008901980485697582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 9298239996915272777818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 8191327223218675843084) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 3457381) (lf 8560226100085774745656) (lf 3288473613)) (node (lf 103915996995733) (lf 131953610063926) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038389123694614) (lf 1022431474555158548) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 972858889278275604) (lf 2007267) (lf 2007267))) (node (node (lf 12819112079) (lf 837765192095219719) (lf 12819112079) (lf 12819112079)) (node (lf 1126004373065261226) (lf 14362001486) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 69825364451407) (lf 140752723410980) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153056760913395896) (lf 7969714098252183502870) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 2751782949) (lf 837764093925867564) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 8855446073854818779212) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1130525565414785092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 999907975236206618) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3195205) (lf 1153025969352065062) (lf 565253)) (node (lf 7010555477762724118670) (lf 8412724199592309817390) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079633) (lf 124803965206540) (lf 16175079633) (lf 16175079633)) (node (lf 7449927759) (lf 6493974567954688507918) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 3441003) (lf 8560226102284798001212) (lf 1220629)) (node (lf 65425170178103) (lf 9371900852629469298742) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061472918) (lf 1022425977131155478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 7674593213570546450452) (lf 8389566517) (lf 8389566517))) (node (node (lf 158336117121040) (lf 1144016568389681159) (lf 158336117121040) (lf 158336117121040)) (node (lf 16980091061) (lf 119861129461846) (lf 16980091061) (lf 16980091061)) (node (lf 6510338137) (lf 1022425978875985968) (lf 6510338137) (lf 6510338137)) (node (lf 9445872513900345131196) (lf 8191183113528157863958) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745468587) (lf 8265060173910305767468) (lf 11745468587) (lf 11745468587)) (node (lf 1908933) (lf 1135024762163740750) (lf 1908933) (lf 1908933)) (node (lf 57731273498665) (lf 140754334384208) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277079) (lf 7969786161343779700768) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812045835) (lf 3457359) (lf 7969840213335401267248) (lf 1812045835)) (node (lf 11879694508) (lf 123157382692916) (lf 11879694508) (lf 11879694508)) (node (lf 14698569875) (lf 140752723214348) (lf 14698569875) (lf 14698569875)) (node (lf 111225344864161882050265136) (lf 8191147080333092323342) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118209782145171) (lf 3252619) (lf 1153040264614051902) (lf 118209782145171)) (node (lf 105015642841239) (lf 119859250413626) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777877) (lf 124808529051674) (lf 1777877) (lf 1777877)) (node (lf 8523800663) (lf 7969840197942238478356) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 16107044869) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 138553498501216) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 1022439173552586808) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881521099734106334) (lf 7969930271034297679894) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 33538124849165) (lf 9298140892434703007788) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 1144046255204073550) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 7674521151578461880332) (lf 893003) (lf 893003)) (node (lf 3178789) (lf 8560145022098342395936) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552835723) (lf 3293529) (lf 8191327243009885143088) (lf 112711552835723)) (node (lf 12282388627) (lf 8265123228703135580212) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 1022439170734014478) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107209818288) (lf 7969930266636251168782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064574753816586) (lf 3506559) (lf 1153040265150922822) (lf 1270064574753816586)) (node (lf 1405154423310975000) (lf 8265105217603160948794) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8389353557) (lf 1022435873407041568) (lf 8389353557) (lf 8389353557)) (node (lf 17249001689) (lf 1153035863748902932) (lf 17249001689) (lf 17249001689))) (node (node (lf 30239724199971) (lf 1135039055815114757) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042086981) (lf 1080976068271784012) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 140754334220348) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 140748628738074) (lf 3195139) (lf 3195139))) (node (node (lf 103915460010125) (lf 11677581358) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 8855419057754612645974) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 1153018271025725452) (lf 1859787) (lf 1859787)) (node (lf 3457327) (lf 6494001601647080685604) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 1153040262869221412) (lf 548899)) (node (lf 105015240155307) (lf 1144009971320078382) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434573) (lf 8855473106447699329120) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 6493920524759159963662) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 3408231) (lf 1153049060304551992) (lf 5436219409)) (node (lf 101716973625493) (lf 8043699250522946633782) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1044959918052671508) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 6789122476433113088020) (lf 2023651) (lf 2023651))) (node (node (lf 14966513807) (lf 12080021509) (lf 14966513807) (lf 14966513807)) (node (lf 33539064504365) (lf 15435874382) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 1022421580158320678) (lf 123710025195735) (lf 123710025195735)) (node (lf 1024123) (lf 8191093041535610290198) (lf 1024123) (lf 1024123))) (node (node (lf 3288670245) (lf 11543363628) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504384708614) (lf 9298185946023162839116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777063) (lf 1022431477910601798) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260687) (lf 999917870841004058) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3342661) (lf 1153030367398641702) (lf 581639)) (node (lf 8781505959783715618958) (lf 9298185929530488422446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 1022413881831981068) (lf 6107603027) (lf 6107603027)) (node (lf 7449731119) (lf 1153009475066789902) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981059645284720644) (lf 3285391) (lf 1153040264479834172) (lf 10182981059645284720644)) (node (lf 34638307581975) (lf 8855419040162426601526) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 1130525562327777302) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072821) (lf 7305703368091958116372) (lf 2072821) (lf 2072821))) (node (node (lf 1335331) (lf 638983) (lf 1335331) (lf 1335331)) (node (lf 34638576148527) (lf 131955757547606) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 1044959919931719728) (lf 53332690018337) (lf 53332690018337)) (node (lf 69826975227967) (lf 7969840199041750106134) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11745452195) (lf 9371864818334892130348) (lf 11745452195) (lf 11745452195)) (node (lf 1044953874766020804) (lf 1035947767908483150) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1621357445551800360) (lf 140752723837016) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3195163) (lf 7674674284960909033504) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13624254603) (lf 3244369) (lf 8191210149419573297200) (lf 13624254603)) (node (lf 16107577516) (lf 138550545711156) (lf 16107577516) (lf 16107577516)) (node (lf 5973385285) (lf 1022405085873045518) (lf 5973385285) (lf 5973385285)) (node (lf 141303419363505) (lf 1153022669206519822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214797335) (lf 3375485) (lf 8191246189211708604484) (lf 2214797335)) (node (lf 135801968320663) (lf 131953878499386) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107521051) (lf 1022407286104293408) (lf 6107521051) (lf 6107521051)) (node (lf 7986667575) (lf 8191210134026410508308) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414894044227608580) (lf 17046683653) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 138553766936676) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564909264) (lf 882808887701962812) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 17249067261) (lf 8560262110191096102934) (lf 17249067261) (lf 17249067261))) (node (node (lf 90673421238057828838834188) (lf 8855464070661142249516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448843) (lf 9298122900026426048596) (lf 5436448843) (lf 5436448843)) (node (lf 811051) (lf 792710503452590092) (lf 811051) (lf 811051)) (node (lf 3309861) (lf 7674737335355692335136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43433863553039) (lf 3473755) (lf 7674692312553558081592) (lf 43433863553039)) (node (lf 1482805) (lf 8486529193584326639668) (lf 1482805) (lf 1482805)) (node (lf 1098997070629994644) (lf 1022399588717477908) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 958563) (lf 1153043559927758862) (lf 958563) (lf 958563))) (node (node (lf 12684894357) (lf 918828887084204037) (lf 8560262142076933308496) (lf 12684894357)) (node (lf 34638710399003) (lf 9372080998813587701818) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402701) (lf 1022408385884373028) (lf 8389402701) (lf 8389402701)) (node (lf 17248985321) (lf 8560289130689348747284) (lf 17248985321) (lf 17248985321))) (node (node (lf 88859811120682653817520134) (lf 7822203208151649861676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 8043735291414593568844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304280644) (lf 1022435875420307518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 936845484885409818) (lf 3383707) (lf 3383707))) (node (node (lf 6936768500368374268044) (lf 123156980039726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 9371954913417183887446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023323630321834) (lf 8191201122429109239820) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260721) (lf 7969786163542802956324) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 8560081975002093977638) (lf 1597579)) (node (lf 131403519221927) (lf 8486457132691753697326) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 9298194966416557129828) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484269) (lf 675618011176157198) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570207763) (lf 3178857) (lf 1153025970828460092) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 9298077847537477845046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1022407285433204758) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 8560009907512451268628) (lf 2056403) (lf 2056403))) (node (node (lf 122056529330318) (lf 837769590141796359) (lf 122056529330318) (lf 122056529330318)) (node (lf 1423171021246464044) (lf 117661971955796) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101321431) (lf 1022431475763118118) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 8191102048734865047574) (lf 2072827) (lf 2072827))) (node (node (lf 7046832169) (lf 123156845821996) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 9372081008709192351820) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1044959921408114758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195157) (lf 8191093047033168429088) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3260743) (lf 1153040263003439142) (lf 335879)) (node (lf 62125695688745) (lf 7527091336166825705524) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 1022421578413490188) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 8191102044336818536462) (lf 17114718439) (lf 17114718439))) (node (node (lf 116560313360530) (lf 3457393) (lf 7674728344649111994430) (lf 116560313360530)) (node (lf 101717107957927) (lf 8486529194683838267446) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346960920) (lf 124805710135322) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 16980549861) (lf 1153018271562596372) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 14362001415) (lf 11208532131) (lf 11208532131)) (node (lf 1432179320012849198) (lf 125358956118106) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6510223393) (lf 140754334122032) (lf 6510223393) (lf 6510223393)) (node (lf 14093884496544365527102) (lf 8191210135125922136086) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550758539) (lf 1035922479140945964) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 1026943867054456910) (lf 6107537483) (lf 6107537483)) (node (lf 16175145191) (lf 6493893502061884063756) (lf 16175145191) (lf 16175145191)) (node (lf 3178785) (lf 1153022670414479392) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155085) (lf 3408215) (lf 1153029268558086192) (lf 1155085)) (node (lf 3557187619) (lf 8043699249423435006004) (lf 3557187619) (lf 3557187619)) (node (lf 102762974708232082422267924) (lf 846754801915494414) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419347153) (lf 8560145012202737745934) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 3473789) (lf 8191327254005001420868) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 981886979388588090) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 137453853434066) (lf 846764697520144416) (lf 137453853434066) (lf 137453853434066)) (node (lf 2023607) (lf 8560172037099036901396) (lf 2023607) (lf 2023607))) (node (node (lf 125906229502117) (lf 131948912164871) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 139653412798566) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214162190496) (lf 936852083230507068) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 17249067233) (lf 1153049058022850582) (lf 17249067233) (lf 17249067233))) (node (node (lf 103915460059301) (lf 810743595673223214) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 8412724220483030745172) (lf 5436448837) (lf 5436448837)) (node (lf 1958125) (lf 7674584201973245181964) (lf 1958125) (lf 1958125)) (node (lf 3260711) (lf 8560226086891635212320) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9961593105863934074886) (lf 3277151) (lf 8560145035292481929272) (lf 9961593105863934074886)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1022408384810631188) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 6789077440436839301140) (lf 974947) (lf 974947))) (node (node (lf 10738630796) (lf 1026915279751708677) (lf 1153043564893814872) (lf 10738630796)) (node (lf 34638576050203) (lf 119860458373196) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1022420480512458788) (lf 53332690034775) (lf 53332690034775)) (node (lf 16443580601) (lf 792716001010728982) (lf 16443580601) (lf 16443580601))) (node (node (lf 127005338427555) (lf 9297942734051098345516) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747289283) (lf 9371900864724097204300) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132901) (lf 140754334236734) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 999900278654697498) (lf 3260681) (lf 3260681))) (node (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 9372081014206750490710) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194637) (lf 8191237151226128269324) (lf 7584194637) (lf 7584194637)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 1153024869706203172) (lf 155655)) (node (lf 26941189316623) (lf 9298077843139431333934) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 9371954915616207143002) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 8191291194421656813580) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 3375461) (lf 8191246182614638837816) (lf 3288473615)) (node (lf 101716973740197) (lf 123157516910646) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 882786897469407252) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 792714901499101204) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805764239) (lf 1144008871808172037) (lf 10805764239) (lf 10805764239)) (node (lf 105016045559987) (lf 138552156323916) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701903) (lf 1022435873675477028) (lf 69825498701903) (lf 69825498701903)) (node (lf 15638143161) (lf 6493974572352735019030) (lf 15638143161) (lf 15638143161))) (node (node (lf 126456052375714) (lf 100067101294636) (lf 126456052375714) (lf 126456052375714)) (node (lf 15369674949) (lf 9371927886321861476428) (lf 15369674949) (lf 15369674949)) (node (lf 9003056068993060733092) (lf 1022435875822960708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 936853181466918938) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3350935) (lf 1153024869840420902) (lf 106501)) (node (lf 105015105872015) (lf 8265123225404600696878) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 1022395190134030348) (lf 15101206733) (lf 15101206733)) (node (lf 7584211023) (lf 8191029986742780477454) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3342697) (lf 1153030368875036732) (lf 12013723795)) (node (lf 1499191) (lf 1135007169977630774) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1022420479572934678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 7674584206371291693076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 158331889188880) (lf 12482723845) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100906021037) (lf 131955623329876) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587351) (lf 1022420481317765168) (lf 17114587351) (lf 17114587351)) (node (lf 8389566525) (lf 8191147084731138834454) (lf 8389566525) (lf 8389566525))) (node (node (lf 3959808043) (lf 139649520484396) (lf 3959808043) (lf 3959808043)) (node (lf 1908935) (lf 981902372551442510) (lf 1908935) (lf 1908935)) (node (lf 9076870067985174806694) (lf 140751447810128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 7010555469509138186272) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740061028098951397380) (lf 3359055) (lf 8191183127821809025072) (lf 9740061028098951397380)) (node (lf 91882494582086001678942224) (lf 116560312827956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 7305703364793423233038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777044238889312262) (lf 3424627) (lf 8560226103384309628990) (lf 10256777044238889312262)) (node (lf 101717107859607) (lf 12482887738) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777879) (lf 107758783856666) (lf 1777879) (lf 1777879)) (node (lf 16443416757) (lf 7010609506107596963860) (lf 16443416757) (lf 16443416757))) (node (node (lf 8338730055520019054755) (lf 15301640197) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 125359358771296) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345490641) (lf 1022424879901212728) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 7674737329858134196246) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 33538393350181) (lf 9298113870836938735660) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 1135032458745249870) (lf 13758980291) (lf 13758980291)) (node (lf 1974505) (lf 8191020978444014092300) (lf 1974505) (lf 1974505)) (node (lf 3326241) (lf 7674701306558673305632) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9887797121270329483268) (lf 3211609) (lf 8191291214212866113584) (lf 9887797121270329483268)) (node (lf 12148170899) (lf 981883680853704756) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 1022425976594284558) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445818464107210014928) (lf 1153029266276384782) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738707987) (lf 3408255) (lf 8191291226307494019142) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 8412670162993851039802) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305357) (lf 1022424878290599968) (lf 6510305357) (lf 6510305357)) (node (lf 16577781943) (lf 7969930269934786052116) (lf 16577781943) (lf 16577781943))) (node (node (lf 125356406571173) (lf 1080987063388209159) (lf 125356406571173) (lf 125356406571173)) (node (lf 14161633475) (lf 1008918473160114252) (lf 14161633475) (lf 14161633475)) (node (lf 811043) (lf 1022439173821022268) (lf 811043) (lf 811043)) (node (lf 17248952545) (lf 1044925280483049498) (lf 17248952545) (lf 17248952545))) (node (node (lf 103915728511117) (lf 100067235512366) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 9371981933915436531796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958115) (lf 7674638245168773726220) (lf 1958115) (lf 1958115)) (node (lf 3457325) (lf 8560289137286418513952) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 8560226089090658467876) (lf 286731)) (node (lf 91277957943850287122169870) (lf 1035923578652573742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 9372081016405773746266) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 1153040261258608652) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 3506533) (lf 1153035866164822072) (lf 5435957261)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 1022435872601735188) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 1044916484389945364) (lf 2007251) (lf 2007251))) (node (node (lf 14966595727) (lf 11677319173) (lf 14966595727) (lf 14966595727)) (node (lf 1126003273486450858) (lf 14630469710) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 69825364418639) (lf 1022413883576811558) (lf 69825364418639) (lf 69825364418639)) (node (lf 1108019664322756792) (lf 8191075027137100775446) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3288670247) (lf 7822257251347178405932) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 9298167931624653324364) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 1044942872669610052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 972891874627551258) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3227973) (lf 8191237165519779430438) (lf 122887)) (node (lf 8781505959783715651750) (lf 8486511175887282241582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429430988) (lf 1022405085738827788) (lf 131956429430988) (lf 131956429430988)) (node (lf 7449927727) (lf 7674566188674247294990) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 3457387) (lf 1153035866433257532) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 8486466144289054965814) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1022431474689376278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 8560036929110215540756) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297089471455625232) (lf 13690830853) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091053) (lf 123159664394326) (lf 16980091053) (lf 16980091053)) (node (lf 6510338129) (lf 1022431476434206768) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609606975676) (lf 8560117995003019984918) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11611234467) (lf 8486421102795223040044) (lf 11611234467) (lf 11611234467)) (node (lf 1777873) (lf 1144031961552699470) (lf 1777873) (lf 1777873)) (node (lf 62129454243881) (lf 1022439175700070488) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293463) (lf 8191147090228696973344) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1812062219) (lf 3490127) (lf 8191201142220318539824) (lf 1812062219)) (node (lf 131953275027628) (lf 125356405981236) (lf 131953275027628) (lf 131953275027628)) (node (lf 8043744303020015894674) (lf 1022398488803180558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510795824) (lf 1153018271159943182) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429905047) (lf 3449251) (lf 1153043563148984382) (lf 14429905047)) (node (lf 100617327796375) (lf 123157785346106) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 124809065988122) (lf 1843417) (lf 1843417)) (node (lf 8523800631) (lf 8560136008302017871892) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 16107044871) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 139653010145376) (lf 12819292335) (lf 12819292335)) (node (lf 123709622460577) (lf 1044959920468590648) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445881521099734106302) (lf 8191291199919214952470) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 59927477723173) (lf 8486511174787770613804) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698504331) (lf 1144052852273938510) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 8191029985643268849676) (lf 892971) (lf 892971)) (node (lf 3195173) (lf 7674728328156437577760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13758734477) (lf 3342681) (lf 1153040263674527792) (lf 13758734477)) (node (lf 12550824099) (lf 8412724202890844700724) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109332) (lf 1044959917650018318) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818464106941382832) (lf 8560226076996030562318) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1270064576834265106) (lf 3539327) (lf 1153043563685855302) (lf 1270064576834265106)) (node (lf 12416639157) (lf 8265123232001670463546) (lf 12416639157) (lf 12416639157)) (node (lf 8389353549) (lf 1022439171941974048) (lf 8389353549) (lf 8389353549)) (node (lf 17249001657) (lf 8191327227616722354196) (lf 17249001657) (lf 17249001657))) (node (node (lf 56628540203047) (lf 1144046255204073479) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868503918561476612) (lf 1135019264605536332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859747) (lf 1022424880303865918) (lf 1859747) (lf 1859747)) (node (lf 3260675) (lf 828759092217905178) (lf 3260675) (lf 3260675))) (node (node (lf 130304812884133) (lf 116559910174766) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 9298140915524447191126) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 7674674273965792755724) (lf 1859755) (lf 1859755)) (node (lf 3178801) (lf 6789194542823244169252) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1153049058962374692) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 8043735274921919152174) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 9298194964217533874272) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676941) (lf 7674512145478718750734) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 3424615) (lf 7674701321951836094524) (lf 1204243)) (node (lf 134702591025301) (lf 8265060179407863906358) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631495) (lf 140752723279892) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 7231844334202947633172) (lf 2023635) (lf 2023635))) (node (node (lf 14966841495) (lf 12080021511) (lf 14966841495) (lf 14966841495)) (node (lf 68723570860085) (lf 16107044942) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862875) (lf 882796793074057254) (lf 140202833862875) (lf 140202833862875)) (node (lf 1040507) (lf 8560027923010472411158) (lf 1040507) (lf 1040507))) (node (node (lf 3825541157) (lf 116559775957036) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504854511622) (lf 9298194953222417596492) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805324288167) (lf 1022435875957178438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293455) (lf 140753058463770) (lf 3293455) (lf 3293455)))) (node (node (node (lf 57349) (lf 3162439) (lf 8560226090190170095654) (lf 57349)) (node (lf 8781505959233624260750) (lf 8855473078959908634670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1022418279878557708) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 6493992582353198022670) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 3375473) (lf 8560289152679581302844) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 9298140897932261146678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565912) (lf 1044959918186889238) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2007269) (lf 7674638249566820237332) (lf 2007269) (lf 2007269))) (node (node (lf 2617548835) (lf 14227767301) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 138552827412566) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 140749300326448) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902529118) (lf 8191201127926667378710) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550791339) (lf 981879282807193644) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1080983764853276750) (lf 1663051) (lf 1663051)) (node (lf 1621357445551783976) (lf 1044959923018727518) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3244315) (lf 7969822190140798730272) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11476787339) (lf 3260753) (lf 1153025970023153712) (lf 11476787339)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 1022407284896333838) (lf 5973385237) (lf 5973385237)) (node (lf 132507191877809) (lf 7969840194643703595022) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410071) (lf 3391869) (lf 1153030369411907652) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 138550948364346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 1022408385615937568) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089207) (lf 8560145015501272629268) (lf 2089207) (lf 2089207))) (node (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196298414) (lf 139653278580836) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1013431976446263456) (lf 1022424880169648188) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141304359002353) (lf 1153040261929697302) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 97318390292645) (lf 8855473077860397006892) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 8265123246295321624660) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007659) (lf 936825693675929612) (lf 1007659) (lf 1007659)) (node (lf 3162407) (lf 8191246169420499304480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9961448974183116652550) (lf 3244381) (lf 1153024871048380472) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 8855464075059188760628) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 124804502077460) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 1153049057485979662) (lf 958547) (lf 958547))) (node (node (lf 12684894349) (lf 918828887084204039) (lf 1153040265822011472) (lf 12684894349)) (node (lf 33539064487963) (lf 13690847308) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389304397) (lf 1022413883442593828) (lf 8389304397) (lf 8389304397)) (node (lf 17248985305) (lf 1153043560330412052) (lf 17248985305) (lf 17248985305))) (node (node (lf 88859811120685952419553286) (lf 7895990184446622285868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 11953940565911115702276) (lf 8265096220299510841420) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 107598678076773038304280612) (lf 1130525565012131902) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 999895880608120858) (lf 3178761) (lf 3178761))) (node (node (lf 8707709976289488486564) (lf 125356003328046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1153024868095590412) (lf 1941613) (lf 1941613)) (node (lf 3309873) (lf 8191147092427720228900) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1153018272770555942) (lf 1335443)) (node (lf 105015240155279) (lf 9298113871936450363438) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632502292496) (lf 9372081023002843512934) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906480301) (lf 6493929531958414721038) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 3211625) (lf 7969876248729490063420) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 954863182198456374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1022408384944848918) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 1153009475469443092) (lf 2056371) (lf 2056371))) (node (node (lf 122058542678166) (lf 12214255621) (lf 122058542678166) (lf 122058542678166)) (node (lf 103916399665325) (lf 119860995244116) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603743) (lf 1022435873809694758) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 8560036930209727168534) (lf 2089211) (lf 2089211))) (node (node (lf 7046897705) (lf 125355869110316) (lf 7046897705) (lf 7046897705)) (node (lf 126458200121538) (lf 963886874261880910) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266394310) (lf 1022435876628267088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227925) (lf 8560027928508030550048) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204805) (lf 3293511) (lf 1153043561538371622) (lf 204805)) (node (lf 62125695688721) (lf 102266661453876) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698586323) (lf 882782499422896140) (lf 14698586323) (lf 14698586323)) (node (lf 16040911023) (lf 8560036925811680657422) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 3482023) (lf 8191246185913173721150) (lf 1237015)) (node (lf 101717107957911) (lf 9298194941127789690934) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 124806381305882) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980549845) (lf 7674674278363839266836) (lf 16980549845) (lf 16980549845))) (node (node (lf 11476967587) (lf 14630469637) (lf 11476967587) (lf 11476967587)) (node (lf 1432213954964701238) (lf 126458467762266) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332287299617) (lf 846777891659677752) (lf 53332287299617) (lf 53332287299617)) (node (lf 115457101795695841518534718) (lf 8560145016600784257046) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6862972516324592599178) (lf 1080958476085739564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996939) (lf 1035951066443415630) (lf 5167996939) (lf 5167996939)) (node (lf 1908967) (lf 7674485122781442850828) (lf 1908967) (lf 1908967)) (node (lf 3211553) (lf 7674692299359418548256) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9887652990688889487364) (lf 3424599) (lf 7674737344151785357360) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 8265060178308352278580) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 1022420479036063758) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419347121) (lf 1153025967741452302) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972893717) (lf 3506557) (lf 8560262135479863541828) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 1008908577555464250) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 137453853434058) (lf 1022420480244023328) (lf 137453853434058) (lf 137453853434058)) (node (lf 17114783975) (lf 1153029266679037972) (lf 17114783975) (lf 17114783975))) (node (node (lf 98967590576290) (lf 1026937269984591879) (lf 98967590576290) (lf 98967590576290)) (node (lf 13624713411) (lf 138554572243056) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1022431477239513148) (lf 1859683) (lf 1859683)) (node (lf 141304358904033) (lf 792721498568917018) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 95119232770189) (lf 8412526041208705155118) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 8486511196778003169364) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 8191093036038052151308) (lf 1941731) (lf 1941731)) (node (lf 3309863) (lf 1153035864554209312) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11745222795) (lf 3318163) (lf 7674728341350577111096) (lf 11745222795)) (node (lf 33538661720085) (lf 12214452278) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1022413882368851988) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 7674521155976508391444) (lf 974931) (lf 974931))) (node (node (lf 12617777300) (lf 1026915279751708679) (lf 1153049062452035672) (lf 12617777300)) (node (lf 32439015923739) (lf 123158993305676) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 1022421580024102948) (lf 53332690034767) (lf 53332690034767)) (node (lf 16443449529) (lf 882787994900316182) (lf 16443449529) (lf 16443449529))) (node (node (lf 127005875298467) (lf 98967589650476) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 8265105227498765598796) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 891820485003231300) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 1044936275599491098) (lf 3293449) (lf 3293449))) (node (node (lf 8707709976289488437388) (lf 139649654702126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139599) (lf 8412724223781565628506) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194605) (lf 1153029266142167052) (lf 7584194605) (lf 7584194605)) (node (lf 3473717) (lf 8560118002699601379364) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p38641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ea939c18d1a45493692680468623085c10f8310a4e3011c9268066a4df18e43a7526d8c6e1682935c56924d5225e44b88cf109549ae35b85c10b0549a626184a4a4cf22fc4465265899611c2931c62b0b1d1dee466877b008d1f1e42c8129104e1f1a912d225008d498635486010ac20a8414f8149062615dc394925f9116233c46d525d8432061292dc8650f4f23443d348c591b223143435259a4b2262c18b897ea4b30c6418d8a3e8efb1df40235257825248ce91987aaa4ab12f4058925390ce1e76469879ca4a313b4603524f89de2e42926d22f0ef1492e91a84bca4871f040984b7789d22dda5ebcbd709ee2e0a5bbc4ef09da2dda5fac09901852fc65f884fd09fe14045d74bf1a4862f142848bf497772fc42818bbaa49314142838ba6a48f2d3c922cb3b2487142c597524196762f6e2768b20970b2e145ed8b8f09d62f8a5edc4e509ce2dea5c2cc05170a13c45ed517384920bac40687f28f0b45cc3c2523f96c60ce44fe523da4622d8a561c6cb0da62b0a402c8cf100948ee3589239919e231e463868690d3233443452378f7a1e3e468878ea46b04a44349233919a1f02918cad7066e2a3a8cac6d1091246542c7485390a648be4698784a45b0ebc3844ba98a1614345d44803902e200a3bec77d016222d43d0522b897a45f6023917d10d548a60238425244b48943bd522790d2489646688548fa323343e851158c7608ca23ac71d222911b6236868f08e9483639084df09ba17a49065223a41213842fa844d089648860d981af00490d761b2835d08d5447e192911ea43f09c413791bea3971c7c32091caa43b1c7c36f863d0e9d486e38d8337110546263909188a4331c748c4485f919e217a90bc627082a176c424840aa42b221442752138c4a142c36691c4903f20a440f4899917e22628c7c71b066e463a471c8e3102a1ce638b87390d020c02908d14511a9483e3258239045d483634b8752908f239442351978ac6465a905c6cb0c561cda904c5ed0d421382903c38f0b1d4816348826f240711ac900c37d004947fe1e4843f09c147f6391910f061e444413791fb84e247023d9c8d10f6547e63e191f7a2fa011a887c7230be606ec0de910e91571f04406c8cd1019212645588d9109121b6436881190fe2042245c437091547d63088666a3e7189439b48af915e176a8f8c6390e9947be370874c91af1c8c26f84dd0be61a9418847718ee2235a8f6c4150c9d468e13491a28eeb1dd446a8728a3d706dc2fa51e9a37e17d28f3c38907e5478e30f91e2a3cb06c419291e380de07ea438c8e510e11cf638b873ca3c31afc39751df8c621cf289cc7232271220e367873a8ee71dcc44151dd8c4a1b3c39b51938e4609a48c951db8966122a8ecc72304d20d1418551d78882110c01251d58e460d343a951d38e46138a8e8c6e9019e0b82256c8b70c9d129e2568697094d473e31987170d9e0cec39c51cd8e2e1b2c31587388b27158c2c951cb86961d3a8e4c3510e9d471e2b5856f0309471688d873691531dd445485daa387176c46a88e5115147061e783cd004946fe1e583c7004946f639b9143a28621ca8ddc5ab0b2146e68ce88e8a36f15b42b7802489c7111429184e2a36b1b342878736908722fc42151b391ae236445c51b1a22e22da8d7c625235b1c5c39c51ab8ad21af430a8584a3531c8c18851a7828a09a40c551a5836e08ca8aec5690c3245728d1c6e9019e0b6a8d0c06f03f1467e8c388e2a33b233c44b519b834e08328ccc1a30476083288cd1190bb5465e1c78592a32b226445f8860a3270d14184519180de07f28c7c25f0601080e2e785d90c9e080c206518d886612228c5c4450dd2148c06784ae8e6f1c5c39b51898d7e1caa8c3c8e511a91fb645f87eca30b060c31f8186a307028405e5181830618fc8a6517f85d6011c407917d916a1df22cac26d0d4e02a416d421d8b2a08740c2517b80aa0fac0385179827a058a152c2c305e10a6e14d8691054945de06d809b015e04ac8bac79d22e7234c3df40f1888a1372077c0f1001a03ba8b8c08b024d028e05280a30d4d45be002800701d545b61318308a2d7098416d51098dce44228b4c6990d4a12927d8d1691f4a067c7d85169833606747dd51678ad6166c2fa5165827a05828b1c6bb053d458688383a122bf0e8c1f9515d8e4606c42fa515b83360b9a8acc1ad0c3e12761e485f4892f127424b86a69fd73fac3238fdea2af079c12a51559f5e1d247d9515385e2454635d82a2a29f03cc07b82a28f9f234c3e7514d827a061a41bc8d1106d452e099851f0ab1452646388cf1031451e21984b3091145164728814a2871dc44735141819e048a886d10d09c544862b086b10c0a448289fc0cf095144f608f821f023944ee2b48582a2730c2c18686910bca1cc289bc6e90d4d44d639083c909c144ce05d80fea2631c7430d83c90e621a3c270512f87561c22440d117110144b61bf8024a25715a41c48588a2531ab4304831b0e51449e38b873b0e7a19cc2e48728a24b239c40bc8d9102d448e12d8300a24305342bd511f83620c3288ec7170c66068c39c911b8bb6239c88cc8d91155445e47288e2a22b1afc39851138ee623b2888c4e10d4a0c3a887c4e1221b112c885c44d004944262b5863f0302169a883c363073d44163718752a207140c1dc838f0815) (ReplayFast.packedGroup 6 0x4bee36f863d0e994be630f806f07f14bde3599238a5eb20a442a52f38b521c22978c5a9071a167a977c5bb25cb167c2d285dd0c7e4b940c152ed887e11aa975d19f0e514ba631f859ea5cf05040af52e5827a1612971c0bb04ca480423952e18c7a1b7c1d283b30b3d4b7e21e846aa5bb05140c152db904e011a96cc6150d7a1caa2c1c5c50b050e1630b838522754b5e46288e6a4c3185493052d58d72133438652d38d6a4662968c1b1061d4b3e190830ea59b08cc11a81b5030d4b2e3fb8778a593064c3bd52ab836e0c2294ec14d2225472630b91c8a51f1de43fb8248a323180c8c84f419e8212048665271871211aa931c76d0f21498635e913aa4470e2421e84bf0d8611aa8f3c61723cd485e2f1872aa4271904903c6d70e99481630b86c323930e2489d48c9882623228ccc61b0e55465628a844509b546461b685749097212c897c85f0911448e0d188a6a2271ac4947511184e24812886c02724e1440e38a926097eb1c8491148e58e2e484a46cc3b9242d080e31a820291a715a495548d18ac64652467c7212219160e2b48582919b1b4490348cb8e464442464c62d2205230e2b19112917f1ba489748bd8e424a7245ac71f23910c46391831091671c6c89148b180622fd2457c56324c5228e31491989143187c8c848838e2e220a181c71b060515d62b08574815f00a4057458f8ac6163a0a8c02b02a1054e0158152829f00ac0a74375805a0dd21b8c02d06e10dbe016836e86e700b41b94063804e018a032c02700c9017e013805e80c3009c0304067804e019a062c0310189030e01880c2818f00c406340c18062030203bc02f00ed01ee017807a80f300bc03c407d805e01f20b9c03302e505d6019817482e300cc0b84179806605e205ac02901690dde016837682ab00ac0aa4177806605da059c029016502c601480b0872700d41c94395806a0e521c8c03507210e5e01a83968e771c5c39d45918ac61642444c8d911111f2e47287ca8eff23943bf489391ca224a00bc8b5002d20c645a88308fbb22d43ee47d3916a1f4a3c4c8b50f11221645a88a28feb22d43fa4795916a1e5242bc8b510ad20f645a883c90772334450482f919a20ba3edc8cd0fb51eae46687aa8f3f23343cf4829919a20ea09dc8290275200641488008fd320a43f44863910a218a42dc88510b521164428844914f22fc457488b917e22f23fec8cf0ff920d6467888a904f209c41a48a5904e229a437c82710dd216641388589083209c420487f90fe2292412c87f1049208643f88208fef21fc3fb47df90fe1f7a3eac87f0fa91db6469876c905b234c41647b591a61ed23b5c8d10ed521e646888789047234441147d791a21f5a343c8cb0d0d22b646486868f97230c34345db9166176a3e4c8b10bb51e0645685da82771f2c09d477f8f9204ea023c781008d1de63bf80468eef1de4023476f8eee011a00bc76f002d1db63b68016a377188c2b191ba90e7239c46c887309ad477e38b91de86031c6c18043058e360c1239fc7170e7d135e38c84d68aef15842bb45798ac215e22bdc5610af54a2638f9288a4df1c7c937526d8ad649b28f2c61f23c9447e391911ea3e31c7c8f851ef8e3e47ba8f0c71d23c146d631891b489c71c8427140f18e4203c28b6c72322d91d4638f87508e9f1c7c3a7474d8e3e1d323a9c71f0ea5441638f910489bf1c8426f44dd8e42137226dc72109b5138639084e08e5f1c7439741478ade051a1b4c56d06d1169e2b585a68b0b15a42c245878ad2161a2d2c56b0b49168e2b585a28b4315ac2d0459f8ad6167a184c72306110c2e391830a861b1c8c186430f8e460c3a894c715225116262b485888e631c74398472d8e3a1cb2395c71d0e554ab638a92aca3ff1c848ff526b8c1a49aa904c7212411212642485da8ed71dac00b52c7812202547da52c580b217d2961c047015e1e743bc52c1a082191c81c52bf96be27f411d89a4a57b1a9c05592b6a57717bc0de81bb0d4e111e223844900494ae67e290af0a7e42d295bc5ef256d495606f802d24a94ade2f6805b236d4ad616c811705b90f461b383d10032113a889c62b0b21213e889884ea5671a3434a87088427085410982d8a50715ac0c09282a56318140a681d0a55f09a41a291d0a55b1c6438b8c0ea55715bc2f7816303f14aa62b0856318394a9e1dc841308194a8e36586cd17f144be28e913e97e7397c103902c975b2fcc283850517592fce5e1850f17e5160e35b912f0b0549969519264a54b1b6c35c84c30e194a8e2838501177149965e1850d18091c4e35c92648e231c443448712a543133c2ae529f85e21c2a94ec6b9087e1a9a94dcb5b071e2cda94cc6b9099a1c223bac7150ee94a5e88b8886a52b158c31786d325294a4e30086a9034e0ce4949529582de1642949c63311c71c54471529181ba45fa947c561110e1fec2bb82810b520b8c385528d8d521804394c7150e514a2e2b59282a5131b5c93751cb8dae472a943c7ff0fcf22fc3f352858f6603aa891c1a722454a0e2de86d924d907660ec85f4a30f16f431b866891c71ca48c388e2909b22fc42648158a161cda3bac7751029495622c9254a5031c6c0d38335060149fe140888d911a22fc3ff527d9116233c3f2527b8bd619b293cc7ed1035231e4678431118d45268a48686a4ef053467e52758ae6)) (q (ReplayFast.packedGroup 6 0x12dc1b99483906221aaa40d479006a39ac1d38e77290239cc068801f0142386c01a8e6b0d760e8435b81631cce38e422c857312bd520601a8e6b006639041d38e7728f2034405086bb07421bfc35b8e1b1cce39548bc891b9c7209f42b9891aa8f300d473583a528f151ee24d84a30d4d51e60198e41006a39ac6398c7128f6126c25186a7059e05140c380351cd600cca3c8e40a8ff04bc3df879d015d51ee0198e41006a39aca3c803328f63902a3ec365073d51eea3d82d5058e1c32a3dc0d1003e061aa3cc5990b3a1c22a3bc13d02bd51d635f9198a037082c80d49df8d5a1aa44ef547384de06ec1844a018836105c50054718c2e0dfc2c4546f8c3e07f2802cdf5200a0724827546d8dde1be4353546b8792137aa34c5f3037606f446754678d9e46b2a32c01f02c5461e1269186a8c718dca30c5bd0ccd517e3ca87b8a6b30c8c9ac545d8dba0b6a338d2eb0e6d19be33885dd0cdd23362b188cca8b71a9488791a8a8b31d548cc545791ba222c3245455888a129240ac6cd1029514e3bd9242a8a31b749b3544f8772102a8e9d1d30be646a2a26c4170782102a9b3c72326cd512e88b920aa257207c47791ac8fe31b0c8954247833a023402f87f1048d5126046824500be1fc691787f0a88f46b42e98300a88b1b942cf544384d20c22a20c5d505fe2312a1fc8a7115950f628b874ca8771a5c1d68708a8730e3c8da850f11d621342055437871e2342a1ac2610d4d50ce31285fd08361922a18c1a5060150be280920aa85b16a411c864aa8570e249355429827a060a980c6a527f24c04187542786d60feaa12c889117123063f488c0a847099c05b829ea843185c2e2913aa83f07fc0fd815703660092a0ec43f2639506e2d58574a8331a5c38754178dba0bbc8b554158d5a0c5c3945413a3621cdaa08c38908e5503e2229134a663186499853418e464d02a06d1b10c914b7696e85a6938b0d4c06849c3938a50344e184e9138d503627284f3139927164e289cb09da274a378c6fb0de21a9aa05c20b02e150260428126a80f1c1c37f86f30b420b1ca02c0d1280702a405386a6a8030e449ffc8410f314ff631f822e87fb4fac3b743f587fa178c1fa47c781261f1c20f53fb84ca09ac17853f984de06ec18753f7815e4fd617393f390221e8a9f8c35901624f641b753ef8b1a05ca9f6c09324854fae3d380c0a7d317942f983f8a7cf48d425b53e5852a02f29f1c6c50b113d2642087b0922700d40188f48921b18f43a9490b9226243419b890aa7c303040098170a7bf10fc26e53dd8d121a5c23753db8bba17a41fc534d8c3e4d329d3c4d3274d4f6641387a49413282427e85031415282651184ff14114f5e3239100a7ab09849cd53d38dce18fc0c085a0a7a3178c2f981f6a79f1b0439842df87d20fbc2fa42d785be1a6416b53cd913222b29e5c79f0f254f2604c80b0a78f1e8c40882eca78b05040b153c3901a0bb29e0c0af001a017a9dfc6b70b094ef616582bf0d4d1e2e3ea878aa777026c058487d8f2a21f29dcc7a9276f1e7405853b589a64eaa9d9c09901621e6c3d388b0a76305d49d7c7d70f994ea602593a8a75b48bc3c85377815e4ddc06153a980f24ea43c853ab813e03b406187ab0f6d4ea69178060a74f013402f93a581da1ecc3c153a38d461a5416e47398e364e84453881b11d61ce29d0c67d0d064e7e8d6939da24a0c02363c6c701760584151539b8dba0b629ccd25914aa30064d2831515ad2f7e028807097b32d6c6008bdf09d22f62600c4f309da30029cbc4450951497e92f85748d031a041805395813e03029c9c087010a3eaa9c8c04f00f138b604980891c593a96014802d00563a929c7c18f02ed4e366cb8d1f0b1a36ca9c5c45701614e263bc887f0b6d4e1e30486ab0e514e160558024a70704dc0a7538183c605829bfc21f04994df63918269226d4dee348830ea6df09a49b75379815e4dde3ce87a8a6eb18cc39f532b84b24caa9b9c26905b54d0e0db9342a6e306648fb536984d20d1c9b4936aa68b180c9a2536f86864db60db91a894e329c4608814d13a14d5636e935490a706041704063811e10944298062a6d71b8c1a3874ea6d317ac8d4536784d21a9a9aac6bb26a94d960d0830ea6c705343588576a6c31a0439f535f862e22ca9aec6330e794d6e1309162a6b31b0439648b58dc6190445a535784d606129aac2ef0e194d4e2778b04a6a30984177829ca69f06b40fd534d835a17d29a5c14d05012756300860913a94d2636b934789961c229a2c36d0af54d0e190916ca6530c84994534184c64aec8b6531b81764c6a99fc3c10c6a103a99ec61726771b1489d52ef8d6e4bba99cc60717194cde36b8750a66b01440124a378c6628da999c2590d5a4caa998c15d0b094cbe8dc9294a65b1b942d0532b8ac61b4c91c532984c60c2a891c63522454c9e36380bb08e14c960de830ca64716a42d053218f9623528fcd1f9024d476e21991daa63f17cc0fd531d8d8e02ec237531b8d8e0a7a98cc37d08d54c5e03780bb02094c56131829ea5a30c9496853138aa615347f041ef83de17d2988c79d0eed4c3e1918730a61b0f2497c530b8c3a4c261978730a44b48942105139865244e2983c06f07f54c160d8916ca60706ec980c1bd23ad4bfe05d846ca5fb055c0fb52ef8db24bba8e4c5bb2391) (q (ReplayFast.packedGroup 6 0x55e623e9578ab9b006c03855cb8306007c06855c9806203643bd533b82be4cec0b055c7832615cc09b8150aa0f0204a8392c4ab8b1b642cf407b802201eaae1c1b904564b12ae0c4c5094d16062c08162a717026c06f938aab7f067c072877aab7b4594a3b86c5070956ee309866aab7311f429984baab6f039425e55b5805a20bc3bd800b06dd56ce13e80b4ab63116ca8255af87ca4ea23eac20729f51f163ea87c4ab5b1fd43e155ab84ca0092401c25f0572200c18055a988aa0f74a41d48306dd569e3ad91f0ab4b19041aa874eab471a3c34b870cab431a8434a83a3094908d63079218845b08d42f5822cab3f18a4107467b8cfa19ec2ed559d868a4ca2acdc5bb27a51af630a86bcab331794398559791de1cf2acac6ad0ce14aae13492aaa83717e4a0d4881a3e622042a055938bf65052ac8c6370b3d563e1c785ab11a156361d583f2ab1714943a8558981da1ecc3cd53b981324ee2ac3c11109bd0b161ac840105894f2606993c8ab0b47dc43584baab07024ca2955818c1a16125e9c57317a555fe025957e8fe3185c3f853b5809a4ed2abfc08300c155f626980ec83bf077c2fa557b86b20e42abcc401072155de297957589a61442ab9c13702e155c63d4922f09ce01823c2c78500c155be0278bd6aa5b0354a96556d87c64ea2ab5c6f30dfe028aab4c3d300c1559e3e18128aacb190c21755638dee1bb4a0155618a7a04a20ffc27d05d907d60fa85e503fd03160628f490729557e29f812ea76f12e49db8866aabb165c0c35483a90612da5bbc39516ee0dcaaadc15f1caa058aa53d4a7024d15fe35d857eaab3550c057487d8a7604c2289c089080a14bc269807910fa144aaabc08f07be0182aaac04d00c154fe06d953eaaa7035492b80c2aaa310fc27054dd90221eba9dcc0d327725372aa7c2c705e1553604183df080a4ea2aa5c04b2a93020c03c5547824e22ac17555458162550e3ce95418f7e049a944c75b251154fe04c9504aa7b0f741b742c5890e0e4215dc2c505761a9aa9dc349297554d6917882d2a6954e63718750aa6f4ef4068553587ca0dbc0088060aa6700d43bd4273828209caa98c401083d54be1f28060aa5b00c48fc4287850e058a14bc0bd05120a5c353552b806a54a6016945280ab036c9dd405380a601542fa5527805204c43df87c10f3a1dec00380b090db12f443682ecaa4b101403c5523841601da5ebc40300f11df6014877c970b0fbc5ef4b77905a20e25bac3610715088e1118b8517ae13cc27a8b7484472ddc5c24217842e088c2fa53f18136116c9f855218902030a3c5c3e900aa01c2032c0650f164e0aa8fc09b04fa02baa63c191298d547629d951b88ae4f9a2bfc57f22f15466019858d0ef2545e3ef8174aa2b00ac06c803126e1544e06a809f24ae0302a88c0b124a612daa87c39f003a0202a86c18d026e054aa85c43d09861ae423853b381a64eca001c83d23ee000c1c855098c220feaa83c057042e0202a82c12922ea02c2a81c21b2a030614a7fc01b010153f601691f6a9f7013c03b54f9890232daa7bc889112953d62b98bdca9e7497416d8186a9cf17bca7354f185de5262a77c05b00fe094aa76cacf29d70cdc54354e9810a31a2a73d49903f953963238ceaa9c731e406f8ceca61318743469308a9c309ec06e80aea9bf034ca6ec0990181536e34a86a3021a041c17054c785520b9a939d4c724e6342aa6cc27f2705535e07180db191d53561638186a9a71e8405854d18116533e026805ea99b02540438c68a997043c11b4a6b84fe29aaa64d4c9190609e463d54c984f609f467e54c78332064c67a54c5805a00ac68054c38116024c62253c18ef61ddc3c3879d27815306014802d191152fe14a9498a97b00cc0178c58a977014404054b9a97234d40c78d22a97306740c98d0ea96f36bc6768cef0a6633aa6d7cdaf1b3e14d46d14daf8a7e14dc6d754b58f5a030aa59cc8b090231d292ac09b24a952c6453881b06092e7e200847d173d52be06c847f295b030c92d84b6a957291c527836d148552a6045804d00be1e163c28128a94f4fac3de54a58ae6339aa51c0d50185528601a80311959527e22d8a6aa93b14f46d2548fa936523c676549b8a7a14ec6cf54998ad215bc0b1549788360db46c154959b2611646da549399ce1164676549190fe1de2a47c53919d5258e08382da92c315a42b5896112c616ac4b3548d8b8e199aa45c6950d1a52261d8922ca90f0e9438454858d6215cc14054819b3236bc2408cb2a8f3045411b5407849619a2998c32f0d7b1af439852d58d8a4cc2576c50b0a022bb28becaeb0a0a2bba37dc0310df638aa639d17d096d246e2ee85e504651bee6398c71006a00cc7358e410df616642cd859d12361c243858493280d38e60a282728df71bec0198e411c720b5416392d49ccf45e4a3b8e558c3244ea71cc0331c8200d47358c7318e2061c00f8145123651ec068491b8d721bea48cc49301a11beea3c86bb00663904a4082c71caa51e401a8e6b2306386c48c8e7307421adc37d8e6722f2246c73b4919a306386c0198e4129020b1c72a947912321164a428e66923300cc720891904fa38e435b9178a90b00d41d08e6aa90300d47359481092639cc24f8e7508ee00cc720839b074e0e8c1d0914d1cee39c47338e390a6615cc22a800b0076) (ReplayFast.packedGroup 6 0x1a9ab73c35324195b9640b868322315b8e222852109b55b8631883b90e715b7e31992eaa2830d3c8a045d58e2e1752b6ec32923b15b6e31991acacf74824b3d84e0a88f18942fd92eaa2d70d3c8b551598e4218ec8ac46878d22095c3988313060117562e886872472207c47494468ba317542e851eb8c7647aab6cd0b52142116476855ef8c7657bab6bc3a7094d5b56a5d811cada701bc080566b8ac60f04b3556d18a4e1d42b67c3530dc61d3a937c6e306a649bab1fc525069a58fab66c32b2d8d5b2e292946aad930f2489a92092cf7112c226967b0be95b1e12581ad23c544161a99104ad8b14f483256c382361d2408e53798132034c9bc542780ba509ab60c32906855afe31e859ea7c71b8432093e2ad6f149c3a953e38a4e5ada955d2ab27c55af61a69328ad770d3488f56b98c825ade1aa8752acef146426e86970d4a0d3cb3b82d8ad6b18441e483f891c3158c31683c1114d112606684490155200640088e0a5771ba495d56b3833a514ab58c08f27815abe21383f8ac0b5814b56c5ed0d4d58761a2961cad571b6cb54c6bb04c64aec96756a7869e483ab02c2652c095a96195960cad4756ac35356a18d561c54b2ac4332ca91a0e2ea868306011e0e3b58782a72f131436d9396ad3f02fc0b482e0a85b05f4a16569d8dba1aec177870ead3715cc1b85699898a0342a0cc68f28314b3e13192cead2f06dc1a4830cad2b1a4434c870ead270ee445356918c6a229ab47c5f303f11f760b887dd0f591f163e28152914705bc451568d864a47f2b45c13d03095a2619091fcad0f48dc0944785809a022c3c256858c2e44ea9bcd37901815a0e04d80aea8ff026c06d947ead0345d4094567f90aa20bc1b8567d8c4e192ab2ac5632ca958261359608acf706e40da8024acf30f3c1e695ab004a055c14e53518d764d42b3bc17b2c0559d61a78852ace70cac03793e923c559c628c84dcacdf158c31688a6acdb1114353566b8c5a22a2b34c51d019e047ab33c02306fe586ab32c26d0049598e37385a4acbb189cb2e56618c364f3ab2fc0932aa5597620a8648a84b5094324565b8a3251aab2cc11f0242460cb2bcbdf01f959563689238aca7206c991c7ed11160834325816926455936037964cabef0994afb56518c7a1b7c2d0564f80d20402b26c42727b557de0d795f6ac97178c2f981fcac9319041a8910487af0f5c32753e3a7c60eb42c24b958bfa17e45ca534386924d0a24ec6110939591e30588a6a60b055c0fe410580de041218fc31f260947b631391ecac8b0d2cb21c1b70619590626e84df0d4a17cc187512d8d8a44b2b1fd1a90bd617cc3a9963d8d2e136a1f5c3eb07e217d29b6c34b26d958ee3e58886ac7317742f483f2ac6f0d7c1c5563586d60fcaaccd599061d58ce314864aac6316ecb17c6d90b4144b630b913b225a1612955c15b00490d0e1a192aaac1f0d24b07562d8d6e16ec97783a10b0d58ae1ce8024ac5317a426d5627a2ca095411753fd83024ff2429c6e710a558960be8167028d588e1b3844e97f714245fd5621a37e0fe2b0fc719086a2312b0ec51911ad44b60ad912cac37057c2c456199132164ab0bc269068a46a2b0ac1b7069246a2b09c8a9116d5846309866c900f0adc10687ed100d4bf60d792fca85b18fc117942d0b41583e0db916cac1b01bc0998100ac170524b035609836a05ec0a356078c021aa42bb56058d4a099c8e084daac071464b00d5fb09ba137caffc44d079e0092afec17f028d57ee22583cd09b557e61e4806f0c3e0feaafbc157028d57d613192d0abe702dc07f54b18e3652c2a21c1a325614dae9b585eb2885483e31f93d3030216a490755f18c7606b41258613045e45e40fb55ef835a184c2fa55eda2120e9c9e955eb82c651baaf4c31b034608ec89492b12bcf1fa447052eba5d646b2af2d41524224d7aa18c25b062a50c2a93c0db2a4d21b6072886ca8431adca1051118d4a444288dc7172235569e2fd95a6ab63036cad8551d81c654729dbc0df276d01960c68064aa33064ca8c4003806a000aa82c0db2a0950ee22f943aa7ef03749fb52dd8d324b7295dc723257523662fe88d8a2571b3c895415d86560572ad7c0e505d555b604195aeaaa7027caa94513809e144aa9ac0892ad951060459534a2fb03540944aed95da45f2a1cc0e128114e8631894388baf175ca2045d18ba24e82469c5df11a545de0149176abbb097caee54678c4a519aad9c0dd2b65547e06e951eaadf0224ab74bd781122f5aa92c0892a49548606c9520a9b30634a6c53a981064ea29f7c19327dd4c4e2a39312a6931d749a4477f8ace1dfa09dc56702754cc630b9330a79f0cb49e75383831a4e0aaf1c6152661539e2ef94e6a7ab0bbc9ea48cd8c5a23329c9c089272538b604a8e2ca3931adc8e449d58bf62752461c6cb118522c606988b0915f1b2c45755e18ec64b4a3b2c76504691bee01786fa921b1b7c48655df8c3611d28c0c13d230144ae19b912b231d57760d283370601446e2b1911b2399510e1a39442ab57099cad555dba43e0c3aad3d2eb28cd544606f9510a69f092c9a754718dae569a0aec6c502ba2284a3881b3035e009413395d9816e0a8aaebc5c90b9e4e7aaeac6e70b4d574e0f18254aba3125406855cf858e123c06855a98a7256a2234c61b0e61118e23184690d4d)))) (q (q (ReplayFast.packedGroup 6 0x5792c12c26f037646a28cbc62d232d59b636586708eeb1b3433846858e4259b2207d6f5112e103a2e4c6850cee174c2e4877506012eee5f88bbab0470f3c36258218a6e430a84fcecd08b6427a8fac4fd0a062a820a7c4fd0a062ee2004c195048a1fcc3e8877b0012053a31cc63923e9607e30883f2b03b0f045855629ac521d4a953d78b1615468630f91a0909315843018849254d603618c89a6a69f1584c0641c38c264d3a09cc195038604e40a741bf827e06fac0dc5f307e5606682e85731ff5605e10d824ca3175bbc1d2918ab02b0ce419d8a78b0271434563581186764baac07c50d16155d660ea808d03a12deebac8b7ab01b1814891580b81c204c4455c8ab05cd60261a18a8ea33f467c39e580786721cf2c02c1a322311a0639e873b0ba61a02b4fd69f0919600e29296b8afe7069cb48475f8ebe5fca8f8c75f0a3e47c2c00c50d23bd4d8638b86310772229c40d88eb26c20c02bffc605114d586605f81692c3212328a4c71704be45248c757fd8c4a1cf2acfc23b2b3d5fee2d588ccaf1316acbc457f98136556606d9558abaf1b3caeb57f78c761272bfac03500665bd2942d2850f355fce31c943cafe318c42868736afdf0d3428f8750942b189c3148a14afdb132cbf5c6b90e195f9636b97e4a92352442da57e98db61c3abf3c6bf0c36577c23980f907f55036312940d23e55f963068582afc70e0c23657e18a4a51c2befc60f0ec25f2abeec5052fb71b348f957d986a654e2bebc6cf0816213c39b57d58d861612be9c4bf087a22fabe8c43d098612a2be7c6d70ea54f863d587db27c15f360258076af971ad439557c9a0de3af422c905caf8f0c94b4b57c586d611b290fc16f16b9232e88788caa3d71844b0a86a3243e47aabe1c36b2f8302b42394c73a95a000463957bf865a4782bdec0990ef95eee1de88a6af730cb43078474af6f46aca3b85a0af6b269c0a68a56af670cb435e578f862e295ab35c7192cd547ae39191eaaccf185cb33449d8e421272ad7c19f2b5d5cfe366973ea68b1abc9a256f58d965bd2b68c6e12da14e5e28a9396ac7b17bcb0b51918d5e46425cac5fb172957f613595fca6c718149b155cf8152573a9a4c6b926910a1e3ac963c8283050414348cb86520c3c348978f11950ff601983fca5c71a4497157b182661474bad57af862a49fe3029363029a49fabd6c32f2f57187423a57a98b724812bd3c0db0ef95ca65128a39071e284ab92c25f2e4a4a02b1ec5172c7a1cacb9486890bd250f2b1ec5170bba178cb1e943caf4b147c90957a38102048290bc519242d5afe36f96beaf431fac10845cb8b965052bcfc5a92f155e762f184deaf37183c9e75799acb62c22bcbcb4509da13ac5b1966116115e5619686c0af2713cc583579188aa3b7abc7c5e30e615e362788b9caf17189c20b8648af13188c324484987722122bc3c9eb0476264abc2ca5313b608ec4bf528184be4a029bbc09926ed5e0e0d38300a3db17f48f6578184960d5abbfcb210a022c7abbec24b2b7539563618e54a55704cc95554cb8222532aa03c6130c76501abbdc4170c9d5de620d85fd0c9d5dde4d984f1138d5dd62fe89b2aee718c4b23544f8826513a4d5c4e909ea26aaad6d5ad024d52b606c94ac857300cc01882b8aee31b0c1c384728b0304f42c056938c0e5a4abb7c5e907f51b06360872eaedb1c6c0d285ff114d5dae20b841b16d15da628391deaecf0eac239576586d611ca4f2c97d06562792baed75d14a95d8e3d780c2aec306b431d824b045d5d7e21e84bf26395d7619589a4aeb712fc2ac5759882a2e92babc51927bd5d563188625162d5d4e5888501161d5d4696c872b0c1e2d4aba7c50f16595d2e0d2974aae9318c4286873ea42f137426f868f242d5cfe318850f0e7d5cf63199748abaf097c19b95d70e525cf4b9f574d835a08c2ba5c625225507962f185e90cd1075e0eb81e50be95d263188a128b470e842d157478ac64f3494a5745a306047215bc2e3056d5d0e03f8120ae8301ac08056fd80d60f2c1fc437f8c2e46fc1bf8024a5571464b7e437f86fe0fca362c6c525555cfeaeb92eaae7b23542e99145231d511631f9444ae770edc3c05729ae521caab9cc7bd02555cdeb8e88eaae6b17a411842b782d20adaad3c6252b4d5cce12f9358ae6358ac2d3572f8bba4f6cb96c3a907f50de61bc83f2ae5718943188bc0ae531a3c26d5727834a44aab92c16f1032201415b52f187721924978840a825b005c3e1812b825601040965619ac322182a16c1b528595c8e474845324715c868a6822ea6b3069418c938724220c028b6c32322da17949ac571f836e0ca4186571d8e360694b23c3b92c8d5c6e2878b10ae33148c59d5143a28620529a0c6c106464d02b8bc62510295c568b282dca4fb49f4958488d829a4d8c4468282a73f0ce431981a7273d5c4e2f98232ae231c5c2b1862b287d5c3e3188b10ae1b4514443570b8d820cb439657098c761c8430896c8ad230f04b48512fa25e23a2b83c5eb03f55c16208840cae07183489d57018c2607e2b7fc17b05b15bf608096fba9760482b7cc3cf09b55bde30981faadeb18ac2c9538786324e1a990c25b26425052b79c5f9114d5bc61c583b4addf1ba422280cf0a4612a2b76c0870fa959961359664ac6f58dc5ba84daadd7148c07856e98516) (q (ReplayFast.packedGroup 6 0x34e41ef89b4992f1c0cc5889630b8e0bc42b483b1075a4c1c383856f0d421a8c8a9871302c2325c6d48d93292a574c1ee967316f9320e6b18d5708b2320ac58c3ad0d424c1c4b182f105261c4c3818707316161fec3f8d30b16f495465f58b58bde1a8c18758b39a320f7c61958b1992e2caa90fd21f152162be22c8b2ab1472b6419a8a90a60f171c9838b60b1431fa40ea4963b142258c3b098a331095c369b1970d286162b62ef84751b4a1a84346853d0a7233c46d980f52ecd62ae2b4856f02c162a66828c3107be3402c53cc4107c6360ac52ccd9038e337ac50d8a13147171c4b158a196c6258c9048b45310a13a43b38b4eaf1f2d8cbc78ad8b0c717bc351856f0ada0c3c56c8319134e02dcc31589f8bce177c33587030cd962760f3833126de0932a4ac5ed0bbe0fdc6d48c4d1b26627464bd495192d62761ef8b7cb13730bc66c81c919a934266488d4d04fa3422c4cc6a10bde1a8c2ef856f0ada07e407c80692709625e03481fcb12b295c351978f06362b6496889a69a8733fc6a1827d1909624e2e3870eb12317bc2ef80f903f24dbc198588f99ea15cc68c588da412088ac45c4f309ea2df293bc31b24ed622622c84711655621e9048b86b10b179c2ef948b0ccd5296a528cd4b0f703cc95b524f84fa4fda2c8c6d10b212e1e5c384e9249d2e1e60384f5170d60ce2f685df3065616e2ef868d0e55258e4b182ef16c2616c4b186a130f64c245b198850e061c1445f9886ab0b038cac25887af2e621c6ce83a130e5621e59c856b16ba0e3c58d588596c25e5c6dd8b6112c661ec9848b630bda1a84346870707620eb497c8b0909ee620e2358b2ab103096c18b8280b0f7295ca4c97970ad22d5c4d3814d1a161c0c686585b92c62d842b4985b0ed24c2417794f10e062d5cbcb89a730f6295ac3fcc7f08b234aac3ec5df0d1a03dc398587b829a342ac2dc96316c25e5c9838dbaa92f05344d35307969e15a45ab85ed0d42177c346870707620eb42358b2b292e61ea4b1c963260e616a69ccd0d1a720724626587989ee2c22c3bc6950d421a8c34d868d02124af2983c9630ad24c1c2b587630b522d842f685df16ae2d745a785f90c4661dcc3c883511761924208841b30f70fcc5845879a612269c2b48b570bbe1a343989363065a295ac3bc3ad12c54c1e2b489630e0216a4351856f0d1a1da4983816116c627545ab89a70d5261cc1b58575106a236c894928d14ae0c4c14e58738bda1a842ef868d08d62cac27b8b0907e6151c26d84ed16894c1e5b189630e0217b435085df0d1a0eb42358b2b09ee4c1c584586d8ad62d724b1cb6112c65e5e2b4856b30e62d5a4b1d86d16c2258c12a8d352f2e619e4ff823b134d5e5e2f385ef069e08ca4b1cd4f2f2e342c0cb802b30da0a9cc338d3512c633c4070809112ae45fa4b1c6950d4604344b158758ad22d5ac33d86704a161ce2d58b5cb0e302e407c92b6b0df191c69c586b8d2a1a34c35586d8d2a1a34984986b8e161c3c2678768b0d315cc5ab57978d2a1a8c2b4979722f20b74064856f0ad25e5c0b291b700d215a4bcb86950d4645e416e82d902264adac32c70b0e1e13143b457978d4615a42b7868d2f2e0a7cc3293812746028495b986704a54e8e34a86a30ad615bc9d158678d2a1a8c10f821b05b1619634697970bde15a42ef856f0ada508c0b081fb30c701a401257978d2a1a34bcb870ab0c315a42b781e102c15e5e1969796a9cb33c4a728cd8af2f1a54346870f0bda1a843b485450996136cbcb8b2aa9e71a8c96853a3a9e64e8ac2fc25b0d6206940a692b1250e0a02c2ec5ed0d4215a42ef856d0d1a0ea41d583f908de0e2ac2dc6950d1a61661d9870c8cd317942f58668b0af036c09356f5837a585a95dc3bd07822bda957c4a9095613ec1c691d3a41646e4b7a4449adba11228d1c9f30476266a224d1d92c7a4df41a291a3019e09a495786e923a660948d498570bca17cc95d81bd0d1e1bfc25588bf074258ac22480f907f6088a808d06b202207247055857ac2a60940c2537d887a4df2c2ac53d21ef14ec87b58538102046ac28c4c30e11613e14982f0a26f599489b584d9192225c466584b9ce210248745849a1f243bc2018e74b08f0ee49d058458b7a5712c02c60930095c160399704ac7f14cc7e3537d8d724df2b14d63f0d321a94b1458438dba22f2a9bc0a12306124423084672a6d61061f18405275160fe30e8730a52314ac2818413085e43ca8b9c19b22e52106473881711d21ff447587e724ce18140d2825b062a1ac40a69363231e0744140975905060674948407b808e1dec420879300f60e4a106c62f04195c7e33e88a6adc70c640d283392d5b18cc33c537b86925c7a193c61d064e06c49bd8730a32f1b448cb56a38d761c842f683cf2d45581639096ad09b5148635d8721088a148437096052dc560f647591b4b07710cc36685d4b0731b2c39f55d582fe5752c11c44b089a178cc1157258da65c92c1bd431306b4494b9f52f7886a4bdab79c5612de560ce03583faa387158430091c3251960c633d9748a73b15ec41a88db2519238e93393628cf3238cc188679273960c68d6867311c560be18c95dcb05b0cdca33582ba43a0612c14c32d053949e62fd87288f93158430183b90f9116862d383a70b41083619a928102de49e410658278bf6) (ReplayFast.packedGroup 6 0xb94108833312d2258c2f385ef2612114c3178ad9066a27fc5f3822f0b920952317c56f261215a4108833308a645b40b282e512d2258c687862e88a7114c5be832915b1114e229821105ca0cd4984833312d2179c2f786a30ad21a344ff87612c4e60a2317ccf905522f9c67a445385ca4c242b58b5d134e295c369831508a5172634a868d0b8e1c2a172c963152108464b18a91042227fc99382e48abf15ac5ae97970cd90b962b58b5d0da615a45ab862f16c61aa43008715111a08e417283130abe2b6412f928d11ba236c46a888b247245142e48301034a269c1258b612f2e192a6a1c9690d2a1a34c2c870a911b258c44685e70bde15ac2b78d43030e08c26a1c2e5111a350c52b9229292f15bc2b6807f016e00929c2c96930d54c9e3519614a6230eac387522992d2258c351868d24520a82929c0b5006a4c42914c5ef0bce1a84351856b0ade15b48a68299046208bc03f921f82264e126a1c88d1a861a8cb0a8ad89a870bcc13a85ef0bce223431782e512d2258c2ef8331293207e4c4c80f91a862f9c089823098430ebc335488d842227fa317c2e5065a0b942b58b5d06261b4c52b84538bbe1a34395856f261215a40b286a10abe09645ab89a71a1e1ac4302876118422d84bcb8d0b26c622343808887015a341c23787cb08a62caa172c2110c5e0b946a94d0f94ae525c5ab42e592d23504351868d1a1e329c172829f0142042408991b719be317c02480e1010a308c03b42e585ca295a687c9691a82258c2b5856f055e325a172c9630ad615bc1728c97830e344a172c9691a820b941578ca70212044c6618cdf18be0214626d4fb18471e3c5d7c7bd024d18be3178a212612295c4d3831516fb62d456c4a21b12a2d8a317d86d042225a42f786a30ad2177c2b7868d053a0a7c0a489ff16ae18bc2d4816126122d8c30098632c0e07ec0e1883504722d8445d866d8c46192a317c9690d1a1a542ef870f07561cc44b486a30d1a0a7c05d8b2b0bda177c5b184f730c60fec5844593993e32dc2c68cac8423258c2b5856f0402062c1088357192e3452108c963040217bc3518211061e61842b5856f031615a45ab921f19ea0c8496897b4842308044b1856b192e62d418986a30cda4b442b58b5d0da618bc4b1856916ae08042b7818b1a1e308c4d3925103461d845b1928d238623743f688990422164c2038b1a8cdb258c2b5856f0402062c68789690d2a179c2ef868d0e1a53cc92883af0cd925a66268a21245225a44b18be7189a2df49398a210d2a1a841d583a107521d9cc5c8d231a1636cc6ce8da5006600ac92984a51b6e11f42008baea4a714ac2a58cf101c6560a928d86716c1018e6b58cfd1a4e30ec6af83e30392191c031522987564aca4b4c9691442258c178915fa6121a8c2b4856f0ada0cb4b3086c70715320e07a846e97cb320c6ca4b8797ca33a24b4cb6314420eac62692b314420e84c3687691442258c5f38c4d271a2e1c4b483a9190525a601a864312c62f9c6268b7d24e628842f686a30ad2177c2b6868d08220bc48af838b07a60fe44b4914f17c925a6071853f012625a4914515f8d424c72641cda50b1a34725f2ccd70b1a33c25c3ca21170e0ea46ca8539241249445f24b8792c6320c5108383170d320ea0e82f096fb28841d5856f0ad20584a5f8a210bda1a842b4856d0d1a11bc1c583a925f128865108b7d052252625bec56916ae15ac993896317ce623c510984f16fa2ab42c68b5c97cf15ac2b7818696fb494cc578767315e1a84346870508e262ecc4685ed0bbe457a556cd810ae6340a510cc4d0d2a1a34c44870931121a843468a21297e620c2288aad31124c9c2b48b570ae611546834aada4a61d84c5e8aad0cca17b42ef83f331192ab66ab8d010bde177c0fb98c11a552886c4493270d421a8c2b4868d08e228841518b2b19062d5c5568d01191209fc52b4aad8ae6341c22c8c7a94431a84c44868d08e2494c99389630bda15a42ef856b0ade4534a4c827502c261e4332938104960fdca608be7155a28845be816f31663472a60c5ed0bbe0fdcc4394c130d23222a60c1c1298261a468c8d871b0600cc0c980df2d6161a6c349874b10f31046238459185161e6929856f0ad205842f798890ec21a843468471317a478cc43856f0ad205842f791e324a61d84c3c8b62b10f621c5f558bda4a61d9cc57d889189a4acac44d253189a179c2ef8705075e199a993cc4d1b761c146268d9112c61a843468db3264e613cc44532792c60bc46268db31b22494c99398bf317a0a54c5758bd989a258c2b5856f030e348c2f785df03ee092c64b5327989a36ec92989630ece0bc4c5e86a10d4615a42b7816122a602dc99391b72412630ec198222b183071c4d358afb15e3252c5fc9630d424c9c1785889b1123252c5ecc4d1b7662ee3b09252a60f1a54346929ea4a715bc2b4930702c24c24a4c8275052a3134c5c8d91192a36ec3b487050a5636cc06f8459016a494c25e58b9af2e2d82983d30731722d8462687052f2e36446d984551655524ea498c78b1731a84346870508d562c66dd8d930ae63432c34c36d16115256a528cf0a60f31342b48dbb1b2661a46864c97a43e27fa626c9630e0e1c0c98385c7075a0ec417898b1192e0a5462686a30d1a453c2ae4c4d8bda17bc2ef81fd07ee09546d48d93189a))) (q (ReplayFast.packedGroup 6 0x1f0440680dd032e07fa18fc53b0979062e2a98d9282ef062c0bb83b1063e36420bbc1771992026c0c5879d22d90c7e0bb922f19920c7c620921f1a56062c67c8d0ea43f023496194ce9a1f343c6738275293234042d4818b19920c7c620921f02ee48bc01482f1260e020c632940b04a6086ca6d540b8cca6212983c199299e07040a682550c864e22687ccc9063e31040c58177245e53440e092c31a5609543328d92863f332404d921f031605dc3ce8d0f19ce036c05782752932340418f8199251f0ec46c8521f806655245be4d0fa43e343c04d81770f3a02bc13a827f2932340290fccf9031545b60578cf981be0ebc6c3431f8316332404d81770f3a339c06d80af04ea5264680827f1aae0c7c69583b122ae1994983985b31390c7e67380db199200a4048877b0f260c7c63294fb040e082468c8d6f05822f9a18fc02919ce036c048877b0f8202b435086a30ade15b40288025015604546c581290a6a51e46c9418b82ee1f3c05680290d421a8c2b7856d1b06062c68c803322a60c7c695818f22da339c06d940b1ade4a3c1038c6519f2014490f528fa51e360aa05c18f00660814947d28f2d62364a8b6c31f1a5605dc3e7818b1a32454c3ce922f015a17b435085df0d1a502c6208cc930fa11cc1f99209271645b4111540b80ba4b0cc538066a58715a42b781c103920584680431f99f20c7c63281770f9e062c68c9153006600a42b4856f270234040c692c303ce09346648201009e03dc67380db0ef61e4c03b52c38ade15a49c08d01063e062c68c81770f9e1e7405685e70bde1a8c3468d57054609fca6c81c11992026c05780d3195609341528236863f05dc3e7818b1a32454c3ce92c31a020c7c67380db281601448db8097192e355ca4bc27f015d325e2f685df03ce325aa05c029031634640bb87cf22a64b0c680818d00660c7c67380db0ef61f048b88c40a58705dc91785690ade05849c081c11882533c664431f82ee1f3c0c58d191a020c7c67ccc4102ee1f3c0c58d1922a648bc66498a72aa90c7e07b8cf9063e355a8a9cd830ad215bc04a8089011e024c6958c651882339c07b938119f2355c680831f838253620c5cd83238e062c04a80891a56086c632418b83162f9c1638cab01a65524153802923ee1eb4a6f418ba38e08042b4856f03161eb43ca831f1a56086c63297cd00fa310420193811b0234041d381991b210c7e5f3819529e105de3d4817703175e5c5f34177815a00a468c8033281605dc65580d330b21ddc0c58d83011e0c7c620418b82ee32ac04c87a9075e0e8c0c58d86863f1a8c2b4856f012a024c6958ce7270203dc8a9418baa4236020bbc1771ade062c62094972585062e0c5831f1a56502c1788d1900661f6405680290d4615a42b793811a02454c09b818d22ae05cc2e38d910b1a36041d283a31b0e360c06f94b70eed525e3c8818b270b020cbe6431f82ee35bc18f8091292d0c7e68c81771ade00a4a798d912b5a036ca4b418b82ee35bc68c818b1a56081c961418b840205dc6b7940b0f220a9413a818b063e1d246c9431fa8e2094a0c5c2110316044c08b8ce718ca362c66493852722141ca3f4177a8163464199817704020814695986304220804199824d05e20c7cc0a5863a512094ab58c6470e0636420bbcd931a3205dc695818f006600a4b5887770122021c673810718c95ac606f94798e0a361a0bbc3330d2a179c2f7817704221d3c3a9875b28f2094a0bbcd930666502c68c80330fb200a42b587031b220bc438281931b0e037c3bb94b71b06199412a83a3063e36042c68177066e2b4aa5bc6a30ad215bc3468093011e339c6209381229d502e68c87d90f7e1a542f382a72d620b0ca058753042253cc6c8819330c616346c094b702e204dca78d4f11a0152de6b78d930402082c1028c651a56094c3328d83020e0e9467394b701b6024c09458639ade15ac0bb8175067204dc5698d0129320c7cc55540bb0b20b0c6b782a70fb253c46808137281604546325859832653cc6c856b1854e1ea4b58582988fe121c6c397b5874a3602bcbc2c7054e5ac6a6f8caaab5b00cc0c98776aa9300cc0188d19058e32aaa79c7031b25062e08481071ade062c63254c18142041cc3d54978212339a9c2c0852587044c632429f8d461a34c30829f293148a63eb880905cd46ce04c92c2a2db361c2a88d929a8716346c84d0f81ee355a67cc5ed0bbe325e1f98bde96fb2f9c68c4a2180965494aa48d8312d310244b1c3a31b01223604b92b6831715ac2b782010416062c68c466d967a05344cd462f81221726ad682448abf02140488c5a88a717bc2ef989685cb32840508c7e8423114c2e48a2105ca08444b1856b0ade25a41548c970b9219b456c862f04220ccc4ff845312c6179c2f78331111a114c5b1856916ae18042e4855f14ad25a62298b630ad22d5c30085c91442295c4b1866d15b218bc108833313fe25a46a0833116fa157e11c824b16c2564c8d9855e96fb179c2f7888d8ad615bc0c3822e8cdb084419985ef0d4646a2317c2e504220ccc2f786a30c5d17261728211066617bc35185c90c5f0cd48d48ad88b9327fc22982110666258c2f385ef0ad617248a6822f3156092c6a193850e021da41d6987316c517264b1856b0ade061c4b486a30d1a0a8410883330bce17bca4b823688a7) (q (ReplayFast.packedGroup 6 0x2f5c3c9879f2b661c1466d4a238ad215ac2b6838b16d62da45b783ad0b5662b242cc5ef0d4603dcc3e830f15c91e6635085ed09c2013c03980890ad215b43468a2307a60e2c1d683ab08de2f5c3cc885908462bac27785690bbe15ac346987101721cc4c3d8bc714da2f22575c5690ad62ec45d98bb5026629b62d58cf09447022420f8a2190a21e3cab749699b7661bc6d44963890252b248bc457173d22ae2a58da8911b084434a86a1074212bc5f8878da4924912260cda3080636621f0d48107c211f423f8cac87c3365c2438cb087ab10142048d9482ef05dc664418ba75a017a0bbc8ab0982258c45584c1122e062c3c68c651b16134c44686a10bda138402781771912177c2b58d8307e6549420285130f222d945da862b0f6a048407c83e107aa03bc1998d5705f2446a446cc410f1a2234632804f12d2362c2698a211357517c076496998821e3463288ab0982150c1d28d83314e360420193a88f1b1304455878d1b16258e2a28d928f1b258c6c1878d012625a23c6c78d195660a466484c10a56554c4b4c18b19cd1e364b18d8302ee322445584c10a56028408a91b71b1601240288c41314e023c030878d10b254c4bda49639156130448bc54d1b2522ae260852b1b0e062c67380e312c6332448b8cab013e22ac06187a72e71245e0bb8c89122e13044b180a1236e014463289ab0316339c0428cc9098214ac6c380e302521ef43c7939112c625a46c549178316339c0bb8c891882022c5368cab01424adc4b181771912062c080868d0d4211ac6738c41011629b465591830526351c68785ed199213842f792cf04ea0284260852b1b0e038c09487c1101a46dc08a8d8b022601fc48b84d32b4235bc1748aeb066a288a536ccc912c6062c6738d87098214ac45595529357151c6c949639992062c6738d83012613042ab8d8701c614ac2b5856d02521ef43c7851d073e3604ab78c65022a32ac2409552831713040bb8c890bda1a842ef80f309c20fec664818b314e364c2a58d8b09a62bf20c5c18b098122ae2408962898305dc6448a6d01421304350868d08d648246c844c19156130445589ab092232ac9048177191211dc6c880971a02339c5be80d52ec52df60bb8c89115626ac2488cab241234046738d4328160e946c085ed0bbe15ac4088b7d17b2088c68c83f307f6351c07c93071aad2df645589ab092232ac6a1940b1a562df2680c5ed0bbe1a346804d918bbe46dc05e9833279e088a6a1c8ab1356124465592090bda177c3468d910e624b0c26188aa9a332f9c3838d431a31502e45584c30bbe22ac4d5849119561a341538d910e6248242f692c384460ebc1f94d91915611dc0bb8c8901ea03e46738cc918820354045809f009a0304a899571275534ae2ef868d0e0a1caa680c0f301ea0fec3988222915726ac0bb8c890bda1a842f785690bbe15ac2b7868d14da028408580d1022e04548db8ce719920a9cb7a8d6f18ca016c03580f900d213846ab873105ea088c56980bb08d605941d28d011b0234ac1638d4701c250e40cb8279115534ae34a86a31a320b642c687071b2129b66558cc9241226ac0bb8c890bda177c3468a6d01e603d408783fb0e62088c05c92b694db48244d58177191217b435085ef0d46177c2b7856d0d1a339c06a8a6d01f2355c18787311a564b0c6c183f30a7a088c09480b908d61ef41d2878f1b0255bc99a8c64a5874a3c15380d502ee32241d18d81258604a4aa987c1090220346c393071a8e52fc5f38707298a49cca995307854e03542b582af1a1e3464176914d04f23402961c56b054e0354018853b1b0e364c38087051b22351c0cf82af1a3247e48a694c4a51f035404f94a6975f1e9c5d74d2b8ad6024c04880851b0634ac63283a3023236041d88d6f2a06364417a8d1922a716345694a6d99ce035404f8c41020201340458a6d0182544c3d4922f0f6a018427380ec94db0a9c5368b7d9a8e0abc5be4a6d82ee613c64449cd814246da4e5c2f5159d26ae6c58cc909a617b435084db02ee32242b485df0ade1a344d59309279e1cc40b280f51a02339c29889ca935717b42ef915307f631046c58cc909a61a8426d8177191215a42b7822301764a3c0b28d01139614c467380f51aae07344d589cc93972ffc536814d13954a3e34686a108d605dc64480bb1992454c2f685df07f6362c26984db29ce03d4673853117060ebcc5351539b16332426985ed0d42136c0bb8c8901e6339c2988b3a922f11f44b1417782ee245a67cc087041253ea0bbc1771a8e02b40cd81971a560a7c6804917922e1e840bb8d4701ba33e46808cc9013602bc13a949899f3245c3d081771a8e547c664491799f2360c3e98917012a02248a98d2b18ca34648b6c21b238d245e01481771a8e03748fb80331a32001c0bb8d470ad245b48bc8d0104fa245a8b6c0ad0d4615ac346827505424fdc153914c99f305dc6a380dd015a1a8c2b5868d1a1e332404d8cf904ea0a84057829f0f3634ac3c7916d18ca4fdc153914d2dda34628b6ccc9013605dc6a380dd19f209d405787a3102202b4351868d0542343c2b593f7054e453468c94c7055e35bc0898caa99f3332404d81771a8e03748b680af0f462044687817719f2351a90fc04d011a017a8b6c1771a8e15a42b7827d02c63402687c19f251d33e606e82ec83ff) (ReplayFast.packedGroup 6 0x62d48d480f906420a940554add8ad227544ec87290d562c8a4ecc6a30d1a0c4caec9258854705dc52c86a10d4615a42ef856d0d1a4a3418998b524b24c74151838b016e5bf48db488d80c604942ab84fb2566482c47588992fea26ac93387630d421a8c2ef856f0ada223456e96fd004a276405b8115015527663b38a550d624484a0d89d895bb05dc1fe806325661d8c09286a10ad215b41c589b717be4c7405c8101236e613cb7a8330935705dc1d08a5900c6526c2f686a10ad215b497c838b136e114498e80b9236e01444d588d322da49cc5f2938d0126299e071922a911b1d8c4464a598bda1a842b4856f0ada05840b192f9263a0e2a4ebc0350742319a4dec19928a526ce2ef868d0e62296453484ef14cd26ae01580271861245e017806302ee109409482010f7a1f0c3c783a110b247dc0158d052ade340a42cd1c724e51096b4394fa8843024ca7443d5805200ac63d406599a6369465b965f1b6653e46ce406382ee019421283d516d60eac21080f501e621642ef86950bda1a8c2b4856d297e0ea41fc8063071645b405d937f05e253041704063b16a17b42b485df0ade15b41fc838b017602e40128049122e49646b18d5f0a72018a48bc5e70bbe19ac34687311356223448b8b5e9357177c2f683f90d1a1cc46b58da51a6a312c1f181cb1365245e2b585ab16b522362b48b5490b317b435085690bbe15b4a73931d07160ea41fc4421898261721eac06508420f540bb8859189e1a54350868d111a154c2a8854b18d20e84635846f18da129448b8c66911b216490483a10d2a179c35085ef0d461a6c3468c53111a03dcc3b92bd256e31848d480cb02160324636875309a60844576924514460cdc8fa8ba6911b314c63389b70d4217bc3518c5f061e040c1d4806b18d246dc05581090216318463682f509a6100456e4859875221623ccc09f295910961d6817680cb05dc21083d518aa0eb41d4806487fb1a54346870e80cb33c43cc8cd5033200ac2f385ef0bbe15ac2b78ceb13560eac676806519b25394335888d012a0ff4ae48c9b014246dc028989b03f2275ca6a83a1170d0ff604a83ab19da215429c83fd084a46dc1f18051185d0ff61d58ced0ad215b429c842507a602e41c54065935615b42b78ceb00ca023c6178051004a028464d83ab19da45b434a86a10ad60e846748b870956120459940658f3233548b68cd713560eac6768cf1033200ac2b7856d00ca30bc0288025012e028464d80d907fa0ad44ddcce30ef3087ca5d406599ae00cc65c83ab19da33c46758cd5033200ac2b4856d009a01943bb91f7245e21ac3bc8cdb2ad20e2c22885392b6d1de66788cd50332335c019802b00ca1de43ef805d026e17bc1d08ce9170e54649f789bb054e0804c27946f0499019665c804d19ae0eac67680e501b2336c64d83a1170e26ec1e98383230609d41498065039a337a4ddc56b07c62c0a4d5c0fd18f226ac06e80df19b61c1467649ab8ada15bc0288025012e31e46758cf10f32335435189ab012a33648b68cd7026e52ec1008311137a02bc3cd87d727de26ea4decc7919aa09d413f8cdf22ae079c3b08330935733c43cc8cd5033200ac67589ab23ee21ac1d58c7919da14e422b84bc935700d44dd47998f3222341d58cec911b1a5434684b10e1d1e661d485690ade52fc0b085ed25f226da210c3d5084233ca260c56f0ada014401286a10d46041c055442182ee04cc63885e70d2a043c08392090e9a22346dc43d582ee10843cc817713560ea41d083d5098215b42b4838b00e605dc42c86950d421a8c34d868d02164af4055806b236d26ae0bb8073137a2164350868d13552bae6d284031b392b8606993769447141c9224a219886102462449bd875205da3ccc3a119d2100c511442182ee1e6421089bb874233a2210c177075205dc1d6807310b22bac2f786a30ad215ac1d08d9d144226dc1e9806f01ee61f46658d5b061e21442108bc915a60c644de4851978e26ec18c8ae0884302242d5842110a21e3c9c84b9f8f12017a575c3a11b291e6603981770f32288c1d48aeb10b303cc42c4aeb875a0ea41c685e700e617bc2b58c8d15d635cc5b58b9f17ca347411b820b141d2e7e5f383ab054e0b1c6cf8caf16fb115c9dc4b6b8d2a1a349884aeb991a15ac2b78aeb24ba2f942b58c8d0756367c5b4845717412da6350868d08dd2bae6d2802f00e634bca66819d0756367c22b8ae5021232ba572c0d32f791e5e3ef879694db134c24393aa94470ea467549c1858e2f9a4c6c9c1062e2632510c07310b11e662f680730822022401781770bbe1e6465c885901e631dc4db96fd25f215a42b7856d075a0eac012816119a6333c04b8cbb01be115c0cc877c936f1a842b4856d0d1a0e2c4d5c3ab08dd21662f685690bbe15b41fc838b30ba02e4c3d47998bda104435085df0ade15b402784e10f32216427a84e916ca5bf4012809713562f5a42cc7990a721a842f684e10ad215bc42c8bb317724c248af89b714ce05940a683ab1a0d21663cc85390d4217b420880890d4615a42ef856b0ade15b434684e509ce28842108a2307f25bf497c8a6d178e2f245d289c10b56009405c846f15ca03dc42c86c714d20594a64825b0d625eba572ccf30e0233c2536c04f0ad2177c2b7868d22be1cac398987d02ca03e46768cd518f2))))) (q (q (q (ReplayFast.packedGroup 6 0x33d46818cff04221634569833715150dde04b80630bda1a842b58c99193a327c6568593026e0d649f78ad309c2157c3ec40cb80c61ebc2b98051010201f48db916d0d2a1a8435185690ad61a344e6811501965814b5c83a304220ddc6488c7d104a322a1bbc0510d2a0204b5c82110d461a34350960500c615cc8db809722da15a42b587dd04fe0ddc6b38d131ab620965d4858d18110dde031857300a246dc04b804103ce01c41e98377104e1e9422d80b086ef018c22d83768fbb01040218569015e1e6c3d087b30fa654340a98cbd1a42003c5d480ec8f5f01f40288173236e025c8b683b10ade15a49c08041196e348c68589cd192a36ec33287af015e1e843e99383038209523d7cc950ade15a49c08d0b04fe455c6b5455f80c600b42b4856b026e15cc3b680e9181105ce0288173010105de0bb80c2867b14c409541738ade01f42b4938100a246dc35086a3017e02ac8b680430402087c2af87af067a1f7c65e8cbb02e655ca2afc09700fa45b402080c10746157c15a8d712a420ebc6ba455f812e346ca9083af1a3d0cf603e821f0402014407c91b7012e45b42b785692702010c03187af0f521e9c3ef87b5105a1ef419e81731a2a344c17a812b01de03ac27384e500220dba0b9c56f0ad24e0402182b519fe04dc1d881731af20e8c2c68d70867b20943ef855f067a33fcab98d148abf344cab98cfc867b0bd419e42e58fba03020bbc7ad107a0e4203ec091012634bc031807d08aa0ebc698407d80fa157c02891b700c60dac350868d02ee02e42394177812201f42af80931a5e05dc05f8051236e025c2f386a10bde1a8c1728d33023232fc05591a91a52020411785ef0ad2177c07c80b71a4e45e417a8cf703ee2904573814d131d0b96298812b0f7a1e9ca518487074634b20bbc051236e0b9465f81771366259402a49b380a246dc172845b00c505de65081150a6234ca098c0910261018e0bb83ab00c526ae04d9504931b1de46b949658f3a25863df812a922f5a0405a48d38ad215bca5c938124e522366d981991a0d21664ea89c12941214604d877c87f330c4a5f8c3687ab120425b42a3883e489c25b406382ee0eb40bb83a900c501f6048808b1869019607180d51961018e031817729362964032842100fa0a8c6358c5713ae234a151c063024a0f542ae817714b2019415186a10ad2177c2b7856d07f2038ca6b80d50ec6367c6838cb10142009490496fd07420e2c6cb931d30e2100c6b198b510a226cc0a6898c87f301f4031817714b20194210949b122e0fe40cc8cba87f305dc52c83f9005e018ca4d945287f300ac65d407d80c60194210817714b2526c6378db31a1600bc071802b02521ef43e0878f0ef62164100807d07422baa1eac06300ca10840bb8a5929360f541fc8c6f1b66342c69a802f01c600ac0ca945287f3179c2ef83d50cd605dc52c80650546018c210949b0d4215a42b5896124120e841fc888d182a30444b285ad135626dc6818a71263a4f3c56e49b788060e3cac28c6a935736546cf838f2b092236210888d1b3e3414469c0e3005626f2446c64718b6100c69643f98ad215ac5de8bbf0b562f021eac88d02ee01941fe83d507f20a4cc3880bc87ab177c032817700c6108452c949b0d421a8c2b7856d136e535c1ea96fd004a02ac064812917ce1f04a5e92730ef52236031812501fe177c0bb8a5900ca0a8c1fe8063024a15a42b7856d049a22341c596fd004a02dc05082f1069e046a446c5e700c6049435085ef263a0bc41a78237058e046a151c5ed0ad215b497c838b136e02e4c388453236d01961fe817700c6526c09286a30bbe15ac1d092b3054601948db80512dfa61740808293111a45b44698b491356275601a80331a35234e12a824d0ec20c44198488d8bce15a42ef856b0cd62bfc4468b49169616ac5a3488d9b4a0f8c625406582ee0e8490482a300ca0844031949b07fa4acc52c888d313e45b493988d30142535c1ea8115019649146d189d51b31234e8b686950bda1a8435185690ada02ac05c80b707160bc497c937f05c1223635086a30bbe1a343b4873122be0bc406480ab07f317b42b485df0ada03e405c888c80cb05dc1d083f911a615b42b78051004a018c959949b05461d6c3aa92090d421a8c2b4811500ca02ac05c8a3715ba16ac5ee8bff09da304a56ec06329362f8460184ed183128de2b58bd891a71a542f3875306aa52ea1fcc06307fa05dc09285e730ba0404c27910502ee61742b685690bbe17b41fc838b017246dc350931d00c6049408092b30eb61d542f786a30e9246a446983308547018c09285570546147c108488d87f20e2a151d2b30ec615ac151888d16b52756049953327d922360bb92b30bda1a842f785690ada1d9c44692f9071626dc98e80b9236e0144469d4ef11a5223615185690ad62d440bb806307fa4acc092855705461d9c12a856913aa1d8c27d8a590d4217bc351856b0d1a1aa4446846f263a0e0c1788bdf02020c4c19898910e5246a446a8333222e5ff451b873c911b0a8c904856b111a13b459f488d8ad62c92151c063024a155c27d83fd2566482c47588e711321dc4bfa89ab111a0a8c0bb8a5900c6049435085690ece275456e931d07062f7c08083130e521ab45274add8bda1a842f786a30ad2177c2b7856d07165abcb7e802515ba) (ReplayFast.packedGroup 6 0x18c1b585df07e604cc11140c58ade004c2b493810d42018c1b5868d08e20ddc1d183b1018a31eca598c9508aa2f4a062c06306d615a422c80c51b3a356c6818aad14d5031604c80c482ef01f4020806319da31e462a8459013202240588ceb0f360e8c3d3952119d1032e00986a10d4602ac063404380fa010c66c8ced18f2025404c8ceb074633a4062c4810189010e00985ed0d421a8cc3e84e10156031c02180cb18d612040bb40cb8112021c6978d31074612046964043819605dc04480871a5e0ddc021417798b6319c1d194cc81971a8434a838d0956010c0438c4f0132031463540c78ade15b499a40c580c611649db40438d42018c1b5868d08e234c463f987f013254445ea84e917a1004e031836b0d421a34065808d053e0c441bb83a3002634b46508d31090211ac031836b0bda177c1fd830880270c4414f8377074605dc03e806306d615a42b583b107f2004c1538be70abe326c6768cf1170e33a42408bf7294a6184a5f80fa80270fe4188829f0746032c041807d0082018c1b585ed0d4217bc2ef868d0026471c8b68c5518a231ac633848108d6031c3d8886f0976010c62794bf01ea61ec9938c5703fa317c1fd873113b20734bbb404388b24ee2009c31107620a7c1d1817700fa0104021806307c2157c6768cd7170e33a41ac8481072a031441f80132a2d157e1d892b30d2a179c2f7866504aa094c98494cb2d721da21f0c31107620a7c1bb83a30196020c03e86950d4615ac64d8c510b260434170810f07c22aba1fcc31107620a7c1fe43778d2a1a841d184aa86230a7c065808d0106023c03e8ceb18d234bc8b68d1d1b3e32bc34a86a10d4604346b982e1021e0ad46d184a908fe2a0a14fc3af0196023c0468d2f010631a48b68d1d00fa33ac65781770d2a179c35086a30ad61a341d983a51b4a2f9414f810d1ae60b840879605056a1c146d184af0e9a2fc4559429f8196023c0468d2f010631a48b68d1d195e018c1b585ed0bbe0fdc2b4856b1a924e8c1578abd153615cc1b698a91552526405d829e82ef032c0468083011e01f4031836b0bda177c2b5817706ee0c442a783a30a86326c62a8cd919d233bc1d8916d090e0f945c383fb17010c46047807d06210dde18886950d42150c1d184ae862333ac2a88da882ef032c047807d0d2a1a840bb84ab09520e8c4558cea82ef032c046808300fa018c1b586a10d1a05dc1bb855f0ef20fe41888c9a8ef3018c2b58ced18d634c42a483b122da0f849c683e51701157e031836b084317b42ef83fa87f314ac046808300fa010403185690ad60fe462a8cd919d20ec48b6835909022e1c1ca8b8117ee20dc1b68865096d0fe6031836b0d421a34188c54907c20c421bbc1770196023c031836b0bda177c1fb8caf1b2a367c2408d9f00c60dac350868d062311ac184c3e508aa2dca065c0cb188601f46178309021e309c04483a318890c260658c430d2a1a840a881778ad615b41cf4151874a12a2065cc2b0d2a1a841c680cb185202640a884fb095e0c2424384fb00c60d641c6807d185e1a542f386a10d461a340bb8a21184e04343a9960514460842184c48718520264031835900fa30bc1b58177080231142a798872765054603e8c2f189205440878c2682a3032c614806306b230ac0448087188a30d41d88c4b02a215cc618986102050546031845b06e6209c3d293c8819730ac0658487090231246238151184e02241d78c448197018c1ac8c2b01963114616809f06123124200817686130224613815180fa043c61740cb80c60d6461580410196309c0438c350762312c616809f01861ea43d687b1105a20f443783950b1a30cc5f393a3075e0b8c62383f9097615ccb4d84f106e5032e03e8c2f071a1a5435086a30d1a30b40878c49095e5814031836b0d421a341d784d3188e11ac22a8bd080fb018c045808500fa032ca618c27076245b46258c330746310c1ac858d02a230ac616809f06120e547a494a286130e8c6218481075e311a0a8c0cb011601f40428c2722da30cca6183b118960e8c621858d0bde1a8c2b58c2d02a230ec1878ad305ea044c61e41518196022c03e8085184e45b461994c30762312c1d18c430b1a018c2b4856b30c230c42b98b50819701f4049804100c60dac2b4856f2702032c2108c971a0a01448b68d5f236e347404b81510ae636946668311139a044c1848c8d1ae61e8c13f881122ee531c08a8d490e0e36ba188c093019632bc03e80630ade15a49c08d0502a215cc6d283110f4e1ef409583b329350c4604980cb00fa108402891b7012e45b468e804101820ad44c643098abe357a0a8c0930ade01f42b4938101963414210916d1a3a01448db809700c60dac64b8d5f008217bc35183111ae60c240a887cd0fa61e841bb8caf0abf2734a4b8c8c86ef010415a93ea82a304dc02185690d1a54340a881c106360c54038846915e50c4603e80cb0ef21082065c56f00fa1a542b5868d0762032c1d7831124ba0ddc4e0870e86ef049408d4311810a032c1d783a318ce018c03e83b118de15bc2b4938118ae15cc02186950d1a31642c685b30e12227c33287cf04aa0704ae34177808205da0b9c06306d62ab42c6988e819701448db807d22da0ec42b78569270200e434a86a30ad605cc0408201043e0c443d783a306ee045406480cb2d72)) (q (ReplayFast.packedGroup 6 0x1b6c35c9850953717fc0d1823b03a1214618a81a504b60534358860511ba236c46a87e70ffa45140e8975931020a0c182819b01ba214253ac61f036601b40fc4a7180564dc2535c6dd309d296e16a955c83eb0364061413f83ea07ec09f816294b303d408d4a418c7e566cb1894772c5928de30685c1277d288e16d925d05b928861e5972d2df9276635292e293af184431b842928c1271e3ae97ee937b39dc868820b208126ee204905e936f08eca2149b38bf6263e19a95e4931b16a4b28498184fa3e624b7d431029a4514889496b8eb649ba106c1a704192596314965292bb1d3c4adc5dd0e552566358934a929f05bc8cb40438086398c73284011cc10dde302837692571ad43b1872e92470f8c82c491384b64e7a484c329120b183c35a87610e5923de18b883f867223da2edc6cd107d0f661ec83e53142176a480c6cd0a0a19c247fc637308923de0d396ac91570c6433c483f8a0a1cda412c33926bd1fbe12c840e8b0f1adc2c347af8d9e1eba3eec84124151f36312864a8f5f06948a4477980622b92369c6d90b7a1c2232dc6250bf619c22e4c6cf2291166ea4291208abf141c3188670881f158491d43f983963fda1f8c6890d2e11ca1f6c6d730050f8630f81f883170e3c8c6404b8096020c0c597cc86ef158445487e325610d8e9b1831524f909163b197ca80b30db4890405786de0dc4228857128ca02f201bc03312263c7402b8037048a373c1f883630c22185c8b283a71e2a3d641278f270392241447f80590ae63d3c1f68f4486c7244c1bb83e11e9e00cc78e83f100ae0d8c30691651e2a09146e783df11ee25640e485731e4e196c7ac43e18746244a1b1c91307c209146e78913074e3d6402c836312b50fc61228dcf00ae244c30f8613074e3d641d183631e9e01644ad4245806e00bca5d8e26806f00dc1f88dce806f0fe40e08037048a0a9c0178e2700663c7410d8f27000e00f40e48f1528ee09d414882991e5a4fdc74143f187f2070401b802f1c4e015c01c803d17be2e1407b80f907e23d3c7878e831e8a14f422d952687f300dc02b802f1c4e0fe46e7805103e6157c038436387460e847a783df1e8900de0198f1d005e389c10d8f270402001401e8f37081e00dca248dce806f0d8c78780331e3a00bc713821b1e4e103c1008057006e00e401d855f17be07c40798f151d0609fc004455f80663c7412281812c92015c01a861f1212474c480436380663c740178e2704363c9c1b1840f80ae00bc71380331e3a07040e381cb1e2a373c8b2861717bd0d8e0178e2700663c7410d8f27040200e401d803d0b9109160178e2700663c741138f3d04363c9c1008007000a00e401e83630382103c79b82450fde1ecc78182f501d5103e1b1805703e6373c0e083f9805e389c0198f1d04363c9c1008005007a51221b1c0331e3a0d8c8a68f15005e389c10d8f2700ae001c01c83f90392071c6e78f3717be0fc45c280f701f23d147a78f0f1d0614f4ad843f986c600bc71380331e3a089c02b85dd12020fe4be7890887f300cc01a91d286c700cc78e802f1c4e086c79380570bc6244c65a8cb30b323d641b195ef0c2218348b28bdf1e2a373c0e488ff0ae60dde1d08f4486c7244c0198f1d0b323d640178e2704363c9c1fc894e80af00bc71380331e3a244c65a836300ad01661bb86471e4d015e040801b00ae01648b3818486c700bc71380331e3a244c65a8cb3044a086c113822b2b863c9c79e85f5074e3d642af8363074619aa1b1c91306c60edc4ae840f220e57b40be890d124600944b783371256164e1389614881f00bc019803507364f8c4b5896f0c5a103a2afc91307f3191c1f0c3a31e9d0dde32180331e3a00bc71383118436094a184c21b2a06166ca83429f840e09120bbc08929f9032e8c1846108ce1a9a062c6d32e8d010e02190d908064352021c409080a434a009c07d00c60dac35086a30ad215bc34680130086326c07980f718ea11cc0558ca708b6031c6288087018a328465b9381193a453c2b98a6a818b010c04483b1195d010e009807d00c60dac2f686a10bde1a8c2ef868d008603cc07c8cb90e62138466f830f018a032c67583f301120f7462a80c7017202dc0bb8adb05ea26ea0bbccdf02ee0c5c562417794ba13b452d40cb80fa004c02180f30ade15a4062938101f2177c346873100c60dac1d8949501960e8c14f817719e619942b7856d004a01a412a429f8ad215ac2b78c1d023649745c341778026010c079807d01f2337c67980b9197203140658c55009e15bc2b493810d4617bc18786a10bda13842ef868d0e6201046748a6d19de151c111806f13b1032e2b785692702018c1b580f30762525435185ef01f20c3c66f85df0d1a1cc42b5916d018e0e8c5c380b715a629d418b8c1c818b004c021807d01e61a8c2f780f9061e1a842f684e10bbe1a34398806319b2021c04a8c5519d6031c05c80b7018a115467694990bbe1a3439885ef03ee3354c5289c30a9a33ca062ccdf0bde177ca4c81f719aa62944c089c7062e263a021c043002601f435086a30156031c0628c5501120ebc67540c58d42010c009806306d61a34c3e8473075e0a7a021c6a30026010c065817701ee1a84346856f0ad24e048a7987d00c60dac238829f076203146d98c8f1a0e358c2b9827f293d0a7e35085ed09c2) (q (ReplayFast.packedGroup 6 0xc849804c9d84b6103a64cc5050a022fba64bd283246132362dc9702980b14142858c0498fb2f2c8eb806902052f2ebb3846e96db2db458f8ba389de2be25b6c4ed09ee2bf2571c29102bd0296aa884e1014a02f2508c09b249d2556172829d04ca060a4a6c083299d2526013808d23ed251e155812f2466314a49dc53b01c6520a1ebc5fd11160f5c453493381b212ec92d81f491b3158c1c788d88b9f0c5c2e74927b02a279c19b89e8922b027c0764903960a08ec4f548ed8ec64b6240ec619277d0b96130829c801f063c9f0879300ee003400782e48d0f0ce49ba44898ba6218c90a838f0911174e28088ed0e761404476873d0d9a1b3c28088ed2ffa13a448188f916b220742e98631122a139c27286d90ad62f2c5528bab16da2e8c38e86b52d82186c21e8ae30d0e1a9a48ac50111da5ff427489030c6218cc5084903922a5f7c476850112052456bef850111da23e45ad4903a3be1cf44418902920f1ad42de922d28c5240eb9e9283154d23ee36c85bd25064a7a47cc62b307123d605d8ba89123014c03844718d7e11c22cbc5972299223e618879702e1211611d96328fd31c64bdd475f8a7614e47ea445d855e4a3a1f3c6ed18d109161228949128611741f3893a8c3b10f4261927087cf25241f3895109d25bac49f43e78db61ad4bef894d07ce251c96c875512aa187490588eb11d2210c44587fd0ebe16a43f485ff2bc623c23f4d78b12651d7e35e91ab0ebe24fc27284e7126e4814497475f862600b4031802b00521a1449982570516325c48a892f0506481435989368c3b141c49943e7afbe253435a8027005600b42fc8c8d111e224442287e90ebe5f2c397861d0c360c4c478892f03aa106c2ec83e68ebf5f7c4a68c8d106a22ec44391170b5617e431187550c922554297920a88bb250c22e89470ebe23e464689512fbe25323afc75f125e221c88b88f512a213a4279893f23fe24da47ac61b2fbe5f2c4a687552fba25523afc4f512a25f7c4a685ab309a24ca22ec9430ebe254430a845d12aa1d54be5445dafbe253422e97dc8ebf1d7c4a1445d926623ac42688e911921174497475f89ea24bc27989370712508222ed19d10be1b44281838f119a451c2d49205126d0916122875f08ba13b449b445d89de24bc4a4845d11f624ea22ec4cb08ba23a447a895511fb1d748a548fb8d72132c21e838308d5117641a919d11f2251c90285a908b923e6015802d0c0231f247ac62b1029224e2e092d490b7374c70784811c091d7e3af9757127d1d7e1228937127e13dcb2d892e88bb233449942878dae1d7a122c94912a2249c64c95e1005600b401482450bc618743078615120623d447e86af09d64d142d588fb110e223c1439195222e224c42d890711f2482c22e88ae9933249c3b1893711e2187490c49278ec6009c01597df1932253449b85ff23c24b641898947191a22443f481d5034a0ca44934c99afbe1d8caf086b5004e00ac4a6892f0bfe13ac49f92d90e5e251c189934511221fa446581d5034a249a646c5f91919325e013802d192b0ee42fe841507cd324646691b9236931a605180bc8ff322943fc4483867631a222ec47d09061172646c02b005a16ac2bc4c8b805600b4358857a99130a0c94381d498fb1aa42bd4c7b81ae0aac62994dd22b531de5628317148531d630a872b0e064982638c09f01d531be1048c3098db493490f4c6b8da20e3c3168509078210dc425840a924731ac1f2892298d7379c1ee8de298d305bc6304c658d425d940314c61a32e46e4b9f4c5f8ac21ac412c88c498b7112c222839e98b3467c93c4c578c8218f40c24c55916a60aa629c0d70181314606c848108060a8a627c3d325212f2601a8bc898971c6497b4309a2da0c22623c7153009310e38a91c2977714ac5dd4c418e325fca556c415155905de017817686c706941b14c3d862a617a61dc6ad310130de2f485a097a70cd4b924b7597a62dd2057c0d3015d2e163208b84986b026ca704c33831a55ca4e3c6d7138d30c604294fa985f0d34b144a158c4a2852616c6bb262930ae35d9422853b1aec14e4037806200da614c68b0d1a1a3c3448467052d309e2f4972e983b1b2cb884c15836a5892604c6bb22052fde35d914e97cf1c54b494be58e2e5dca5eec6b124fd2f5638c969097a71a3ca1d4bd1aa4a14dcb4340af813202ba5e4c09323ed0f7e1ef8ada8023034c04c8487002252d22e7c771102e096ca0a85cf06012f1e30c86c307121fc40a4815905065f04036c3890886475c8df806d07f52e161358353036a05ec5c28236977b1ae4b1e96f528a260948eb4861886e123499f884d10c1238e47188ea976b1ad43984bb386521af25d4c43d09862b7214fc18f25960a7a5d3d2d90e0249825d2c5391fb52e86079846c85431aec1504b87a46a12ea43ec0e310f92e16b2486e3022a0b824d5c59523d112263188507086e0f0424485390815072e0e5921e884b02144d54391810a1092008c795107a01e4008839097030264a904b7381ba09f41734b6b86b20dca579c28905e12bb6016809301c21dda4b6c35908b654f2481c96d0c3a240a575c6dd0e1d2b9621e86db24d1225e37480cf0955163e2c7889708150b6e16b935705b52b7635c846e95b7022caaa4abdab364bba559c6271116213420a92f0955b0ee4313840a9553) (ReplayFast.packedGroup 6 0x66c404812690233a749e393c890134f0c3e0428b833609d4228828b0fab0374707428b8dc6204414580bb1d3a0384048819b0faa3a7429d853d1c4e3bc23eac9451286514a145c0bb04ea14acbaf87d504ce0a2c404826101ba03447888f1703fe04c2404c19b1d0a3a74048980b054e03423eac7d5017637fc15047d58a56066c13a8451189a03746f180b50f361e743c787bf02623c447d182a91f9a3d8c089880902261f547194c4d8a56066c05d82751d5e3a1474e809101c2602c1548ed71d1e02440898c4d1c3137fe295819b065602ec13a845122ca48146ff80dd1bc602d4153879b0f3a50a43c787bf040204c47b180fd17be38cc04394fa9bff066c74e809101c2602c1539429040203f47478bdf072238626f9c0db18a7550c05a4c4d840e3132408c6e3226520260438e328dc702ec13a84510dc63b0c3d180f71be63dfc046809b009a02cc3d087892aaa54bc1f19083075242323d1d31b0d4a3942371c0bb04ea11446ff86e3054e035c0cd8de305ce3a3c404809f0f4e314a371c4511bfe02ec3718e5301ee09d440887a301ae066c6e48e8f013e023401380311c7e08ec0e48eab2852089c70c93850ef61e4a71fc08d02224e9c77a48119c7e1e8e9e487a31022035c0cd82ec9ca71b8c05d931b0536460434c914d0b3e1a941d2931c9ca302ec35d8bca9c7f3b5c7478c7b813e31ea6ffc19b0dc602ec13a84511bfe0a9c13082a1263604f419580f702c2378c05d8e851b92042c0838ef51c320e1cc20846d1c4f0ebc7754dff8336389c6ff4e299ba2487c7824e2788a202ec71381091d0937fe0cd86e31bfe1144713c0dd04ea383e9e380b49bff08e405d86bb1d0a3b5c0838e19041237fc19580f71b92012c0e48eab2852459448d8387227537fe615829b01a24534a14839b87365112371c6e31c1e408c22880bb1d864f243cd878f04ea37fc83e810d1efe5bb47294e0f88a21b8c70793c90f46204406b82391b4a09d41764e0f81763abc37182391b4a0abc06b827505ce20243d380bb18a6027c7474dff856a4de2371c0bb0dc63b0c7428dff01761b8c742826102124e6a6ffc0bb1d5e08e40838e19040e37fc0848ed69bff0ccc154822d13cd1b8e13a84510dc63cbc8118dff040a041c72980871efe026ca7d8e05a79602ca67cc92713fd1b8e371827508a2037405a879b0f1e33e47028f1f1e7e043478296ed1c513816084902b020e3974b768f8a99f30aa478f81071c7e33e47b546e38472369413a84510dc6378c6ffd07d02123cba371c2391b4a09d422883331bc63cbc81182051bfe3814371826105b138164f38107045937fe3218333017637fc1968c2b17524f540684dff82661da484a4de381ba4fd405a4ddf8c32376e35b913a9ba714ac3c64dcf809e03b227fc4ff0a0e2d126ddc2d32ba136e6201956f27fe55ea6d7c52f0a7243f2147c6bb051e1a9a6d4c1e300e136966d28da9033a063c8114da99b4a40640c990489b4b06440cf819b2039367e16180d09b3b0b7c0384b6ba7b22daa03dc02f080601ea5e9c3a507664ba2410c21b03050c76b4182f50f46208418e4bbfa64a009256fd0472116191c849400f840e003a551cbbf15be28345e98aa2853f0a7c75640439bde3944845908500863afa3bec0dd0ef934d67a38f2b1cfe3d0c6e68f0101ba0f949f84043881234d2008d05921a6010c7a18e6321b2021c0084d999b320f8c1ee8dfe9b33436c1f28e0a9b2f393c20190629b2b612420284011cd5364e3a681110e9d1cae3aa86b50dae25743aa86b50dae1cac2ee81110e9936460cb819b1ff5362e357961e9b0f22ecbc54d838c5a50da47dc8fb230d360662f88e69af31d6cbf249078db2241a6b9c3b10aa922ae0d288aa855b44a44a2831511b61ff412d89590d5a053414180dd034a23548a2830111ba1f9c9339363033e1824bac856110a2312c156917e9ae30f043138c429adf18946a44d5b8d765ba26abc6092dc535260d283192255351e99791ce9a871b34282873a9a6b020c0084933813e24ca699c6910d4a11aa697c3592a7934b60cf802901ba54ca695c4032ade4ffc1c94d2980524f02693c0e327cd348eb3f841e9a43120404c93b69a3f1c549904d1d8d764c3a462d3a10c8e324242ec38f118a21748c64d1b84b61f2c94e4145828a061a68ccfcf07ca376a68acf5b056a40fa689c413137d343e65f9188955f1b3c36586cd155d33fe20d8cfe9a0b34146e2808d1d6d341604780951b81031612c80c49a0746c48d7496f84b60c544b74a0f8c52189c3118a0e9a03542c1fcc3a115c9073680283f9038e07346f543f987f2377a2cdc3150b3528c65188415141933fe20a89b899ef1b6cbe84cf59ef23e4c3238f9699e32104bee4ceba14a0bd47c64ce98db65b5c3844bbb83121b642df94870b3d206636c85bb2f6d166e12d970d286216a440d88190e22499c3fe82e30b351e365f8878d1776301a47cc8e911f1339e2b9938885ef0bdc91c43238d76098c191959899c71ab418b95d699b352ec08d4cb5a7aa459465a4cd384ca0582666c51d0ab1332e35d82ef0e15332629293de997f178caa84cbd879a5a8a65dc6a708d60dac0314cb799424c7265ac26105de0a82659c5ab26c532c6138830a995f1acc12d983a995b16342da889d106e1f5c1c9801502e932ae1a28bbc9943)))) (q (q (ReplayFast.packedGroup 6 0x1aecad1846e88bf017c380845e8a9f036c629454b83724b14118445f80be0f5605d831d875a11b20e5c41b082a2c420aacebf102239fa09cc643140228c45024131810e38ba02fc239017609d4228805f051604e467a813102aa191c7768e0b0136023405987a10f1231eca6782912021055613a8e131df2023404d80b30f421e24a6781cb0392405c14890ba82630a2c11c813919ea04c405d827508a203dc0aa8647033a3bb48578029013602cc3d083d51ea6034c22f83a521d2378c0438243063a39c408690c888bf02ec09c86bb08bd0f560aa864702720a2c11c8cf5026203dc857805f07aa04241d28e512652432487486972b9e0bd496085a522a50f56a0e931d088610f408580d10aaa5f643c690f882e31aec6ff915082ab055413a845101760a2c09c8ef9047233d404d80b30f4220c40b883a5075643c44b690e282e30a2c09c90fa82ab09d422880bb051604e477c823919ea026c05987a510de11b41d0815521f643fc8788f5d0a72037c1ea415580be04c407b80bb263a1a9409c843d088611b413a845105163be411c8cf5013602cc3cd87d701a2389c1c382a7020e4b042a786c71cee063c103813502e104e62a58dc900be0a2c05d827508a2040c196832b0522394c21f8b9f0e0a040c322819d0c8e1d7c3bb93c90f421f4c069803106261de44a482431bae3774bae899b02aa04e426a8c428eef00c40ce82391a0a3a2c6e28ee71d4e009c06c81c918d91d7e0ce8e7f1b9a3c4c04681c90ebd152e02f8705017604c4321805f1c1e03dc6e4819d0c8e0a2c13a845108da0e843bb854b0052034c9e487a11ba242a47c790e51bc6021c121831d1cda04348614dd1813206743bc80871a424edc734847f021e439a2a5c0f701764c7435291511bc211b41d0843d08a23a2c7738ee10a9612046e84de1acc25eb435e8071003605826e8c0bb1dc21da417796bf229a2ccc2c68eac8a9714ac2a58e3f1dd11dde09880bb08da03dc1d0819d0c8e0a2c13a8e7f1e023ccc7a68f470052037c9c580350f3a1ddc0438243063a38940868f3a9b9338cc704805f017609d422881030522394c5cf8705012a372471187a10f1237443bc819504823d9c90f8de09ba338a46e881c91e2d372604a8dc91d0a3aac77883e3006206540e480d92219394e382931c9c67017c382805f026238247298e0f01ee025405d827508a24c749ee846d1c461a9422084430f3645443d383a11cc21de40c78e651c6640ea732d4df17020a9c81991810b3e4532730c4511c461e944378f5501be3a02729ce0f01ee02ec2288ecf1d0a394c3828ef09ca73a3c29c8e3f1dea152c0888ed72652272a71fc09f295d3826145805f017609d42288f911dd6026c05987a10f1238fc704808d0396533c85681c90522403a71fc275051602ec7758f910262017c07b90ad1c1e3d440698e3f010e090c18e8e6f021a431a71fc28b00be04c47078f5101ee1c1405d8eeb08a24c7423686a50882110c8a88779031e40dc719cd4b027a0e1c03486c69c1f1c1498e8b9f888610f4707475f9e9a2e7c6e64131851638cc7f5875f017609d422881311c7e191c7768e65074a43a271fc53d21f504c67f58e3f0c8e04c47764e3f9fd604c477c4def9cfe3b6401880d51bdd38d60a2914d22a11d0e38f89c50e86500a719c75f0e0a017a3afce330c8e0a2c02f80bb08a24c7423680ff088610f414882ef01a238d43af8f0b1fb23484729475f8c8e03fc14880d11c6a09d47328e3f07421d7a71fc6471c7e38d674c8ee70a7638d2719c28b00be02ec13a8451263a03fc221843d05225a740688e331c461e944378e611fba3f8c6298e818a7212f2719ce331d3a3a147788eab122e3974018802b032a48aa732c029033a024406d92528ebf1d7c8724e618262397629e853b21e9394e1d08fd49c7f09d40984e359d323b9c75389171cfe0244a8a95669c67024404a8fdc9c4f0b1c0684e23816a02bc06f8f549c3300bc7114e0f85de03426f9d6b901011e8e04887a29bdf00b48fc4d4bab56009409e915098a7037c0698f0c9847308c03c491781aa038c74047a3810e38d22a7d5f70a9b01a48eb445fa7ba1c22145c3af18a5017e2a7828b0c8e02ec35d827508a2190c632854d122e423c6a58ebf0faa37cc3d1832d01ee1da46f78f7b0dae023404d804d01661e843c4805f2a5e072483f845f1ff937fe3528bca9be702ec14586470a9e245c75f827508a23ed49638df29bc700d48fb4d29933a08ec4fa4917875e1f52098c0db016a45d4098454d8a9a04cc05d828b0c8e153c75f852b04ea11447da92c7122d1536099854c922f036c48b454d8a9e15325cfc0df016a34a43d08005173d153629580bb04ea15347de8ec51f020244a3f454d8176153263dc6470472382c85781cb19e9314e05d8c4c88bf117c6ad47d581761aec9ee870e8a9f11442a78275051606743ea454d8a9a31361d4846c8a9f1aec2a78e5110db1a5c385454f8f460cb42a786bb0c861da436b84cd0e1d1b8e274899a8a9f1b8c1458647017609d4228852b10da153c74d8ef30aa63b9a436c19d10d9153e626854f0aa23bb2626ce990a9a3a7a408ce8b18f63b4a371c27505160244070812701c20674404428b8dc60a2c7dd809108a202ec76180db04ea314a145c28b01ae066c37180bb04ea1144408809101ae) (q (ReplayFast.packedGroup 6 0x190c258812525c20d4c1aa8253027229a426f854080230c941958ddf0ea6070438f873303c207bc9e29179199636bc16e83a501fa0fb408681390a2634d402180d7131e004436383e51c0e375c7008dcd1b7d00465188dc3047e0a7c3bc845b0021263e5ca898e9cef0eac0f48e689cdf2a0454284ed151d36be733955b003e588a0f4c3af07e907660f481d898fb31f46d78fef03324122734c4cd0eaa14941114e679ab63412732c5dd0bd6179c6ad81f89cc7177c2f781fc83b7076c0f585f483f7177c2f781fa9cc344140684e538bc64c7a629c5dd2e0d0a2e629828a83df07740f74e338e8e1c7cb618355010206cc9624e17921a1904b2497209ae3069c6b84dc5834a52c267ac1a5063235c2155c2ab218d314618d89928ee738143b94a6da4b20c544d24a659fe2410c13e8eb294bf190496642aba11a0aac7a849b389ce2d0a4a6ca6514ba13a452f48df868e4dca3bcc77b0ef21e1c6e28e8b129a385a2a0c5410ee729145288a4918d6292a2a0c54114da394a2a0c9b31c1e237c3b985411413289c2778a048a8328242a04c0199ea3c8a0f8d2591801077e0f881de94e70aa451d4a6d8bf6383caf288df159e2b2c566877309fa1502534c5e32d1d144e7ba8e49009e29b213dc64317ae3144719851324b209ec534841714e5144e8278f710a263912536cc511eea417c791904520ce0374536429f853e385a729cb19166e2d6c6358b429ca3291420b8a4c9c9717ec2fc8b549c872b4c2d58ad09c67411c7b785131c8538b6204956c9c5301a41984e25a5362c6270fd85722ea0152702ce1f1c0a3b2c13e90009c4703f40f380fe93033a4c4c08fa49c3f381413d82791d4d38662fd85ff2ee938562fd94571c1d384ebb58b46944b2c1c20d8b4c9367284c5128a3918d628aa09cc9b30271383e35692789c1327f427789f29c0b3ff475f827f20e9370e014802d004e370a682d55b278a34126f9c2bd0d4e17bc6f94dff806a38626dece991f8e3ed47cd8f0b1ec2066c6de428b851639e406b8e9498fb36bc63e4dfb89ce15524c7c9eb160e29f4562898f148526ce6fd841514fe2c6452289b3158d37ee4f58b0714fa2b144d98a429be708cc8e34c658d1a3192154c2a920f23cec1579028855337cc79582a91e3537ce15582b5204137ae155928e9bd31794c0d4c23809e308a6f3c0ab236d379602a93c91e01378601880d52a5137760288df29bab3c1c3238f109ba351dc72a9178946300c45184dcd809e29b2212c09108492bb65768e98826304c42124dcba4b24afa6e4cbaf2945314e06d8c529b8308e43238aed15463c447cf8f631f9a36f61558a10826302540984daf833a06540cd8ccb1ffd34863ce87bf30ad117e22f8b4c98fb332c63e4d1581c2551a682c56f0d4d332e7338da498fb065c0cf8ff897af468c95f84e91a512bb674986471d392a8e7d286471f7528c601a80331e31280604995608fab188cac747898a6e14fc83646c79bf6012c73143df8bca06d40d6933a87ab024c500428b81ba036c0698f0882e33de46f683df20b902d60cf8aec80bf017c19580bb0d7602d40ab8c7c816b0cac05d81708167532cb5c405f817602cc626805e81670ebc02fc0b3051602ec02f827508a225b426683d51d7a41ac837853901be02d43d2886f021e041c25b907108fe3ca21eac0b3026602ec26693dd08da25b4059828b07aa017c13a84510c861f54171810d021e041c994969d07420e0c5ef810306260cb414887692d725afc040804914621b1c3c487a110d636bc75c8e7b1d6e3ad475d80d92b711e263c48061154641a47f98f232a2a4192551c41508362a8a363c08f0d8e3dd2518cde71bd214e468a46c7809a01040478f2320be29b4833428b85161b1c05d81030c86095436383d500be02ec13a8451099a4c742368443087a0e845eb8a312d3a0342518c0bb00be114451883d500be09d422887d50522332c7258e1f1a42391a518ceb91d6e14e45184ccb810600bc6d78ccb0f423414022906914e23fca6d7d3c9016a037c7924bd79baa36f46e08de71bca026c0278e0517ad34566ea8de91bd638fc6e54ccb8f42009c0418ccb1a0b1e6c3d0878f0f12552c20a957e99973c8c0698cca8d8f02cc07b80bb099a4c7423686a5070e0e0cae686c699eb411415590529997378c82f4c7b8dba332a636ca8f09d22a12629c0e101aa39f2059c4cd016531467438eb71c2a144c75d4b9f9dee3d6c8678d1526f128060428e70884b4e4c7168e4881670f5402f80bb0d76190c98e93dd088610f4384969d01a244cc19680b30ed2109407e496d8c860952212c46d084a5b0a4b1c53b2d8902ce05d913306424c7421e84432d3a034413a934904aa03f42368451075202cc212c38317bd02ce295811b12da0e841ab84250402027c4b180b30f361e743c787a70f7e28048be8c31173d1f5e3eb8ffa94633adc6e083e314612e7e0498e48970336bc87b8fde94633ae475b8d051cf638546288eb494033eb47838b811f51258e75c89631d69109673d8f07084a387a4b6cf5f1d0e3dd477e8e2d2a7d25261d0906290630e94831481185564de23ebd50d203d0f561d983d48fa714f4835477789ea13a457e445f95fe13bc59d405f80be117c38383d48ebf58ac1b4445f80be0ecc22f4645a51a1aa492f45559206264a22fc45f0176) (ReplayFast.packedGroup 6 0x1b5c99b9207138a17742f485e72f96137ca0186b915d92db66ca984b309104e61d781388b1305642c441398022010c90381f10271150604480951c9d04e60088043242604e4a5d80430a820472576c4cf044515060218011099a1502551c04300221ae436b97d9253d1d4e27b8b0a8def190c3a941398022010c9038c27027203f400880430a83481c2f484df02661bda09cc0430022481c613805f0086004499b92070bba5f2c9ef84cb0666484c97d84b12fb20d3407e8103024a0c4c09c854094e70f8c1ee8dd894db0a540b34a5f89ea139c5154a09941228ca518d25914da29524d9c993132e13c44ce42738bd617740fc8e6504e5263e4d98b06916b248c57f40438a3e010a3a5d21d116a297a3a0c64721b5010e1d7804282ab2ca40a2c4e9163d050e0a181828087133436b80112b4a055429287410c86094c03792d300861c1c37f83a525c20eac0a2874b06a62eec5ec8bd70b3328c483941458dae58e43a7404380221d04969815500de190c36b95a504a652ec53981310a4a13ec551874b022e0d4c1a6814501f20e9497083b303e606243858da50d76010a0a2c06f0c86094c09880110dae2bb44c782750b3206241d381448b3316645eb8b6d1d792f5e3218bd696db3ecc7bc853d28fd2bb6321825302621b5c008870b25c21aec1d28189066207cc6d2804295471b5c00881f10e9d29ce36b83ab2c72364a0aac1550e8129969208b4c828b05142d3498f931e03fa021c64314ca010c06a80e11e6129967e28dcb22a928c680f858d20c5270e32390d0931f03f403783309303187c0d781f8884b1774bb74131884a04c2007c087001d237e3da80ec8e8313343a080110a4a147c39782229023267418d8a4c8e5f1ad439748099d7a3be43238eec8ee72db45948b0709d62d0a3a2cebd08b641723a1d81920e51d06266851f0a4a1d041a983b30dae0044111832d0d6a4a7a3a0c0110dae1d3c2ee97cb04451bde39582228a27190c28945999fbe3d4c7c9903908ba423a289cd291bf6468a20ed4bb01f9072e0e58af7082e2bfa20ccfeb1f65051696e814487cf166416e42ab89e613945a1427b84ea51da008c75d00210516a1482a0802313340a286ed002209ec8c180a101a239844e296b927aa0a7c62b9351003603d4bd1427b80221bb40a2827b05373774079811c84f713341d58755075e0fd436341f18bba17a4ac64011855607c437b83af00221d0c0f7c3ab1961004600881450e021c1437686f70eaa07c4155874704f607bc00881450e021c1437686f70eaa07c4155874701fa09ee39983ab021a5a1497096cb23aa5ae43218255075e12c41fa80f7053609ec0b38772855707c40a297cf055317a42ee828b875e56320f8c4cd18a505561d583f4828b133437b87050e020ebc3a287410e92004438f851302aa0eac9708cb107ce028c0a280d127aa56f49a880f907e905161c294170756190c12a83af07ea37a403580f301f2614c11796270289055600884cd0a8a1d243a087450e021c1437b87550a2607c407f80fd00d6190c12a83af0e3e5b2c53296c31b5e52ec46f82752652505c20c8e6f05520aac600822507d64cf4b138155033a0a2c6de8091024e556404d88091ef5106613a8643083237a499e9627083a270c29e8b1116762d345a38cf5159d10767d88dc110211066145871f07420facb5f8225146236944c7841d08322c4246fc2010e3e1ccc19882f311be60940db815f07d631f44c0828b1cde30046de8091024e37bc3de87bf10461e741a08de508b642f24c0cea514e520465768dd5154626044088fa694e70a2c7288a73012614f44a2945294e737044c04a658dee1c041d583851bd232c4ab180d12c2e32d419841f18c8609541d783ab0216043c97083852d9607c216dc3cb00b507c61fa8de901ee0c34119829b05b606240b381f11c0a29ca0f8ce510c862f5c0f88a6499971fc48f39477186d26ee4dd8e489963177c2f683f285370a6c8b14bbfa8e632c45df4a7385ae29ca14dccd305350046008806f199536be35186a11bcd34d605080d0828b051414e4ccb899a1d74629c7550d8f1b1c57f979315f11b1e3638b4d172b13dc59046c789e213d459440118eba0044266871f0dda1bdc5ca83ab075e1b1c30f83f70bda592c1e583c707ce028c0ab80248d8f190c36386ed18a65ae41294c5380221b1c26687551ca6137c111498f848a010c4c74b958022040a4c7caed1baa00c48d947798432094a3a9c64104a6314a363c5451ced144e2a28e6880231d7400886c7099a144c98485ed0d4201bc26d82228d8f133400885130a8a4c24037988c8a271d740088513261213341d585ed0d42177c26d83af07ee088a289c011261213341d585ed0bbe15141d783f7311907ce0188dfe83df3774b6140118eba00420f4c3ab03d1004600880f703de19043a387452df507be26680110eaa1c7c0f9956303de39820f9c513002203dc0f98e328a27133400887552f9e07be292806f0445004637b86ed0e0a1c0438f8643002217742f586410e8e094c0fc83ab1bbe399c35281ef2ac603449cd829f827a315a0f7c0110e8e17ac38086f707561774321864104a607e43a2832b024653fcaad4043848a47e2008c3af07560fd426686f70dda39dc3a987430e020eac3aa87050e3e0cac1f3801101fa0c9419583330626))) (q (ReplayFast.packedGroup 6 0x325a769c99709e2264a761c6b5307d3ab613082ef26a21b74b8a4105959213c456240a5820a47f475680a5020a2cbc5678b4f169a2d2c58891b511ce1dc4ac98a4d283a2c849c384f7133a5b4c57f4c1b8ea2306a756c10523fa02943b48ead1846041476193990d7610bc89a86971d9f0ec43844ec5932e0c645644ec3814a1da461196d3085d029608291fd01493ad635c92ec9933056451b478b836a5fda052c105014a3264588899d169e2b3c5978eb5020229343c598370d8e0ce4b8489f49d7f1a3c34b8708980b171c38440a5820a47f40524891980a224275cd46b0d8d3adea7d8eb3a8be24523c5c6b925da45ecaa842ad8ca60ab2052ceb31d6e325c0828eb5020203fc3c580a49d6f041475993991d6b507408080ff0d8e5c242e394bb2d3a34d41ab811a992f325c29d853d21513ace08291fd19313abe015802f19cf06646734e8f8a0e14145864c99820a03fcb6987210d8e10fcaa885e90c261ae42e3846b075219ac1259507193234d4728d3bd15d5326608d835705762baa611d8551fca14e47ef4ba58d724c62448c891174a3f82602c52d0a6214bc7ec48918a7614f48794873810a308a156c65d11210416082845f0f1a041459d8c05020a21ccb6984ed165e2d3c4ce82ad0d9a1824356970f0ce1303e3548670980b041422f8873020a5b4c4ce831b1ca20ab61568a4c90e704145a645d5878221ccba44105820a1e342948c0e820b041427481550eee0404899806f0557292c18d899a820b2cdc082877716862d8c21b86cd0baa1da41559697020201bc5eb8e8e8bab2d0c3bb81550baa04149568c9916c63014a158cb7134a2d5452a8b192fe20f0447588e7269e317cc0489fc9d1f09447d9853b20dd32662948fe90a7643f2602d1e500de19945fec38307e9175664c8c0517f9041608285d51d1d325e7e085391f7d303e7e1853b216117560828eaf0ba9301627e8c0e946315842fc88e48bab05543bb8b4316c62cdc60286cd086e28c48998a5516c63ab43b4942b16aa158412d89130d6227f473485d5192e2d6a518cb43166e2d8c602877702aa4ab475982ab086e1b34a158b55226628c452a96c704b627f420788e90d0d3ace02f96d314613abe0828e8f09d22d1427481550eee2cb428286cd1d5e3ab43b4942b167a1804354883f0ce2575c4f9862b150a4a0c59f4eaf86320c5c4cd931714953ab685a853b1f8904160828b4d167613b4156d133164104160828b3b169a293422f84ed16422b3c5a68b2f169e1b3459d8943122627d475687692d8e50ac4ce82ad168d3ab69238529217104167498b3b169a13b422f8acf16422d3418c80bb020a2672749cb4d159e0c5c5264be98ca63a4a5bccbe909e613d45bc4be9973213c45f44b9b9736104c5e64eab8ca658e2753c01b2c120202622c06307ca0f746224e9f80c60dac03784209d3b23a43fe88eb24ce053474cd1212f860a0a74ac78b1d2719742fa4a5f9e963d742c68f20931f43bc880858d207d1dde3bb898e9407297c50184e9140d276630896fd13b10aae5a084e916bd055615581549d1f2b5c745c4e9159930861d98c209d0f0ecc1d7866e9d0b1ba48b54c1198220db45c64e8389ee2bfa740c81f2b2d39fe2798b2a9cfb1d548e54e7b86920942737ce6f159939de19b8a8c9cdf13ac5624e698e2e1b2c96b920a9ccf2cec732c4eb15fd39867308b29163e13a45904e6185562d34728c4ed1675392606794169c672d2c703c4f5160938162748b409c032b5419c89fa97e74494343496f8c0a25ba54cd26722410abe1578a98978b53b45a74b71aafe4eb49c2475197e62f1420b8b708dc31b843a84dff842a08842fa4bf388362f122f8cbf3040a082472045e18bc217c41fb4cf9924e628c67c4dfd86b20e526fdc537025137be8b2832b22f1372604f8dc89bcf027ca514de5810a04a25e8c09317a131663128c58944301ac5104aa38d7e2a8a470c71911c11916300864498eb1ad463a49078c1e241a422c5ff108937662fd978a96e7065c5b9491781b6245a617c525185d31ce314932287b3182c1ec462d81b231ca004c02b0011163e316858e9baf1c84b3d4dd58e425b226e6c6bb2cf1371e37297309b3317ccaed4bc5978a10545c84bff9d5207246e34a198b562ffa4e1c9c32191285e6cc8a19143e13a450b4dcb969e2c442868b3a9b870cbc5ef4dc18a4e47ba6dfc6e12d6d369630f8a6907f513fe27f8da49b7b1ef4c2b4da5aea62c6a3a0d0e30e82417248ac04f122936666cc84e509e628aa6ccca2709da28ca6cac19b1a29303e64c8c0e9a3343e49eb907099a75c4cb3d4c7da84a15da62bc6c32821314e8d791b10f9930065ef810097772eec6fe83dd1c0d2eee1f183e521b10b66a3b92e705b12bb67f38faf0c8e3f6a539ca731a312a8eaef983f17bd27164c9899d09ce266a233d1c12aa1118658085ab16050aa69b393032c2d0a6ea09864e84e717e42ff899e82735f6469a40439b322db457b40118086004432181392426094a09cc1390022010cbec8d350dae0a6c1d782a9008600449039337069a5f6436b81390e3e1774be5855b27b6179c2f484df0446040405d846708c202e419882730d4d0aa61d783b30086004490393db266e17a4ac381390bba5f2c099822301762a8a09cc1390022010c1549206827304e400880430e3e) (q (ReplayFast.packedGroup 6 0x12aa48bc2051c75153e48b854e87cf0f9c5754fad8d121a3c2544f1195f22c7c2778b288c5b00c43164e798a663eb22a7c54f1e22036473c4ea3805200ac7514e47880a10047234fa98b7e58ba3bcd5d30ef2051a6e5c5bb1bb513fe27f8dca9c4300c40178e209c77082471d4c1b8a7e24ca3a8c75118353c2678481cb16953e9e1a692889c8b406c722413f8c3e04fa78cc07f05b507560a6860503a9361e2948f1883171b440c545cda33a17346c34f438d4a10c41c786d110be46747a149078ec2241a74ec6b11d393e96bd48a529f471ae49794f9fa0720e8c81a4e8186723a04bc14f9ba21e585a7ccd20b236a2c527b8c3a51ee13dae7b58b629f2f1c5c31981a323893e468d18b409f1f0d1446b4f7f8d6e17141c24c7d8bf231f26efc5c5070e377a76cc4371db12fb67bf89ea976f08ec4f74bab976e14342858baa976f2edc2878bec9f033e04286850b16193e06ba78b0e9eff2c2419d8a7c9ef71b543f74f758d721c3a7b8c35d073d3dbe35c93469ed727f419d8a8e9ecf18248914f638c0e264a7b0c63f2b893d7e11d89f083a717fc11d81a303a525ee0d281a712f53d7619b8a7e9eb357b45ac4e698ac639a20adc5e90be60d3c0ad96272c1247020adc15b23810d0e0da8342983f09841504ac395864a8c60f4f55899e1c227a8c33715090b5e17182d69e9f1adc384415b82b65822795c5bb1e564bba7a3c6ad0bf618947a34f4d8d561ab4523406d8c3e01b2442c8850b653d1e287867095cf1aac3548ae69e8b1b449ea9619282d3cfe30b8f3e9e875a7c8cb4f3f87121b0cb0d4f3d89f60ccc46b4f3b8c7e2ace2fe8ab28b1f0e3c2c74f378b523242798c1192e9932ee34a8cba97d70e045f54f2f88664f3268fc6ad1a3d3cb61b586449e570e846ef42a9ac7a0aa2793cf1307e53c9636a825f24713c8e31d824b2c213c7e6948b4a97e70ce45f988b29e3b1ab4ad34f1b82420a9408e4f198f1a42e278bc3c92a111ebe2b086af0f5d3c1e3528f069e2b2b3c5a7833913e93c4e2f185e90ccd21b6347886c9387270c82b4f11922e153c74d4cad832632b2784c1cb1e113c36128833126de0bc2784cb1708262c12783d30323513c1605d82f09e07516c2704cbb8d1a1a8c3508cba9e032cdc565831714913b167628b28800b001400380ec9dfb178c2f4866a85b706e416d4e598dba2aba103d04f1cb2081c8124e3d806600bc71e4ef98bf64ce277ac5e50bd619aa779cda903c6006c0af4eeb8cca1da2774c91528be4e42747ce8f1672140c58d4ee7a3ae480a67fc5bb225926b691b93908c3326b467f89d08b1318642c44801850620043944ee18c021aa49ce4ec9a13e115422b8ec89d87116c7794e6f833e54ca345c68b0d261c3a729c69708d506ce30f8e5323c60fec0d981af2401258e6ef81628deb258c37a8faa9cbb0f2421746f58a723eb2375c6f50dd61a9a5cdc43f15b91d463a88b9a997f1b6461b42d783020b5a5f5c5e52c352abe35d943494cb39747ee85391fc507ae0f58bf48e77622cbc68bea8e632abc39d41bf87520e8c1b440538bea014c0df434382fa08c2052c343197e029434686a10d461a6c34a8cbb0bbe1cc45324db59d3e088a679cbdb16990db65a38b2106da2bfa65fc0a50d1a177c39883430d421a8c34d8695197605521a1d209014904166da853b19e502960528105197e0d0c59d8b21176a186c7324343814a041465f8e6f0d7a11d4aef97ab0bee183c5978b3b169e2d1c4ce8aff16961b3438c84370ac20ef431288e5102a068c47389f5068644cc5438c5f149939be35e8ec3176a24142fb861b1cdd3b66312914309ad39be5978b3b159e2d3c5a3899d15fe2d2c1de8561034a239265fd1fd020a029435e82f71d862ed4482861b197d3476177935122ca4ad265fcb2f159e2d3c5a58b4716422bfc4ce84330d9a1894357836d1546293465f91af0e6e0ccc5e2833909f64f544fa817b2c0132fe35785610e3623ac47492672472464412f85a92d3a2a1a551c5610e36096cb1d912085ef32fc23a4105820a029417b91fd1546186c68e91fd2d2e5d0407f91830a520c9e040811c85ef029408291fd154647f4191832701fe04048c18bdf05ed2a8e23a85e5232603fc0808d3515460bde294811c820b029408282f6993b1c6c64e42f785ee2b347708ac91db239ba770d5df138b139c56242f785ee271476cc61b1769390e58484eb165527164e28c9789ce13c458f49c595fa26ce2728af885ef577c17b8b4509ce2c2217bc4750c1e5eacaef86bd22660bdc59684e715f50bde4d989c5034a325c7218a4b05ee294a721c4e71682250449f8cf0992f139c59e49b3926224bc5808993148633c458242f7877a28c2082c10516722b6417b86bb08d22c24a0e86c189e22caa17bcec3134e1af45ab8a57062a053417b8b2b0966059c80142f788ea577c3078c96820b44c4761810505ee2beca0e8ed285ef1b043b086bb0e6217dc2ee86bd0a0a0bdc5628ad52fba23ac44594331c861b645598ac685ef1b043b08c970d761cc42f186bd283a13844d9843105ee13c45938b2316161894bee85612e6d0bde21786cd0e2e2c1457c8b012fba072c25986af0ac223a417b8f8e9da713c458e41059da62ed42f1955102093b4e7618905176a325c65f8ed31daf291c2788a429da70c547694c97885e) (ReplayFast.packedGroup 6 0x1ddc0ef416582ca07ec05c8069236d09de00981ef042201942ef8bb50d8d08462f686a109961d8c2a283fc83bf15a45268b4d168e49dc4ce41738eee117a05ac0ff00cb018c1b581df12d2077c00984c7074a0194063806301f207bc3828701075e0abc1088451241205cc3aa878d0a52368c6248d4d1b6e33bca2080b482e7004c03281df03de0abc26383a501f21c1438083af0422311405d894d0eee618418985690ad62e245c58b7f171e2e0cc38928d0da21c5421b916d11b605cc2078d4f04ee342a157c013098e0e940f7870100ca0ebc38281df01f2618429584cb0a8a22348b6927314e6328c9d189cd055d29ce8c18d3502264f524e6c07d018e3f6a446c5ed0bde016c4e6811c83df07bc2ef97cb00261334c4641ef8026132c90485df1119077e00981df075e07ba0efcc6500ca077c108d88d26125f7c12a41df80ca1184009870518ca131cc3085ed0d421d742a284db03be0842230cc6508a61182032c013075e01924b4c0f9084111862ef97cb31190196229801300c60dac2f385690bbe15ac65889d50cd601941fb80f9188a2c1457f94e508c252721fbc4c718ca1c14031836b1962177c2b7920904464c243aa933b042214a40ef40658bbe179c4ea866b00c60dac65884530d2a15a434697cb0e1625a442c83f718ca03e4622806517250fde5bc83f717c127561d98012911b5f2c3b94453899e004a1fec4db0ee50fde03185691821077e35182a100c615a4a558f811a11061e38285ef0bbe07e4031836b0ad229ca032c06324ea3432009c06507fa0ec4009948f0d3632ec0ef410588d24e62063cc6722da2752032c06500c60dac34d8cbb0bda177c1fd920900260fdc11197df085d01961fb8105297e004c031836b0ad203e45718703111a114c0328cd5292a62944cf40658ad615bc082869b197603e42f786a3061e2b8c00983f70bbe2ed4381888d16d20bbc0c380b7018e52fc939920900c60dac03298c313990196031807d297a00b403291f896d3004c08294bf0e062da42ef8bb527312da634d8cbb00c615a466f8d6319fa35ac22a853b29e922362f780f9297e177c0fb866511192b8e1b683f692bf2b3c4ce83191699114e332825487ef004c031836b0bda177c22983f7291e311457f4453820a004c031836b0d36177c65d8cb1241203e422948d38cca0954446ce9f085d2166031836b0d2a1a8434d85690d1a0a44682436d8d2a1a34767410581fe0db4082870316d2018c1b585690ade234c9848ae310b23314a4a8b2290b32da4031856900fa14ec4468c8f199e36cc683845b013615cc42c48d386da48245b4815490b3257cbd3436d86da35cc0098c7901fe03f442c85df30b61d84346930b279e018c1b585e70bde455c63f8f1f11a660cc6d789c119da08c2469c6950bce1a842f7869b0d1a0bc46e18df304612166904807d16d2018c1b5856b04462f64c198daf13820ec446983a300c600b442c938d08aa48aa63fcc7f00c531e663c806286db523c1b6471388aa116c6474453976a088a1b6c01316d2077e031836b196215a41b640ab80c60dac2ef856f2675004e00989270156004c34d87130ece151c65d81df02020a4c8c18453227a094a229c7130156077c08082930ec652fc2f785df03f20cc42f780ab03be0404b0b984e83bf1c4c38180130a8e1d743b38763015652fc29585ef01f2321412a88a108a6077c05b91b6990b17bc35180f9061e52fc2f385df0ad615bc0fb8c8505de02dc0c380c704620d5c0904c858bde1a8c187869b1976018c8c193991ac6330c6538d6708aa38fa055c0130156249e1d883fc815703f42b5856f01560bbc0c380130a56179c2f792cf01fe0caca4587670eba455c4938231084e2f7a055c0fd0e261d9c07f91570ec61a843518c85003202ac4e08c9b19db179c2f78081022608ba64dc0130e26151c78d4c8585e246dcb1e8e288e27522c009c0130d1a1a54386876300c60dac34d8cb119763212009cc9b0202326c389806306d632c4295856b0ade155c2ae870303be0bbc05b8187018e234ca5e80131973147469a4013802601947ee41df8d3632eca5f918305e217bc2ef81df0582046c5ef916d03ed077e032801311a6077a63ccced18f2495465c4c7f9a6262dc63f4df3858237ca64dc55d1f9e1d8c904869b1976018c1b585ed0bbe0fdc3b941df83be3f72032c06519353f76031802d28a647dc676886b1ae93f6ea9480629f9f03e43894c67806a00bc6334927924e08426bac45509791c4e031836b0bda177c1f986a10e2615743b185570a321dca642d2090ee5249e1ab8927190935cea6b94e2998b018c1b59492990b018c6ba8c8524aa331264fc5531ae61c2264dcced01b2326a0efc0330062327a029c1df00a534e64cd8cdb89ca265a66bc0891f9d29cec588d39133d0abe2ef85ed00c60dac1f9856919b6326ca4a8a73055e335a651cca319b6035c64d4ca381aa03846514fd5836a09327e7c40324493f362508d349f8f475c2374fc387264bd421141d98caa07627e0d0b50a7242ba722c4c70021245e48b8e449bc7064c6f14edf805200b476f4db99b7241aa107c633041d3efe2f89057203e082c7274471875e0ea42384db9a0c6393c82e8db91ef13ef62f2927a895712ac7ddc3a108d53ec61d088969eeb1b6c2618f7488e710f42394e3b887a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc72494ea91672d2c02f8cf28c3b2d2c4598a4d0c3a5eb49988e6516411876b9582f31d261da430e94eb1e2a2d34acd86ad0bf659b45a4461d84b60d0c35b97fd0ba223ac47488e71116173c5e18a3315722f8c554861d0b522e1a55cc4350d66312c73486cf182e566c55c4b8987124b7a459ca4d2e56096c588899d0782069418a85ff0cf622cc261843d0d6e4b7c8958fb1150d22ce5908a41086a1acc60e8b488cf70bcc4fa8f1517e622cc40f867a970f2e3c60c8b7f8bfa59724a3c51d0a4e2d3a3d7c5b924da51dcac045a7810a024c206458f898a04cc4a342b3888a32f427140bf95f602fc53e97df160a18941598af92f5a264c2c78b0117661af456283132e4d163ebef8b0500be290cbd68993125e24c436687170b1e2bfc28291f311d221047bd8ac5086e232c57e458fafbe2c1402f8a432f5a264c495876309960ca456283370b350ace53e86b508660acc57f892b11da4c2c18983291602264c3d78ac4856710cc53e97df160a1b3438b850523e623ac474889910be476c8a3838d0b1e290c1968b7f16021584357923904be0acc56291bb2d2e4b3c58193f90bd61b640c185a696ff1c5c36684330a0a5f7c58291f311d2217c8a3838d0b1e5ecc521458f94fa1acc3f7932b16024bbc58140bf95f65b7405f97df160902fe56286dd0d6a02fc57c97ad00be264c521831504b62dfc57f8763099623b4bf6870916020b8c2c74b7f80be290cbd68993062a189449789310d9a14148f98bf311d621044f58b012b362c0c2b1976d076e554495d8afc817f2b1436e86cd0e2e10cc05f833913d62dfc57f850523e612cc474885f228e0e348848af703162c0a5bfc6b512561d8c476930b06260cb458082731326290c2b086af1a3502fe36e86b5017e2bfc495876311da4c2c1968b01132625bc52140bf8d6a1b3428297fd11d2239c42f881723b602fc9858b8713260cb45bf4b878d6a4c2c35e89931d5a2dfea188a4296f30cec36796de96d31d7428f933695e74d54571c3b318f52abe36d86b9087a1542551c5630da23cbc4664a6185aa3f3214ec26505392556a1489548e5318243944a298d9a20542858437225d284631388a894132b3418c899a940718247b149d5b01a2b624e6c3a5214d27069ea968b26a125a64b4897e93573d445664969948a276c9a78a4e8dcf1b9c79d429d82ae0a724a3c51d117e1a9437480cf069e5d0c4a3494d867227ca4a3c44702f60b8249dca7d305a2b12062c5ab0189249e2fe860b1345163e2d48bdc83b31b442c7401380260762147c013051d246e0098e588f17004c3c546eb80261baa0edc01303b5245e0098be891a7004c55748bd802651b2029c01300a50ab600982ac9157004c6ff488d80263a52430c013280921660098d9c8e5b004c6ad454b8026152a389c01318d10fae00983ea8de3004c4d541d78026075a065c01301951a9e00995368d47004cc2146a1802644da34dc01326f91a1600986848d2b004c8ac449d80261272346c0132bdd118e00984628beb004ca8342178026085a15dc01305750a5e00982968bdf004cab545ed802651ea2f3c0132805177e009934c8b2b004ca28456f80261bc216fc01305bd15b600988bc8147004c051456b8026165224bc013092d15a600985f48aa3004c35345498b5218e22a2c63b2ef913064f9833b150912264668a2888c31ab43548a4e88bf1ab43548a6088a72d644fd959b16a510866a595f687fb004c72842638026098ca368c2c87ef3d7c4cc436d8a163b621a1c6331d010abe3588aa284ef03544a3423188822e92108c0cf1d0902ae26380aa83f718fc1a141ef857a2bca0f5c91b19a5077e0718b8680f7022403d41878a1221820b2c0911b29031e5018a08816b182445540ab9f5a33a203ec455127501960cb8a1080c71b44244401380260ebc0634013818e249c0c38165018e234c0b280c700260ec4904869b197601f42ef8bb500c636d40554063a41262d434d8cbb00c60dac2f385ef0d4615a42ef81f704461084c1980f309822fdc6d780b52732270408480651aa6245c1188a1a830f0db40634165818e004c34a868d0a92327a063c0c72412018c1b58cb100fa177c5da8172818f04cc009407d80fa0ebc03e80c702ca004c07a86950d1a1c2c2a883f682cb031c03e80130d2a179c2ef868d0e0a216433397cb01ea03dc9048c65030e09547aa8db4818f0ecc03ec01300c60dac2f686a10bbe1a3403e80c72566154c07b846b24120fec21787610445031e1d8807d802603d4031836b19621a6c65d807d188a2be405ac71300c501f607b801280cb018c67e85731ad5004e0ef816500ca018c1b585ed0d4615a42ef856f08a602d45da8013053a4e041fd80bb3119004e00983af00ca04040328165016a004c2ef8bb5316a018c1b58cb12412526422981eb0e02077c01685690ade15b40f780b9074a009406380692732337c6a08cfd1ad6357c03e80e10ae6384c67341ef80c60dac658822283d71a5434681df13aa1c2a0efc013075e004c26680130e0a01942ef868d0e5a1c1c2f3866708a6018c1b58cb103be52fc0b285ed04aa398c0f5822283bf004c031836b03be0ebc65841df80261c14230416582ca018c1b58cb1075e004a0b2c27718ca02ec13b8c6500ca15a42b78165002601942ef8bb503de08442f781f72412) (ReplayFast.packedGroup 6 0x1e7c3d680c1054e060c0c49825243a33e23cfc22d08ee06cc794848120c60e9c83980d9080a41c47bc809f0222043c7278495074641ac2a095151ff604f4a1482a718aa03042ccc7a90f6a14a42688914845b10148388f7903663ca404f879f20de07d43d4859920d624cc0878e4f0f5a1e54027854100f2104c116459983663ca420290711ef2027c3cf906f03ea1eb441e87950f521e740878e4f009e00c41d883a907464174831802d06b237f400b858b0b3204d40c28201270a30d46f6479f880a41c40878c66880b06cc794840520de3de41d783a520d6418c1d5848720ba0b14414887b0f3d20c6243883098cf0ebc1d583a51b7110167bc81b31e5211fc06c840501e64ed46f6440583663ca423f8f79013e07d43d4879d080931962748a4a845b48bc3ce87b5186a37b4abf8e4f021e08b261ac0f3080b4e2c75e422d880a3de4026822c8f3f55dc8318d970802043c838440583663ca404f8f78845b3de4abe9070836704240838e4f03663af482b822d02163de4838809b009e319482882f501d61edc3dc879f0f2a30d48258c67080a102455c906a98cf4e44020968304ea0bc2632cf79009e026c07b8ded3082134c83580ed0f6e1e7c3b2d38b075e41ba116c4950216033c83895391d1e2cbcb8d8b4e83673de40d981071c9e03d4828810920ae0bd43b282cf04d2407c116820b13d11d9608490571ef2041c7278d3502165b443b29070836704240d980a1092a02f4bca810b1d7239820d9c0bb20ae3de4050849501e603d4828830b23c20bd4749939915ae06cc27a8c768ecb03cc07a96eb1bda4144269808305ea03bc3dc879529f608042a1c4c1168912563b2849520de038c0998fb2892b1d942a18f291a7a04cc7d980e101b6412c75e80a1092a1d940998fb301c2412c2a18f2901b63af40508d3d01a2280615f82cb05de032a24ac4bf092a26b624782968ecb1d947bc49499f022d142848b38914302144d68de48ecb228483783af0266228483785431e5241ac2ad8765022a0e946cb476582663ecc8358a010f7a1e3c049855b0a863ca49c88764914304cc7d9852b0a863ca42588559114204a43e0880d12923af465c82a70aba045c08a8f7920ae393c1c8820b203e0b1c82595af076241ca4a4c4b10a863ca4295845712923ecc2ac88a12a0a026c7bc494998ca41c42a18f291ef24e2c04d84d30f361ecc083894898cb150c0858f289293373c72745438266150a3ccc4b11d7a026404995532a0a12044a497c88a874a842a183a920b9150e622854320de1154622854320de14ac7bc87991893120455c4c458ab20ebc2ad4c2d87c64e940304c11826615625f1c48112912ae61d1906292d32ae47fd48bf812622ce1d7906a8eb357443ac48a1810a1d9608a8e4e8eb3123c2a847258a7e424232bc5370a6a42222bdc57b0b130c949fc457b864a36648f2861f0e46447c45583251b3201bc0d895eb22ba4794129865725f1080e0d1823b18e507163928a55038a291c10184ed1495080e3928a55038a291cb2d8202885722cc47e420389ee290a0e2d7571496071421e8a490af6295c28585891486080c528920b11d61d94529842b1132294452797fb148910ae90285a919222912101c58914861c9452a842b13b6080c30085fb1f4a293a2c4d75714961c942778a54885718fcbab8a4b038a10f4524857b14ae1b3422186a50d3a1c9452a8a452bda5fc451d88e7102e585451f982f12fe177c65f817d237d080e0e2843d149215ec52b84430d2e1a3cbab8a4b0e4a29541008633102a13bc47588e714861dc410185892eae292c52283c1085516268f38389199616248df442b8e4a295438a8a4f12d24a34189960c840718cc40a88eb1116213428584110856294c52286490782080c2d48a31240a293a0e2c1c514ae15ee3ae851f2eae292c09992fb22965d6c2ad8a51096229242088c6b1489071626586b908d60dacbab8a4b0e4a295438a876514a617ec312875911d6239c9338771148a0f042778a430712293c354928d2de615ec18981a102920714450897e8eb35c5c52488bf14761b3c3ac4765aeae292c3928a55174a13bc5214759afe22912392c7631822132c3ac8a570e2e1d9452997ad12fe17fc392813323c2486496c94750ab20c4c5f185e5149e290c27d851d147e15845248a45034a23649b08a5106660ce419b89db147609549fe4c119822305e3b1921698231ad45238a4b0ec646642758a4297d351dcb3147598eb2452a5f1c329064229525f0c4c50ece2f660998ccc976b1b5c8f84ba582661d9c21592a0972713b44cb4b8f898e5fa25c5c6410e9d1e161f18784970f115c25b4ab9a29a04f48c295c494db0bd4638495b813e0ad406049478a361562459c4c5002119ee14a8a6d0d7a4e62242c7151ecd074630487292bce074223cc48508f23d5a23dd0ed08f63d2a30ec61d16421d5496985251ccd18763aa86b512b6481a197c5c718f50b5e28e89472e56148c29384fb05e618744598b1116962d1c16b8769169a13b459084c30d72017c55492df1d2616a479642d78ac20f0435a832f133a5db416b88eb149a2ae48ef432faf5a0cbc59084691cc90b5e358825b0bf215844a28943034a210418a97272eda053433d91df24162a1c3ff828106662d2406782d691671474b8c461d96761874bd988b29573)) (q (ReplayFast.packedGroup 6 0x3be077805720de00546248f288003125407784770002393c02b906f002a3ca423f90712976080408c90571ef203047d980d501261e6409480f90f7a4144052882305ea1ccc1a040ef81de1ec4437805720de03047d980151e52035429d84ba81df005479480c101de3eca03cc0151e5203047d987a900f203be6f38f7880f3005479487bf00ae41bc0608fb301aa120483183a320d6024caaf405780ae03047d983af0fa5015e45980c11f66005479480d50126015c75e807924ae22c203cc0151e5201e4418907080f3005479480c11f66024c06a80310002393c08c8f7920ae45f46f595130f86412c15382b50e0e407c83983a514e225a202bc0c11f66024c00a8f2901aa0004727849500ae41c408c8f7920ae027c13b904b075604a4a8987bf056a48bc80f817103de03e418589cb20a1015e7bc80151e5203047d983a50756418c82e8487058a3d246f340158002393c0608fb3022a41c400a8ebd00f222fc1d7906b0a6e0e941d583b320c64174200835907ba348c20f87c70e862154070882f20960a5402b40eba45e258203cc0011c9e04548388f7901823ecc83780e30a6a03ac83580790f0a37b203cd06f00f20004727811520e203047d98535002a3af424a81df08ee04e407c80a481d701e40008e4f022a41c40608fb30a6a0e8c831807d88fa077a03cc0011c9e045483880c11f6614d400a8ebd02261254049808b20d637b41d183b10752418c82e847d06b2115403e8b2107a62f7ca5d842f01f202ec72a95f0802b0004727811520e203047d9801500f203ac8378535025503ae06088bf1f6501e600a80c130ae3eca00acf790f7e1e741ef8f7901823ecc3ce8055015a0eac3a240019ef203bc79480c11f6603540428405018203bc7948fb301aa0214093801501de3ca404f804f01d6069c0a1827501823ecc06a8001066608cc042802f0f7a1f043e1878f0f4e203403c8de703660a9c12f81cf0daa18d48258807052a05ac0158ffa839f03047d980d50402117480f94291b220bb20a1c0c11f6603bc79480d5010a101424a80c11f6600040778f2900e60474116833f05e2412c00a85270c6a027c199804f010a245407583c1034e08040608fb31a7634dc947845d203e466c0a194290fd63fec40b9119250217dc0e7831304f207dc4bf452781823ecc0778f2901aa21ca202c7b52a810cfe15383530b3206ca116c0c101de3ca47d980d5010a11dc6e440ef800208cc0608fb31a7a028407780e301c241bc8258dbb1b3e123c261829681df013c0608fb30002045c8388bd120d614c4450840915710006119801500e603047d98d3d20ae048408d820b203e03bc82580e10001058e146855081df298405081ef1c4e12645578296800303047d98085046601cc090811b002a415c105901f02c61ef441187b304021254825800101de134411680cf0a4e060cc128cf8845b34d429482a70e660cfa000c405000203047d98085046601cc090811b002a415c105901f02c61efc917802f05ea41441168d9123f110160608fb3010a08cc03981210236005482b820b203e058c3e0880d0f7e48bc3de87b3009e03ac19a82f520a208b46c882ea82c703040b18fb2846703047d980851d7a348475e80c11f66036c4398ebd01823ecc02a80730466365c3b2906a87bf4e2c837423387420e94be4416b82d647da116c29928ee07040f694d11bd900560608fb31862005479480d50f1e1ef4a044015802a03047d98c310f1e1ef469e822d0466045c8388405209607bc2a0906f01c60f7a2a0c0a11852573c6dd8550880b1e3c3de80c128723eca1efc5351bc908ce116801501823ecc618878f0f7a0214039812102c7058c05080c11f66389c248887d20dd08b60608fb318621e3c3de808507bd00560608fb318621e3c3de823301823ecc0428c31002a08b43c982a70f1e1ef43e882f104ea1f5c43e906f07561c1c3a1422d81823ecc618878f0f7a021411683dfb0ae3af2116c0c11f6630c43c787bd010a08b414a8233a872412a116c2a701823ecc1788163a09603840934015a03e03047d98c310f1e1ef4042812701823ecc61887930f5606cc79487db18663fec417804501c6036c070888f20de3af48258135002a0eac14a918302c64174228857106e506ce06a9394818306cc794840520e2043c0888f791c9e415c02780c1203e0ad411687930f221eac3da94df1d7a29b407a9050845b06cc794840520e2043c7bc811120ae08b4060901f046641bc727820b29f6150445942339c9e082c06c848112b6418c3d6879529f615041d1906a818308b423b81b31e5210148388f79013e043c72780310f3e0304011813503f604f47fd839f0056418c240893320dd03063cf8201045a06cc794840520e23de404f810f1c9e04443a5906f01b2120483183a3074e0e84835907320ba150401694fb0f261eacae480c103320a9c8c28ffb07be08ca3a5c40520e20444087879f0e9608b423b8f791c9e013c0d98f29013e12541d783a520d6418cab785290f22134446f479f880a41c40878e4f1ef21e7c8378c35030a162c1d783ab074a20f261ac79f20de06cc794840520e23de404f810f1c9e00c409a813d1ff600ac1d290631267013c1d783ab20d64174ab7835924c520f6831906b20ba0d64695479f880a41c47bc81b31e52027c088905701b2) (q (ReplayFast.packedGroup 6 0x13d456b404b8bee076c45c877103ce22dc88b841b1b4e36ac2fe804b2192087c1dc911905fa3e4a10fcb1b1eba5f7458c8b0d2b26033ca0b8a4483cf18943138b1a83b708e45b5404b883636b42fb8201038208e410f82210096079c0ed90af076e297445c8b6ba3da5de43128b1a94bb106c6d385fd0e3613d452e911905f23e4a52ec6250c4e2f3a0a7ca6f0bee092c11c93e307da29745838b1904722d7c2fe8599116e211c2738bef029e23245568c0b071a16fcb5f4a5d87da381c27a97c715ee17ec2cc84f311722be43b8805f18ee13a47078a5c94df092c5a58aff04965f1c5ba8b6b162208e48f688b909ee1dc4590928d1c1e017c6ef8a6e96eb17dc5a64b6b8bee3a4c5a58aff00be2e52025ce0b009639c255cc389174d1cae2919454873b1d543958e45184508de31f81812212201c11b839d00fe5992550d1ad1e7a1cda536d45301c603542454a618db66192508c4c50aad000e04984010005260e026808f1859249e2cc8751116d1e26037976122f2092c0d697008ea31c641e08a1088eb390c30795e108e9183e59584e5169d144e3b4853688eb2d8c1e2c4ed16550f0e1e183c50ed511c600b94d28647069c62142798652016a0dfc7891cda14f471841238102048a02dc05b0c1e11d40db405b836e09cc19496970bee44e41a692510d7e5664138869927f211d42f285e304a24c04aef874300b606fc13c84cd014906feaef811101e63404238832280b704040888109021a33dc02d8025037e0c8e3a8878d20cd09ce194969723b209cc19181b713f6577c5468b0516822ecc2fb86cf077a249c5a98a6d134509ceb4b81b72bbe09cc8f089f313d61d8c27389f484e709cc191c333227109ce8ec9697036e0c8c139876323c109ce35f95990d3217dc5d993012bbe144c13980bf04f3130c13c8fbb094909ce5308b3b077a2a1c13986250d9e473c47592671116193c1ee8983168e44844ce4983930629bc536c56122392986312977909ce22dc88b97fd239e141c55041b7836e242459341b78bee06dc5d98b229397106c14d498d8c8609440008689976e265a0dbc1b70d1125a62fc85610e320ef4b0997788d132cac4cb86430eaa39f4128868913dd06de58f89690a0206dc47591dd2fba2a042248b1c836f25a458f898d132e16ac59286d90c4a17e42b0871d1116325c57c861b036e27bc0d18bd5161506de0db8593069218fca1691bf0ad126b635a832908d1263628085f9254e22ec45b8835222e47ccbfe97dd0d920ccc4c69341163926364cb9363148d25a63a18b2092c3105c3658507281924ce4b08755126525864b08ad692c71114b7c84aa92c3258427a8ace92c31d74499446f88de2dd4236495b89ce13ac5904933af4a484c2928acf09ce2b32495c4370a1639a242ec4330ac61b4442e4915862632ba46fca970a0e2a4a45fc1af2609007600e801900d2507a459c0bf1721223e2fe85f916012156280850d16cd195e32b8fb71f6a14cc7dc4853817e2c2241ec525241920c642f818a905f05248bc898d2c0d1b4e47f86bb074a1b4a411c319034a0742403c0cf2ce91cbe3aa872e8fd7340cbbc46699f7a0ec433447d7abea15ea3e9c345223d1f1e31998068f3f0c545f9479987020092180c25f06011e468df85de8f1314ec29c8e2e8f0b0b7c44847658f124192392c78920cd195e32b872521151d5e3ab90cb0a7e43123abc5353041080e2ff820289ab3ebc26a8faa8537189414d474b9e4240d4240903c8e8b17e4bc4447b80e203f223cc47908f51d0e194892a8d1308ec000466ba192100c8604623aa1a4ebc61945f78d6a4c2a2a0c54120c11666313977a8a83393420190668a6f09449288000846b1d5c11a45278cbe15a228bd0670a5a419226ac5371cf112b60a481d089571aecad58550892b0944000447f80be2b2222ec6b32ca9107e28b84df09ba17a434b943c867f107c9cc8303067d0f562d58c7c867f14ac1ea842f067e117423f8cc9165111fe22e84f1160d0f561ea845d27320c0c58384d5075e0ea475a43d5afc20cfe22e978f273211fc986852b09a22c6428384ab092a1da47c990f905ea148c8648117023204447a98e711fbe0cfc48a83d506ae1ee4100879529f512569cc845d08fe12b418987210a4e150491f84948a8317a42f986131e46092c0fb866b0b824f14375449588ba4e6498684952dd65e3c58c85070c623c04b9f88eb109a513c1c688ff1c49149e25684e089ab13c459444ad887e4e64986852b0d8d12ae209849588ba2c1a23fc45d15ad103631383b9082a103222ec45d18ee13d420fc41f1d2511761819398883f0c4c09996712eae03fc22680bc87bf15fc2a8434194aa07142748e9286074c341d495f885db135418142db8c46105cb3584ac856b206c475868084f31afc19491392b321a6408b8277887a12aa119c2bf095108b62618010819b1ba49078181221218fca1681b9073a371cb3280cd10a5073e03582da82e3258c0af416b81420344ae889ac82871a24729412ba57e0002077c45b16d602c2060c29528ed01e601992c880af50049c840158f6221bc25d40019ef201e483580c11f6600046f6808b00ae41bc00a8f2901aa027c1d19063175e548203cc00100f248bc02b906f002a3ca40608fb31ef205c45f18c1a8003015c83780c11f6603bc835853f0001) (ReplayFast.packedGroup 6 0x2546b28115022e3f3424c849f18ba35446608d59010a013c6fe8839105220b43c9837329f6548c22882011a22460c14b8954812b02542988cdc812b330403e8d55012a358466e80d7190211640eb93d900a9035e03e8d55012a358402085650ac6158469a847701ae35646fe8839105a087206bccdd01ae024c1d18d5c81af010469a849b094611dc04a8d6119ba00fc61285670ac2035c13a86bb051e17b467d82891a7e065c3e2812e812b010404a8d351902034404b807d1aaa063401f856101dd025603e8d550ac611dc24884931aca35646fe882910f63304aba8d590802053a03ec3ab1ac201f469283a91aba025401f8cc1042635940858115022e337462e8d510a7e5a1c637421382c20ea46ae83ab1ac214cc01f85652af211f441b8865097506361d28d5882f3013c3b5407d875201f2092c03f170d01f609283ab00fa11dc66e8d5d1ac214fc07dc09303bd01f603e8c5d005e010469a8c810052049466e8d5d0756358429f809301f634fc01f92432b7e0afa03ec12519ba0eac03e8160824b04940a9c3ab1ac1049607d8d3f1aba15941d683a11ad23564127889d106e55e40858d6481f735742b28563075a0e846b483ab1ab203ec66e8cc11a561f4207dcd611aba01042b385650ac61584049853f01f6320469a847701ae0e5413a8295107233ec3e7819902a503ee6b08d5d0a7e024c01a803f0aca158c01480fb187201f462e840307263f0c41b86430ede0664ae98cfa80fb35846ae853f0126045403e8d6481f702b4092805d01f505861d08d5881af460c2288d268083058468880411aaa035c0c982be81af0a9c2b3856302c234440ba85610fc222940208d55075a16cc6b4404184260b0c6a881611a2201046b082a70ace15942b1856101ae32040508221031a064c67d8d6927ca11441b9883310561f7c41b8179041631741d38d59072a11f408a8d6481af01046b0803f08b2075c41387a501ad0afe1d68d68842734fc15385670ac60584688819102ea1f84452824f1ad2084c110c2a70ace158c0b08d1102ea1f6441680411ac215942b0821d88aa0dca0b0c0411ac230942b285630ac20b1c16782d51a7e0584228821d08c635541b98833105620b443f88370f7e093c6b483a71ab20e5423e8d650216045466e8c5d010a21f210ec2c71a7e01041538c8126b60874405889f044235541278d690b022dcc67d424f8ac615840cf85b284430104be28160843b1e746408d61271633020b0c2c71a7e0a9c01f85630ac205846b4819f0b66229440982ea83af15942b0845906e505860eb8161074e35620ebc3b11aba024c04487d119b905860b082c71a7e075c109c3ad1aa9075e0208d61006a0a9c01f85650ac200b4a7e8047101e209c1b9845905d2320413a918282c30b1c69f82d505a20b3c61282bf032e066c34780a919f6349409e83ad043a355411081d705b205842be85c3049e084c378856930460f42110c0411ac200fc2b28477076256a46ae41d783ae4704b11404180820dd468882c704410dd6020819103260b2e69f87071ad10106165804101fd0d860498dfa85970a9c2b38563059634440ba87d90066010464080290aca330404d8b6b0ed90b2e0208c81054e0b1c1678d3f26b60eac66082cb0d1e019467d813d0766556a165c03f184a158c2b0856f05d635a4442880e80c3116c03042bf984a06440cf81971a2235a467d82cf05aa0f7a06bd3bb198101862b2856106e501061538c250ace15942b18561057e018466e80412306035c079845108ca344461c8d5502ea0f943ec882d06e9010615f80411a7e0a9c01f85670ac609d41658d11245205d2165c04105ca0afc0308cdd021635940508c2505aa04f44699601017603cc247844f1872041c1b2836118ba35647168d54857f0104110cd3f033e0ecc6b44061854e30942b385650ac61584030918308a211946aa80d71a2205d43ec882d06e5035e16782d5019501860208d3f054e00fc13a82e7101a1f0409380458126053a020cc25140100fe61285670ac6011401f8cdd01b6038c07080d51902358469f8ca500820a9c15f82c70596032c68893b10f05010601f8cdd01aa329406d8c810142038469f80e31ac230942b285630ac234d40b5891908ee11442328d5916ee355201fc22100821594660803f1a7e039406e80d71ac23204652810b1a6a35940838477092631746ac80578812015a01fccc100c232040698ca501be358404d803f0076159c2b28797113a1dac5b5c04f0fa3041c62e47978e0e35a402285630ac216ca030c22105e2010402287830fa21e1c03047838ace15843c14221808201142b38563054e08846b080df01b203946408ca51a7e0b1c6608d1102ea1f6491780608f0709d414a879680c303cc61c804d00c254bc1f18d5507523572110c221194a034c640803f0076159c2b280f307560ebc6608c391aaa357404f804d0f06555a537c04d14bb03cc61c479782a633ea110c2a7008201142b385630212041c6608d5118ba013c1108d1102ea1e5ca914221820e31740858d65058e34fc06e8c8101e630e4c20814f875e3572025c24b085e17dc537814f0ed2012c58285f7049613d45af404b8bee08e4025822111ba222c58385fb0b322bda110c04b2f8e17dc5628b0709e6564c57c821f80be290a0edc05f15f1012e02597c70bee)))) (q (q (ReplayFast.packedGroup 6 0x3f1401590b9029e14c406f414f819e038206fc0e51f8a037c8578085029d037e23b8493214e035c0728fc5005642e41b087bd106e55ec06f414f88ee033c0a780e181ca3f146b680e101b641dc0b58ed0829f035c0728fc5005642e409487bd10f214442698f84826f00ac2ac40fb8746429a06bc0d701e3039407f40d7805642e409b80d7029e03ec24980f081f700ac09c80fa829f04dc06b802b217212fc09c97571291035e09b80e50056035c06797d90ab203ee9ef8d8681af03947e290b501c604dc22880ef1a6a11dc07d90af27ce02166b68091011602148288df71cb6035ca5d83e907de085a09bc0a1005642e46b691830d7604dc9aa8d350db61c3438482970936429c20083b1215d04de01590b9074a03c68538401025d03be0728fc5005614c485c40e59f0a00ac85c84d301ca42d429680ef01e204cc0678109156242743708c07066e0cec5779643144d04960798df681df3e1407290b5005642e40838e5b009e03bc7c28ed101364e2c269958881df04240838e5b01ca42d401590b9027234d48ec909d0a5a04cc0798df71e2a610410090af16e20f941d490a081cb00ac85c81071cb60eac85080e51bee553409740e58056041c07280f31da1039672d8f8501363e141d290a7009e42e4abe83af0f7242bc3ca956e8057042c7e2802b01ca14ec85a40e5874a429c09b80fe8057049485383a51f8a00ac0728f85022e427407790b501c604a43de878f022a396c02783912a4608040a7902681cb045409290a702a642d47e2907701c200ac07786fb01ca34d415381290f822034ad783a72175054e4e6812582a641dc09281371da23f1406d80ef02521f0469683b32175054e0928f85026e3b447e280db005200ac07781290f7a1f0c3c783af0e0e42bc85d956f1792378c0ce8e5b204e414410d814f858e572a09bcf85005635b405081171a6a045484e82a71cb604dc71386a70756409c13a82952142082c3839007217615cc31141379f8a41dc0708873080604be1d790ae824b00ac7e280ef216a038c09281171a6a045484e82a71f0a04a472d87bd0f820e443c7880d041655bc81390af058e0ec483b95af2175049685a8fc501c603bc7688f8502521efc3ce938a81cb3b440148fc5216a038c07296d9012a514a072cfc501c6492a015c02b092242d47e280ef0a763b4485a8fc501c611dca8d402b814212642508d6d1f8a03bc23b8491216a00ac0728125052d00ae6b6802b200e0a3c8c1812588a214ec69340ef810a045472d40e5a0ee124485a849f214e00d47e280e308ee077c95c83b123f2067c85d40df8756428206bc05101022f7c06b8001075242841d890bb280e06741d183af085e429c85a852b02663f1404880e32a55035e5ef81c100a236a480394bb0762080410d90bb07520e8c81390a1214e04dcae393af27dd025683b819f00fb0eb485d40578742429a02ac083021e396a022c2c90b2d01061d8803f00820112023d22f113d011602283af008e0e8c1d48d7e808f011c1d48d8e808f01541d480350aca158c61f8d451b0a009c0cf80e5049e22744528837008e0e5403e808b08fa32a4672810b1b1101562b38293075e0bc41d483a31b0a0a9c61f8d8f198e35fc01380f519ca14ec04580e32a26546465482c71a2d01161d48c86808300fc02083a901f2321a020c0410752115c02a404180820ea40228055875e3612022ccc7008a0e8c6bf40458136037c01485670aca00d4240847d08e232a46c4804f022a318a020c03f0752010401485670aca03dc6728cc7013601543cd879d0f4e1efc6f38ca9067a362408a8c63005e013c238404181b603dc672403f808a35541d480451aaa054c0208ca5007e027c660403f9aba00fc66e80571902025406b8a6f1981035e0208ca50062159c2b281f50f521db40138a5c80af01146aa8041194a015c0208ca511621ec44378539024902560228d550082015c652403f9aba14fc04980451aaa0104652803f02521ef441b816100fb15942b184810729015e2408160808b015c6b085610aca011410e4061aa423d2403e40578aca1584022837107ba053a022c05719ba01846b08045005a209c0308d6100823294018803f008e035c04a8d2481af01046528031007e209c016804700c2358402b8cdd10561e9c41683af1aba035c62e83b31ad256b40cc8d1119f6086ca148cc1054e06ca06bc0611ac220ac41b818d0aca158c2018392812b066c0ce82ca80fb12046fe406180ae33744168867007e115418f4057905600b403e80571ac211640308c8080af0ebc6ae882b106e00b40208ca5074a356416280571ac901f641387a50082329403e93c9190101f6415802d00c3010465280310ace15940798c391982013404f876a80af010465280310ace15940878cc118ba027c0bc4041807e15942b0804100fa355406b8d6500c232040508d3508ee015c6ac89191ac202541b9882d10ce14b425b409580c23204050804100ae356448c8d6100fa11546aa4057812a01040308c81020e317469a847701ae3594660856500ae020c52e4061812a330403e8d55005a159c2b2809b020e3174017804f0ed620ac03040d78216025603e8d55005a159c2b28cdd01ae320404a8d65022a3174660802f010a013c04d876b1b79035e66e807d1aaa010461285650ac615840508d3508ee) (q (ReplayFast.packedGroup 6 0x27d415182bf13e2143c4f642bf8546033c4f6850d272e27ca151d1df13d90a5635c88bd0dba1bac387428f8ca219642b4428988a20bdc02d4287811a0922127c23f049e2c64131c4e9161d093e1278b2d09d22cda127c24f16c613a45a2424f98da093c4f984e913f9093e2418b5b09d22cfa11fca87169e27d45a48b1109062cba11ec031005246ca0c7c19d031e4102049c093100e44240da81b904da58aa11bc15d164508ce4658b3a84431b647b7421d8eaa4b6210bc43311920e3c259884a842715cc2db420b84d65bfa0fac6a5046507be05e810283d70a5417841df8c220eac1d98f2683231d5c7e4963f1f9504e61cf96f081c704cc07184cb0ece10b42ae40e38ece06442de81ef032204e43b3842d28c6184c36c84cf01c6093494182f0827306443b3813911fd06460ef81912fbe2ca20efcbe103222e9457c84ef163e0a1c0f581df08222cac5858b1d164a0ee428781d883bf171c0ef41ef899e1c420efc76703bd07ae2d48767085a077e7898191174a2be42778b1f09c21a3c34b8f548323133c0c841d783120e9447f41b3a132115c763419788ae5e420c8c767026606442ac418d831a2bea0c8c519032106563358e5e83232e9422897df0ee506365b78b9d153a281c2418b9682f348141d891e682d718146074165a8ee16820b0c8b70c99053e11e823f23ed04e61d181378b8e19ba09ac6d71e9d04ae128812a825f0cc49cc8002824b18c41c78a2881f714e49d040f195aa39dc5b040ef8cbe22aa072c44b06d10156037805481c71aec60240e18ae220ba06fc71b1e49035e390896281835b343c440a78e46098a04fc2f324790266329888c812b099c4ec4093869e08da00ec32b0039023e36c83e6810b1b7468e408388525ad203ec6971e85018639081ea80af069c19c936080ab187c8df972d25f101160538e38805b1a4c34e84a8802b03f41498100800700ac0228fc101f600ac85a80031e72120401680031e7200549d98ed0808b000c79c80151da20264069802d01621e94437802b097a42d2016c02b216a0054071402b80063ce401690b90056005476880d7276500b601583af215e00547688f85005a3f140498e1e805b00ac1d790af1f0a000c79c80151da2026406980b127721e6c3c787b3021e044472d909d009e00b419a8c70805b0224a7d402b802a3b441d5814e802b3e1400a80031e72027c01590af005a0ebc85a402d805642bc0018f392a4203ea00ac0150f5248bc3da802d216a0eac85080f31bee013402a952e805b1ea43da802d008a396a02ac0031e72027c026805501da134c85c404580063ce404f801501e637dc02680ed09a6043c85c402d802a00b40418124805b013c0018f3901b21eb43ca87a9013e00ac857803129f608041d890bb07520e8c85090a7005a0d640308de30eda162c8138135030900ae00a80451cb600aca9a8124805700ac0228e5b08062732022c015021e000c79c8f85013e005485c84d301e6260c6fb402ba16a000c79c80d91f0a10447e0802b1bee0f8c04795550f0e21a402284510979011685a8df7011e0f8c2088f852aaa000c79c87870f56027ca9090a7074242841fa845515f100ae0798015805642d47e280df002a00ac85a846521423f14042845100063ce406a81290f7e20b41d290a71a5e04ba015cfc5010a0054228802b214214ec02280031e72015c316404580564284080809500fa06740cc819320a2401c81381e3018100ae7e28085002a000c79c80d506d600ac828804501c241dc07283a70762429c857848106b256a2072d0bb0332064c8039027052a3742070c101002a065c0c89007204e078c05d947680573f140488045033600ac83b40459f8a14ec0018f391bc23f12015c101002a35b40ce8195031e42ec80390270afe0a54022813d03de51dc2a68550802b000c79c8fc501aa00ac85a8f85002a14ac0429553025212043e090a710d20e846ba90a0802b3f140158f8500063ce485a80d50a762c8422a90a101c200546f340e1a16a000c79c80578902015a015c0031e723f1406a80311ada0ebc857809301c21a3c34b83ab074a0ecc85090a721761c2c016835907ba00ac803819925b65a6a070cd6d01c241dc2f786f3052d03861d790af01c2000c79c8fc501aa00c41d583b3214242ec016819f2b0503867e280df8a7a04ba06bc487139900ae2f793e4800700ac072800301ae03c409c80a501ae039409b40db9f022c6a06bc0ef01ae133c2668b2081af03947e2802b217214c4228800301ae03947e280df216a0e941d583af0766429c85090af217600d4016809301b603440708f85003e560c450819d0326396c8288821204d053e22d90a081b703947e28c7b23063b4406d8129029e1f020a9c2a702c9053e85d8c7b23063b440148d2d00f241dc1639026810b024c04290ae81bf12c4228800301be038e22b8ed081bf34d49aa9182800735b406f8003214e128c24d814f01c61144b6c918301421aec14b870c81c7053c8508153215e00ac85c80e51f8a037c85a853501c6024c06b847707ba0a8a0a9c00301f5053e02b800381ca3f1406f90b501c600ac85c853508ee035c25d8865106e55ec8508003075242ba001c47701ae037c85a80e51f8a038c01590b90a6a12ec4328837072e55ec850886b10ae024c00184230b5e01f206fc4c301ca) (ReplayFast.packedGroup 6 0x1edc406814d002e30f40cf802981ba0baa00bc09b01da1edc3ed87b9005206749c7856b0efe00e400b43db829a1814358828319121ffc1ed8a988ad7445c014809b01da1edc3dd87b90fb61fdc9c782490efe5f7400b893d2dd625021ecc14d0ac21c5c44383d92241015e0a686050d62158418a81a504b61c5c31887c91092104cb8e83b900ae48543ff8377296222a420589590506021ca7d8887005203743c98e6f26c5127e27d85f701ea25144a1899d168e125c5678841093e2d2448382d716965f6c597449f81ea17dc4ce894512861f7224bc0f511960ca44d68e6700b5114e07a84530ad65bac24b8acf167626b424f8afe892f09d42fb856b092e114c2be8bb315a515f6bef856b2dd6114c13c8bb30ae32b1c56685f713162b5424f85ff158a258427285a9240a2b222b5c4530c2a09e427d85f701ea14a446597df159e2b544c58acb158e17fcbee84170d9a23ac47484a11116217c11d978b13d216a46ed83a1157a2b4c462838f076e451caa88ac8893f03d45d984e7159d114e07a845309a214a422985f701ea127c4ce856b0986336a2b5c0f50bee267426886b509ce34e45c48992892f1b6c35a871d0b7615048d592e7092d127e229825b04f217dc13a83150ad6127c27d80f5068615c45a4857389ca2c922b8c90714820b5c27289ee893f1b6c27d86b50bee130c29882770db6127c0678541151515ae18a86db09f61ad42b1862b0ad6130c96f82770712033c298920b14fe5cdc53e456b834a096c30a84fb2f96154636585630ec2482c4748c4b164e2c2c2ff833c88a7114c2a896eb1efe2bf22a8c4531efe214a2a0c5bb0b4a51dc8d5453d8862482c73488e90d662a0458e89ef069e01f2229c25b04f213ec2fb827501ea5f7c229899d1336268c20d96eb0d7a26644ca8313308e0d0c4d089710c7e2062229c27504f2096c18a853d07a60bcc2b884fb01ea2d04b758b35162e3c24c1b98470686114c078453d8c1606941e9861509f61ad42fb80f50a7e1504b7581cb0aa214f407a856b165e611c5a4456b87721c5c2ae88eb2cde13c4592455dafba482c599455181ea2c442a6c4f11615150607a8c97167514fe0d28531068614fc54289f32bda2cfc2b1920b11d62f94587453f87a617dc07a96eb039655442f483cf079a20642998a7f1506611c5454533acca1a8a13cc4fb0bee09d44d382790a7e2eccbef8ad916c21c6c0d28541168a5bac8ff8b391636554458488d90bd214ca2a0c27901ea14fc5a786b509a2139c584838915724b7c294453f965614fc5a280f50c1d14fe35982790c2a03d45a784fb0d6a17dc13a88cb2dd62b6459c8b1b0e36096c259885d16ba14f636c85bb1b960e848d58be925c909e607a85f7134e2d3c27d827516ae181413c8b2b08ea2d1446596eb2fbe2b6459c8b1b16c20c5421984b309e21f545848b5d0c3644d451086a5089611340128c1513fe49444db88c10b3109e6228853d119609e229ec0f52fbe2d842fb89a716ae2b6429e853f087a14a229fc5f7134e5f7c5b08ad90a7a2d1418a81a504b61c6c30286b10ac21ad429682819636079c140453d862a069412d871b0c0a1ac42b086b5087e079caa8852d2e7514ee64e899e8a6720645ae4531866e5774892888288e710f429643f18ac618ac3f4428187821e020b2c1650fe1082e35f871d05020a0c17180ad07e211cc105856b10a646fc30d83fa8a5b053441a87fd1d3114462b088e9118e3a72269c94d159913260678276897708ec4f4446f86fa5f9a07ac76301ea1b5cbe585dd0a3e1d32232c3c103b10afe3188464832f065c76190e081eb23b43b186b52bc20afc26591e108de03d42ae84bb076229ac7b744bb857e57843b184cb11da1ad423780f50aba0ec438840f58ec603d48f041618c4e1d440b042bfabc2132425d8e430ec60afc05f44bb8976132426888ed0ec611d426981b7148e24dc49c8b23159217dcbef8997164e2104c169717131a2a042c78b1c89a713ac264c763242e2d143a187632f2a071460b8acd161e305c2fb88ed0ec62cf44cd893f12820afc42091b5165912ee3b19794896f09447c88000894b19fc43884d689431b34287829a839f01fc0e7449996a21b9c58944938a1a0cf220ec11f0242460c20e4491af3a4f3a247d6eb1595108e2118fd108ae3a5a238c4710a8111f600f8019119d11c672389ba88cb06941e0871728625b9440f88e73061113ebfd94f719650e068eb977101721b0c01291d707021324235442388aa116c74d44038806437c22d8ef08807115c2014409804a111c3af440388aa3b72200c6db05650fbe07f810123065b521f4c4bf00210f9e1ef8b4087cb017c51f43e3963a13b459643df80be292a1e8c32b0c3e01bc21388bf2c4107e62f5829f2a0607e21ccc6290c4e27721cbc64123490e4e3448b268723608c26f4375985644b20f1c1e326750dce36c85a480a30144115822510b10dc6050837082c71aec0b143718eb234d21b4c64304a50a1635d82850aa105f62df863f1ec23ea41cc817d00490d8638195c486b31c947d7433d91c223ac905431f862a00fcbb642e99f163e1c3238f7285ab509c0ea42cfa2420f6c0ea42cb8836344a164c44709490b16894899e85874be40378a68857f13145ec42a393fe0a8c4f386cf235a18c44f642a385460afc28389ec857f))) (q (ReplayFast.packedGroup 6 0x13fc272813b834a2c8c5938b0b0bfe0cf41a18b25148227ba02bc315034a096c2b0860500ae04ec96985510a620d0c0cd84e5164e2c9449c8937150227bc42080932fba2c720cdc0f516922a1c5888b4b13ea0f044728093165d04ee07a89b315fd015e07a84eb1642015c58540ddafbe17dc4d3805b16c211d422880dd16ae053435885610bfe0c540d2895704b61c6c58d81e705020f043fe83771b8a256414182410486039c3be40dd88ea03d45a78029019a11d407a8b61169e134459c8dd309ce2c248e4920516362d742d4841708c9033635e86b501ea131c21e92df19060e24217889080b7016c56c88cb06522d14144847480b703d402d80cd168e2ecc56740cd80b603745d9805b0052033406e84d109ce2b1409d816d89ca2b2209dd7df239215c456940cd819a04ec566946b158a4f7c2788ac8827717dc46583292dba5a5c4d6890916822a142608f9115fa189436787ea80b717dc02d80cd027605b446596dd133609dc542416d819a17dc4c58acd04ee0a1c53c413b80b60334282813b091e2b3209dc0f5119613fa066c0f504662b3a02dc02901ea134427f80f500b6125c567405b8d6a17dc13a805b019a0c4c08289c4819b016c06684e515925f7c56a809d15a61ac438b86b502da04ec12c86cf033505b60b688eb2fba2b2c13cc0cf19ed05b60a692670fce4d8c54d85a927a627a202dc4d100b5033626885f701ea26744c5805b8652016a014c5f704f2114c24f8029019a262c46583291336016e272805a819b09e4229802902da5b7406697df15a9033613c8453005205b4b6e80f5093e13ec06e8287159a1c5c35a8625013a2b4c06689e9034608ec4b48ac508d20c4c1bb83c1158d0a1eb6e86052dd65f7c5658ac715aa113c20b8ad3094257b425d416d89f6037424f816d04ee29e44658a8484ef09dc14388cb135a2bf2143c6cf0e2e2b1456692d32dd644d43b08acb08622b546c097dc84ef1b3c12c86050d621c5c35a8277159a5bacbef8acb15aa13c4bee8ac90a220c4c17b42778bee232c194969712122d047c889ca82db13ec06e849f027603b4272827709ce05b213bc6cf04b21ac438b86b525a626b4234876115920c4c56a819b8a2247720b6cac526f627aa09dc4d114f20ca44d6805b09d629f2076c6330346053430285610e2e0964367833b0e7e139447588e911de499c3f488a7100a1fbc645912106b60ae421d836f10560f0c0b6813a81bb2b444658329135a2cf402d84eb160100a6229827909f61ad407a825b005211a4189834301ba14c407684d1033609dc4fb8a89019a2d4213bc6b5005211a407684d101ea14a426386db04f2114c06e819b09f60c4c9698531034a096c1a18761093e1c5c2b086b10c0a09dc16780cd151a29fc31284e507820a1c54042cf8c0a1ac42b0871713da18c427283c113de0a1e239878084ef2a2c06784e504ee2c920d5c9f1121e27ec48881a990825c5a0cfc91f151a24846788a82833713ec96981a50ec2162c905824511d62264bfa884116a617fc19e8b1281db13ec13c86b5005211a418980dd0a62096c1a1845301da162c905824511d62264bfa8841167a47fc89a96eb0a7a2c4a076c4fb04f21ad4014846906260374298825b0686186c22985f704ea03d40cf96eb226a2884352844b089a00940d480ed033506a64fb8c1516a1067e07a8b3f150a03344f9419b93e22a0caf68b3281db1ac42b081a504b61c5c23b86cd0a5244d41e484310f960abc3f182d481bb09e412d86b5005211a418984fb25a60d0c3b0861b08a6127c2fb899f134625c406e899b2dd647fc89a83c91bae26644ca8997086218fc25987d5134103762fb802925a61d844d18453133e17e413c849f01ba16ac4b0899481bb134413c80f50bee00a4969876113461894229899f04b61ad4234831309f60d0c4b888f111e6127c38b89a100f223ac47488e7109a205c06689870d9e463c3f785d9035606a421c843b086e1db44ca8839082e0e5420540cd812614a2014c27908a6127c27d85f70052267c4c980cd2fbe268a066c6030ac217dc20d80cd1342482c8d88744819b189438b85f70db201e447580cd034e25c431f8ab3132903362fb88a70772265203cd7dd24361f1c4cc8987012625c2014c25b04f2114c27d81a5062a00a458097df16a61894ba58343151227dc03c8b5101262c4c24c983d166101e638b8563241623acb238b1280530c540d2825b04f213ec3588605029a00a42c586cb048a1e7c04e944b110e1f8c3fd936303aa4ac4bac8959050616b414380dd0fe6066c3bd8079066e00c4401409d8d9632cc94b91f2805318142b08315034a0bcc13c8453093e1c5c00b8853160624c449796eb120e210457e8af7160a4aec15f87510c620ddc19988b7127603344814017829a1ac42b08315034a096c38b80170c4a18cc07683370e6a00a43ff88ad12b20a0c04e80dd03361f9441a9363268a067c05893f305d5066e0a6860525625d648b94029829a181493387e700524d8a076c14d0c0a0c540d2970d2862206c3f38029a5625d640ce82490ff216d200bc6050ac20c540d28717002e50c440d92670fce0b3c45340178c0a158418a81a504b61c5c19b833907b245144548305077e0ef41dd83db013603b43db880d002e0d8c5ee819b0051005e12d8315034a4514182809b01da) (q (ReplayFast.packedGroup 6 0x9063448f61164908d6042821d08ee06a411a80bf082618c446585052fbe46d4278984711d62d6442686d9289e0e34593807905ee343caa8856d065a17a465f8e392b8a02e4380831c846b5f7c8ff8b27035208748da88e910be23ac3f691350896113434b86a50d6a11a418996610c3600a446585f70d9a021428297df0e2e12cc0c5914716b20e342a08a21004a30544bd8e01195e5e144c28a7713c6083c203934e80535f7c26880290352087431888cb0bee1b34042850508ee47cc475884d111608d405f944f119213c48f69433071a2b4c2d486d915663d842f495510d1108d646596610467005c51f421d843a598400b8a44843b06a446585f72fbe021410e807905ee554418983b7158e141411989bf0a622a92119c5051eba0ad42e886252eda265210ec477035202fc2a68084841706a48ff80be836f20c4474416d802e17dc4bf4085add617dc0d4873301ea5f7cb9581b703aa598424893cf010a22cc27d85dd0bc653ac270873d0d2e23ac10589d1139226e40b698471566273a105c1d5092213ec07a96eb2fbe06dc0d48733010a53acb95873d11d6598445997b30e2e06945888b4b168e0ee4b7941d581ea005c52641b781ea232c56741a981ea06a40db8cc90c3906de07a81a9169d02162fb832d09225ecc1308084835306a409d832d2dd6598442982f70d8106a666480170a4a5b2c2488ed6833f145c29c852f20d9066e3aa801701ea5f7cbca842f073a294a0b6c619059626a420b89b08277005c52b4125802e28ea07dc6990de6458a06ec4330d5e037a066cac713da0cd453f40c593562d1204ecf05254901e6351826d04d6119a02dc1a30fce0f5c0e9405783461fb49a783ff2b3d005e00b805700f2005c36b87550d6a016c4ae833323c20ca402b8235233217dc07a842f073a268c4b78ad480b7005c02b807900b61ad43aa91990dae17dc07a97df12ba10bc199839d12de268a03cc6b50eaa466407a97df018a5d4202dc05b002e015c066875500f2027400040cd8d6a1d548cc80f511965f7c56a80c5885e0e7204ec5f7159a39f44848f9080f317dc03c8acd1cfa242412840798d6a1d548cc85f711965f7c562893304a1016e00b87550d6a466402b805b0ae6487403c834d1589016e38c805b0d6a005c3aa919900f22be45808ac50d6610d41948e7d12124dac4f58b05018a29f203cc4d100ae05b427581b680b7087400b405781ea17dc4ce80170eaa1b5c35a97df0e5e4b644ae8b4b065239145a383330b362b3a014cb4111962b5200bc02901ea005c02b8b4f168a51ac58493df0d81015e00b805b005217dc02b8079133651ac4c993df09e2265a03cc02900f24f7c014805b002e015c18a8079013a5f7c12d85f704ea250449f8b2d1ba62d04366974b2fba244c542884113e61b7459e834f0a7e02fc3f8838918ea0b6204ed7df2dd609e45a0974b150901e600b80792dd62c7c359805b005203d427f96eb062a015cbef8b412e962a1406785ff0db6096c35a834313e6024c59f8b0f013a25847348b3d0b5210c496c8b8f0e0a12a203cc02900b6005c02b8079165a2c74a3584f110a501e6366805b0052005c02b85050f3e09d4bef80cd01ba5d5403c40dd886210cc26e8b1e819b17dc2b08563019a13c405f946b13e62cf45208b3e819b158c2b089ef164629045924079afbe00a402d801700ae1414366825b0e36033442980790a990336a358b1f0e6e1acc96b407989e25c7459388eb2fb9015e12d871b0bee03d44ce8b3b034a51acb7597df1e1210bc57f8b2f16225cac9ef84dd0c161b3428783b9164210c46d086b3287d005e02d80290bee03d406e80572fbe005c4ce8b4b062a189403c8b49019a2cbc13c9727150d033607a85f7133a5f7c5a585ff034a142c19e8b1080f303d42fb899d2fbe2d2c4a1894504ea01e459786cd0a161e7c4fa863f103206a45a3407981ea17dc4ce97df169617fc18a827929d60afc588401780ae5f7c06e805b005217dc28080171346189406689a100f223ac474884d01f62b941c6944d132903ee2fb899904661b3421b853a819b03742fb80572fbe005c4d1850100b600a4365920b11d623a444c80cd133210dc2738c9d1326267c9028f3713290336bef85f715ca0e3406688af0b56267a00bc0dd0a02015cbef805b00520c5409d801716b2066cbef8b35162e0f0407d8124802f04ec02d8315034a037428080572fbe096c38d80290bee09d42c5819f166a1b3421b8bf313f618fc40c8b530ac21ac40a68017081e0abc2e487cb0fca0dac54687fb03aa0d3c02e820a833f5f7c0cdc2790a622a3209dc05b062a069402b80dd04b61c6c01486b50bfe1894ba5819b033e10f413c813b14fe158435883c10a5a1e020cfc233033d06ae2738852833f096c280831506865d2cbef8241033e57b40d54241951257b44fb423389ce472405f419b8336016c18a80dd2e9617fc2808057005209144a58a8b04f21574475884111162d442738b03162a5e7c902419b81ba016c28083152e9618942ff81a500ae00a42b1809d067a482c47583f12eda0edc09d80bf02f22c4a09dd7df04f2033454440578bee03d402b8cdb1339015e07a84d109fe5f7c06e805b04b60bcc2fb8275034a0c5402b813b0d6610d40cd8b4716222d2c1e085ff183a0afc5a48a411e29066e2fb80f509a2) (ReplayFast.packedGroup 6 0xc1600b8c1885ef005c57842ed802e2fba175c017143d0b8600b8b5a85bb005c55342d9802e2b5a16ac01717850b3e00b8a328597005c58c42bf802e284a15cc01717f10ad600b8af4855f005c5604289802e2d8a143c01716bd0a0e00b8bb88503005c6064277802e0cc2139c01714a909b600b8b9884d7005c54e424b802e25f2120c01713a508a600b8a34840f005c59441e3802e2ba2009c721002622f427083cd079e5994178410b802e27f427989ee8027005c009844b00320cc422692210d4a1be43778721040e1c4cb00810b01fa07b40a3954f1e36047c11394ba8217004ca3582070266023a009c01708960064198844d2442111435286f90dde1c8438282070e261c0c292851909b21da448b868d002656ec9868637045203f40f1810b02220bc4b4582e0845307b440e8138840f01e417841f784d658020f1c0132e01024604896b3080506e688798251e0647ec8d440e584e2009200cc01901ca5b9c17840e58a4a006202acddd0239006600b801900aa5d5c3b44055802e1be437787210e2600643b4813301fd006600c83cd0451006617887052dde06e432a80550e421bbc37c87030032599429988bd0e26113401280e5093a040c0388ef3193257f409c40e585e206e400c87212cca22f4226802524423f5200cc65f0caa1c8400c83cf0ad2488407241b9802e06e417887050df21d6c3b380550e063bd48c9833f054e1c84377807903c6042c088810f222a1c4c103863706c20e840d98ec903ee3b349dc8f34840f005c37c86ef0e420bc403c871300aa1c0c77a81b90e0a078c088810f0216464c19f96ef1dfa081c114c44b09c1081e1cf87031dea445403c87050eb61d9c8c98efd054e190c37784e10d4a0b84b458a371d4604e41e981b303ee38848598ecd209a42a479a8e572146034c0ce8cd683ef14e47998b7d1d9507be84b8539213106ce5908f150365078e77e84de83730bc438296ef0eb61d9c05241719c3a3bec7578efe82830674a4840e58372093205fc01723fa0cfa02ac6650ece1d6c39086ef0df21c1438183a307520bc4395926b00aa02fc07285f327a202640f740e587520e8c214872105e201e432e86530ad203942708721089a488405e82ad020502fe390816702e234140d784d9122d015600b82f10e0a1bbc3b48429075249ac1d188ff0ca6199438180550282059c8bc81710ada4b4400f81af017a0cfcb7b80bf1d9252ec5908af903c6429410384f52e51078e00b873b09ea2eb202ac72108521974332805503c6015417884df03df1c841e683cf2cca14cc45e844d03dd015600b82f10e420ea41d186650df207dc114833111ae09a42ca94690582245c0a38054845329a4b80847d01ca48820fbc2f101ee58047538f1a83c70ab40fb81af2c010076177801d06564d6a02ac3672bfd007605d82ef04820a64615832f02ae184c130824307561c041d288ff0452007412581e313820424080401d802e0ebc120815700aa184c77e801d004a039411142298dba517416e8a232d1608a4610424385de1b7435d989284830bbc19582e4846b005c5a64233802e2d0a10ed68913e5075612d871511d2239c91c87710b9506ae3ae841e8337005c762418b8dba171c94c413b8c7618446ea8528825f005c4ea8b628257005c09740f5802e2cda05fc34f045d023e00b86c6810b2bec4d48973135e262424189b480c7005c3b4812a8053023c25340178052018c2fb8999005206ac2fb8017132e23d44bf4029805206ac031808501ea017c0ea813b017e066a07ac017148e2c7459587552e1617746e040298356018c0148085802e0214523979b164d0216bef808511ea2cd2014c1ab00c6090401480f50316598402f8b1f12b62be20c5c643046a08cc00b81a51492291c35f843d043a1404312871d17522abc12b84e71486577c0c5831301f244ac1a18a3b13b63c643504241835603d4590805f03a908d60148272835706acb3081d509ca08760148017149506ae0d5821d005213c457e421d805203d459d420b869e47440bd844700fe45020d5c1ab01ea11444ad41ab81ea139457f41a989aa0d6429a876483170f1c220846e817f1ad4a2c40b18bb20bb204dc09b250a02c2031c02901ea018c59d81d52cc22bfc19689051696017c4ad4063802e00a403180bf1496139452340bf80c6598423b80292f2a1d5464b885280c7005c014806307ce5ee4525406380c602fc09d819b0eaa51d205fc05f2f7e5ee43aa8b6080c711dc39980632cc206aa031c017148a018c19980bf227228fa05fc017148a018c2fb897f034a0cdc19c8a3b13b6005c2fb897f09fa02fc2ff97df010902fe00b8a45067a0902031c6310782005c2fb897f0d9a1c6435f847700c65d242738a5111d6239c05f881708d20c4c19491c9147e293c34181a52ffd05b601a80310919049642f9146810b005c5294029add6005c0d48125005202143998a492cc2017c7698852824b00a4bef96eb166900a635a81a90d9a021428284772fbe17dc10e8029046a47cc47588e91116217c09280bf041611a4b30831302da14c42ff80171476166452397850966062c120d5ed14a105b623b81a9024a02fcb30816c824b06a404285050d9a08d48f988eb1116213410e8417005217dc2788aad23da50ccc23838d0b52090402f807905ee0c4c0b685310249))))) (q (q (q (ReplayFast.packedGroup 6 0x4a246c9958b03e200ae5a58b4109ce2c12007c00f0e0a00ac07b810d02220e941d783ab03d2010a007c705001e1aec13a8313021a044408480ef01560d040948707075e0eac1d282ef06ae09b471a82011dbe2db403d878d17e251ac58a8a5f0112063c000804b1d1e11a2044c0af1dda3a4470d80891dd102be57080d3015e121c3d090e91cd605dc86b407ba07e39d47ad8ef72202263c87c90ef0326034c03d40ab8222042408680ab00220e941d7947116da2c5a077d3432bea4b3c1a69641049a19a403180ef0001046e18c89a2801f0bc408481110e0a003c3838313021a0a9c16091d906a60d3c19f80ab075e0e9408d800104a6190c5b6903f220232b4877400f821a0444084834102520c1c19f82f1054e0d4c160811b1dee39d47ad903f01a6003a1a0c111021202aa198d65b2cad01a60348380865b17ccb9a43018e2e141422e88f885db1b5445641f3834a07ca16ec64306ce43e2161c4ed17450abe28c83912ce10ab6099832101fd0a4e946899e85231d7428d84bf18210a1602f812a813b18c4a27409b813a2ea2027c04f01350a062e2837b1bb509b636c85bf17a61c22135c0bb0882110c21091d6847b0d04525420f93e24dbc54140dd8ac2037206fc5610d52037a0f9c337306a463a0cbc75d098a065a0e8c3a90a89052e2e788e7062e1a04908912681af030c25b825101ae000202dc5010a0a0bb2023c717034618a411d85ff22521ab4af488dd25d607443f387ed111619f4365814b03a6083c422805b2afe011c2d941ef866a259418041398b7204e20d7c9c7035e30bc0dfc45108dd06ce4088234835f0d1c4e38bbd0372066658f8b2109d2081a0cbc133128d05f61578331065a0b7421b84e718d6360c13584110a9105c627484f3163d05068df83fa827750749ef95510dda06ca09cc6370c1a1b0cb8197d52852168a098c70f001a1c22094c133099a03cc1d783ab07ea023a08dcdd3086903be25b80d789d23c7a061c3bf0929028e26586b90a3a0fe496f40918c4e499c44585770c9259f40a4841104720b0a03bc06f084e0fd202ac1971641012650783d48033139411a4015860a0a04273826c8027149429180a4801b1be43778013009200340f780190e0a1494195941d002a03fa024c00d0032004c024875b0656580409c93fb035e04043bc920c809300340f7801900261bbc382832b2bf6035c052400d80261c14a0e81ef0032004c37786f90e0a01543ad8015001a580400d802fa8d611ea006c7050df21bbc009801903de01543ad80152d12003200ac7210526028c14b84450149003638286ef002600640f780550eb6190c17782750e421c0c08d811702320d5c2a78523002a080409d80a5055a0a14148844d0896136451b80ef071604c40068b210846100c09487bd0f821e3c41d802f18b6162c0be85b5009206740cc80771c6d00be09487c308063a940f9809114e23fd422b8ea0801b3a94098854f0dea29940df819d005e1dec8fb81410f261eb42c594fb00ee0e7c0b8800d047a030c74684811d11046e37c86ef002600640f780550eb60bbc3908523002a218408d94bb02762f7a02ac1ef00260d9c37c86ef00320bbc39085252c024fec342886100aa00520f7c01900261c1428c96030aae006c21381ef00e200520f7c01300320bbc28c86f90dde1c84b0196eb10c21d74afa95f7023e0d5c113811c827358040ab93d109bd048e390910b0955006600c85e50bd617cc5fa80190be617ac2f2870309c210fc09984df1bae149412683671dea10a404740198032137c37780130e420064b0093fb0ada57ec00d84ab0e0a178c1e498232c6e048c3ae875b07da397409c825306564bf209cc24d02723c7c03888b48273067c2aa84f5077d048e37780192c024fec2b683c90246154c047412382461c0c77e813306cd048e00986ef003257ec3909601003612acc1183c90df20bbc9fd868510c215b400f87050e0607bc09c817d049a094c09195f52f0107be2a9843a8033004c37780190367136465e40198a32004c2928367021e044429184fb0e421c1438184e1122e006422586a52aa206e41779115093203dc5fb80f328524a2c25382ef19f206cc0f7849f0939129e44991e30271127e67c819b09e60a2439888eb11320b2c18a832f129e03d224ec2ef19f2023cb3981b303de066c27982e0836711a40d94499aaa25ad404740198caa149a009c0130032516c183c34505e1063638a93328033004c3908019117a0c1c0dc4017802e0632127c017049d125e00b8a608923005c289447d802e5e3a19fc017067d0d0600b834088e7005c561446f802e3982234c01712bd119600b8f1088a7005c91f444f802e3daa04fc017013d111e00b8f0c8877005c7754439802e4e6221ac0171d25055600b8154885f005c3bb4173802e05ca20fc017142d106e00b8e248827005c70440c7802e031a203c0170ee50ffe00b8bd687e3005c72543e7802e38621edc01714490f6600b8b7a87af005cb9e43cd802e5d721e1c01713c9088e00b8222877f005c95f43bd802e4aa21ddc01724c90ee600b8bac873b005c94d4395802e48c21b3c0170ed10d8e00b8c1286c3005c5aa435b802e25421acc01713490d0e00b8b06867b005c4a94331802e2afa197c017151d0cb600b8ab68653005c515431d802e28e218ac01713f9) (q (ReplayFast.packedGroup 6 0x16ac09a8a2c80175b4400480110dae1d3c310933709f62e2c90e800b13d200c401b8039006a16a42d581350e1208a435c84f3143500e620b831d13c213cc18b8a1d1f46385201bc0310dae2e2cb68800900224cdc27d921d0d761c242d489f9006b105c0ec85cd119900c636b8b8b00624cda019cf41218100c615f84e90a4a282a005c0090dae2e2c0dc800b082e282c27482be801706e4b68800900221b5c99b84fb17164874005803109d2282a018c4f3006216a438486b9028900c66ec88bb233a13a4244400b863a0afc19484e507820bac7d181d880131b5c5c5928913f5001e13080cf0dd2082c0a884ae800b001401b8039006a044c018803300ca001c0048275001634d49f1803b074a126c25190cb1b62058c082403b806200dc0198035007201940028113000e002413a800b1a6a4f8c35d8d9b217e43ac1b8828d0209002e00583a51f1a5fe4771400b9f2a5fe47774009800e03dc002803100ca080401c803b007a049c31781c128ee002400583a51f2a404c77797f9025209fc17982772161002e01a90eb1dc640340ff90870e0a43ba004c007000a00dc0198065006a02840048d9b1f1a43ac09495d101960bcc0224009806e460c22880050062080401d806501ee00f431781c128ee00e409387bf105a001c00583a50742404c86e81c906de38341e98176800f00dc0198065007200ec0038d3508ee00248c1812708a21f0443484b8801300c407b8065040200ec01e862f001200dc01980071a6a0014018807f0962028402880f70226019405481c720123d9417a8128815300c401b80331a6a4f8c0028113020a426a004c0370066001c69a82750012128c24d803127c6044c03281631aee063c6684009800a00c403f8033096200dc00380a11a6a014407b8201007200ec01a900d001207240e38e0301f24292028d14d027a1b94b1582c8800f12c40028037022600c410d803300fe089401a800719263b8c76a80a90d7601448a6813d1c2e16742f3802506ca1cb4082405184ea324c07b8005006e041c018806504560894100803900763aa400481c117fe05dc0288785021d02a601b8007192612c407b8005020e00c4032822b044a080401c803b007a049c31787c1038221a4a3b8bff02ee0fac3c28d751db5001e0328039006a001c7c684571c3d001e01b8033022203440028037020e00c410d807f006612c4088803900ca0e84064813701ee0804003803b007a0084054839f07461674255862f2a8a55640a681c108b209f4a3b900a826f0e9c01b8e27074600842ab839f0b3a218437c8137170234644b341118072019423b951c819333440648d8c820b04444948921066e255a07bc005006e044c018821b0066019401c803520c241547bb8193074a41b469a83a11d76416c064c4591c3d019601b8107006600d47eb80050062086c01c803d074608047d783a707423f9c5768fd304921fcc41d85b50426162c8a68f9c806700c4002821b040200dc0838039007600d415382c700663f5c7d78fb9074e0e8c5769172806700dc002803104360b1c1008033074e0e8c1538039007600f409387c30fea019468a904680cb00e401e824902a62b7a019c033006e044c002803104360b1c0bd80c9054e01fc1158225040200d46cd8f8d217e41840bb879105be0dfc8b2812900ca03e46754033806e0014018821b058e0a9c1008039007600f401a80331c06421c83081270c5e1f040e081c9101a403413d82e6806700dc00282c707420e8c07b8f7d006637c207bc2a7007200f468a4033807645c43df922f17762b6a018c0370226001401c803d01ee00cc15382c70062345483d4031800a00dc01982c701ee00c41538039007a00d468a9086806703dc01b8113000a0624486803300620412019c005285203dca5d80370226041c01d8035217e3e246bb8df920120e940199055039252a41d18190820b00d47c690bf02520bcc08240f7806e001408380351fae044c7e58031822600c401a8073122224d40ca80cf2a1e24f448680f712ae235c36681871281065648881891242243419d89568067605c188861306110016019803520620e848178037020e3e847b48039007600f419e81270f7a1f043d9800509de13b4ada4193a7c6063e4908957066e04a20bbc03b007a2f7c0e0862e829b001c01c8fb91d82195c848908108b25412032cf8d210e3b8c032900c825300e401d840522dd04461139642821f155c4a241059216041448e833912490416485833b066a24b207bc92912220ce44ab40efae8a03f2069c475168902be1398359029a0d82044c0e3011247ac0b940ab838a13a45264089869206e2030c3a90ccd003e09983af098e003a025c20709e208d2007c00f099a023a021c45305b1003e38281df02521c141d98061001e012c8ff800307564c348fe82550336202422d8740801f1c1400782f103d203dc03791d90255003e1d596390112018402186f30dfe04a438283b3001e09d4177932901560954037832b0bc238d4430878d0a522e7a055c9c319f24b34087878d1a31022637983b301550186030808881570e941d596390b3d018602186ff02521c141d9800f0096000c1d283ab070a51ac98691fd2c72043c12a8105196a018467c8195162d02261438e05169501ee59a838f162d012e07b81e880871c1400780110de6) (ReplayFast.packedGroup 6 0x11459380c900a200dcbd880550a3e01945b080410fae268a032c06526a60a1a02ac065050e4d4c0648037026601444d197b10a56015403285091669015603783d31fd2384404580eb00cd0146028803700ca0a1c4d184ef01510146064803700a20104032850d0eba0154c00920b1c022d6404980f080ab010428e80650c6214341e0804511d621340998a110822102c1c68ae5164d0106032828709de01544738771008226444d8811b1efe0a4a02ac63100ca205459a4041960a3dfc143960d06264a345a940378192010401b80518eba2d8201bc041006e03244fd97a516c1010601b8051008201ec14380650a1a18c427780550d9a2cd202ac2870c1219c40b586ad00a901ee01b80650a1a18c40208051050e18241e080c9008a1c545938b3513f6132c9a1931d019a2b540d281f30f022a341a7807d1eb101460e080c9050e0c4c08d80cb13f6583c56a40418192028c028403780a2010459a80c9008202b403284d100f600dc143860907821b347cb80cd80ca0a1c2b08b531efe4d4a056c07b16c101060228b2701925d7c064851d050e032c020813314210106066836b175202b402040cd897e1ae496f40cb86360712020c1a30c6a0a1c304806507821c54621804122462374277912900a90326032828709d22d2a054c7d716090286374913e80f7132c47e406d89865072032cb4100a20a1cbab91ff1c6501565318f7f14ed01465938045850e13cc022404f835e0d9c06b404596960114b2d828709ee2c12022cb4109da0a1a01ec7f102b201b462b403b8dbe18f40b2403797562fec5e640358c1202b43f881490d5a096c40040078a3a001a019c519024100c62b3812d19c100ae2dd92ef2c623cac1d094770b0d0086276899a802b0f5c39f400b859a0b4c065400980125b4499b8b69165e149407a84e916590026b6886d7266e13ec5c592890012002c019802b002a00c4010838f006a43b42d485ab09661c2409a86b91645008694486d717161d3cb688009006e00c40159355002a00cc3688563001617ac99b803b05e600f4010829f04a604ac16591a109ea2bda01ec2cb148a17ec68f811508f100ee01b9369158d008600486d717164a240104037805600cc00580092da21b5c5c59337243a062401b803b02de40f481684b50966120419a8f211a6a04547588f6d009e390201dc033006e0e3c53f403780561b5c5c5921d03120054019800b00124cdc01b803b206a43b40b784b3008a2a7a01bc4fb082e00d42d485ab026a2a240b78f9e802b00ac36b8b8b243a00540c4803300160024b6892890062011458b838f21da40d4259816f15550056015803300160024b6886d70e9e2e2c9448b690062005401b807b21d9005626884e9002a0154061403780665b44944807b25121b5c5c596d1001200c401593552182002c25980092da21b5c3a78b8b25124874018803d0dae081401b903502560e4c25b91a70ad900ae36b874f0bd600acb0b86d72b164874b6883a5002212c4019800b00124cdc27d8b8b2512062458b838f00ca40d2015c6d72b164874b6883a5002212c4019800b00124cdc27d8b8b251200ac0c4805100cb05bc0be84e9156900ae36b958b2da200443a7928916d22b8c095802b00ab01bc6134051a05a40d41c780cc8067487494496d1006600445ac40338dae2e2c9448033007b094c0004033807600f402293550dae5fac0048b8b0e9e4cdc90e806500660814104805500a1019616381150be1015602a84811c56540479040558bba39cc81e94bb053e07e442d901503922682028c6d717161d3c90e8037035e04aa022c6d70d720024b688b8b2512487438f818910c200cc1298001040a1d2a01ec00b243a0b842798b2480770024b6886d717164a24018d21d2a1e0e7c01181850043094c7df400b96d248745a480092da21b5c3a786210bba2e2c944921d16d2002c18282d500220e3c01090c1006216a4466919d1176211412080370c9617e42c18362806f17741028209206a39aca5d81f8806343c409a85ab06c50086b68928916d20c1436b874f0bba2e2c90e950f073e0e9c0118281030a0d8c2d589bc80175b4436b921d16d21c7c01083a7001500865b48b1116d21b5c018921d25124cdc27d874f004200dc35c870908a21b4400485e90bba2e2c38f838f119a43b444d919d10c622ec01d84310d4a12340b680d9007a3b949dc82a702de062481a403da1da11444a1846321ae12f443583b121d20fcc1ee8ef9171a053cb3e403b8d7200e61d6846a806f2da499b84fb0dae1d3c3108021006200dc38a86d10e3e2c8421986ab09da00e41c788cd1b062a8c86090f11136115c37e88631dca123438982b126aa2a1a01cd33716d214945d840378dae5fac38895a3164213b427b8037071e2ec489a8b66806f10cc4688455075a435a018c0212da24cdc27d928916d212c40088bc11b0610dc2928c0280435b4436b874f0bd24a245b4802100221b5c2d485e90bba00c494c8b20806313dc1458b8c804316a436b87091d7e04d435c8b2109da138450c8c0280170e7c1d2947d074200843889299052e0152004d6d10012004436b8b6900162e2c3a785dd0bd20b3c90e8a2f141a00c4466889511124cdc27d838f113648545568a050c4217ec8ce88bb0c92104401b8a2d02f2149420f40378d5258d4a0d40318b52))) (q (ReplayFast.packedGroup 6 0x494ab284d10402025c08b83db1fbe39c47a98f931d6630c204bc051016e067c01482f3026e0a14092840105e6067c028813700520a1405b8125023a1e8c031834f2aca1c8411c86bb04ea34d4430869709b60cb4068801f012e296c20c955910110496103823309d60d0a05bc19f00a200a411c8063069e0bcc09b8285016e503ca35913509f6046434b844b039e048c0fd8473046a0a2410382cb01ea3e641ce812511d102de1798137050a08d4106820680a300a438d819f0666078c2ff81a500a2058c1a78289065e1894a33972711d60c4c0e38133042a596c0e782cb046603fc24983c1016e0b84b798cff06c1085602f820705120cbca3388eb24ce0d0c9a28361055e101a028c029033e0144144406580ca08aa028c1e3034a17fc014871b05e60ccc35d8625042a08cc16583c130021ce4475831311165bcc09991ed0f9a0d841a185a90c2e5d042c280ff00a20dd210ac5ff2dd6596c1a180f50596105425041e380520d620d4c1330a32596c600811c8053067c19981a9042a189405a805f0052261c13f8333033e06a410a8625016a017c4cb84f3133900a602f834f0d1200a42798d288053017c1a78689042a0ccc355826105e61aec177802909ee13b40f197868053189405a85fb107e316497584fb0d9a1b2c1fb8979098a033c01442158666619c1a7805f134e2cacb998a908353067c0d489a7033e06a402f833305020004115821504320d3c59586ab26b213cc276882304ae097c55d8b450292051cb01428180be2cac0f7c13709da13dcbcc8b448353189419980b50bf60bcc02f81a9133a0a044c3834f050e0a2c27b84ed03dd0a2e31280b50bf620fc4b8428785e6066c41f89748503189405a827f932e189405a82f30d5613b427b95a703df264c0f1d65b141106a62798996833f0d541a981a90186058c3ae87490e8e08d402f81e304fe0a040cf81ee8503105c165427f8a4200420f7c35501e24194a359564833f0d540b184b106aa03c4b659565033d078e00486d701861d7411a835903de0bdc27281e283df058c13f831503de0cba13fc19b041b139411941ef834a17fc10681ef05c106a60d4805f085609f60b892408353017c29286d706aa03c435d842b0a425b2c0088131074e09f40d4875315ed06a6ab28471021a06a47418b2084fb1a2427b978684f71b740b488c3255e16a4163868b07f909c67e391d701721e64235426d8d9a142c356865a84d72d145668ce3150902fe18980be806f3e9c01b40098c860022027c643009d018e32180628113022401b406180c200da131c96b006d04e609c803683a3074401b4255b03e00da06cc0d9006d030e32180c2803b007401b418b831600da129c545006d0946bf0803684930a3c01b41d783ae00da03dc07b006d038e07180368487190c24b42418c86124211ec6d3006d030606080368457190c29b42298f5e00da112cbe1006d087632182d684372ed401b4083810600da0adc64302b5085eac8803684273c4c01b420b9e2e00da104c643088d08163c5803683ff542401b41f9980a00da0faceab006d07c63218e7a83d3308401b4099813200da04ac095006d0796743803683bf23ec01b41d5991a00da0e4c9d7006d070e0f28036835f28dc01b419591fe00da0c9c643189d064631c8036831f501c01b4189838600da0c3cd79006d0616bb0803682fb5c2401b417b8d2a00da0bbd6cd006d05bea15803682db518c01b416ba91a00da0b2d283006d058e32183be82a749ac01b4151a51200da0a7d28b006d05362168036828b16e401b413d8b8200da09bc64306cd04d62de8036825b1d6c01b41298ece00da093c663006d046e3308036822b196401b41118ca200da087c637006d042e3098036820f184401b41058c1a00da07bc5c7006d03c6321825081d7199401b40e5885200da063c01111f900ee01d80c7062900ee01d80e313e9031e27484f309ea27cc4f791ff13d500ee01d93290076031c0dc89f2818f00244ff8037062a276c01d911f12e244a446a91172e2e27c422489e70d9e5fc44f6403b801200dc19983150546239c3b8803b13b6383c894831312e215ec8fe841313d500ee18a805f13de13b410e4009801200ec1a580f1064a0954004405584de0392004c9c701d6002461780c7138e00dc1a69825185e01542c9807f01ee0092075cc2f138e03ac01b8e4508de073c888936c81d7002401b841f045a08c41a68bbf064a00dc004841f045a08c41a68bbf07fe27b418a89f5064203aa07bc17308de08b411840f1a8e62da4004803701e25914186830b0bd606f434882711b7e0044773810b13e903c6b4b8c2f16d20024063403bad760942004c037007608ec004875d040230bcb5d8f1f0dc60efa01dc03b069a30bc01b80090eba5af4b5d982501e229344ce95e902e611bc79f8b4681e3098c075c5fb0b3222e43b884e9133644a4525403b80121d7401b8c2f2d7a5aec11a82cb04660d640d185ff05b6139c49384e505c20d0c2b0820700760d82004c34d0011036626182428027146400940d78a1a1752066c6ad03a903262818216815b1b0c5c44033826600ca054c33f0479022e195826a80fb0c84af9407b875e077a033c69903e901963ae828880ab0d2c1cb4005800a38f2028c3130cf501163b8871518be0b1201bc037162d010612f82ec806f) (q (ReplayFast.packedGroup 6 0x13b462c831323fa2bf2045c11d01f604cc0458afb019e147450883a32b81022e0458af9023a006c0a3408b823a006c36680cd158a0d0c57e89eb0a161a1c4738817104a07146ab808b1325051e1a184ed15f9050e57d850b15f90336066811d00362bf2066caf701f6047456283430b1e2bec366843709da46d457c80e3019a087a0a0c8551706141c5b2411d811e03ec03c817282271ae436c8135099a04c207dca7d158a0d0c07d8ce31485042635683170e2e44a40d2860911ba5c7c33840fb8212038c07d410981f6017c07fc01b080d03ee07f808f017605cc5cd843f01f632f4aa840ff8656264c5628a7d066e0d0c1898609034a19e43188af681df14142858a9700362a52045c32b0d7604cc05d964f01162f2a068c42b043502f65218c510685020638682490e1d01ce798818480e31c7c32085de80670f2430f8bf4805f1a6c04d40238c4a1b3c550401f8a2a002a00dc519001704ccb75801f2c02006c0058326803f58040da801f00165d5cb38811f023a1a941138147004602f4afb82990351008e07e80ff03da0cc2005c721001659c43478697188a218400696768017002c390975728d6580c0d596710046006c00f855b0aae137c3478697074a0eac2f183b70bd22184aea961d005e00cc955841d00e617d4a5d831306561b1407e8a7302521c040b48a15111e01c4021800709ee07bc562883f13d501c6174807113d21c6c15188e911ce5b940d282ff12ea25e412596a112ed01c6038871b034e5b94bd04071958a0424491402face21a5c390800b0d1e2184b0e960309be17cc352855b2eae044c1688147005e020403883ee810309dc038c017025100be0ab83ef03da03ba005c7212c0600bc00d801f010203440fb946b0066137c6cf82d10be6051c038814d00160a6414e8016805f580c2ac801b010200cc26f85f309ba1a94a3593df2c06007c6cf875d003600bc168814700e2460c14c829d002e0532038c0fd01fe07b4038402f86ae34d4b00801b2d1a00ba09fc3a315c902a618b80a8824b1b7c2d0411984e60b8422e80f4822f03d417082cb11920d0a086c0fd1c4601c2081c465046e265a06dc94901b503c613b8439213502de09b812a812f0b2c20a834280ef0ccc88f40398fde0d82001c06f0d7202dc01c800306d60fd41d88427026e48b2001c0030626025c03b85a90c8a09ca03bc039016e133435c81030e1100e601c8369000600e4116871f03c202dc35c806f0c8201dc38797e301720bc4b04879080ef0ec45fe4039807202dc0018313012e00f4037861f009237bc03b8c3707f501de0a4836b0219012635c806f009100e635c806f007201266d283e1130229d41be922123ae02e45e54039816e000c2bd8097007a01bc30f81c1029237bc0ee80f10072045c21283fb07ea0edc208811900ee04dc0248351045d01261cc81250786277c02489e0824b0c4c51f83230799046635c922c822f0dac00181490626025c086cee104e500e603780f1016e1ae401c822d01870bc43874039816e01bc078803901863afc081c1c5026d03c61d683b107e900e635c80f1076600e2078c6b901862b740f5870e81871ae42658137253d02de26680b38706050a001c57b0166071409b8002816700f4037813f2da608b411886d700de040c03786f7007a187c05c922103fa45e40598368812f00f452740038152000a01ec06f0c3e00f43f88389017205640a0407d89862abc57283a11a65002e08e800b0241015e0618af326de04aa014c51d1421001e0038ac91656265c6b78a80800f00a40038057163e066c5648b2b132e2c74312850b0d9a205432d88eb0cea6074bb640578a3259c426f844d02b500a623f85fb00be27bc0cd883f1655005e0cf8029002e025c086802106ae27a4084847f08a22b642fd833300ae16a462986cd091e019202bc4cf2d39008608680f100760d142fd87150666045c010968900be04cc9678321055a04044cb8a8116562c7c03e85eb037606f4b558d350d9e519c0c18b1d016e314c475850b0a8e16a43f682c305362c2cb1788a306fe015c5a8402188a200ec3148345066604cc96783212d120ab408085eb2d5634d405b84fb07c600842768b45150a2c3c39e848311d62cfc36c8202822f017c34484ed2d12468a078c0f10002017cb44898d09da468a086c0f1026e000469484f300be2632084c23b1315025e00b8029033e0d2404b8137050a035656784f31591025e1a78349002e00a40cf833301aa017c56c80972cb62b141578ae7021213dc0cd41098c4a17ec97595a70d9a29ea04bc0290692025c00b40d5add60d2404bc05f00cb2b34028c4ed1591005e014801706920b6200bc19f00520144312833300c6058c061805f00ca04cc04b8345259e0c84b44807d0bca17ac2f981bb037a04040688183016e13ec2a3873d11d6222c06a83e70c9e1f341ec85a92c5e005c8f684eb050503561bc8024816f04cca9d811c812f00a416c40658db65aa416c4051856a0d2403280628053067c0288029026e25b4000402985e6067c028813700520a1405b812509a255941ed8f93012e2f7c089810d0232382c7a98fdf05ba013406a93ab08ee0ee41444097833e014409b80b70052018c1798285024a55941ed8f9309a2080404b81091ce23d4c0438eb6812f014405b819f0052018c1798137050a) (ReplayFast.packedGroup 6 0x3ea011c22d0e66011c07e80ad06c2008c1f8805f04e61ac435c92df06d615d441a88bb052203ec11a40fd801202bc119822d00be1ccc02380f501fa00f41f883610ac209cc47e8235086e0b6438d82cb0c4e0f04284806b082e0764170863d024a45e4024823902c219340d388bb062a3decaf6832e81fb08b405782330596142407e88fd046903f602f8009087209dc01f82d906b206942ff8273015e08cc3998047059601ac20b83c10ea2076444382e126c647241b040af8e665b2c023409787e203ea005c4fb0a16002c1194087803608ca03ac0230b521ae455481370486017cbe982f0804716a402f871f0012008c90283610b560b845d486b909862abc31e932d01725fa415e8e3880d716a402f847700ea0a240088047240a0d842d582e10d721b5cb5f96510e1e0e848bc83a305e237a423595fd07ea01ac8eb4075859601d425884cb01fe08d407e91ff05c2105cc23800080eb1ae416585a900ea04c436c82e10b560d849028001012e611a03ac6b90d9a1ccc38b82cb0c4e16a402f827308a208cc21b83c100ea0f4c90283610d6216ac2d882e10db21c3c38481370e6e0db4518852b11d2239c27c81a10bae3dec207887705b20cbc12b825d0fb615ec9b791a9061e05d410480af02ce058c1608fec80eb1ccc23b80750a52033203ac23300ea04cc04b8001059614ac2fe86b90d9a189c2d4805f08a20d6c19e8737308e128447582e1033a213436c8221155a1034387838d0902021c1b98a672a9e3c3c2a38f0a80eb14ac00085fd012e1b3416586270b520d6c19e8c6b05c2088439b84a1145223ac474819d071a213442f8f61081a0c5403a8a6d02664c4c7ec40ff8db20b2c25884cb046a5f7447580fd087e47fc0008ab30bd2138207ec2352fba23a442f88eb109a1b3420b88810c4e16a41ad823302e6122c1e092050b4e0d842d8952c81f75e2c16540efa40a47242d482e1083622ba066d56503960b7205ec4ed1615022e0968129167608cc5a2808901162b340548a4b04b609ac0b28b3f017a13fc90540bd84661ab447488e70ffa1dc489484f309ea4a344cd8b1f00022f1c59e408b967608cc56680bd02ee28244cd808b11ce1dc49c3928d163e05bc59e408b968a022c4d59769161d022e5a2816505de2cfc108808a817b2cec051c4f50001022e6e9920a80ff059409482e3001a09140458085067a0b8411988e90ac61b2c9b7807f04b621046258361040e0e1c0a9408b82ca022c9b7807e811744a446a911711b61ff418d81c104b630ec4ac8149035e2d445a3942f0cd9021611a82e1285e08ca03fcacd05b213a45674047808e0a22034c4e70465011e023823500d2008c0088525199201dc07a800103260b2a03bc0f50966081a034c2330002011c2738234808f031c011c1970045010627282068047000411a817319920086278820680030d0c011800100420fb40b94021800201040118aff004200245218ac513d6609c2748333107a2bf2020c023000209440b940218002008457d8521004605ca010c001008e0104354802080830004023825115fa10dcb5e8ac50e2a061c0a8826316020d5453e85610c0227ac57b8c410081011e02f8af9004613cc57f400180022c22011c00101a22c22010c18716010006045800101120d0c01083450046239c3b8804700d201dc8fe96eb06260c94946808f00fe44a4521407f80021ccc4cf8139010901de0349689011501a60b980478002038a011c08b00420d141998001011200ec02391cf01de2bec11288de8043022c00080890e66008c0108bed09f6112446b81428047008c034808b00020224b6d803a80d3022c36786cd01f629f2011c34301164ca44738771029a022c88f93290045011e045800101124d7401d4023868602f4394899280430d0c045911f265202f40008089007618cc3998bed1486280c22486ad0eea2bea000c08b0042006c399813700010086045834300461c5c0108157008e0ccc1a28afd2ffa0b0c474805f160229f452186cf0fde10dc0518afa808f022c0ab80210686008c03485fb0c4a1ccc88f9329017a051c33886cd15f6112428e807f17d900860a0808b09f604cc03f802100ee0c94968964f15fa047434880550a162be457d84cb06ba2b92010c08b06861ccc0108047068a32acb2c402180424ca2023c08b00760d0c01180690e6602f493c88d5222e473c5f68a3d008e261a03fc13326de5f1c1a485932686048408f8bdf2d3203f42ab9183027e34d2034c6ab03b6117a011c08b00d20ccc1a18625223e4ca405e807f15f21aac93c88d5222e008c2248afb0d9a13b45508afc804701fc07f834300d20ccc0459329223e02f403f8af90d5649e446a911702e6008c53e407f80d20ccc04598250d863c1c2ca815900fe164c233817280ff04cc04580690666033478386c3304a05642658add04e25d0c03f8cb914b10566034873317d9033636198252652447c0ac40698116033457c86c302ae04cc0ad83250b1201a4080415b80be006c57e808b068602f40ad8c59288e569c28686c905522a4a0adc3430d5a07120accbbf17d60c320abc08b0e6604dc0b9800183725a341a481f12f0e00020a6c6ad1485051e1a180bd18b10336066811d89f60d0c355808b023a2bf47c796410626569c53e411d89da0d0a07dc44915f503361a186ab0116)))) (q (q (ReplayFast.packedGroup 6 0xaa018c009002200c40054011803200443eb8017802e4ca2008c0190af6004401a81c5001600240f3881511ce1dc4475843709da1b3400c857b0e2a44a47078995132e0c4c1e093f91e7e01144cf89872de609a49b24035803215ec005800909a2036c586899914920f0435691290636237432d867d0d9e121410740118016018c59781b304da2932003c00b0d561ab41f28ac88007002c274800700ea012c01a82f3001617ec31383c10006070413b803f2eda2374a0a80468007021c0258035000e0064005800301a2267401e8b47002235c44fa4011800e034400c803d168e158400585fb27c601c459783cb078e10dc0088a870daa347a008d3e30022190438f8b852d9e59948eb829480070064001897e810f001c268803880eb0344588406389d2002a025c00709a2017c01cc0d108dd00d6005800705e602a402f802309d20344590402389da002a003c2f3001600d400380a900be02f2003c00b000e070401186ab0095008e01a800b004617ec41f89ed09d22c44aeb927914fe235488b97170b1e2c3201ac00b0046001c0e081e70bf60f0428684ed006a00e4025927918b2196c46a82fd0cfa1d42025c00b09a21aa435680ab00be040a01cc0390cee19cc8de84d6807349e432d84a511a900d60058023006a17ec27683c1000e07040f382f309a2006438a80a90e4e017c08185612de6024462082f90b5216ac4f7836d164a0e6c58e40358a1a0f0443a88dd11d65fc4c00867f0ce6135c17a92788047002c179802308fa00c602f83c48047002c1e28019001613a45a78b1b000e17ec02f8003007a1ae426586ad1c1e2d5c46e8561012231042d485ab13fe2d7436c93d30185001e00c800b000e2c6c179812f134e33d45ab84ed1656017c1c48a57099a00d4236400785e6002c00383190152017c5c94007801613b400584e905e6001c09b82851641001e00581e705e6008c5858007132e0f042868109148d008e00581e709d20bcc02f80ab04ee383c671803f11aa445cb8b80231332261c10e82788047002c70788d5222e5c5c09985fb034a02d43a883331eba59a4586401f87d223f200cc01902e6007c0638197003f006400f84650016012c00c8001004613bc4cd402380be002c01c80190002008c03181c52252235488b84ef0061018e00c817280af2cec4808b2c8047017c02b804b00461a6cbe980b68047017c01c80190002002c0b984ef038a147454280231e39015e02580190002002c27782aa809700e4025801f0032002c2fd805700c62c7c5258acd04d623dc4f981ad00d7002c2fd941511aa445c46e888b11ee27cc31296a7167e482c27d827901b5018e005805d89de000202bc01f0032017c232404b8072002c00f800109de4b441929697007606c4b0b801900022c7c54291cf02e623ac2658133108634cc080836b00ba32545874047838a293201cc01900022d14277800a80632cb406d97da804713145a289ab0a8658540999169074600a200fc00109ee002a00cc01b011e006cb7580010016006427a8b2e80330064000800b09ea33245a7401980be02fc366800b000213d45268f471621002e00c8289003e03d400582350a0a5f74475888b00460004025806b2865008e00f80f500320a2400582352fba23ac44c88e90d9a1c5c0118233086e00c402f80ef04e60d8464e87ef05b20cbc2bd80fc8063002c2374023803e03d400c8289001608d4bee88e910be14143668031040e008c20d91468063007c07a80190512002c11a97dd11d6141404b40238792138400c8289003e03d4366800b046a5f74474885f0a0a081c8a3838d1efe0fc4475888b008e04dc75f8f61075657e4031400b810e015c00c8289003e03d4312881511d6222c3f388e9086e134400580750002025c103803104e6008c3eb960d122a0b62011c2730596007c07a801905120d64c1b82d900720d14011403984e60064144801f01ea1b3438b832f1efe00e2018c0190512007c07a800b09a2189440a88eb11160b2c03a8001086e1b3402b80d7078204cc295835b067a5a9400b835926520b6407380e92eda1594018409785962264933801f01ea0064144805f00d603bc139836107e21ac49b1809106b101d6165801f01ea0f4c03a405780320a2400f80f50c4a2054475888b11d210dc268800b05960f041b68057000201d6203806b16fd015e00c8289003e03d4366871700ae0cbc1ca844f0fae4d0c0e7961504e61a4402a96670071015e19988990fce0064144801f01ea002c312871700460b6402182fd05f65bcc1b080ef2b36081c170841b1e8a0462011c1330fae32ac8ec96172b3a4dbc1ac805706260c5420e81d30a8e01749f4401f80320a240118075046a007c056823280eb008c00c82890a0203ea011c019051202bc04b8075046a5ff4475802308dd01d604b8233015e1314099851d0aae104403a8427000103f600c813700ad02be05780fb812e08ca057c01905121894057873724161b3c170832f019b024c2248042815f0ccc00c82890c4a23ac42680af046a0b2c1e081330a3a00a4b828120815f23ac2728023040d02b628682ca80eb17f400c82890c4a5ff427588eb040e222c03a8648812f0064144801f281e148c11a82cb0a0e0332011c07509860064144888b2866000405680968033008c10380af046610ac00c40478b52) (q (ReplayFast.packedGroup 6 0x42c019802300022c4400686072dc20c4c19f8c2b1b9a2fd2024c02900362b3c4fa8b4f046a01166ab899c8037000c005968d133a006c5a38561005208d430489f50346002c5a786330e2a011446e88d5114e445c1db8aa109c61b345974045846a002c89496891499006e36c814f003606bcace942880371adc114400b8052006c00582f31e2a2cec0228a8700522d3c02388e730022c42023c2350006173c52680d917b501160148b4f167608d467184ed149a23d4590400b8036002c01486db046a2d3c567863300225aa4224899d0366293454386090d5a1b3cc08401b808a006c567801113390116022802905e63c540018235165e2cec4fa86cd086e142c319873f11d2239c40b84ef104a0004526804708d2057400e8b4701be2a1a023c817046a000c9408683150e00744ce80b1188d006e0148003008a07040058633046a2b3c304801b062606ccace93f90306053c11f401b808a2cec597850b0d9a08d400d95951499006e2768b21003632da022c029169d00fe0af81ae807b000c361814503aa0e8410b403988d22a1c5978acf133a2c440f98b4e806f08d406480f4806b000c38383af04260eac37f86f304aa3d54047403182aa000c1e4802d81ca0eac12a402b81ca2ff2014c003025a00a401580e5032100ae00180f68053000c128821b025a1b5c07b92990445008e0ca83a302d9007e15582328037000c01b80030112004412680030036585c2f285eb03d1006e001801b025202240eb814f049d006e00181e480332d142748288802f000c07140118006038c00187d30fae4b44afa80f705e25a54266822280130024773400b807627a2004c0b91f8d001e34c86a5197a1382001c00b0032001c0048011002e000c1e491ff23fa51ac781801b1e9a0c4c27d8333069231641204003800e004400b80090006006400585fb168a266c312801f150a1b3c1558a4b0d5a44a433892eb11ba0ccc2a19267304a073cb0a8593237e1a4402a9667167a32cc8908b3f06d610247c0401f800e00240018b450c4a004400585fb089256749b7804f165a071415586cd0d5a3e043384011800e1f5c00c40078032007c181802302562bcc005801100460a1431280070052265c6a48a80805300a447387710016007c003938709e6006c4ce402980160044312801f000e60b44c380b52dd62a0c8da8f5c8023008c008800b00522d3c01582851cfd00ae00f8303003100a600d801e8047007c008801b026d007e00880070006006400585fb168a189400f8137161e008c4d58a8504d602d4367982d04be292c1ef899b11d623a435d8b1f02ba593440286ab167a024406e85a90b562cb459f8243056e58ba011c003001600643128b0f0bf600a452582ef004625344f980b5107e266c1898c2b07a1008e011834f0b1e23ac9ea8b2d113205a40c09197167d00a647b941513e6235488b8b0f004746d42c78b2c803f00440018b450c4a001c00c800b003e008c05a899b005223ac47488e724ce173c52583df02ba0cac58f8b3d09e600ac59d8a85098a0374596402b98f616a4b0593508053000c5a297fd235e1b3459684c509fd008e0088003168a1894003800b0bf60ccc062894d004600a490597db167e024c596402991d6239c44c8771282a292ca0b93d518f6033c0b481810b522cb42c88b3e8047036c2c784fe803f00440018b450c4a001c00585fb003e03144a69355149604ac12d9415035a237446d88d500d6222c88b8b1f2d4e2cfc2b186cb24165a8468f84fb165a10c4050401f8046000c0088b45000e002c38a8d7d1af6433400f8b1f0d5600a454286cf305a097cb9140298016000c0038011168a008c6be801f163e1aac31285fb26aa02a4525883f25d619e42e789f30d96068445c920f167d007e001801f165a1b6c00583df2fd62abc04d814b09f6019a011c00300222d14003800b0666007c59686db00462c7c02f83df2fd61ae421e814b04d60a9415d84fb0059008e001800700222d14199801f165a11445ec846e803f000c312800b016a266c00c86cd235e23a447385cf14960f7c0ae9355163e2cf406e8a848023002c2fd80070022000c00f83df282a237400c805f08a2250458786270046266c13b8851063e2cf41db81788047222c933800b00060f7c356801900be17ec01e8b3d012216a42d59349167e2cec07085990472012200fc03900235b2c00c4007800e000c566800b00360352003c003159a47fc00c40038006018c0088acf000e2b6400f800b0006004402840078046002c3128063000600445678007003217ec0148acb0d9a13b43388ac90626017cb0684388053018c0018011159e04cc011800b0c4a134428e802908222b1c1e0806515ca09e41c697d714f1008e001981300230044011869b00121c8c04d81370a3a01f2011c019006215ec005802b0c4a004403185fb1e9a11240118b21132e2a0406586cf301e19c2015c02b00635aac008402b801200643eb89a70016295c89480090032018c5a78011001623749338a570fae269c39184d1098a00ac5ab80d322422abc1b58d328057488c1e2401180120064005871503ce004458d83c10fae269c0188a570d5a0c6c2768b2b005627fcc3381a306ee2d5c25687f080570024008800b00321f5c4d3803114ae2ce421b87152252236c9b78a91031a3dec5ae8b570c7e) (ReplayFast.packedGroup 6 0x540038091004200440328b2d011627cc4cd86cd0c661cdc47387712252292c05d83211942029a010c00701460244009800d0042012450440218006004c007816f0122003400a8003011627cc56692931679006e001808b00c5004e009800d037d004e0cc800d8006004c00083c9226a00b400183c9001e0034390868f0d2e5064040811b075a37a2009c00709ea03d400d8013001e04ec103401b8026006c0108015000e0f4c0098039006a23ac4268003040e044c08b40218006005400383d30026022401d86330bb623ac426801b2d1a0cbc1ac8273040e096435c843f017e3a7408b83610db200f200dc079040d004e007800d006e00bc00995f90049004e00d8021067e003c0068037005e001c13b8025000611441e481ff28d600c476480f300250086003800f001a00dc01786a525a200840018721079207fc12a910f013100de89a8024806b350c00340258042001a00dc0070036008627880008037000c007800d0e42041c1e496891442008436e891b0896020c091802f004a081400d4021a26a000c0838a212d12003c00686a50d2e112c0418123040a013c01780211a6a03cc66c402f875a0eaca0c40218006041c390800d07920a84105801b83ea014a00ac047000e0054000802123fe006a010c047008a13cc003401b89d2019a00ac00709ea011a007c015001e023c001913501ee006a00ac015000e05c4010805c802b0054003805d04660084014c041000d008e00180390112017a00ec0690001006e75f803510d9003e001800f01ee1334388400faaa201e4178941d001e000c05d941d0e0e006a00ac0030046081c00e8001002a09cc02382cb047a0b843658401006d008e001801d002a09cc3908047000e01b421f80f512365a2401c82cb0226045c427973e803b47fc0018207002a09ccb4482d9008e001ca07817d28d603d403b831509f608f43668687059606dc1704015803a070413a80150255008655492a500f6026a00ac0151f360cba00ac003003a070413a80070042000400a8361020a1adc0a9813d00fa077c01195510bd20182011c2a7005100860018259054e011ca07817d23fe072407a805f040e0c041704015800e000400a8887108e008401795510bc6008a00ac00304b2011c367801d04ea001c9b180590b52081c55486b9017e10fc02a8e9d037202241998014803b000c13a8047000e0d64085801d0596148c31880f50bb623ac4268057004647fc2bd8207067e0b640218cae8047000c011800680af000c085800702f6008e0118116804b0b9407c8c1e8033000c09480070032000c09480070e0604d409e87010b52015c039809306c20b84042862b0d9623ac47392671132230c0b4802502aa09d405d92ff26360a841b583cd029218142bc40258006226409a82e1027a0d841de8701024e046c08881150b521a7c12b826104ca099c1979295062a152c0128d8b040e4bfc04a835f0002092430181a10fd101ce0018129000e022c1198b3d167e27cc6a38a8504c2302405d817080af000c09a813d0e02049c08885a900ae000c09480870022024c1de836104e60b8404282d90d621b2c47588e911ce096c64e88992c3e24ac21888af1186081c07a838d02d22b9404b80730629025e6a38897065d024e0018129012313a40034087800e13a40434057800604a4003808b04662cf45258b3f08c227cc300862b0d9623dc6a38acd150a1c8c00882690556015c3388aaf09e65dfa043c36106b209cc471808480fb000c08286db0b050176025801c809301bc001802a80730e5402e804880131ae408380e52dfa062c382800900720e0c1da92df22c101ee38187070dba14ac35c807b00f21324025407b8a56007203ac07909f609e4032406389a6019a004c6b9001100a610382cb05c2018c01b401980520062038c029019901ae014826a808700a4021406780522d12032c0291ba5018e014847280bf00a4227405d8052027a02ac0291d1d014601480a4809f00a41ab404b805214a2024c0290569011e0148288808b00a4595403982fe053a00ec01d007251ac2374033805200ca01cc01d00061ae401c80b303f100e600e800300f500ce1ab8cf901e1007600e93df02e50076111800309ba137c34786970bc617a4a44816a80370f3c1e4810d0385002eb468010800f00a40058003000e0224567801b16762d3c00e899d00660d3c0b2818516922c440b491cd18c2239c0238b2e806700a400e899d0016000c0038089159e2d3c11a8a8719c629340bb8172803b00a4005800301122b3c00d8b4f046a5c3c05a401b8052001c59d8b4f046a002c001801b159e2f140b28b49003a267430481a509262c4200ec0030666001c59d8235001601747bf80c08037002c0018088800f00a40038a4d169e08d4001800b01122b3c00d8ce3150d006e005800302fa000411a80791729001e005800302fa001c03c808e800f00a4001840100164d0c390801b164210fc09d941d000e00e42b7818e8037000c005817d000213dc11a400b80165bac014801d003608fa00ec01d1f36002a00ec029046a2d3c4fa8acf008a00a44fa8acf034e2d3c00d8b490d96158c319823500162c4400e8435149a20945f9881b09f62f9ca358000803b00a4001800b00360074200823e803700a4001800b13ea2d3c11a810f00363c5456781a70092))) (q (ReplayFast.packedGroup 4 0x44009801900020ccc011804300e2021417088eb113211bc35c843d09863dd413d8185001900060018007002a00742e99215002600441dd80050036033c00780190db611bc2618f751c7600241c68001013a0b2a00ec013002208ca00dc013002208cc0088029001e004c00c800505e23dd2009d6eb0009004600296eb0022005400780070026024400d806b029601d40b8401398ca001a008c011000a00540038a3f0d5a0244566918b281e29e40008ac70d9e181c2af4011867e3a2c003400d80060d6403f8272800b000c0128011001a0054003802100b6003c00986b9003200bc00e8201009600ac028802d087242c485b8539215603ac827819d006237d4013808d1f06013412381cd28ee053c00290251ee242942c682b9096a5242018c0f3189900b6001818903a22e82015c003001e003400c801d004a004413b8253005a05ca00ec003005e00940098031003a01bc0154031800600340258011002a001c010805b001e004c35c801900662bac004842e805f1334009402d8006039200ec00d000e008400e402580260084006800700d2000426680bb2fc5004600180210022022418a4011802a008407a86cd001a00441ac8233000e016c009863303461cdc475889900d2000407783610ac218145ea82ca8043000c009800f001a) (q (ReplayFast.packedGroup 2 0x1c00280010016266c3048a4b003e1ab45bc8449150900260488007802600140008015000e000c044803b0db65aa4224800b0e4608cc1398359065e140427280ed040e0d84557826f007d0006000800511ea0014000840104fa000400286db0566000400280070466139447a82068003000c0028015001e) (ReplayFast.packedGroup 0 0x5c00280010db65aa4001801500260024007808b13e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38641 : (runProg 6 (evenMask 217) (s38641,get4 s38641 0) p38641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h79 h96 h100 h103 h110 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z7525,(R u1 Z5 1)⟩,⟨Z1129,(R Z5247 u103 103),Z1129,Z1129⟩,⟨Z1982,Z5818,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6863,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R (R Z330 u67 67) u72 72) u103 103),Z3758,Z7709,(R (R (R Z330 u67 67) u72 72) u103 103)⟩,⟨Z1310,(R (R Z5433 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2198,Z6129,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z7048,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u110 110),Z4171,(R Z7852 u64 64),(R (R u78 (R Z702 u77 77) 78) u110 110)⟩,⟨Z1469,(R (R Z5592 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨(R u124 Z3095 124),(R Z7182 u77 77),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z961,Z5078,Z961,Z961⟩,⟨Z1746,Z5675,Z1746,Z1746⟩,⟨Z2602,Z6602,Z2602,Z2602⟩,⟨Z3359,(R (R Z7352 u64 64) u77 77),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,Z7582,(R u65 Z32 65)⟩,⟨Z1164,Z5276,Z1164,Z1164⟩,⟨(R Z2053 u36 36),Z5899,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2806,Z6907,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),Z3795,(R Z7747 u64 64),(R u65 Z415 65)⟩,⟨Z1338,(R Z5456 u103 103),Z1338,Z1338⟩,⟨Z2234,Z6186,Z2234,Z2234⟩,⟨(R u121 Z2942 121),Z7083,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R Z755 u77 77) 79),(R (R Z4319 u32 32) u96 96),(R u79 (R Z755 u77 77) 79),(R u79 (R Z755 u77 77) 79)⟩,⟨(R u78 Z1532 78),(R (R Z5610 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2439,Z6438,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z1023,(R (R Z5122 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z5712 u103 103),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2661,Z6661,Z2661,Z2661⟩,⟨Z3417,Z7420,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R Z7632 u64 64),(R u4 Z152 4)⟩,⟨Z1195,Z5330,Z1195,Z1195⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2847 117),(R Z6970 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3832,(R Z7781 u64 64),(R Z514 u15 15)⟩,⟨Z1372,Z5504,Z1372,Z1372⟩,⟨(R u100 Z2270 100),(R Z6253 u77 77),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2979 121),Z7125,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4439 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5628 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2479 u64 64),Z6494,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3243,(R Z7264 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z1076,(R Z5146 u103 103),Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R Z5734 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2703 124),Z6736,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3471,Z7448,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3721,Z7670,(R Z250 u14 14)⟩,⟨(R u121 Z1265 121),Z5357,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,Z6066,Z2166,Z2166⟩,⟨Z2902,Z7009,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z563 4),Z3879,(R Z7811 u64 64),(R u4 Z563 4)⟩,⟨Z1393,(R Z5536 u103 103),Z1393,Z1393⟩,⟨(R (R Z2346 u77 77) u110 110),Z6313,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨(R u121 Z3037 121),Z7152,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z4651,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u65 Z1694 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6549,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3301 124),(R Z7301 u77 77),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1113,Z5203,Z1113,Z1113⟩,⟨(R u46 Z1938 46),Z5770,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 Z2739 117),Z6804,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3506,Z7480,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3581,Z7536,(R u1 Z10 1)⟩,⟨Z1137,(R Z5259 u103 103),Z1137,Z1137⟩,⟨Z1995,Z5823,Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z6872,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3776,Z7718,(R u4 Z341 4)⟩,⟨Z1317,(R (R Z5437 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨(R u121 Z2930 121),(R Z7061 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4187,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1495,(R (R Z5597 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2412,Z6390,Z2412,Z2412⟩,⟨(R u124 Z3099 124),Z7191,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5090,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1755,Z5687,Z1755,Z1755⟩,⟨Z2611,Z6617,Z2611,Z2611⟩,⟨Z3376,(R Z7367 u77 77),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,Z7599,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1173,Z5287,Z1173,Z1173⟩,⟨(R u100 Z2068 100),Z5958,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u53 Z2810 53),Z6915,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3801,Z7754,(R u65 Z428 65)⟩,⟨Z1346,Z5468,Z1346,Z1346⟩,⟨Z2238,Z6201,Z2238,Z2238⟩,⟨(R u57 Z2951 57),Z7092,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4371 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),(R (R Z5615 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2448 u103 103),Z6458,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3180 u64 64),(R Z7237 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5127 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z5719 u103 103),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2666,(R Z6670 u64 64),Z2666,Z2666⟩,⟨Z3424,Z7427,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z175,Z3682,Z7641,Z175⟩,⟨(R Z1207 u32 32),(R (R Z5343 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z6018,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),Z6976,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z531 79),Z3839,(R Z7786 u64 64),(R u79 Z531 79)⟩,⟨Z1376,(R (R Z5511 u32 32) u96 96),Z1376,Z1376⟩,⟨(R u100 Z2279 100),(R Z6262 u77 77),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2999,Z7129,Z2999,Z2999⟩⟩,⟨⟨Z864,(R (R Z4449 u32 32) u96 96),Z864,Z864⟩,⟨(R u79 Z1593 79),(R (R Z5633 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2489,Z6510,Z2489,Z2489⟩,⟨Z3247,Z7275,Z3247,Z3247⟩⟩,⟨⟨Z1088,Z5158,Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R Z5745 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z6746,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3477,Z7456,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3727,Z7676,(R u78 Z262 78)⟩,⟨(R u121 Z1274 121),(R Z5371 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2182,Z6078,Z2182,Z2182⟩,⟨Z2907,Z7016,Z2907,Z2907⟩⟩,⟨⟨Z619,Z3883,(R Z7822 u64 64),Z619⟩,⟨(R Z1418 u60 60),Z5549,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2351 46),Z6322,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z3041 121),Z7160,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z917,Z4669,Z917,Z917⟩,⟨Z1706,(R Z5657 u103 103),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6561,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3314 u96 96),(R Z7329 u77 77),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z1117,(R (R Z5222 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1954,Z5784,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6824,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3534,(R Z7487 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R Z7556 u64 64),(R u1 Z14 1)⟩,⟨Z1155,(R Z5264 u103 103),Z1155,Z1155⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨(R u117 Z2782 117),(R Z6882 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3783,Z7724,(R u4 Z351 4)⟩,⟨Z1325,(R (R Z5442 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2222,Z6158,Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R (R Z7067 u64 64) u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4203 u32 32) u96 96),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R Z1499 u77 77),(R (R (R Z5601 u32 32) u96 96) u103 103),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2423 u15 15),Z6409,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u124 Z3103 124),Z7200,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u4 Z978 4),Z5111,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1787 u36 36),Z5692,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2635,Z6622,Z2635,Z2635⟩,⟨Z3384,(R Z7386 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,Z7615,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,Z5294,Z1178,Z1178⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u53 Z2820 53),Z6941,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3808,Z7760,(R Z462 u14 14)⟩,⟨Z1353,Z5481,Z1353,Z1353⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R Z7106 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4423 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1548 u96 96),(R (R Z5619 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2458 46),Z6474,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3209 u110 110),(R Z7247 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u117 Z1058 117),Z5134,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z5725 u103 103),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨Z2679,Z6680,Z2679,Z2679⟩,⟨Z3430,Z7432,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3689,(R Z7651 u64 64),(R u65 Z202 65)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z5347 u32 32) u96 96),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨Z2890,Z6986,Z2890,Z2890⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z3866,(R Z7796 u64 64),(R (R Z543 u67 67) u76 76)⟩,⟨Z1384,(R (R Z5515 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2295,(R Z6284 u77 77),Z2295,Z2295⟩,⟨(R u57 Z3013 57),(R Z7136 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z887,(R (R Z4461 u32 32) u96 96),Z887,Z887⟩,⟨Z1597,(R (R Z5638 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2499,Z6533,Z2499,Z2499⟩,⟨Z3260,Z7281,Z3260,Z3260⟩⟩,⟨⟨Z1098,Z5174,Z1098,Z1098⟩,⟨(R Z1919 u103 103),Z5753,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2726 53),Z6762,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3491,Z7463,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3733,(R Z7686 u64 64),(R (R Z277 u66 66) u72 72)⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R Z6098 u64 64),Z2186,Z2186⟩,⟨Z2911,(R Z7026 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4137 u32 32) u96 96),(R Z7832 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5564,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u46 Z2359 46),Z6342,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3086 124),Z7165,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z938,(R (R Z5060 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1735 u36 36),(R Z5662 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,Z6574,Z2560,Z2560⟩,⟨Z3331,(R Z7333 u77 77),Z3331,Z3331⟩⟩,⟨⟨Z1121,(R (R Z5238 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1969,Z5795,Z1969,Z1969⟩,⟨(R u117 Z2749 117),Z6836,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3546,Z7502,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,Z7567,(R u65 Z28 65)⟩,⟨Z1160,Z5270,Z1160,Z1160⟩,⟨Z2040,Z5848,Z2040,Z2040⟩,⟨(R u117 Z2786 117),Z6899,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3789,Z7736,(R u1 Z389 1)⟩,⟨Z1331,Z5448,Z1331,Z1331⟩,⟨Z2228,(R Z6170 u77 77),Z2228,Z2228⟩,⟨(R u121 Z2938 121),Z7076,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4275,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1509,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1509,Z1509⟩,⟨(R u79 Z2431 79),Z6418,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7220,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5118 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u100 Z1794 100),Z5703,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2649,Z6642,Z2649,Z2649⟩,⟨Z3390,Z7399,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,(R Z7622 u64 64),(R u4 Z144 4)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z5989,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2834 117),(R Z6958 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3827,(R Z7767 u64 64),(R u78 Z473 78)⟩,⟨Z1367,Z5492,Z1367,Z1367⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6234 u77 77),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7113,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4431 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1568,(R (R Z5624 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u46 Z2465 46),(R Z6490 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3233 u64 64),(R Z7256 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u117 Z1065 117),(R Z5141 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R Z5730 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,(R Z6706 u64 64),Z2693,Z2693⟩,⟨Z3446,Z7441,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3696,Z7661,(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R Z5352 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨Z2896,Z6998,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z555 4),Z3875,Z7805,(R u4 Z555 4)⟩,⟨Z1389,(R (R Z5520 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2332,Z6302,Z2332,Z2332⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7146,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z897,Z4491,Z897,Z897⟩,⟨(R u1 Z1663 1),(R (R Z5643 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u110 110),Z6541,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3293,Z7290,Z3293,Z3293⟩⟩,⟨⟨Z1104,Z5188,Z1104,Z1104⟩,⟨(R u46 Z1929 46),Z5763,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2735 53),Z6785,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3500,Z7474,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z303 u15 15),Z3750,Z7699,(R Z303 u15 15)⟩,⟨Z1299,(R (R Z5418 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2191,Z6110,Z2191,Z2191⟩,⟨(R u57 Z2918 57),Z7038,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4153,(R Z7841 u64 64),(R u78 Z695 78)⟩,⟨Z1455,(R (R Z5588 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6358,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨(R u124 Z3091 124),(R Z7172 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z943,Z5068,Z943,Z943⟩,⟨(R u100 Z1739 100),Z5668,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2583,Z6594,Z2583,Z2583⟩,⟨Z3352,(R (R Z7342 u64 64) u77 77),Z3352,Z3352⟩⟩,⟨⟨Z1125,(R (R Z5242 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z1974 u110 110),Z5809,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2754 53),Z6853,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3551,Z7510,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z7526,(R u1 Z7 1)⟩,⟨Z1132,Z5250,Z1132,Z1132⟩,⟨Z1984,Z5819,Z1984,Z1984⟩,⟨(R u53 Z2759 53),Z6866,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3762,Z7710,(R u4 Z335 4)⟩,⟨Z1313,(R (R Z5434 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2200,Z6130,Z2200,Z2200⟩,⟨(R u57 Z2927 57),Z7050,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u77 77) 78) u110 110),Z4173,(R (R u78 (R Z703 u77 77) 78) u110 110),(R (R u78 (R Z703 u77 77) 78) u110 110)⟩,⟨Z1471,(R (R Z5593 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2406,Z6374,Z2406,Z2406⟩,⟨(R u124 Z3096 124),(R Z7185 u77 77),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5081,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u100 Z1749 100),Z5680,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2607,Z6606,Z2607,Z2607⟩,⟨Z3372,(R Z7359 u77 77),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,Z7586,(R u65 Z33 65)⟩,⟨Z1165,Z5277,Z1165,Z1165⟩,⟨(R Z2055 u36 36),Z5903,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u53 Z2807 53),Z6910,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3797,Z7749,(R u65 Z421 65)⟩,⟨Z1339,(R Z5457 u103 103),Z1339,Z1339⟩,⟨Z2235,Z6190,Z2235,Z2235⟩,⟨(R u121 Z2943 121),Z7085,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R Z757 u77 77) 79),Z4355,(R u79 (R Z757 u77 77) 79),(R u79 (R Z757 u77 77) 79)⟩,⟨Z1533,(R (R Z5611 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u79 Z2440 79),Z6442,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7232,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5123 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z5713 u103 103),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨Z2662,Z6662,Z2662,Z2662⟩,⟨Z3418,Z7421,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3675,Z7633,(R u4 Z153 4)⟩,⟨Z1198,(R (R Z5340 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2859,Z6971,Z2859,Z2859⟩⟩,⟨⟨(R Z515 u15 15),Z3833,Z7782,(R Z515 u15 15)⟩,⟨Z1373,Z5508,Z1373,Z1373⟩,⟨(R u124 Z2271 124),(R Z6254 u77 77),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 Z2980 121),Z7126,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4441 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,(R (R Z5630 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2485,Z6498,Z2485,Z2485⟩,⟨Z3244,Z7266,Z3244,Z3244⟩⟩,⟨⟨Z1077,Z5149,Z1077,Z1077⟩,⟨(R u53 Z1888 53),(R Z5736 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u100 Z2704 100),Z6740,(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3472,Z7450,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z251,Z3722,(R Z7672 u64 64),Z251⟩,⟨(R u121 Z1268 121),Z5359,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z6069,Z2171,Z2171⟩,⟨Z2903,Z7010,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z564 4),Z3880,(R Z7817 u64 64),(R u4 Z564 4)⟩,⟨Z1394,(R Z5538 u103 103),Z1394,Z1394⟩,⟨(R Z2347 u77 77),Z6314,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u121 Z3038 121),Z7155,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z4655,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u65 Z1698 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6550,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u124 Z3302 124),(R Z7305 u77 77),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z1114,Z5204,Z1114,Z1114⟩,⟨(R u46 Z1939 46),Z5772,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2740 117),Z6821,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3527,Z7481,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,Z7543,(R u1 Z11 1)⟩,⟨Z1146,(R Z5260 u103 103),Z1146,Z1146⟩,⟨Z1998,Z5830,Z1998,Z1998⟩,⟨(R u53 Z2763 53),(R Z6873 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3778,Z7720,(R u4 Z345 4)⟩,⟨Z1319,(R (R Z5438 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2212,Z6142,Z2212,Z2212⟩,⟨(R u121 Z2931 121),(R Z7062 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4195,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1496 u77 77),(R (R (R Z5598 u32 32) u96 96) u103 103),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2413,Z6394,Z2413,Z2413⟩,⟨(R u124 Z3100 124),Z7196,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5102 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1763 u66 66),Z5688,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2613,Z6618,Z2613,Z2613⟩,⟨Z3378,(R Z7368 u77 77),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,Z7603,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1174,Z5290,Z1174,Z1174⟩,⟨Z2070,Z5962,Z2070,Z2070⟩,⟨(R u53 Z2817 53),(R Z6916 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3803,Z7756,(R Z436 u77 77)⟩,⟨Z1347,Z5469,Z1347,Z1347⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨(R u57 Z2952 57),Z7093,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4407,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),(R (R Z5616 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2454,Z6462,Z2454,Z2454⟩,⟨(R Z3205 u110 110),Z7242,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u53 Z1043 53),Z5130,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u100 (R u68 Z1859 68) 100),(R Z5721 u103 103),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2667,(R Z6671 u64 64),Z2667,Z2667⟩,⟨Z3425,Z7428,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3683,(R Z7642 u64 64),(R u1 Z176 1)⟩,⟨Z1212,(R (R Z5344 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6022,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),Z6977,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),Z3841,Z7788,(R u79 Z532 79)⟩,⟨Z1377,(R (R Z5512 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u124 Z2280 124),(R Z6266 u77 77),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u57 Z3010 57),Z7131,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z875,(R (R Z4451 u32 32) u96 96),Z875,Z875⟩,⟨Z1594,(R (R Z5634 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2490,Z6512,Z2490,Z2490⟩,⟨Z3257,(R Z7277 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z1090,Z5165,Z1090,Z1090⟩,⟨(R u117 Z1907 117),(R Z5748 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6752,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3486,Z7458,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3729,(R Z7677 u64 64),(R u78 Z263 78)⟩,⟨(R u121 Z1276 121),Z5376,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u110 110),Z6082,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2908,(R Z7021 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3884,Z7824,(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5551,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 Z2353 46),Z6326,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3083 124),Z7161,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z922,Z4695,Z922,Z922⟩,⟨Z1712,(R Z5658 u103 103),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6562,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,(R Z7330 u77 77),Z3317,Z3317⟩⟩,⟨⟨Z1118,(R (R Z5235 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1957,Z5788,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6826,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3538,(R Z7488 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3587,Z7558,(R u1 Z15 1)⟩,⟨Z1156,(R Z5266 u103 103),Z1156,Z1156⟩,⟨Z2032,Z5841,Z2032,Z2032⟩,⟨(R u117 Z2783 117),(R Z6883 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3784,Z7730,(R u4 Z352 4)⟩,⟨Z1326,(R Z5443 u103 103),Z1326,Z1326⟩,⟨Z2224,Z6160,Z2224,Z2224⟩,⟨(R u121 Z2935 121),Z7070,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4251,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1500,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1500,Z1500⟩,⟨(R Z2425 u15 15),Z6410,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u124 Z3104 124),Z7209,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5115 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u36 36),Z5694,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2639,(R Z6626 u64 64),Z2639,Z2639⟩,⟨Z3385,(R (R Z7387 u64 64) u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3639,Z7616,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1179,Z5296,Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2821 53),Z6944,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3809,Z7761,(R Z465 u14 14)⟩,⟨Z1355,Z5483,Z1355,Z1355⟩,⟨Z2243,Z6222,Z2243,Z2243⟩,⟨(R u57 Z2956 57),Z7108,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1553,(R (R Z5620 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2459,Z6482,Z2459,Z2459⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩,⟨⟨(R u117 Z1059 117),Z5136,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z5726 u103 103),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R (R Z2690 u36 36) u60 60),Z6682,(R (R Z2690 u36 36) u60 60),(R (R Z2690 u36 36) u60 60)⟩,⟨Z3441,(R Z7433 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3690,Z7654,(R u65 Z207 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R Z5348 u32 32) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R u46 Z2137 46),(R Z6038 u77 77),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2893,Z6990,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z548 4),Z3868,Z7797,(R u4 Z548 4)⟩,⟨Z1386,(R (R Z5516 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u46 Z2299 46),(R Z6286 u77 77),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3014 57),Z7139,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z888,(R (R Z4463 u32 32) u96 96),Z888,Z888⟩,⟨(R u79 Z1598 79),(R (R Z5639 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2500,Z6534,Z2500,Z2500⟩,⟨Z3263,(R Z7282 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z1100,Z5176,Z1100,Z1100⟩,⟨Z1924,Z5755,Z1924,Z1924⟩,⟨(R u53 Z2729 53),(R Z6763 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3493,Z7465,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z281,Z3735,(R Z7687 u64 64),Z281⟩,⟨Z1282,Z5401,Z1282,Z1282⟩,⟨(R Z2187 u110 110),(R Z6100 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2914 57),(R Z7030 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4139 u32 32) u96 96),Z7834,(R u78 Z689 78)⟩,⟨Z1447,Z5575,Z1447,Z1447⟩,⟨(R u46 Z2360 46),(R Z6346 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3088 124),(R Z7166 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z940,Z5061,Z940,Z940⟩,⟨(R Z1736 u36 36),Z5663,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2576,Z6578,Z2576,Z2576⟩,⟨Z3337,(R Z7334 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z1122,(R (R Z5239 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z1971 u110 110),Z5800,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2751 117),Z6837,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,Z7568,(R u65 Z29 65)⟩,⟨Z1161,Z5271,Z1161,Z1161⟩,⟨Z2044,Z5849,Z2044,Z2044⟩,⟨(R u117 Z2787 117),(R Z6900 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3791,Z7738,(R u1 Z392 1)⟩,⟨Z1335,Z5449,Z1335,Z1335⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R u121 Z2939 121),Z7077,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R Z752 u77 77) 79),Z4291,(R u79 (R Z752 u77 77) 79),(R u79 (R Z752 u77 77) 79)⟩,⟨Z1518,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1518,Z1518⟩,⟨Z2433,Z6422,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7221,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5119 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u100 Z1799 100),Z5704,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,Z6644,Z2658,Z2658⟩,⟨Z3412,Z7405,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3645,Z7625,(R u4 Z145 4)⟩,⟨Z1186,(R (R Z5314 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u57 Z2102 57),Z5990,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2836 117),Z6961,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3828,(R Z7768 u64 64),(R u78 Z485 78)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6238 u77 77),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7115,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z833,(R (R Z4433 u32 32) u96 96),Z833,Z833⟩,⟨Z1571,(R (R Z5625 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u46 Z2467 46),(R Z6491 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3234 u64 64),Z7259,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5142 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1877 53),(R Z5731 u103 103),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2694 124),(R Z6710 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3447,Z7442,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z225 u77 77),Z3713,Z7664,(R Z225 u77 77)⟩,⟨(R u57 Z1242 57),Z5353,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2154 46),Z6054,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2898,(R Z7000 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z557 4),Z3876,(R Z7807 u64 64),(R u4 Z557 4)⟩,⟨Z1390,Z5530,Z1390,Z1390⟩,⟨(R Z2342 u110 110),Z6306,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7149,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z899,Z4499,Z899,Z899⟩,⟨(R u1 Z1677 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2504 u110 110),Z6542,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u124 Z3295 124),(R Z7291 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1105,(R (R Z5195 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6787,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3501,Z7476,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z304,Z3753,Z7702,Z304⟩,⟨Z1300,Z5422,Z1300,Z1300⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨(R u57 Z2919 57),Z7041,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z4157,(R Z7842 u64 64),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1459,(R (R Z5589 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2401,Z6361,Z2401,Z2401⟩,⟨(R u124 Z3092 124),(R Z7174 u77 77),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z954,Z5069,Z954,Z954⟩,⟨(R u100 Z1741 100),Z5670,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2585,(R Z6597 u64 64),Z2585,Z2585⟩,⟨Z3353,(R Z7347 u77 77),Z3353,Z3353⟩⟩,⟨⟨Z1126,(R (R Z5243 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z5813,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2755 53),Z6857,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3563,(R Z7511 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7528,(R u1 Z8 1)⟩,⟨Z1134,Z5251,Z1134,Z1134⟩,⟨Z1986,Z5821,Z1986,Z1986⟩,⟨(R u53 Z2760 53),(R Z6868 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3763,Z7712,(R u4 Z339 4)⟩,⟨Z1315,(R (R Z5435 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2204,Z6134,Z2204,Z2204⟩,⟨(R u57 Z2928 57),Z7051,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4175,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1472,(R (R Z5594 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2407,Z6378,Z2407,Z2407⟩,⟨(R u124 Z3097 124),(R Z7186 u77 77),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5084,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u100 Z1750 100),Z5685,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2608,Z6609,Z2608,Z2608⟩,⟨Z3373,(R (R Z7361 u64 64) u77 77),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3611,Z7594,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1167,Z5283,Z1167,Z1167⟩,⟨(R Z2056 u36 36),Z5914,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u53 Z2808 53),Z6911,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3799,Z7751,(R u65 Z422 65)⟩,⟨Z1340,(R Z5460 u103 103),Z1340,Z1340⟩,⟨Z2236,Z6193,Z2236,Z2236⟩,⟨(R u121 Z2944 121),Z7087,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4367,Z758,Z758⟩,⟨(R u78 Z1534 78),(R (R Z5612 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u79 Z2443 79),Z6453,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3158,Z7233,Z3158,Z3158⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5125 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5715 u103 103),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2663,Z6666,Z2663,Z2663⟩,⟨Z3420,Z7423,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3677,Z7637,(R u4 Z155 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5341 u32 32) u96 96) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),Z6006,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2866,Z6972,Z2866,Z2866⟩⟩,⟨⟨Z517,Z3835,Z7784,Z517⟩,⟨Z1374,(R (R Z5509 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u124 Z2274 124),(R Z6258 u77 77),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z2981 121),(R Z7127 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4443 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1591 79),(R (R Z5631 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2486,Z6501,Z2486,Z2486⟩,⟨Z3245,Z7269,Z3245,Z3245⟩⟩,⟨⟨Z1081,Z5150,Z1081,Z1081⟩,⟨(R u53 Z1891 53),(R Z5737 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 (R u100 Z2706 100) 124),Z6742,(R u124 (R u100 Z2706 100) 124),(R u124 (R u100 Z2706 100) 124)⟩,⟨Z3473,(R Z7452 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3725,Z7673,(R Z253 u14 14)⟩,⟨(R u121 Z1270 121),Z5361,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z6070,Z2177,Z2177⟩,⟨Z2905,Z7013,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z566 4),Z3881,Z7818,(R u4 Z566 4)⟩,⟨Z1397,(R Z5540 u103 103),Z1397,Z1397⟩,⟨(R u46 Z2349 46),Z6317,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z3039 121),(R Z7157 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z915 u66 66),Z4657,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u65 Z1700 65),(R Z5655 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6557,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3304,(R Z7317 u77 77),Z3304,Z3304⟩⟩,⟨⟨Z1115,Z5206,Z1115,Z1115⟩,⟨(R u46 Z1942 46),Z5773,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2741 117),Z6822,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3530,(R Z7482 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,Z7549,(R u1 Z12 1)⟩,⟨Z1151,(R Z5261 u103 103),Z1151,Z1151⟩,⟨Z2001,Z5833,Z2001,Z2001⟩,⟨(R u117 Z2780 117),Z6875,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3780,Z7721,(R u4 Z346 4)⟩,⟨Z1320,(R (R Z5439 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2215,Z6146,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z7063 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4199,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1497 u77 77),(R (R (R Z5599 u32 32) u96 96) u103 103),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2415,(R Z6398 u64 64),Z2415,Z2415⟩,⟨(R u124 Z3101 124),Z7197,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u4 Z973 4),(R Z5104 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨Z2623,Z6620,Z2623,Z2623⟩,⟨Z3380,(R Z7380 u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R Z7604 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1176,Z5292,Z1176,Z1176⟩,⟨(R u100 Z2073 100),(R Z5966 u77 77),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u53 Z2818 53),Z6934,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z3805,Z7757,Z440⟩,⟨Z1348,Z5472,Z1348,Z1348⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,⟨(R u57 Z2953 57),Z7101,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4419,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1545 78),(R (R Z5617 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2455 46),Z6466,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3206,Z7245,Z3206,Z3206⟩⟩,⟨⟨(R u117 Z1053 117),Z5131,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z5723 u103 103),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2670,(R Z6672 u64 64),Z2670,Z2670⟩,⟨Z3427,Z7429,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3684,Z7647,(R u1 Z180 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R Z5345 u32 32) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6026 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2882,Z6979,Z2882,Z2882⟩⟩,⟨⟨Z535,Z3854,(R Z7790 u64 64),Z535⟩,⟨Z1379,(R (R Z5513 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z6270 u77 77),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u57 Z3011 57),Z7132,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,(R (R Z4453 u32 32) u96 96),Z882,Z882⟩,⟨(R u79 Z1595 79),(R (R Z5636 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2497,Z6522,Z2497,Z2497⟩,⟨Z3258,Z7278,Z3258,Z3258⟩⟩,⟨⟨Z1093,Z5170,Z1093,Z1093⟩,⟨(R u117 Z1914 117),(R Z5749 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z6758,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3488,Z7459,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z264,Z3730,Z7679,Z264⟩,⟨(R u121 Z1277 121),Z5390,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2184 u110 110),Z6090,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2909,Z7022,Z2909,Z2909⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3885,(R Z7826 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5552,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 Z2354 46),Z6330,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3084 124),(R Z7162 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z928,Z4713,Z928,Z928⟩,⟨Z1729,(R Z5659 u103 103),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,(R (R Z7331 u64 64) u77 77),Z3319,Z3319⟩⟩,⟨⟨Z1119,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1119,Z1119⟩,⟨Z1962,Z5792,Z1962,Z1962⟩,⟨(R u117 Z2747 117),(R Z6828 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3540,Z7489,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R Z7560 u64 64),(R u1 Z17 1)⟩,⟨Z1157,(R Z5267 u103 103),Z1157,Z1157⟩,⟨Z2033,Z5843,Z2033,Z2033⟩,⟨(R u117 Z2784 117),Z6889,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3786,(R Z7732 u64 64),(R u4 Z353 4)⟩,⟨Z1328,Z5446,Z1328,Z1328⟩,⟨Z2225,Z6162,Z2225,Z2225⟩,⟨(R u121 Z2936 121),Z7071,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4261 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1505,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1505,Z1505⟩,⟨Z2428,Z6414,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7212,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1789 u36 36),Z5696,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2646,Z6630,Z2646,Z2646⟩,⟨Z3386,(R Z7389 u77 77),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3641,(R Z7617 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1180,Z5301,Z1180,Z1180⟩,⟨(R u57 Z2089 57),Z5982,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2822 53),(R Z6945 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3823,(R Z7762 u64 64),(R Z466 u14 14)⟩,⟨Z1358,Z5484,Z1358,Z1358⟩,⟨Z2249,Z6224,Z2249,Z2249⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7111,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z811,(R (R (R Z4427 u32 32) u96 96) u103 103),Z811,Z811⟩,⟨Z1564,(R (R Z5621 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2461,Z6486,Z2461,Z2461⟩,⟨Z3229,Z7252,Z3229,Z3229⟩⟩,⟨⟨(R u117 Z1062 117),Z5137,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 Z1865 100),(R Z5727 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R Z2691 u36 36) u60 60),(R Z6686 u64 64),(R (R Z2691 u36 36) u60 60),(R (R Z2691 u36 36) u60 60)⟩,⟨Z3443,Z7438,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3691,Z7657,(R u65 Z208 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5350 u32 32) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u46 Z2147 46),Z6042,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2894,(R Z6991 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z551 4),Z3873,Z7800,(R u4 Z551 4)⟩,⟨Z1387,(R (R Z5517 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u46 Z2304 46),Z6294,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z3015 57),Z7142,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z890,(R (R Z4465 u32 32) u96 96),Z890,Z890⟩,⟨(R u79 Z1599 79),(R (R Z5641 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2501 u110 110),Z6537,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u124 Z3291 124),Z7285,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z1101,Z5179,Z1101,Z1101⟩,⟨(R u46 Z1926 46),Z5759,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2732 53),(R Z6767 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3495,Z7468,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z291,Z3738,Z7691,Z291⟩,⟨Z1288,Z5403,Z1288,Z1288⟩,⟨(R Z2188 u110 110),Z6102,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2916 57),(R Z7035 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4141,Z7835,(R u78 Z690 78)⟩,⟨Z1450,Z5586,Z1450,Z1450⟩,⟨(R u46 Z2362 46),Z6350,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3089 124),Z7170,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z941,Z5063,Z941,Z941⟩,⟨Z1737,Z5664,Z1737,Z1737⟩,⟨Z2581,Z6582,Z2581,Z2581⟩,⟨Z3341,(R Z7337 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z1123,(R (R Z5240 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z1972 u110 110),Z5801,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2752 117),Z6845,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3548,Z7507,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,Z7576,(R u65 Z30 65)⟩,⟨Z1162,Z5272,Z1162,Z1162⟩,⟨Z2050,Z5855,Z2050,Z2050⟩,⟨(R u117 Z2788 117),(R Z6901 u77 77),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3793,(R Z7740 u64 64),(R u1 Z396 1)⟩,⟨Z1336,Z5452,Z1336,Z1336⟩,⟨Z2232,Z6178,Z2232,Z2232⟩,⟨(R u121 Z2940 121),Z7080,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 (R Z753 u77 77) 79),Z4315,(R u79 (R Z753 u77 77) 79),(R u79 (R Z753 u77 77) 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5608 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u79 Z2434 79),Z6426,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7224,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5120 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,Z5707,Z1805,Z1805⟩,⟨Z2659,Z6646,Z2659,Z2659⟩,⟨Z3413,Z7408,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3647,(R Z7626 u64 64),(R u4 Z146 4)⟩,⟨Z1189,Z5315,Z1189,Z1189⟩,⟨(R u121 Z2112 121),Z5994,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2843 117),Z6968,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z3829,Z7770,(R (R Z490 u66 66) u76 76)⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z6242 u77 77),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u121 Z2977 121),(R Z7117 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4435 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5626 u32 32) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u46 Z2469 46),(R Z6492 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R Z3235 u64 64),Z7262,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5143 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R Z5732 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2697 124),Z6719,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3469,(R Z7443 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z228,Z3718,(R Z7666 u64 64),Z228⟩,⟨(R u57 Z1244 57),Z5355,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2160,Z6061,Z2160,Z2160⟩,⟨Z2899,Z7007,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z560 4),Z3877,Z7809,(R u4 Z560 4)⟩,⟨Z1391,(R Z5534 u103 103),Z1391,Z1391⟩,⟨(R (R Z2344 u77 77) u110 110),Z6309,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7150,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z908,(R Z4539 u103 103),Z908,Z908⟩,⟨(R u65 Z1689 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u110 110),Z6545,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨(R u124 Z3296 124),(R Z7292 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1107,(R Z5197 u103 103),Z1107,Z1107⟩,⟨(R u46 Z1935 46),Z5768,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2737 117),Z6800,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3503,Z7477,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z306 u15 15),Z3754,Z7703,(R Z306 u15 15)⟩,⟨Z1302,(R (R Z5431 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2194,Z6118,Z2194,Z2194⟩,⟨(R u57 Z2920 57),Z7042,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u77 77) 78) u110 110),Z4165,(R Z7847 u64 64),(R (R u78 (R Z700 u77 77) 78) u110 110)⟩,⟨Z1461,(R (R Z5590 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2402,Z6362,Z2402,Z2402⟩,⟨(R u124 Z3093 124),(R Z7176 u77 77),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z956,Z5071,Z956,Z956⟩,⟨Z1743,Z5671,Z1743,Z1743⟩,⟨Z2599,(R Z6600 u64 64),Z2599,Z2599⟩,⟨Z3355,(R Z7350 u77 77),Z3355,Z3355⟩⟩,⟨⟨Z1127,(R (R Z5245 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1976 u110 110),Z5816,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2756 53),Z6860,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3566,Z7516,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R Z7530 u64 64),(R u1 Z9 1)⟩,⟨Z1135,Z5256,Z1135,Z1135⟩,⟨Z1990,Z5822,Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z6871,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3775,Z7715,(R u4 Z340 4)⟩,⟨Z1316,(R (R Z5436 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2207,Z6137,Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z7056 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4185,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1474,(R (R Z5596 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2409,Z6382,Z2409,Z2409⟩,⟨(R u124 Z3098 124),Z7190,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5089 u32 32) u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 Z1752 100),Z5686,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2610,Z6610,Z2610,Z2610⟩,⟨Z3375,(R Z7364 u77 77),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R Z7596 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1172,Z5285,Z1172,Z1172⟩,⟨(R u100 Z2067 100),Z5954,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u53 Z2809 53),Z6914,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3800,(R Z7753 u64 64),(R u65 Z427 65)⟩,⟨Z1341,(R Z5462 u103 103),Z1341,Z1341⟩,⟨Z2237,Z6194,Z2237,Z2237⟩,⟨(R u121 Z2945 121),Z7089,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4369 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1535,(R (R Z5613 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u79 Z2446 79),Z6454,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u46 Z3177 46),Z7235,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z5717 u103 103),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2665,(R Z6669 u64 64),Z2665,Z2665⟩,⟨Z3422,Z7425,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3680,Z7640,(R (R u4 Z158 4) u36 36)⟩,⟨Z1205,(R (R Z5342 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6975,Z2878,Z2878⟩⟩,⟨⟨(R Z518 u15 15),Z3837,Z7785,(R Z518 u15 15)⟩,⟨Z1375,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1375,Z1375⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6261 u77 77),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u121 Z2982 121),Z7128,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z859,(R (R Z4445 u32 32) u96 96),Z859,Z859⟩,⟨Z1592,(R (R Z5632 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2488,Z6502,Z2488,Z2488⟩,⟨Z3246,Z7272,Z3246,Z3246⟩⟩,⟨⟨Z1087,Z5155,Z1087,Z1087⟩,⟨(R u117 Z1903 117),(R Z5741 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 (R u100 Z2709 100) 124),Z6745,(R u124 (R u100 Z2709 100) 124),(R u124 (R u100 Z2709 100) 124)⟩,⟨Z3475,Z7455,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3726,Z7675,(R Z254 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5365 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2178,Z6074,Z2178,Z2178⟩,⟨Z2906,(R Z7015 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z618,Z3882,Z7820,Z618⟩,⟨(R Z1415 u32 32),Z5545,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2350 46),Z6318,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3040 121),Z7158,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z4659,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u65 Z1703 65),(R Z5656 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6558,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u124 Z3307 124),(R Z7318 u77 77),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z1116,(R (R Z5209 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1947,Z5782,Z1947,Z1947⟩,⟨(R u117 Z2742 117),Z6823,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3531,Z7486,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7555,(R u1 Z13 1)⟩,⟨Z1153,(R Z5263 u103 103),Z1153,Z1153⟩,⟨Z2003,Z5837,Z2003,Z2003⟩,⟨(R u117 Z2781 117),(R Z6877 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3782,(R Z7722 u64 64),(R u4 Z347 4)⟩,⟨Z1322,(R (R Z5441 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R Z7066 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4201 u32 32) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1498 u77 77),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2418,Z6402,Z2418,Z2418⟩,⟨(R u124 Z3102 124),Z7199,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z976 4),Z5105,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,Z5691,Z1782,Z1782⟩,⟨Z2634,Z6621,Z2634,Z2634⟩,⟨Z3382,(R Z7383 u77 77),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,Z7609,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,Z5293,Z1177,Z1177⟩,⟨(R (R Z2080 u72 72) u103 103),Z5970,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u53 Z2819 53),Z6940,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3806,(R Z7758 u64 64),(R Z461 u14 14)⟩,⟨Z1349,Z5476,Z1349,Z1349⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨(R u57 Z2954 57),Z7105,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4421 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u78 Z1546 78),(R (R Z5618 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u46 Z2456 46),Z6470,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R Z3207 u110 110),Z7246,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u117 Z1056 117),Z5133,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z5724 u103 103),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2673,Z6678,Z2673,Z2673⟩,⟨Z3428,Z7431,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3686,Z7649,(R u1 Z186 1)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5346 u32 32) u96 96),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2131,Z6030,Z2131,Z2131⟩,⟨(R Z2883 u64 64),(R Z6981 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z538 79),Z3861,(R Z7795 u64 64),(R u79 Z538 79)⟩,⟨Z1381,(R (R Z5514 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6274 u77 77),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u57 Z3012 57),Z7135,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,(R (R Z4455 u32 32) u96 96),Z885,Z885⟩,⟨(R u79 Z1596 79),(R (R Z5637 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2498,Z6526,Z2498,Z2498⟩,⟨Z3259,Z7280,Z3259,Z3259⟩⟩,⟨⟨Z1094,Z5173,Z1094,Z1094⟩,⟨(R u117 Z1917 117),(R Z5752 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),Z6761,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3489,Z7462,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3732,(R Z7681 u64 64),(R u78 Z274 78)⟩,⟨(R u121 Z1279 121),Z5397,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u110 110),Z6094,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2910,Z7025,Z2910,Z2910⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3886,(R Z7831 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u124 Z1424 124),Z5559,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2356 46),Z6338,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3085 124),Z7164,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z935,Z4719,Z935,Z935⟩,⟨(R Z1734 u36 36),(R Z5661 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6570,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3323,(R Z7332 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z1120,(R (R Z5237 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1966,Z5794,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6833,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3545,Z7501,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7566 u64 64),(R u1 Z18 1)⟩,⟨Z1158,Z5269,Z1158,Z1158⟩,⟨Z2038,Z5845,Z2038,Z2038⟩,⟨(R u117 Z2785 117),Z6895,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,Z3787,Z7735,Z387⟩,⟨Z1330,Z5447,Z1330,Z1330⟩,⟨Z2226,(R Z6166 u64 64),Z2226,Z2226⟩,⟨(R u121 Z2937 121),Z7074,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4263 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1507,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1507,Z1507⟩,⟨Z2430,Z6417,Z2430,Z2430⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7213,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5117 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1790 u36 36),Z5700,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2648,Z6634,Z2648,Z2648⟩,⟨Z3388,(R (R Z7397 u64 64) u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3642,Z7621,(R u4 Z143 4)⟩,⟨Z1181,Z5303,Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z5986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),Z6947,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3826,Z7766,(R u78 Z472 78)⟩,⟨Z1363,Z5486,Z1363,Z1363⟩,⟨(R Z2264 u36 36),Z6226,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7112,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4429 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,(R (R Z5623 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2463,(R Z6489 u64 64),Z2463,Z2463⟩,⟨(R Z3232 u64 64),Z7254,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5140 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z5728 u103 103),Z1871,Z1871⟩,⟨(R (R Z2692 u36 36) u60 60),Z6702,(R (R Z2692 u36 36) u60 60),(R (R Z2692 u36 36) u60 60)⟩,⟨Z3445,Z7439,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3692,(R Z7659 u64 64),(R u65 Z213 65)⟩,⟨Z1235,(R (R Z5351 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u46 Z2149 46),Z6046,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2895,Z6996,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z554 4),Z3874,(R Z7802 u64 64),(R u4 Z554 4)⟩,⟨Z1388,(R (R Z5519 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2321,Z6298,Z2321,Z2321⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7143,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z895,(R (R Z4467 u32 32) u96 96),Z895,Z895⟩,⟨(R Z1601 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2502 u110 110),Z6538,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3292,(R Z7286 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z1103,Z5183,Z1103,Z1103⟩,⟨Z1928,Z5761,Z1928,Z1928⟩,⟨(R u53 Z2734 53),(R Z6773 u77 77),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3498,Z7471,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z302 u15 15),Z3745,(R Z7696 u64 64),(R Z302 u15 15)⟩,⟨Z1290,Z5404,Z1290,Z1290⟩,⟨Z2189,(R Z6106 u77 77),Z2189,Z2189⟩,⟨(R u57 Z2917 57),(R Z7036 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4143,(R Z7836 u64 64),(R u78 Z692 78)⟩,⟨Z1453,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1453,Z1453⟩,⟨(R u46 Z2365 46),Z6354,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u124 Z3090 124),(R Z7171 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z942,Z5064,Z942,Z942⟩,⟨(R Z1738 u36 36),Z5665,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2582,Z6592,Z2582,Z2582⟩,⟨Z3351,(R Z7340 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z1124,(R (R Z5241 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨Z2753,(R Z6847 u64 64),Z2753,Z2753⟩,⟨Z3550,Z7509,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7577 u64 64),(R u65 Z31 65)⟩,⟨Z1163,Z5275,Z1163,Z1163⟩,⟨(R Z2052 u36 36),Z5868,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2789 117),Z6905,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3794,Z7743,(R u1 Z398 1)⟩,⟨Z1337,(R Z5454 u103 103),Z1337,Z1337⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨(R u121 Z2941 121),(R Z7081 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 (R Z754 u77 77) 79),(R (R Z4317 u32 32) u96 96),(R u79 (R Z754 u77 77) 79),(R u79 (R Z754 u77 77) 79)⟩,⟨Z1531,(R (R Z5609 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u79 Z2437 79),Z6430,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7225,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5121 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5708 u103 103),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2660,Z6654,Z2660,Z2660⟩,⟨Z3415,Z7409,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3649,(R Z7631 u64 64),(R u4 Z149 4)⟩,⟨Z1192,(R (R Z5327 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u121 Z2115 121),Z5997,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2845 117),Z6969,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,Z3830,Z7779,Z493⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨Z2269,(R Z6246 u77 77),Z2269,Z2269⟩,⟨(R u121 Z2978 121),Z7122,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4437 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5627 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2472,Z6493,Z2472,Z2472⟩,⟨Z3237,Z7263,Z3237,Z3237⟩⟩,⟨⟨Z1070,(R Z5144 u103 103),Z1070,Z1070⟩,⟨(R u53 Z1881 53),(R Z5733 u103 103),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u124 (R u100 Z2700 100) 124),Z6725,(R u124 (R u100 Z2700 100) 124),(R u124 (R u100 Z2700 100) 124)⟩,⟨Z3470,Z7447,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3719,Z7667,(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),Z5356,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6062,Z2164,Z2164⟩,⟨Z2900,(R Z7008 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z561 4),Z3878,Z7810,(R u4 Z561 4)⟩,⟨Z1392,(R Z5535 u103 103),Z1392,Z1392⟩,⟨(R (R Z2345 u77 77) u110 110),Z6310,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨(R u121 Z3036 121),(R Z7151 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z4567,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u65 Z1692 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6546,Z2507,Z2507⟩,⟨Z3298,(R Z7295 u77 77),Z3298,Z3298⟩⟩,⟨⟨Z1108,Z5202,Z1108,Z1108⟩,⟨Z1937,Z5769,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6803,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3505,(R Z7478 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u79 Z321 79),Z3756,Z7706,(R u79 Z321 79)⟩,⟨Z1305,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1305,Z1305⟩,⟨Z2196,Z6122,Z2196,Z2196⟩,⟨(R u57 Z2921 57),Z7047,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u77 77) 78) u110 110),Z4167,(R Z7848 u64 64),(R (R u78 (R Z701 u77 77) 78) u110 110)⟩,⟨Z1464,(R (R Z5591 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2403,Z6366,Z2403,Z2403⟩,⟨(R u124 Z3094 124),(R Z7180 u77 77),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z958,(R (R Z5075 u32 32) u96 96),Z958,Z958⟩,⟨Z1744,Z5673,Z1744,Z1744⟩,⟨Z2601,Z6601,Z2601,Z2601⟩,⟨Z3357,(R Z7351 u77 77),Z3357,Z3357⟩⟩,⟨⟨Z1128,(R (R Z5246 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1981,Z5817,Z1981,Z1981⟩,⟨(R u53 Z2757 53),(R Z6862 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3568,Z7520,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38641 ok38641)
