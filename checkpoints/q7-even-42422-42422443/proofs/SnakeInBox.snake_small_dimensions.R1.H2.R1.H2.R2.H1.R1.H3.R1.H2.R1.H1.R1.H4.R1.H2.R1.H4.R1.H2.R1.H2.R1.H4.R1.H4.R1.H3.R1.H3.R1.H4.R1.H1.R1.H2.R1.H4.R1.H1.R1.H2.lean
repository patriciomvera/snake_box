import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s31976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 112160789856286) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 1022408384810631188) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394310) (lf 7010609507207108591638) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476770955) (lf 3539315) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 16912449582) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806791) (lf 1022435873675477028) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958097) (lf 7674701321951836094524) (lf 1958097) (lf 1958097))) (node (node (lf 12147925139) (lf 139647037456430) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289616048152) (lf 8486430120989594075200) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 134704738771141) (lf 1044959921273897028) (lf 134704738771141) (lf 134704738771141)) (lf 2023639)) (node (node (lf 14832378005) (lf 981901275925528660) (lf 14832378005) (lf 14832378005)) (node (lf 35738356244511) (lf 138555109113976) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 7231844330904412749838) (lf 1810525) (lf 1810525)) (lf 3293449))) (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 7084360466799689891884) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1022405086409916438) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 8191102054232423186464) (lf 909411) (lf 909411))) (node (node (lf 13758505101) (lf 3408255) (lf 13758505101) (lf 13758505101)) (node (lf 12148170899) (lf 9298077846437966217268) (lf 12148170899) (lf 12148170899)) (node (lf 131405532684431) (lf 1022421581366280248) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 8560262131081817030716) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 927843786880041018) (lf 14429708439) (lf 14429708439)) (node (lf 136902151184553) (lf 9371873843126332932172) (lf 136902151184553) (lf 136902151184553)) (node (lf 103367511432038939215151126) (lf 1022438076188426328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531563521802424)) (node (node (lf 52231030431767) (lf 1035947770123173978) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866527) (lf 1022407284762116108) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353229) (lf 7305766415188206534670) (lf 16980353229) (lf 16980353229)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 113261241024556) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1022408385615937568) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859787) (lf 8191237162221244547104) (lf 1859787) (lf 1859787))) (node (node (lf 927828394321764486) (lf 1134993976576671774) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93091568025196665124454420) (lf 139650057355316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448465) (lf 1022425979681292348) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 8191345269503022563398) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 963875882433953856) (lf 14563877015) (lf 14563877015)) (node (lf 35738222026797) (lf 136353267253326) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076798002144061571222) (lf 6936651388628737638412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389501021)) (node (node (lf 12819095703) (lf 17046683653) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 1044959917515800588) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612367) (lf 5903633724897170210836) (lf 140202699612367) (lf 140202699612367)) (lf 3326241))) (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 1135009369000722478) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 1130524463487221792) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 8191327236412815376420) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027071633) (lf 1144008872412823596) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 113262180548666) (lf 12416508055) (lf 12416508055)) (node (lf 14698569875) (lf 1022431477373730878) (lf 14698569875) (lf 14698569875)) (lf 16443416757)) (node (node (lf 12550660243) (lf 981896877879017548) (lf 12550660243) (lf 12550660243)) (node (lf 139100906021045) (lf 136353804124246) (lf 139100906021045) (lf 139100906021045)) (node (lf 136354006220952) (lf 5903624714399380570126) (lf 136354006220952) (lf 136354006220952)) (lf 1148555359906676926)) (node (node (lf 1297071879269580816) (lf 1144050653720461432) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 97926090784102505085681668) (lf 1130511268139532302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 8191201126827155750932) (lf 1859747) (lf 1859747)) (lf 3522863)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 99517413531813) (lf 117658348077086) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 1130506870495608852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 7969840199041750106134) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1581229) (lf 1144052852273938478) (lf 1581229) (lf 1581229)) (node (lf 100949364644900102929465414) (lf 1022418281623388198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857723298000) (lf 8560145037491505184828) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14295441557) (lf 927840488345157684) (lf 14295441557) (lf 14295441557)) (node (lf 12416622745) (lf 8486457142587358347328) (lf 12416622745) (lf 12416622745)) (node (lf 134704470204565) (lf 1130522267014070342) (lf 134704470204565) (lf 134704470204565)) (lf 8121032761)) (node (node (lf 14832279693) (lf 14228185172) (lf 14832279693) (lf 14832279693)) (node (lf 69823350956063) (lf 1135033558256894052) (lf 69823350956063) (lf 69823350956063)) (node (lf 68725718556749) (lf 8191075022739054264334) (lf 68725718556749) (lf 68725718556749)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 98967589650476) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1022420479572934678) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 7010609512704666730528) (lf 811051) (lf 811051))) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550824099) (lf 9150512901047276126260) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297806) (lf 1022425979412856888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 8191246185913173721150) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 12483354682) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 119860458373196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748167) (lf 1022439175968505948) (lf 119311441748167) (lf 119311441748167)) (lf 2056315)) (node (node (lf 10551960982613777367054) (lf 1089636) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260897) (lf 1130504670935449612) (lf 35738356260897) (lf 35738356260897)) (node (lf 69825364451415) (lf 8191210130727875624974) (lf 69825364451415) (lf 69825364451415)) (lf 3277079))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 1130506871300915232) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 8191327234213792120864) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 810742499986800684) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025301) (lf 9298276004821570879540) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 972880880249536572) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 14563942553) (lf 105562042564672) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 117661971955796) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 8191075021639542636556) (lf 1777753) (lf 1777753)) (lf 1139548161054703836)) (node (node (lf 14966841503) (lf 126452763508836) (lf 14966841503) (lf 14966841503)) (node (lf 12953526433) (lf 1022405085873045518) (lf 12953526433) (lf 12953526433)) (node (lf 140202699579551) (lf 8117288049742616723476) (lf 140202699579551) (lf 140202699579551)) (lf 3211559))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 11611234445) (lf 1035933474257109038) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323533) (lf 1022408385884373028) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 7010609525898806263864) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 105562176487470) (lf 10134659219) (lf 10134659219)) (node (lf 16577454231) (lf 119859250413626) (lf 16577454231) (lf 16577454231)) (node (lf 51133264076821) (lf 1130522266477199422) (lf 51133264076821) (lf 51133264076821)) (lf 8523800679)) (node (node (lf 1319061) (lf 1035940073541779532) (lf 1319061) (lf 1319061)) (node (lf 12953559221) (lf 14630551642) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608357357961290) (lf 5903633721598635327502) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8523817025)) (node (node (lf 864779649745617040) (lf 1144052852877934716) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 112163408068740) (lf 972855591482097678) (lf 112163408068740) (lf 112163408068740)) (node (lf 107598678076773038304280644) (lf 8191246162823429537812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211577)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 810742502202318980) (lf 136350046027806) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028807) (lf 1022425976996937748) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 8191210135125922136086) (lf 16712016103) (lf 16712016103))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 105564660367504) (lf 9297996781644673400884) (lf 105564660367504) (lf 105564660367504)) (node (lf 122609573945547) (lf 1022424878693253158) (lf 122609573945547) (lf 122609573945547)) (node (lf 1007735) (lf 8191237177614407335996) (lf 1007735) (lf 1007735))) (node (node (lf 47830836387863) (lf 98965107015732) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 9002984002601856041108) (lf 1130525565549002822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905775456473)) (node (node (lf 18144022421519) (lf 14362402902) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216607263) (lf 9372081023002843512934) (lf 69823216607263) (lf 69823216607263)) (node (lf 139103053766869) (lf 7969822180245194080270) (lf 139103053766869) (lf 139103053766869)) (lf 3162383))) (node (node (node (lf 106501) (lf 3424597) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 837764095402262572) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022431474689376278) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 8117414157129253093408) (lf 1941731) (lf 1941731))) (node (node (lf 81605370651179753903570950) (lf 139646903238663) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661834789) (lf 117659824472116) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523156041) (lf 1022435875017654328) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 8191345265104976052286) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 1135009369739460666) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957909034) (lf 136353133035596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610110881943) (lf 5903597691702104670220) (lf 122610110881943) (lf 122610110881943)) (lf 1007675)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (node (lf 4362592289) (lf 1022425976460066828) (lf 4362592289) (lf 4362592289)) (node (lf 69825364451359) (lf 8117450176030667472910) (lf 69825364451359) (lf 69825364451359)) (lf 3408159))) (node (node (node (lf 1630343) (lf 3342685) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 139649520484396) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 1130511269347491872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 8117396144929766834212) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 954857687928700972) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 7896071256936496496698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1022438074309378108) (lf 14430150867) (lf 14430150867)) (lf 7852564565)) (node (node (lf 1302667) (lf 1116998269764829248) (lf 1302667) (lf 1302667)) (node (lf 68723570810925) (lf 14227898452) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691900403601495359512) (lf 7010609501709550452748) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9335178535360133824700)) (node (node (lf 122608365592719) (lf 139646903238756) (lf 122608365592719) (lf 122608365592719)) (node (lf 13624713411) (lf 1022408384407977998) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530088606) (lf 8191093040436098662420) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3309867))) (node (node (node (lf 1384593) (lf 3539307) (lf 1384593) (lf 1384593)) (node (lf 12684992653) (lf 13825065006) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 1130506871569350692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 8117414170323392626744) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 117656804573230) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 138550948364346) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 102762974726246480931749908) (lf 1130512371275055172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130791)) (node (node (lf 1220749) (lf 1144026464598868044) (lf 1220749) (lf 1220749)) (node (lf 16980123837) (lf 139652607492186) (lf 16980123837) (lf 16980123837)) (node (lf 12765696389844703002698) (lf 7010438366023221690382) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3416479)) (node (node (lf 11476967587) (lf 10603577374) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1130524462279262222) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 6936696430122569564182) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 10847144907794660253702) (lf 11543101484) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973352521) (lf 1022435872601735188) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 8191291199919214952470) (lf 909421) (lf 909421))) (node (node (lf 11610988683) (lf 3506557) (lf 11610988683) (lf 11610988683)) (node (lf 3959840787) (lf 864790091213045812) (lf 3959840787) (lf 3959840787)) (node (lf 131406606508239) (lf 1022435873809694758) (lf 131406606508239) (lf 131406606508239)) (node (lf 811091) (lf 8117504244514963456060) (lf 811091) (lf 811091))) (node (node (lf 10256777031044749778950) (lf 864793391962521658) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115288703129) (lf 1135012667535949888) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106488855) (lf 1022438075651555408) (lf 48934106488855) (lf 48934106488855)) (lf 136905641107641)) (node (node (lf 52229017165839) (lf 1144031962157006934) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 1022398488668962828) (lf 17114341567) (lf 17114341567)) (node (lf 16980353243) (lf 7674692289463813898254) (lf 16980353243) (lf 16980353243)) (lf 3195157))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 864785693166534700) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022439171270885398) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 8117423164328507850784) (lf 1958115) (lf 1958115))) (node (node (lf 113810124955787) (lf 927828393717252126) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638464533) (lf 12080414772) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010252492816) (lf 855787289937690684) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859795) (lf 8117504248913009967172) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 918839886160166976) (lf 5973155865) (lf 5973155865)) (node (lf 12819325099) (lf 116562057658446) (lf 12819325099) (lf 12819325099)) (node (lf 135804653068487) (lf 8190993956846249820172) (lf 135804653068487) (lf 135804653068487)) (lf 2056379)) (node (node (lf 105014166282383) (lf 16912449541) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543137) (lf 1022435872064864268) (lf 4362543137) (lf 4362543137)) (node (lf 69825364353055) (lf 8191291195521168441358) (lf 69825364353055) (lf 69825364353055)) (lf 3211553))) (node (node (node (lf 335897) (lf 3424613) (lf 335897) (lf 335897)) (node (lf 24741897609229) (lf 9372080991117006307372) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1130517866417356832) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 8191201135623248773156) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940559) (lf 11543830572) (lf 14026940559) (lf 14026940559)) (node (lf 12819308723) (lf 9298023806540972556346) (lf 12819308723) (lf 12819308723)) (node (lf 14698602707) (lf 1044959920737026108) (lf 14698602707) (lf 14698602707)) (lf 16712114389)) (node (node (lf 1794195) (lf 1144019867529101376) (lf 1794195) (lf 1794195)) (node (lf 12953559227) (lf 139652204838996) (lf 12953559227) (lf 12953559227)) (node (lf 136903762043033) (lf 8117423153333391573004) (lf 136903762043033) (lf 136903762043033)) (lf 140203773386943)) (node (node (lf 1297054836638023696) (lf 1144040758115811430) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14161633475) (lf 1130506870092955662) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 7010609506107596963860) (lf 827491) (lf 827491)) (lf 3522861))) (node (node (node (lf 1006739467) (lf 3391859) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743847) (lf 14362001454) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898083468) (lf 1022425978070679588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 8117423177522647384120) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 126452897726510) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 7822338327135587500096) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307530389) (lf 1022435875822960708) (lf 119311307530389) (lf 119311307530389)) (lf 17114783959)) (node (node (lf 1810573) (lf 1135020364721520718) (lf 1810573) (lf 1810573)) (node (lf 16980091053) (lf 17046683748) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 6125039686479826386958) (lf 122610245066955) (lf 122610245066955)) (lf 3178761)) (node (node (lf 8338730055520019054755) (lf 102265185058846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1022399588717477908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 6936714444521079078934) (lf 131407277777095) (lf 131407277777095)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 9371864810638310735902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 1022418280415428628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 7231970436092025864214) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 12953428137) (lf 17046683694) (lf 12953428137) (lf 12953428137)) (node (lf 44535523106831) (lf 1022438072698765348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941737) (lf 7969849227131725791292) (lf 1941737) (lf 1941737))) (node (node (lf 14295408787) (lf 837768495663366196) (lf 14295408787) (lf 14295408787)) (node (lf 11511308769138242289688) (lf 9150512907644345892928) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 119311307415701) (lf 1022431477910601798) (lf 119311307415701) (lf 119311307415701)) (lf 2039929)) (node (node (lf 12684894349) (lf 981901276059746388) (lf 12684894349) (lf 12684894349)) (node (lf 69823350956091) (lf 139654620758136) (lf 69823350956091) (lf 69823350956091)) (node (lf 51133398294605) (lf 7674566188674247294990) (lf 51133398294605) (lf 51133398294605)) (lf 3326217))) (node (node (node (lf 1335435) (lf 3178833) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 7527082324569524437036) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1130491477466808342) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 6936804522011184791584) (lf 909387) (lf 909387))) (node (node (lf 13758734477) (lf 3441023) (lf 13758734477) (lf 13758734477)) (node (lf 1532083) (lf 113261777895476) (lf 1532083) (lf 1532083)) (node (lf 8781650092566125297862) (lf 1130507972423172152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 8191345264005464424508) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 954865384510095418) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136902151184537) (lf 116561923440716) (lf 136902151184537) (lf 136902151184537)) (node (lf 103367511432038939215052822) (lf 1022439175700070488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9187586568371679461560)) (node (node (lf 52231030431759) (lf 1135026961791287386) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325151) (lf 1130493675819008012) (lf 17114325151) (lf 17114325151)) (node (lf 1135028616763703500) (lf 7674701296663068655630) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3162391))) (node (node (node (lf 122887) (lf 3440987) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 9371873825534146887724) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688581) (lf 1022418281220735008) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859755) (lf 8117459193125526880288) (lf 1859755) (lf 1859755))) (node (node (lf 927828394254614662) (lf 1144001175697211422) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973740181) (lf 1135006070466183220) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432081) (lf 1130512370738184252) (lf 14027432081) (lf 14027432081)) (node (lf 8389599349) (lf 8191327260602071187536) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 981890280943468608) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 138552290541646) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076770979996205891734) (lf 7231799293808627335180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389500989)) (node (node (lf 14966579351) (lf 17046741118) (lf 14966579351) (lf 14966579351)) (node (lf 12953575585) (lf 1022398488803180558) (lf 12953575585) (lf 12953575585)) (node (lf 140202699612319) (lf 6789077440436839301140) (lf 140202699612319) (lf 140202699612319)) (lf 3178789))) (node (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 927847081589604398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 1022439171941974048) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 7231970444888118886438) (lf 16980484269) (lf 16980484269))) (node (node (lf 1712273) (lf 98965106622510) (lf 1712273) (lf 1712273)) (node (lf 12819259559) (lf 9371873833230728282170) (lf 12819259559) (lf 12819259559)) (node (lf 8043744303020015894674) (lf 1130517868430622782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023543)) (node (node (lf 12550660235) (lf 13691297868) (lf 12550660235) (lf 12550660235)) (node (lf 12685107373) (lf 138552827412566) (lf 12685107373) (lf 12685107373)) (node (lf 136354006204568) (lf 7010429358823966933006) (lf 136354006204568) (lf 136354006204568)) (lf 9408965512754617893054)) (node (node (lf 12953329823) (lf 1144050653854679160) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 1022425976594284558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971973) (lf 8560136008302017871892) (lf 59930430971973) (lf 59930430971973)) (lf 3375413)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 774711505958748292) (lf 119857371365406) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4899528773) (lf 1022421578950361108) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 8117414151631694954518) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 1417361) (lf 7084387492795500675124) (lf 1417361) (lf 1417361)) (node (lf 100949364644900102929465358) (lf 1022420480646676518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958563) (lf 7305793462074738245692) (lf 958563) (lf 958563))) (node (node (lf 14295670933) (lf 12080685108) (lf 14295670933) (lf 14295670933)) (node (lf 16711622837) (lf 117660629778496) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 1022438074980466758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8120901689)) (node (node (lf 14832607373) (lf 1035944471454072916) (lf 14832607373) (lf 14832607373)) (node (lf 34638576082975) (lf 1144050653250650212) (lf 34638576082975) (lf 34638576082975)) (node (lf 1567303803656110156) (lf 8117306060842591354894) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3260685))) (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 9371756731943835041836) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1130506870629826582) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 7231970441589584003104) (lf 614443) (lf 614443))) (node (node (lf 43432789794827) (lf 3309953) (lf 43432789794827) (lf 43432789794827)) (node (lf 12550824083) (lf 116560312827956) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 1130512370469748792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056439) (lf 8117504245614475083838) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 102263507681338) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751533025091634) (lf 9371927886321861476428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311441748119) (lf 1130525567025397852) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 10805829783) (lf 1106020) (lf 10805829783) (lf 10805829783)) (node (lf 4362592317) (lf 1022420478901846028) (lf 4362592317) (lf 4362592317)) (node (lf 52232909938719) (lf 7305793436785970806798) (lf 52232909938719) (lf 52232909938719)) (lf 3293463))) (node (node (node (lf 1171591) (lf 3195229) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 11543543852) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1022421579755667488) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 8560262115688654241824) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 837764097616855084) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 9372062981116543303732) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 1022435875286089788) (lf 6107603027) (lf 6107603027)) (lf 8389566565)) (node (node (lf 14564139161) (lf 105562176782400) (lf 14564139161) (lf 14564139161)) (node (lf 35738221977645) (lf 9371909876321398472788) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526426882133) (lf 8117306059743079727116) (lf 66526426882133) (lf 66526426882133)) (lf 1139548161054703804)) (node (node (lf 105014031999119) (lf 126452897726564) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305118368) (lf 1130491476929937422) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140202699514015) (lf 8191075026037589147668) (lf 140202699514015) (lf 140202699514015)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3441003) (lf 1253509) (lf 1253509)) (node (lf 12684992677) (lf 1116998268757737518) (lf 12684992677) (lf 12684992677)) (node (lf 121509793800333) (lf 1022418281489170468) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 7231970454783723536440) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220755) (lf 112159112134702) (lf 1220755) (lf 1220755)) (node (lf 855785096216887446) (lf 12483067962) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48933972254741) (lf 1130524465500487742) (lf 48933972254741) (lf 48933972254741)) (lf 8523800663)) (node (node (lf 1319053) (lf 1135019265209892940) (lf 1319053) (lf 1319053)) (node (lf 139101174472885) (lf 126458467762266) (lf 139101174472885) (lf 139101174472885)) (node (lf 12765696389844770185298) (lf 6124994650483552600078) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 8389599297)) (node (node (lf 1335331) (lf 6641602572536254922782) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 1022435872199081998) (lf 116561454579844) (lf 116561454579844)) (node (lf 107598678076773038304280612) (lf 8191291198819703324692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227961)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 138549069316126) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1130512368053829652) (lf 5436416069) (lf 5436416069)) (node (lf 15638257833) (lf 7674728322658879438870) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 9371783757939645825076) (lf 1466419) (lf 1466419)) (node (lf 122609573945543) (lf 1022425978204897318) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 8560172059089269456956) (lf 974947) (lf 974947))) (node (node (lf 10256524826167014998022) (lf 1135006071204577332) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711622825) (lf 136352327729216) (lf 16711622825) (lf 16711622825)) (node (lf 9003002017000365523092) (lf 1044959921408114758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775456441)) (node (node (lf 34636831121431) (lf 117656804687958) (lf 34636831121431) (lf 34636831121431)) (node (lf 12953575611) (lf 9372081032898448162936) (lf 12953575611) (lf 12953575611)) (node (lf 14832853205) (lf 8117396132835138928654) (lf 14832853205) (lf 14832853205)) (lf 3211535))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 9297996777246626889772) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1130517865746268182) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 8191201133424225517600) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723237347941498886) (lf 86870478667806) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 29140480991253) (lf 9150548929844295155764) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513254010252525640) (lf 1022438074040942648) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2056419) (lf 7674737355146901635140) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1144016568860000314) (lf 5972893717) (lf 5972893717)) (node (lf 12819341499) (lf 138552156323916) (lf 12819341499) (lf 12819341499)) (node (lf 135804250415303) (lf 6051171644292049518604) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 88521357582479) (lf 16644087928) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222010401) (lf 1130512367516958732) (lf 35738222010401) (lf 35738222010401)) (node (lf 69825364418639) (lf 8191237152325639897102) (lf 69825364418639) (lf 69825364418639)) (lf 3490079))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1144008871808630828) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1022425977802244128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 7010609514903689986084) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 963864887317676076) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 8043645209526441345082) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 999902478013808700) (lf 14698586323) (lf 14698586323)) (lf 7852564533)) (node (node (lf 1532063) (lf 1135012668140126272) (lf 1532063) (lf 1532063)) (node (lf 11658630518499585720364) (lf 126458065109076) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 12691900403601361141784) (lf 7969840193544191967244) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 2089087)) (node (node (lf 8191210140627843072142) (lf 139647037456484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161584323) (lf 1022418280012775438) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530023070) (lf 6936804515414115024916) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375405))) (node (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 15906349229) (lf 1035941170838618158) (lf 15906349229) (lf 15906349229)) (node (lf 8707800064226900869260) (lf 1022421580024102948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 8191201146618365050936) (lf 1958119) (lf 1958119))) (node (node (lf 1466515) (lf 119855827861550) (lf 1466515) (lf 1466515)) (node (lf 1107989974287171734) (lf 139650460008506) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 102762974726248130400518164) (lf 1022431477776384068) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130775)) (node (node (lf 1548437) (lf 963883579015348302) (lf 1548437) (lf 1548437)) (node (lf 12685058221) (lf 9372081016405773746266) (lf 12685058221) (lf 12685058221)) (node (lf 14967087323) (lf 8117243010447808053262) (lf 14967087323) (lf 14967087323)) (lf 3514795)) (node (node (lf 12013838499) (lf 1134993975837835294) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1022439170734014478) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 7010483406417541988374) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1135001672419229740) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 1022438071625023508) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 8191345243114743496726) (lf 893027) (lf 893027))) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 1482931) (lf 9298023803242437673012) (lf 1482931) (lf 1482931)) (node (lf 122609573945487) (lf 1044959919260631078) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 8191291220809935880252) (lf 811059) (lf 811059))) (node (node (lf 10671562903) (lf 864793392096739386) (lf 10671562903) (lf 10671562903)) (node (lf 136902151184565) (lf 1144019866924908608) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426915254295) (lf 1130524466708447312) (lf 65426915254295) (lf 65426915254295)) (lf 136904835801273)) (node (node (lf 52231030448159) (lf 14630821978) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200686117023) (lf 1022399588180606988) (lf 140200686117023) (lf 140200686117023)) (node (lf 139103053717709) (lf 7969840194643703595022) (lf 139103053717709) (lf 139103053717709)) (lf 3227925))) (node (node (node (lf 1220741) (lf 3227993) (lf 1220741) (lf 1220741)) (node (lf 1515689) (lf 9298023798844391161900) (lf 1515689) (lf 1515689)) (node (lf 14698504331) (lf 1044959918186889238) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 8191210140623480274976) (lf 2056431) (lf 2056431))) (node (node (lf 711647915559436422) (lf 981871589245796382) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538661720085) (lf 126455917625396) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513254010118275088) (lf 1022421581634715708) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1859763) (lf 8191291225207982391364) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 927847085414924352) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 117661569302606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976533143) (lf 8117234002149041668108) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 122606352326799) (lf 16912523388) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575613) (lf 1130522263121756172) (lf 12953575613) (lf 12953575613)) (node (lf 122610245099727) (lf 8117540248023215046670) (lf 122610245099727) (lf 122610245099727)) (lf 3244321))) (node (node (node (lf 598041) (lf 3457381) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 837768490630152238) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 1022435873407041568) (lf 121509793849541) (lf 121509793849541)) (node (lf 2072813) (lf 8117423166527531106340) (lf 2072813) (lf 2072813))) (node (node (lf 1187981) (lf 94567060504620) (lf 1187981) (lf 1187981)) (node (lf 12819308711) (lf 9371810782835944980538) (lf 12819308711) (lf 12819308711)) (node (lf 14430134467) (lf 1022424880303865918) (lf 14430134467) (lf 14430134467)) (lf 16712114357)) (node (node (lf 1532043) (lf 927853682484691020) (lf 1532043) (lf 1532043)) (node (lf 139101174472891) (lf 1135023662652227668) (lf 139101174472891) (lf 139101174472891)) (node (lf 136903762026649) (lf 8191237151226128269324) (lf 136903762026649) (lf 136903762026649)) (lf 1148555360443678942)) (node (node (lf 1297071879269629976) (lf 1144040758250029158) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8338874188302428700867) (lf 855762001170251790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 7231970434992514236436) (lf 843875) (lf 843875)) (lf 3408175))) (node (node (node (lf 2885787659) (lf 3424627) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 14630469678) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1130512369127571492) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 8191210153817619808312) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 138547391594542) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119913) (lf 112163071557696) (lf 66524279119913) (lf 66524279119913)) (node (lf 117112149942421) (lf 1130522266879852612) (lf 117112149942421) (lf 117112149942421)) (lf 2089207)) (node (node (lf 1810621) (lf 1135020364855738446) (lf 1810621) (lf 1810621)) (node (lf 9298023808194401697964) (lf 136354877866086) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 14967070931) (lf 6789122473134578204686) (lf 14967070931) (lf 14967070931)) (lf 3211529)) (node (node (lf 1351717) (lf 9297996769550045495326) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1022405086275698708) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288199) (lf 8191093041535610290198) (lf 135805324288199) (lf 135805324288199)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 113260301500446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 1130504671472320532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 7305757412386998288406) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171595) (lf 3408249) (lf 1171595) (lf 1171595)) (node (lf 1417385) (lf 138546787418158) (lf 1417385) (lf 1417385)) (node (lf 52232238784527) (lf 1130525563267301412) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941713) (lf 8117423179721670639676) (lf 1941713) (lf 1941713))) (node (node (lf 117110136283283) (lf 864790093561856052) (lf 117110136283283) (lf 117110136283283)) (node (lf 94300641436780481642561560) (lf 9371873836529263165504) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 134704738771093) (lf 1130517868967493702) (lf 134704738771093) (lf 134704738771093)) (lf 8121147497)) (node (node (lf 14832377997) (lf 14228168788) (lf 14832377997) (lf 14832377997)) (node (lf 35738356146207) (lf 139654889193596) (lf 35738356146207) (lf 35738356146207)) (node (lf 68725718605909) (lf 7969714093854136991758) (lf 68725718605909) (lf 68725718605909)) (lf 3178765))) (node (node (node (lf 1597579) (lf 3211601) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 7822230229749414133804) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022407285433204758) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 8117396142730743578656) (lf 909355) (lf 909355))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466531) (lf 927840485996347444) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 1022424879901212728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 8117450202418946539582) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 981886982408585274) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 9371900864724097204300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 103367511432038389123694614) (lf 1044959922616074328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1121531562716496056)) (node (node (lf 10551960982613844549654) (lf 1135026961925505114) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1144019871287689374) (lf 1022408384273760268) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826911) (lf 7969849201842958352398) (lf 1826911) (lf 1826911)) (lf 3211543))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 116559775957036) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1130504672277626912) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 8191246169420499304480) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 1144001175831429150) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1144013269855141940) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912791199888) (lf 1022431477239513148) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131109) (lf 8191345275000580702288) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 12885991488) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 139651802185806) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061472918) (lf 6051252709085342334988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389369917)) (node (node (lf 12819095695) (lf 17046683655) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 1130484879860072462) (lf 12953559225) (lf 12953559225)) (node (lf 140202699579599) (lf 6936651393026784149524) (lf 140202699579599) (lf 140202699579599)) (lf 3195173))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 11611234469) (lf 963875879145439278) (lf 11611234469) (lf 11611234469)) (node (lf 130306960662733) (lf 1130525562998865952) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906480301) (lf 8191201136722760400934) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 102263507337262) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 116560715481146) (lf 12819259543) (lf 12819259543)) (node (lf 1744981) (lf 972881979761164350) (lf 1744981) (lf 1744981)) (lf 8523817079)) (node (node (lf 14698373279) (lf 13691314252) (lf 14698373279) (lf 14698373279)) (node (lf 139100906021037) (lf 139652339056726) (lf 139100906021037) (lf 139100906021037)) (node (lf 1794139) (lf 8117234003248553295886) (lf 1794139) (lf 1794139)) (lf 8523849849)) (node (node (lf 12953329817) (lf 1144052852743716988) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115943860034904068) (lf 1022431474152505358) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930430971941) (lf 8117423157731438084116) (lf 59930430971941) (lf 59930430971941)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 810740302977712260) (lf 10604019742) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 1022424877485293588) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757367775272) (lf 8191201127926667378710) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 1581225) (lf 102266661453876) (lf 1581225) (lf 1581225)) (node (lf 100949364644900102929432590) (lf 1130506871703568422) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 958547) (lf 7969876248729490063420) (lf 958547) (lf 958547))) (node (node (lf 7822230218758660702340) (lf 12080701492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 119859653066816) (lf 12953526441) (lf 12953526441)) (node (lf 8117540287063797563540) (lf 1130524466037358662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 66527500640313)) (node (node (lf 990895282853150860) (lf 1144030862511161428) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823216705583) (lf 1144052852273938532) (lf 69823216705583) (lf 69823216705583)) (node (lf 1567320846287667276) (lf 8191093037137563779086) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 7084387488397454164012) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1022424877619511318) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 7674692299359418548256) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43433863667727) (lf 105562042269703) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 954862083760619572) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1022431476971077688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023651) (lf 8191291221909447508030) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 102263641899066) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751533025091626) (lf 13691027532) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122610110881991) (lf 1044959922884509788) (lf 122610110881991) (lf 122610110881991)) (lf 1040507)) (node (node (lf 10805829775) (lf 15436128358) (lf 10805829775) (lf 10805829775)) (node (lf 35738356228129) (lf 1022424876948422668) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451407) (lf 7674728318260832927758) (lf 69825364451407) (lf 69825364451407)) (lf 3326231))) (node (node (node (lf 1237127) (lf 3244381) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 136350985551916) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 1130507970812559392) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 8191345248612301635616) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 918828890909671468) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 9372080995515052818484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 1130522266342981692) (lf 6107619411) (lf 6107619411)) (lf 8389566549)) (node (node (lf 7969822190145161576596) (lf 1035933476472012864) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723839311925) (lf 119860995244116) (lf 68723839311925) (lf 68723839311925)) (node (lf 12691760790363645214744) (lf 6936804511016068513804) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1139548161054572732)) (node (node (lf 122606218043535) (lf 138547391594596) (lf 122606218043535) (lf 122606218043535)) (node (lf 4765294659) (lf 1022407284896333838) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088654) (lf 7010501419716539875348) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3457387) (lf 1384581) (lf 1384581)) (node (lf 11611185293) (lf 1135012667535654958) (lf 11611185293) (lf 11611185293)) (node (lf 130305886822541) (lf 1130504672546062372) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 7674692312553558081592) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237139) (lf 112159246352430) (lf 1237139) (lf 1237139)) (node (lf 1107989974287270054) (lf 126456320278586) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 51132995510293) (lf 1130525565012131902) (lf 51132995510293) (lf 51132995510293)) (lf 7986798679)) (node (node (lf 1548449) (lf 1135019265344110668) (lf 1548449) (lf 1548449)) (node (lf 12953559213) (lf 136354072559706) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844770185290) (lf 6789077437138304417806) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 211114689232960)) (node (node (lf 2617548835) (lf 6862963501421172195358) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 1130522263255973902) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076771388835266596) (lf 8191345242015231868948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 139648580960286) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286981) (lf 1022431474555158548) (lf 5973286981) (lf 5973286981)) (node (lf 16712016041) (lf 8117459187627968741398) (lf 16712016041) (lf 16712016041))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 7822284277342989189172) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967751) (lf 1022431475763118118) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 8191246184813662093372) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 1144013270325116980) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622809) (lf 138551351017536) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834291348) (lf 1022435876628267088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905641238745)) (node (node (lf 52229017165847) (lf 1035945571099918422) (lf 52229017165847) (lf 52229017165847)) (node (lf 140200686117051) (lf 1022395190134030348) (lf 140200686117051) (lf 140200686117051)) (node (lf 139103053766861) (lf 8191183109130111352846) (lf 139103053766861) (lf 139103053766861)) (lf 3244303))) (node (node (node (lf 303109) (lf 3473751) (lf 303109) (lf 303109)) (node (lf 1384613) (lf 9371783753541599313964) (lf 1384613) (lf 1384613)) (node (lf 14698537163) (lf 1022435872735952918) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 8560136014899087638560) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723245044590043142) (lf 864777998933950494) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538930286629) (lf 119858847760436) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 1130525564609478712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 8117459212916736180292) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 1144016568994218042) (lf 3825475609) (lf 3825475609)) (node (lf 12685107371) (lf 139651667968076) (lf 12685107371) (lf 12685107371)) (node (lf 119311441649815) (lf 7231763265011608305676) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 105014166282391) (lf 16643981319) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362575929) (lf 1022431474018287628) (lf 4362575929) (lf 4362575929)) (node (lf 52232641437727) (lf 8117459183229922230286) (lf 52232641437727) (lf 52232641437727)) (lf 3522847))) (node (node (node (lf 335889) (lf 3514795) (lf 335889) (lf 335889)) (node (lf 837764100167843978) (lf 9371981911925203976236) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1130512368859136032) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 7969840206738331500580) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715087) (lf 11543814188) (lf 10805715087) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 105565599039546) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 1022439173821022268) (lf 14295916739) (lf 14295916739)) (lf 7852433461)) (node (node (lf 1794207) (lf 1135012668274344000) (lf 1794207) (lf 1794207)) (node (lf 106115557187765) (lf 136353669906516) (lf 106115557187765) (lf 106115557187765)) (node (lf 136903762043093) (lf 8191201122429109239820) (lf 136903762043093) (lf 136903762043093)) (lf 8523604031)) (node (node (lf 1318945) (lf 1135033558861054054) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1130504671069667342) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915261587614) (lf 7010591491709087449108) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3440941))) (node (node (node (lf 756688309946728580) (lf 3482023) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 15906218125) (lf 1144027563506122798) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132620) (lf 1022424878559035428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089199) (lf 8560136028093227171896) (lf 2089199) (lf 2089199))) (node (node (lf 1728659) (lf 1089582) (lf 1728659) (lf 1728659)) (node (lf 1107989973884518550) (lf 9372062984415078187066) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 121510599237843) (lf 1130517868833275972) (lf 121510599237843) (lf 121510599237843)) (lf 2040055)) (node (node (lf 1810581) (lf 981897977524863054) (lf 1810581) (lf 1810581)) (node (lf 139100905971885) (lf 16643981412) (lf 139100905971885) (lf 139100905971885)) (node (lf 121510733439179) (lf 8191029986742780477454) (lf 121510733439179) (lf 121510733439179)) (lf 3547567)) (node (node (lf 11476983971) (lf 6862999530218191224862) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1130525561790906382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 8117288050842128351254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 1144008871808188460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 1022439171136667668) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 8117306070738196004896) (lf 893003) (lf 893003))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550840499) (lf 9371810779537410097204) (lf 12550840499) (lf 12550840499)) (node (lf 122609439695047) (lf 1022420481854636088) (lf 122609439695047) (lf 122609439695047)) (node (lf 679987) (lf 8117540273311982485564) (lf 679987) (lf 679987))) (node (node (lf 118208171548823) (lf 918836587491065914) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614280873) (lf 9371981922920320254016) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232641372183) (lf 1130525566220091472) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933528)) (node (node (lf 34636696838159) (lf 14630838362) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 1022405085738827788) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 8117414147233648443406) (lf 14832804045) (lf 14832804045)) (lf 3277077))) (node (node (node (lf 1351813) (lf 3277145) (lf 1351813) (lf 1351813)) (node (lf 1908905) (lf 9371810775139363586092) (lf 1908905) (lf 1908905)) (node (lf 8043708269824413548682) (lf 1022407286104293408) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 7305793446681575456800) (lf 1958091) (lf 1958091))) (node (node (lf 7600770206283894702214) (lf 10604306462) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337380) (lf 136351522422836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 1130507972691607612) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 8191345268403510935620) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 954868683044978752) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 119860592590926) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389566557)) (node (node (lf 122608365609119) (lf 16912449543) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691421857) (lf 1022438071088152588) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202699612375) (lf 8191327224318187470862) (lf 140202699612375) (lf 140202699612375)) (lf 3277089))) (node (node (node (lf 598057) (lf 3539301) (lf 598057) (lf 598057)) (node (lf 11068532865973856059428) (lf 12080021550) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 112713566560397) (lf 1130522264463933472) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 8191246171619522560036) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 1135001673023848492) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 112162668904506) (lf 12819308695) (lf 12819308695)) (node (lf 14430134419) (lf 1130511271360757822) (lf 14430134419) (lf 14430134419)) (lf 16980549845)) (node (node (lf 1794187) (lf 954875280114745420) (lf 1794187) (lf 1794187)) (node (lf 103916399665325) (lf 119861129461846) (lf 103916399665325) (lf 103916399665325)) (node (lf 136354006221012) (lf 8191291194421656813580) (lf 136354006221012) (lf 136354006221012)) (lf 1148555360443678910)) (node (node (lf 1297071879269629968) (lf 1135043454465704056) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1613893) (lf 1130507969604599822) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 7969840197942238478356) (lf 1892579) (lf 1892579)) (lf 3440943))) (node (node (node (lf 9597722763) (lf 3473779) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 819246) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523139655) (lf 1022431475628900388) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718415) (lf 8191345261806441168952) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981044251920580612) (lf 138547525812270) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279119897) (lf 9371864829330008408128) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510599237829) (lf 1022438074846249028) (lf 121510599237829) (lf 121510599237829)) (lf 16577781975)) (node (node (lf 10805747853) (lf 1144027563976278094) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (node (lf 14967070923) (lf 6936696425724523053070) (lf 14967070923) (lf 14967070923)) (lf 3227913)) (node (node (lf 55528357437477) (lf 7822284265248361283614) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486173379) (lf 1130491477332590612) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608413863) (lf 6936804516513626652694) (lf 128108608413863) (lf 128108608413863)) (lf 3277117))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 116558836432926) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442438) (lf 1022420479438716948) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 7674692293861860409366) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 12953428113) (lf 1135043453861691438) (lf 12953428113) (lf 12953428113)) (node (lf 52232104501263) (lf 1044959919126413348) (lf 52232104501263) (lf 52232104501263)) (node (lf 1908945) (lf 8191210156016643063868) (lf 1908945) (lf 1908945))) (node (node (lf 12147957909) (lf 918833288956182580) (lf 12147957909) (lf 12147957909)) (node (lf 12953526453) (lf 116561118134336) (lf 12953526453) (lf 12953526453)) (node (lf 121510330671253) (lf 1022435875957178438) (lf 121510330671253) (lf 121510330671253)) (lf 8121032793)) (node (node (lf 12684796045) (lf 14227767303) (lf 12684796045) (lf 12684796045)) (node (lf 69823350956079) (lf 1117019159478976612) (lf 69823350956079) (lf 69823350956079)) (node (lf 68725718605901) (lf 8117288046444081840142) (lf 68725718605901) (lf 68725718605901)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 8043591158634331406380) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1130493676490096662) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 8191183119025716002848) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 8486430114392524308532) (lf 1466515) (lf 1466515)) (node (lf 8781587041621250719886) (lf 1130511270958104632) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 8191237178713918963774) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 12483338298) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 117661435084876) (lf 1531963) (lf 1531963)) (node (lf 122610110882003) (lf 999920070199853148) (lf 122610110882003) (lf 122610110882003)) (lf 1121530463204868280)) (node (node (lf 10551960982613844549646) (lf 1144034161180262490) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1581121) (lf 1022418279878557708) (lf 1581121) (lf 1581121)) (node (lf 52232909938767) (lf 8117423154432903200782) (lf 52232909938767) (lf 52232909938767)) (lf 3227927))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 117659287601196) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 1022420480244023328) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056363) (lf 8191291205416773091360) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 810742499852582956) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 9371981916323250487348) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1130517868296405052) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 8191345279398627213400) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416458905) (lf 12886007872) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 1035941170838798414) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798001593970114710) (lf 7674566187574735667212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852565098911132447113276)) (node (node (lf 14966579343) (lf 17046757502) (lf 14966579343) (lf 14966579343)) (node (lf 12953559201) (lf 1022399588314824718) (lf 12953559201) (lf 12953559201)) (node (lf 122609976598687) (lf 6789122476433113088020) (lf 122609976598687) (lf 122609976598687)) (lf 3260709))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 12684992683) (lf 12885426222) (lf 12684992683) (lf 12684992683)) (node (lf 121510062301325) (lf 1044959918857977888) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 8117450189224807006246) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 105562042269742) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 117660227125306) (lf 12819161239) (lf 12819161239)) (node (lf 51133264076869) (lf 1022435875420307518) (lf 51133264076869) (lf 51133264076869)) (lf 8121147479)) (node (node (lf 981886983952547978) (lf 1035940073407561804) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 16980091067) (lf 1035945568885309526) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 8191020979543525720078) (lf 52232909905995) (lf 52232909905995)) (lf 8523849793)) (node (node (lf 12953329809) (lf 1144052852273938439) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289283) (lf 1130517865209397262) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 8191210134026410508308) (lf 57731139018789) (lf 57731139018789)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 126454441230366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973286983) (lf 1130511268542185492) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757233557544) (lf 8560136009401529499670) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 1581201) (lf 837768493448773684) (lf 1581201) (lf 1581201)) (node (lf 114912858300615) (lf 1022421580158320678) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 8117450201319434911804) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 98964972798004) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 12885721152) (lf 12953526425) (lf 12953526425)) (node (lf 9003002018649834406036) (lf 1022439174492110918) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 113643491687329514818043960)) (node (node (lf 1302559) (lf 1144030862645379156) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 9372063008604333998182) (lf 69823216705567) (lf 69823216705567)) (node (lf 121510733455565) (lf 6936804512115580141582) (lf 121510733455565) (lf 121510733455565)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 1384615) (lf 102266124582956) (lf 1384615) (lf 1384615)) (node (lf 14698520779) (lf 1022425977131155478) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 7969840204539308245024) (lf 1958125) (lf 1958125))) (node (node (lf 81604190059559036492267526) (lf 1105925) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638579221) (lf 9298113875234985246772) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1130517868027969592) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8191327250706466537534) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 1135009369605242938) (lf 2214797333) (lf 2214797333)) (node (lf 11585104750433446281258) (lf 126457528238156) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 135804653084887) (lf 1044959923018727518) (lf 135804653084887) (lf 135804653084887)) (lf 1007707)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (node (lf 4362592313) (lf 1130511268005314572) (lf 4362592313) (lf 4362592313)) (node (lf 52232909873183) (lf 7969876223440722624526) (lf 52232909873183) (lf 52232909873183)) (lf 3359007))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 1022424878290599968) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 7010591500505180471332) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 918828891043889196) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 7822284280641524072506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 990895278759051324) (lf 6107586579) (lf 6107586579)) (lf 8389566517)) (node (node (lf 1302675) (lf 1116998269630611520) (lf 1302675) (lf 1302675)) (node (lf 68723839311917) (lf 981901273710936148) (lf 68723839311917) (lf 68723839311917)) (node (lf 103972048106303450790821912) (lf 8117396131735627300876) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1139548160517701820)) (node (node (lf 122608365592727) (lf 138547525812324) (lf 122608365592727) (lf 122608365592727)) (node (lf 13356277955) (lf 1130493675953225742) (lf 13356277955) (lf 13356277955)) (node (lf 1004422578034032798) (lf 8117306064141126238228) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260715))) (node (node (node (lf 1253521) (lf 3506539) (lf 1253521) (lf 1253521)) (node (lf 15906218149) (lf 13690830894) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132676) (lf 1022420480512458788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 7969840217733447778360) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 113258757996590) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 136351925076026) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 102762974726248130400632900) (lf 1022425980218163268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375)) (node (node (lf 1810593) (lf 1144026464464650316) (lf 1810593) (lf 1810593)) (node (lf 139101174472877) (lf 138553095848026) (lf 139101174472877) (lf 139101174472877)) (node (lf 12765696388745191374922) (lf 6936651389728249266190) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3293443)) (node (node (lf 11208532131) (lf 94568603549726) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 1022438071222370318) (lf 116561924366468) (lf 116561924366468)) (node (lf 1892455) (lf 6789122477532624715798) (lf 1892455) (lf 1892455)) (lf 3309881)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 837764092583591980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 1130517865612050452) (lf 7047028805) (lf 7047028805)) (node (lf 136355080093864) (lf 8191246163922941165590) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 9887797121270329483268) (lf 3473789) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959840803) (lf 105565196386356) (lf 3959840803) (lf 3959840803)) (node (lf 114912858267791) (lf 1130517866820010022) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 7969930291925018607676) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 1144013270459334708) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115288703145) (lf 139650862661696) (lf 106115288703145) (lf 106115288703145)) (node (lf 1761367) (lf 1130522267685158992) (lf 1761367) (lf 1761367)) (lf 136905641238713)) (node (node (lf 34636831121423) (lf 1135024762902249558) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575583) (lf 1130481581190922252) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 7010609502809062080526) (lf 14832853197) (lf 14832853197)) (lf 3178773))) (node (node (node (lf 565253) (lf 3178841) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 105564659515436) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1022438071759241238) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 7231979448788838760480) (lf 1941675) (lf 1941675))) (node (node (lf 113810124972175) (lf 918821194462494750) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538930286613) (lf 9298140896832749518900) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513254010252525584) (lf 1044959920468590648) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056371) (lf 8191246189211708604484) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 918839886025949248) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276715) (lf 9372081008709192351820) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631495) (lf 7674485122781442850828) (lf 122609976631495) (lf 122609976631495)) (lf 2056411)) (node (node (lf 122606352326807) (lf 16644104312) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362575905) (lf 1130517865075179532) (lf 4362575905) (lf 4362575905)) (node (lf 69825364418591) (lf 8191246159524894654478) (lf 69825364418591) (lf 69825364418591)) (lf 3178785))) (node (node (node (lf 598033) (lf 3375461) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 9372062976718496792620) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 1022431475360464928) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 8117414159328276348964) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187983) (lf 11543085063) (lf 1187983) (lf 1187983)) (node (lf 9002857885867424645268) (lf 864793389747929146) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1130525564877914172) (lf 14295916691) (lf 14295916691)) (lf 16980582645)) (node (node (lf 1532051) (lf 1144019867394883648) (lf 1532051) (lf 1532051)) (node (lf 106115557187757) (lf 138552693194836) (lf 106115557187757) (lf 106115557187757)) (node (lf 119311441764505) (lf 7231979437793722482700) (lf 119311441764505) (lf 119311441764505)) (lf 115457101795695841518534718)) (node (node (lf 10625612834976808763408) (lf 1135033558995271782) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 1022420479036063758) (lf 14161600707) (lf 14161600707)) (node (lf 9371950412022486253726) (lf 8117396136133673811988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457325))) (node (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 14227767342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1130511269615927332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 7231979461982978293816) (lf 1958095) (lf 1958095))) (node (node (lf 1220629) (lf 1105966) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9372080998813587701818) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 972885278296047684) (lf 119311307530437) (lf 119311307530437)) (lf 17114783975)) (node (node (lf 1548429) (lf 13825531982) (lf 1548429) (lf 1548429)) (node (lf 16980091061) (lf 16912449636) (lf 16980091061) (lf 16980091061)) (node (lf 14832853195) (lf 6051252710184853962766) (lf 14832853195) (lf 14832853195)) (lf 3383707)) (node (node (lf 12013887651) (lf 98966650126366) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1044959917650018318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 8191075027137100775446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 7969741125347505913888) (lf 892971) (lf 892971))) (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 122609439662223) (lf 1130506872911527992) (lf 122609439662223) (lf 122609439662223)) (node (lf 111830139851395718072385586) (lf 8191327249606954909756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429659287) (lf 918836587625283642) (lf 14429659287) (lf 14429659287)) (node (lf 136901614280857) (lf 9372081002112122585152) (lf 136901614280857) (lf 136901614280857)) (node (lf 103367511432038939215151174) (lf 1044959922079203408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521933496)) (node (node (lf 52228882882575) (lf 119855827943514) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 1130491476795719692) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 8191201123528620867598) (lf 16980353237) (lf 16980353237)) (lf 3293461))) (node (node (node (lf 1613957) (lf 3359067) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 112161729380396) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1130493677161185312) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 7674728328156437577760) (lf 1958059) (lf 1958059))) (node (node (lf 927820697673220230) (lf 1035914784774340638) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858316945) (lf 1022424880169648188) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056518695862450) (lf 8191327255104513048646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 954868683179196480) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026805) (lf 13825245262) (lf 35738222026805) (lf 35738222026805)) (node (lf 8191327264458147414166) (lf 5903633720499123699724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389566525)) (node (node (lf 10671546511) (lf 16912539772) (lf 10671546511) (lf 10671546511)) (node (lf 12953575609) (lf 1022439170599796748) (lf 12953575609) (lf 12953575609)) (node (lf 122610245099679) (lf 8191345238716696985614) (lf 122610245099679) (lf 122610245099679)) (lf 3293473))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 12482723886) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 1022438072430329888) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 8191291207615796346916) (lf 1941677) (lf 1941677))) (node (node (lf 1319057) (lf 1144008872278605868) (lf 1319057) (lf 1319057)) (node (lf 16577454265) (lf 9371864826031473524794) (lf 16577454265) (lf 16577454265)) (node (lf 14698569923) (lf 1022425979815510078) (lf 14698569923) (lf 14698569923)) (lf 16980549813)) (node (node (lf 1794235) (lf 954875280248963148) (lf 1794235) (lf 1794235)) (node (lf 12685107381) (lf 14362116182) (lf 12685107381) (lf 12685107381)) (node (lf 119311374647448) (lf 8191345237617185357836) (lf 119311374647448) (lf 119311374647448)) (lf 1148555360443547838)) (node (node (lf 10625612834976808763408) (lf 1135043454599921784) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042086981) (lf 1022424877082640398) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 8117414150532183326740) (lf 1859779) (lf 1859779)) (lf 3457327))) (node (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 11142328850567594852366) (lf 16643981358) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 52232238784583) (lf 1130517866685792292) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958121) (lf 7231979464182001549372) (lf 1958121) (lf 1958121))) (node (node (lf 10182981059645284720644) (lf 139646903238702) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511056563710483300376) (lf 113262583201856) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 121510599237781) (lf 1022439174357893188) (lf 121510599237781) (lf 121510599237781)) (lf 2023655)) (node (node (lf 12684894357) (lf 1144027564110495822) (lf 12684894357) (lf 12684894357)) (node (lf 35738356244527) (lf 139653412798566) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956933029675210) (lf 7010483402019495477262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260681)) (node (node (lf 55528894308389) (lf 105563719991326) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1022407285298987028) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 8191183113528157863958) (lf 131407143297191) (lf 131407143297191)) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p31976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce41bd8a4f07061cd439c83411892331c6668c7117b232f409b8419006a07f402183a500be063c3be88830f7607627d6c7350e722bdc4f4831500ea3e5c1458b1f14b20d04185837b04222b347d0c20118e120ce39a8833170920d6376851f106a17ca7b4c825181322343c348338e6e20cc5b7486381ae01d2419c90f0e361a1c30886150c0e236c2ec87350e521adc35586450c761ce45788b7d0cce1ba4419855902822d8c2d48f69162a0e0c3ab88a510ea218c60485f49ed31ba4333873915e21ca435b86ab0512293c5408245071a3cbc604c21305e120ce4df807501ae20cc2d285ad09522d0a419caf1137e3e5c58a838300ea2a041458a4f0dd2199c2a48f310eae084c451888905e20bb4419810f16323da45b14b198ab215547cb855f074a2a6609082f094730524518c0df00e9243e46d86ab0c761a8c344871f181208ec071890f137626fc03a490f8d461aac38f8735121e0c444e7c9450ece270a495c349068e231a487c6cb0c9e038c35186ab0e3e08ec60485d900ea24ac188890e92571cd4488c767138d243e31d86b30d563c14301823b00ea159e4a6873512b21ba4333873712861ce448d872911d20e34123830b120a0d1c14a83290fee1fd43fd88751112200c436887b115218b434f85670ead236e7d68a311f5e1cd435586a30e3e185446d8c9f121e0ee44958c48921f28c435186ab0e3e185448789cd1221243e39a8fb11f3d236e7d78a310d461aac38f8615139e243c46d834716ed273e39a83b7076a3114495c0df1f421d9c4e689cf00e9243e39c892b15ad236e35b86a3121e0b4401d88db1223273c7cb8b1891b700ec1a488db12963e8c51c48db80760a2446d8f96921f24444878f971531302635586a30e3a052c38f4a319f5e1cd45bb8a3106463e7a518c7350d561a8c390814514620a247cf4a318d6e1a8c1688ab900d601cc39c821118120d1c1a88a3098131adc35182d1193e302463882b915713ebe7d68faf0d461aac38f86150e421adc35583bb1f6205041774fb1851e24b64d489ab00e924ae496892b1f2d3ebe5bb87351f3d3eb65bb873506223e7e7cf8b789f570c2c1bd477f80be1dfc41e4fa59f4a1df27d4c419026e154c7d3c4bb10763e9644188269f470a2c03a4fa193a2274c03a4f9f8ece2c3a7cec7350e720e920d2c10f03493e6e1e784049f33052c03a48478dd616a4266856b108e21543fc88a7065a18943ab4f97851e0a3403a4f95848a0d241964f938e66167c7674515865a3e442b8450d8a1a1a9c28a4f918ff6200c4244f8f8e6a1bdc33c875c8b231cdc2c84f8d8e661b742cf87489f17037c0f44f639ec61d727c4c88910653b262698ec89f0f038c03a4f8590061fea7c1c87510c53cae3168f2b0fed3e061ff86009eff3bc44474efb8e620e047be832b0c563bea7bec3811da517de2ed85f69ef70fcc2f94f798cb61d2a7bbc23b06493dd625e84a69ee710ac2374f718f7a3dbe3bf805e9edb1eec7b5c8830fd51fbe42987ee9ed313342904f678bfa185a3bbc7770fa53d9632e86889ec71ac419d4f6190da18b27afc6750eb53d7632f8f5b886a3d327acc3f31b6d22460568d9e8ee31dc44484f578d521af4287483f913e20fa7aac6dd0b3e1d327a9c3670e7219842d0874e8ec319d43b04f5189aa135c0164f4f8e720e843b140b7816e0a422a2c23d052114fe2a286af0a7d3d3633b864a9e9710dc219802c9e7710ac79d4f498df21d6a7a3c5dd0bc20872433c77710ce18b27a2c7470c5a223c44f88668ee71dcc4234f43814609da7a0c89310813cfe218842d00593bbe77788409e6f3cdc4514f3d8bbe1784016481d90ea207279dc6651e113ce626585830ad11f86380812105dd1dd63ba87e09e631cb41218f309e6f22244304f35848e09f276cced90c5917de1f985f6906b218c43a88349e6718fc31d839306753cc61c38f2f8eae3c9413e4f2d8c5a2114795c87510d9164636e85910e913ca641f889f111d3c9e43a87de9e4b1f7c43a88a49e4703a408643038606017c3f6877f90e61dfa790c3cf08050b5e01e822d03de0832166c2cd0d520b5a78fc7991e3b22343dc4f1b853a0cea78cc29b05dd14be293852f0d7d3c5e01d814300e917fe2ee85ff0c953c560f7820a9e270b4437083ea87ab01441ea842b08013c46027824b04393c3e2ef83e89e1b3c24325873702cd3c2e19c81f504a93b367668407080a124c1e7846e9d9b12747664f098e7209343254f0782963c16027823100e93c0e217864a9e0314e429b86be9023014403a47c5911a1f123f9c88b10211ec63f988930f611a3e3958eff0ada0cac41f868f0eee223c3a34eff8e561fc43fc87770ee6223c423856b0ada1a3430e87469dfb0e2c05681a69df71a742b74ef9849a05e413b432186420c8c03a4ef78d9a1cb437584c90c37186c3a3888f0eee1fc443b83290c521a7a30dc61b0c3e1a7c1948ef590f622243fa4ef380de157a778c89f0fe13bbe3b888a09dbb176436986531db93bb614e82d49dd71c0435f4ee986360b42773c73709b216ec21a857e9dcb2284771c8930fe53b8614a83289dbf176476ec2010bd93b6e31688a11db3224c4344ed78e5e132c2c285689dab0f3c36c83ea9da71cbc196489d913e2272768c10b05a13b3e36e87509d9b0f542044ecb8df61d8a764c5910afd) (ReplayFast.packedGroup 6 0x235a240c8591112225208cc4810231175e09f8074890311ec46d890f10663f6c2b386110e6e1cd435586450d460a3c7cb83210e4215642ad84070b9a3eec4af8d1d09062fd405f802500fa0fac23985a31a55046623d890f1fb6236c41985670c221cdc39c84810806009401485d702ce18447908cf50d461aac30a886318b2101c28b84030056009439a86b70e721c0c0c7883b043a325c023885f0e42345c09b84150aa220dc44587a305ba0464619485f8e362c6241dc18f18b2145c3818ce3076220ec5f380c910be345c296853503a5217e09b841503be244c2a845d788f6243c30888db10663f6c2b38481080600942eb883b81ae02fa2ebc90f10663f6c46d8567090211ec3088403004a00a441d8a2d11b6176448788331fb6159c240861508f618442038f210806009401485d714620fc43038af90a5a14ec5e283b7076207246748cbd19ba217c0bd8cea978b1cd439486b50d561ce458b8b1115aa24c45d9c38d14cd2be635586110d6a2be4090854095f3181c39b87350e362be41dc8cb4946311ec308840708060094014883b07e21aac30387370e6a1ad42d28485145a28c42a0871b15f20ee45ea4a318e6a07045ee83b10eaa2c5a516c73513fe25ce3b38a1490771cdc39c89728baf1cdc39c883b0bae25ce0c7816690c728e449d872090771ad435586a30b4a121443187210a8224ec09f883a90c728e42ac883b90c62f2a2ebc6ab0d46175c3908a390a5a31922ebc5170e061c6c49d8c5d18a2319420c885f0a7631846118045025a154441b888b0f463f040ba8bfc8903236c48788331fb6159c32786150bb228c424089730bad1e1e44587a28baf1aac35187210bae11fc241847b0e6e1cd451680d70b9a2fd22ebc93b0e06345c62c8fe1026e103c23d87370e6a031406d80d7176e2f9c0188079090e34742eb818f03b21ee43dd888d11061e1c41d80950aa610fc27283df07de33d24b9c90f0c2a3f6c46d88330ace1aac35185d90c9e28c424087211276181c35a87030a2e150c09f8075018a0a2c06d80d712e6345c62c840f026e154441d88830f762e5e7ed890f0c2a236c4198567127631640f081d90762063c7ce8ce292e71b2c32785d90e5210342418bed17962e5c09b80310aa220ec41c8883111a209c3cc84bb087e11342258bf10bd22f8442c83ef07d222242728507005622545e2820b0e8e03fc15d8bce8903184430a87370e6a1ca439c871b14722ecc2ac855500ea031406d80d712e63154241848108fa11fc5e583b915aa3f7c5338b0d1dae091c7964c5588f61cdc39a8c59176e2f9c1dc8135006201e42438fb11a3a346c2e985a3031e10fc78e4bb388f61cd47df876716160fcc5884a3188f6236c48788331fb6159c30886150c0e176439b873514621c6c51c8cab18aa0ee44af8af98aaa2c4458b8b0d1fbe19a437485ad084a3b5c2f98f83108928c67ed8d0511b6243c41985670d96193c30a86070bb21ca435a86ab0d461c0c3908d09083224ec62a80d1026e28c428b85430aa204fc41d883900ea220c446828b01b6209c3cc8bb3097600c4225843f089a17a46788d0d10b20fbc1f4888909ca141c01588951826082c3a380ff057631ea518c47b12bf1cdc39a8d109277051c518485f87ba1cd435a86450d46160422484e708de142c57c87671649159e31d86cb0c9e184430385d90e6a1ca435a86ab0c8a1a8c026804b00a2129c2b3833d1f861c6c1e2854312763f8c3348cc307e6341468486ed1ef6217c44f8857111e17a43a383dd0b021124273846f0a16257a43cc89310f21a7a661c9990ece250249dc73512fe1d9c49d4973995e120c5ea4567809e013435b86ab05e21b2c32786110bb21cd439c871b062225cc2b389350ece246a2b3c3430acd25ce35a804d00a21aac2a18645009618ec2538cc7199a2f646618c2b090614644b94fed868e0d244644a2d8d561a8c7f0872094433fac516834714413fae1a4835115153fa601b8fe789d63f3c07e88391fcb22343cc4fe393b61d9c4a64ef7868e3bda7f0c31500e93f7e5ac8fdd8ece2c1a7edc687121d3f665b8858716693f5e41d88831f9134462e68fbb1a213f561a38a2e9fa728ac7e8c34714693f3e20a85529f9b017c0498fcb98121dea7e4c7bb03c134ae6958fc50e6e3f1e5a6858916513f162c3858516453f0e35b86ab009a013c1784fc181ce04527dfcb4516ca0fcc5bf4fbb8e6a3eec7decfbd168a169c5b24fbd8b5216b459d4fbb8e6e1cd47dccb711f6f2cf42d98b5c9f6b1cdc39a8fb3962e2c342d48b0a9f632c342c28b069f5f2dbc599858316ad3eb65c28b6f0b522d8a78ec09503ae3c743c34a898046009c0b34a6d95120e341c18a6c95132a241bf8b1e9f43013402782f49e6f1b4c43dc88910f61a7a54dc88310752a463db8a3b91161e42489c83b11061eea419c90f11b61aac35188330e420c5448949318dd2199c2a189310a8128ce37486670952129c498c5a507e21d5c79b85f292271aac35187210622185430886ab0d461c847d6830b0d0e181c2ec87290d6a1aac322863b0e7228cc03a8811009a012c49889d711fa25544898543094e199c3748387048e0cfc14a899712f60ca47bd8f830fed28ce39c80c50516037c06b837b042228ec56c8a33152208041a58c7094771ce41bd8faf14762a6c1a28fa09f5f)) (q (ReplayFast.packedGroup 6 0x313c6068d0100f204bc3058fcc8f4701b403085dd002a08740348011007e2f7c6808c91017e17c424b8cee8f33017c7e580968f230c441c982ec8e5309341b182768acf159c01c803d1a6603346bb4567807200f42b34645897a1a2231dc6750eb9159e06480c71a890ebe7af8f8f0a5a0b6c39243058ce6180a159c5c91ebd0abe121827c83bf0c4437a871e82332184444881e816b02d44dd8119016a1d9c39a89c28233243c343811883a321d442d4119816a00ec01c803d007e243c308860711b6176439b87350e521adc35a86450c761ce435184730232193c3658945051207440ef85110e360b4c4b18039007a00fc48588d5040231fc63b844b1745077e49188d112ba26344c589810692091433384230b0e3d120e8c6cb007600f439b87350e521adc39c86a303a225bc4b3891d119a258447586e906921614265838d0c360a54483831105a50746365864f007600e401e803f0bb21ca435b86a307be16242f48baf181e31dc42c8889112a1d1c19e825b05760b5446341198bb2268c4f2892f13aa254c4b586e90cce0a24328842311ba23ec122838d0c5a21ac4368869111221d44498861114a1f6c519875704fe0fc42d680a7094e25e205ac90f0c2a236c35586a30e0620cc7ed856710c6074405a83a705120a3c7cb8321024a1c846228141028a308c5fe87e90066039c3cc8c3e816b3f6c35186ab121e185446d88330ace218c0e88c5902321b2c38180b5031e077c1578721188a0ebc03a80c50516036c06b82b3173e2f2c156804300f202c43ca87911106222c3f588230972017402d8304875f01bc2ac81450ab61adc3518291075e0b4413582d2875f1cdc39a87290e722c2c58b8b0d15aa3f7c5338a970dd613342c2838d068e0a5430d42af8c2a0aba159c73914420dec62441df831e1a8c355861510c631640ef83af055e31120efc18f0d461aac30a88630c22077c157c71b1fc2031406d80d712be2e7c5e5882300f2010c44587910161077e35186ab10c6063c39c87030e4231141da8c4903be01d4062828b01b6035c1bd8b9f17960ab403c804301621e543c8888311161fac41184b900ba016c18041df876a31243b387370e6a1ca439c806f0ab205142ad8b6516fe2bcc5b88bfd1fbe1bb426685850c360abc5608373052102d60e881190d461aac48786151fb6236c419856710c61cd439c81df0ece02d41d28c4c816b1a8c355861510c6316439a8739075e311438d8c5d08320acc5e580cb0972208c445879115e6010c1c0837f01690ace06b80850175077e35186ab10c61cd47ce8c4d162e1ce456a838f13fd074608c88db121e20cc7ed85670d9618542ec87a310be0acc1dc883703a2063c39b873503be035c03a85591f6a174468e41df831e2f9c518819903223474619853101da048a0e8c3b913fe04d41dc86150e6a077c0e88b1683bf184430387350e52191431d873917ce03240ef87b711161e4402188270169074639c80d700ea15647da8ad51a3a0744533838d19c520de46d85d9121e20cc3658fdb0c76159c08c87a310be0acc09a83b90a92184430a86070e6e1cd432280d1106e035c03a85591f6a2c2c57f8b17161a2c442668667106a0fc420684a309721744414818f10e61ef40ef4a338cce17ca41bc8db0bb2243c41986cb1fb618ec2b381190f46217c15983b90c22181c39a87290c8a20da518c7370e6a191431d85590ba212a457f485f8f46046435186ab121e18547ed88db1066159c39a87390e42217c7f080c501b6035c518895f104620a444588730f221ef45198bbb17da010c03c80b1031e065c1d28ce8946704dc0f04a319fb6236c48786151066159c08c87a30d561a8c3908fe101ae036c06287350e72345c5db8be7026e010c03c8b970f6e222c3c880b1031e065c1d28ce2945b20a443987bd03c1257e25c84b708321034209843f1a1233ec1e783e8922712e40ef88d7905221cc3de485f876e0ec442f80d71fc11df6441877d00bd217e42f8fe08f8320b40ec88010f81217e39c828b11ae217c7d58cc690bf010c145873910be3eac65e48d785161ce47d58bd890bf0a2c062873906160b6c108837b191a33346388221083204dc01a883b89723e9402f42b38c22185430387350e721c6c65780d1056601d406d80d717522f54021807910760ec465183a5031e02c43c8888b0f6e208c0ec805b097120ee39a87290c8a18ec41bc73914ce209e57f8b1716222b541c68a3285671cdc39a87290c8a18ec39c806f0ab205142ad8fdf05220acc5338aff162e3ed45888ad5071a32d46518a3303a21742159cc050e6e1cd439486b70e721a8c3b383b707622d945bf8af316e2327c26686ed0b0a09ac30d82d318da0acc56047a38232236c48788331fb6159c30886150c0e1aac3518703074e0a241478f970642049439085490ab205040a2855b0fd21e8c65780d103c21ef44398829097212dc209843f07de329a3f4c6b70d4608441b482d08f471adc35182d30f4630cc60b8c7f01ce00cc3ccc2b9044e0c143f4888d0f3203ea3d1c7370e6a03443d18c27104e12e441488730f7a077c0c781950ba23212413c40d082631ec7cd8c768f47176439b87350f461034209882705722ac45608ab51576133433385a91069209e6078c13079e0faa3d1c227006a12e441388830fd61df4182805f0402) (ReplayFast.packedGroup 6 0x5c45882430882249c14a838d04ba1764367872b0faa1f64444880310b21f9444d85eb0bda0b043a3860709da17fc0ef4441848608044dd8657002e22c43958927115a1fc444f84408f2326ec00b80150f2222c6144892b12060d444654791802a01b448589a904020df437a86570d9e1cac49388eb052a1fc444f87e710da1b644c247778eee1fc2036c28911a90186353852b0e410056030806d002a01ac3c8486d8bb2215c3f185eb057a181c17b871e8fcf1b2c32785d90e56215c3f1888f0bda0b0427687468faf177443647918dea0c4415183930f220bbc7a3821d0c2219cc0ef87250c021b6429a855e8f471bbc31d44418fa609721d7c7e7060721d43eb401791b60c0c00b89bb016a0ebc36786ad0e56252447389190c9e0d1c2208747111e227c3f888ad06fa0e3431d89568883190435c86a5007600e401f858108ee144c49b858912790ebe47a89bb069a0c0c00b86ad0bba00fc01e80b5088218ec3b389d912660dfc6398cdb13a2179c1d7444193761d9c00b88e502da26ec1568303002e02d4472837b04ae26a41a688e506fa1ab42ee87a31ebe0e8c220866b135911061a684408fd3109476b44418c72190401c803f123a05ec34484790c0e249c22089628f471ab431c85dd007200fc4ec88b1121e0ebc0ff86070bce1a245d68c4f0f4603343f448e58c8601a401c803d00da09dc148430391ca02d400b86ad005e0c0c4ab48e5802e1ab44dd80b511ca209c0178767122923964dd80170d5a02d40178767069a2744472836311ff01a4036829091cb190c01c803d18de09dc10088de802f005c46dc827121522b61238ee090db18443788304802f005c181c3031375005e05a80170dea270c03580691ebe18ec0de81e88e53099c3254017802e26a213ec21304f9005e034806d002e0a422b3c1c902cd0c0e3b38944805f0e7c31d40179376005c394802f06062394473838d12310c0e32785d90d9e1cac01c803f0ece239c48c866f068e091c14a83290fe21fdc44f887510ae223c43689070bd900be05a89bb002e1ca437a802f0c76255c47f8933069a0dfc487402f9376005c394864f0bb21b3c3958069005e0044030870306fa236c45688e712ae24641d18347048e0a5405d83290ace1fc444f88570fc617b42f582bd0582105c098822b0605236e1be80b51376005c39486f5069a236c487c64f0bb21b3c39588ff1266091c14a83290fe2227c42b87e3111e17b42f582bd05821d1c30382f709da1c7c2ffc6d91319005e4dd864f0bb21bd4367872b007200fc05a80170c7617fc4ab88e70cde243c48c8347048e0a541c683290fe21fdc44f8875111e21b43a3862d0b02107c23b8937088e110c6ab48d1899a16a42b545ff8dea18ec468890f12ba0d3439587670c7600fc47f893306fe17fc133892392463a224aec6110ece2762410c8751041234637a863b121e1d9c46848e5870e0e0c47248d1869a193c2ec872b007e23fc499837f11a20ebc13389238bce39fa487c2a3049a0d8c19d4017802e18444d680170c0e0df44dd864f0bb21b3c3958039007e248c473866b0e5224641a38247052a243c1944923802e181c1be89bb0dea02d41a687670e520ebc46dcf5f07461f7c13388da923b01a401c8013002200fc0b3817b0b8211dc26248db8cea236c32548eb91d60a5449348eb924e23d4123832891b7004c008857d02cd1f7e01d8039002600440c687198ae6059a1d7c64f0bb21b3c3958039007e24cc46d88ff048e0a54194841f0fe2227c42b888f0bd21d1c2c0844308ee25ba00bc9bb016a005c4a287df0bce0df437a872b00d20d3439483af0e311f7e4a2837d0dea1cac034834d0e5223ac1d7c2670ece17fc7af86750d12192c24889ad098a180418283af07a917fe49989d911fe091c14a83290ce6180418285ff0fee1a24247821310ea25f43ef867104f923ae01f8e2b077239ac16d83051359005e1be89bb0c9e1764367872b007200fc00b872911d624644738347048e0a54194866b121f1fc43fb889f10ea215c447886d0bd2241e3a3862d0b02110c20f8477126d23ae1be89bb0c9e176437a872b00d2004c00880b5069a1c641338767121e234601c803f11b6107c32586770d0225f423989068e331bd4035803b007200bc01f87031c6a3a4c6f183b9025e39d416e82d91c1e039c7f38ea10e321afc4e78f5f0a4e157c27a818c802f179c394894500da018400a85ef043a1bd44dd8017007e02d41a688eb1cc623442f8871d0e3e3a2c16c84050a5314a435f48eb86fa01a4009801104ce23ac487cf5f0cea0e8c344864b09221314217816691d70d3432785d90e5600e401f88eb0c7a19dc34084730ece236c4be8907884225ba475c34d0c9e1764395864b083e1d9c46dc93311fe091c14a83290cd63caa468c6a70bde00e40308017007a00fc13b8e2b1cc618fc1dc85f10d1239ac745871905ba101420184930a81218e10088628883194436985d90e62091c14a83290fe21fdc44f887510ae21b42f4862d088a11045da48cd852a0af2413c6db104d222e26985128e5300e401e872890b7216c43a87e690d30c6c1b482cc90c71b4c2ec865304860d2c2f5886184ba217e42c88890fa920de79387f690673bd434f4827807600f414d830b05a5208e1008c6e8fd7088464d47e9807600e4017803f175a))) (q (q (ReplayFast.packedGroup 6 0x1d1a290c54b0a4137a632a8c489bc71b6c18d87209aef0d443a349498ce225226abc6e1021614426a2c0ad0ce209fa0ebcf7103ad34ce03985629a570a4c19d4d1d8db63ba268dceff0655227e3178637113d345e35086a90eba18fc19d4d1183ee00b2686c6e10216143a684c3e90a193416315857099f713442874cf58dc20b42678c29d05a133ae037856299d310bc6514ce38cc60de43a84cdd868209141964cc78292158265ec24d067532d614e86be995f021c0614cab849a25f2129c25104a63d42653c3ff0945259e4b386350b21328e33280a308e9325e36a887a991b181c38e4c8589a6142a63fc3cf08011b1636284cd0a962eea63dc4d10a1531de1f4850a80bf0f84407805e98e302242534c6d91423d045ec4c658e5a0e3c14a875710f22282630c2b10bd52eee1ef8bba98bb021405d4c59844a1df262acc490ad91fee1c787fb1125314670f85f11c952ede3288bb69777160c5dd8828989b22847a0882898933ca43a34c458cae1d1a61fc6db05a130ce3308748984f0dc43a74c238dde1d6a60bc6070a921c922c7c58f1827134c2bf4c0f86e21d32602c6610b2a1d225fec0d90181122e212848b1dad2fd6330874a97e319f44ea4bed8cc2166c3a44be78b4219843a74be18a5a15825eec5a10e912f66266858717ab108c2b4448b908a20842454bcf846a08425e5c6d70e3d2f162658287884a15a2141c287050601d25ddc4ef1062210a5dbc3df0bd12ebe32787469753091c1984ba38dde2e7e33e875a903f207c7c4851e972f035c060494984862162252c63d094924ee1e784049053108c414486d8da621b2498c72d12611e6601887988a2b1cc428a49078e5a3cba473c03f1e25186e395861a91a309144a440898096022241ac5db1069211e3988846915b03447d448ab8dda3dea44fc7351ec522363378f309113014476648878e5a241a441c6f311cd22061a78fea80c31abc03047d58e6e1f52017c735005d21fe39888ac90fb01147e042b38e6a0aca43bc23b127521d639688d090e71cc47ca48558cca3d0a414c72f1e710cb6398832c8bd317642f440fb806603ea2f9c5db0be5081601a8204840700d410143e1806e0f821f1c03707c5024e0188092812b00c404a40978062025a08bc045022d045602281148227011408940af808602ba059c043016502c602180b0842f011c10b4215808e085207fc03301fd0f9601b83e48433011c10c40fd806603f21fbc04907ed0fe602483f887eb01241fa45f58bb617d23e8c89f0fa11ebe44f87ae849321cc124480b90e6202a3e3c8730f8d1e2e439878a902b21cc414480990e62052401c88310111f2e44187ca8f4f220c3d3479b91061e6a3ecc8030fb11ed640187b48f6721543d9485990ea3d82429c889110d1f9644487e490632224418485191122162400c80110a1203e400880e905b20044164819900220623c0c8530f01219642988648fff214c3ff47cd90a61f32438c8531155212e446884a900f2234403469f91021a7a437c87f0d3d21ae43e869e8fa321dc34f462d90e218b23e7c86f0c591e0e435862c84931f3c12447818fa2092202fc78300bd1dee3c0805e8ef31dec02f476f8ef2017a007c76f001d2dce1ef86510da2114c0478277163307ec2f647fb8ff6200c57cc8a90ead224e2d8838f06561a74396832d0c561a5c31287571083228444988410ae10ca6398832886631cc4198432b8e620caa197c731065d1d1e39587468eaf1cb43ab456d8e5e15b22b8c72f0ae115a639785688ad71cbc2b5456f8e5e15ba2f5c5d90bd517b62ec85ec8f471cd43d1463b8e6a18ea182c5dd06091fc625e87f0816b1ccc05a47618e6a1d82519c7331ef128c639a8f5e93ab1cd47a449ad85463cca4d1c7331d9d26363998f54931700ec791498180a23c824bec7391e3525e61168f1492df022c785421d809e0872202c05108091026028840888070144201440180a21002203c051080d1d7e39a875e8ebb1cd43ae475b8e6a1d6a3b1c7350ec525ae39a8eca841700f4105457f8e6e15fa4b3c7371d911d36399874c83f317840fc43db8bbe0f6a05fc04b017d030e02580c28c0b17743024123809a048a060c04b018102ee02580ba817b012c05e40a580720292086c03b0219180e2ee86028c0317743004211807a0842106c03d0419083e01e820e87d300fc1f443ed807e0fb21f5c03f07d50fbe01f83ee86771ce419d47518e661d423a7c7330e9d1d2e399874a8e931ccc3a449158e5624524b0c04f1e8d257e01f8f0e92bb00fc76a494986923bfc76940898176021c044864a87af10142ef83d70d7d1376321825304a21afc26dc4db09ba00b249ec1331fd1073e17681cf05e124de0c6807f014924ce35286ad0e3924ae329891d8402097248ccb6f0b62284a48ac72f0e5a2dca487c6f30cee17743088f80920f19ac3748756920717642ed8b8891d71b642ad87208f230c543c848e7862a239608f82f091b71bcc2a086a70e41232e37986d90aaa1c82393c5550a7d1c9639286a10e4d22c638b8715029921a60a0813f0e411fc633b842b09511f5636c84d30d7d1e4618980748bff1bd430a83130e3d11066f58d67090637a2036cda91d5a120c75440178dea0c5408d82ee802b005c01d803d10d2242c4d48017002a1e4403688f5040226ec32b80b50f46) (ReplayFast.packedGroup 6 0x70c7b050f3828214c409150f18f9a085a877c02b07d543b610e80230175081611081ed040943ae26885550db21442874c4c521cf197423b50e583b23c7c07e50e38cc61a941bc874aa1c3146461d50df810a3cf286cc64321b1437618590a2a19301340278ff298d743246358c9d0576300a86dc0c917c943668668276a1af049c86ac0e7022506ce35686bb037206cc17a50c7a18a34042098d1e8fd7431c3f58c869f530aec7d450d381a6434603e80baa19f00f401c8276a19b17847f850cb828a13fc2b150c9a192301c15a8bfea1930adc15c8c6ea18f08a41128c68a18b106c20b8cf2a18343043bc50c3819a03445da50139fca404a860cfe501fd42fe16390a2a17b011c0218bd0a17701c40378324a173177485bc23f0c2d428e2f090a28fc73bc43f150b58bce313a859c049008a30ba858c6ad0d7217742ef85430a82124c20150afa15e1c1c3848cb0a15f32dc3858d24a15b177c1f58bed12bd21962ef84fd07d51dee432877aa15717742ef852d0809426601d9098a1531ab435d85dd0bc201cc0a5821d05e1429e2d98a04a14b16e459d50a3846e0832850c6d30bce0af27dbc7531f7a3eda84fcc43187a0ae45fd509d845e087284dcb6507e62d1284cc0eb00fe3cf284bc6a50e9142564248f850655424e0ae81590059424633e85cb12d5423e2d48ae68eff1dfc2a64f6784663d9a846c4350951262e09d898a97db1b745f6508b8552094419d50898cca09da834c6ef20d1421e06d80e308e5421606a8c5ca1071a14340864aa10313342b8507f864201d430a8724a0fb10bc2bf507b8fae41e41179060a0f319cc3088688a0ef1444235850ea0eb196c839c3611e1d3ce62688f389bd32f642c38de89157176c45550718dae28ca837c19d1af941b609e8122a0d73ca42b75069872a1d72833c6d7180941961ff86fd0a793f263be8fc89e871bd47a1435b86b63cc27a1c7391e85418e11a8290a0c3038c14848cd85f2233282fc2a30675417622884af0d113b7e1ef8edea0b719d44ea50598e0e13ba82bc85910d541560e88844a0a71cd437d9018a0a30914194504f8bda0f7423b504d8a1a144c2688560a0970524824c0e103d1411e26985931a19411637a830b1e31410e0a2855e9d131ce474440ef81de0504091852b05ca40fa820c615002a01d2078ca451492161452740ef81de03c481fc7150e221afa10ac27b04293e56202840107aa3e5281ec0f101de1afa81dc1b3017511e6317863d08e511c623c863508e11f0606887c109691e7e07d82ff0fde1e7a813c40b079a03f481383e0a0731e1c0899037831e02ea230c46107d112862fc84a1080540d62fd8533080940ce8048778a06318dc32484749faf0edc0f0405d80ba016402a8fd70a99206638d86168f5b20643d644ab81ee0ae4275851105a62ab2252c4a5095540be1f0880f0f1d163e217858ea05b1a84357850ea05718bc31e8474a05316742875027901e1e82812c4110ef9408e14d8fea88d3198c22cc6df0ea10bce22c84690c950bae17986b105d540862b0855f0db21bc435f44f789ee140435f4fdf81a63f7a80fc4632019407603f80a4a037039c07e501985361afa80bc1f304194056075810ca02703ec0048092a023007c1f5500f8bf6185a079c0f30d7d40361e783e8a0171e94804cfe501f9117e22f83e8a00f07b410b4ff580f23fd23c9cc090f2540163b28b149f3703ec7cd8114a00701bc2625001879e0fb27ffc0f300593ff61e783ea9ff71aa41774ff980f202ca7fac0b11fea1e4a7fbc50107d53fd660480949fe71aec35682f09fe308d41064fef8dc2042c16882d5046e082a7f5c6f505d93fa606f8fbe9fcf07b410b85ef0c2d3f8e01f807490771064068883a9fbf01f40524fdb96a616145b54fcd945e0d3c5784fcb8b522da27e1c83310fd3f0616f82db06091e9e0a182c5064912de3d38112896712cc02b84b69f7f051c0f4482b90ca20aa7ddcd07193217c4692460f8ef621943074fb58d621af42a04fab848e09fa7d4c1ed04053bf6136820a9443307c15d8c86943f035c1484881944222041a1834d143d1ec61c582471dfa1ec41964eeb8e720a8c7754fa58cf6086c3024f9b9fca1e927cac67b0c953e3e1c88f818cde1d5a7bdc6cd1bd531163668c449ef319447454f71852a0cfc1954f638846114a767c6f51d9d3d8607681229ebf0e147aac2431a8930fe1858c3e9a370d0c1c08d1a9e931bec1cf875c9e8f091c7694f458cc61d2a7a1c2a30d7d32362a48c8c9d9f1b6c7674f398dc21afa799c66306de1d2a483c66f120d3cc6151839306753cbe33d86fd07fe1802795c3fb094d3c8e10086d30bd53c8631583309e3b0e4c188835907953c6e34b87569e2b0d1c43f4c3f853630fa789c393060e0d541e5435786ae32f2787c6df0e953c2e377837d0eb9345e1ca835b113f345c44f874a9deb1b5c3904ee98dbe0dac3a54ee1854a0872768c30705361b841b48ed09dab0e2c5d44ecf86161c82465c31111953b3630f87469d970a6c18582ce9d93033404b4ead8db23aa618887209d27132c2b54e8b87be17b24bec35f12f93a2614e84dd12f933d60858cf49cff3bbc2b64e6b9e96192a3bac7750c59398e37e86be994f19ec6534e4b8c4e15a26bbc6cf0cae35da71ac17b067538ae37886049c3f1bcc6f14deb8caa)) (q (ReplayFast.packedGroup 6 0x22aa77ec6ff1f49383e0638ff89bf308d477e487d824e21f2159c6f9056500be37d802e8c670e8c84840b58c6602d24bcc03d12f136560c881951b290a861cf905e84730a8411c4d1b8ff21dcc2b748cd8d922332688cdf91a362b941b1864d16a219443278b231a222d5a702c1571e7d35067028b069a3737e43268d1b2042383c5ab4d1b9f2a2aac14a8f0f0b4a350458385811f322d5c32a8b230b2e2d3468d8a070ed61d9c5aa8b591fef0e8c3d14f0f9bf219347fb8f0f15553fde80f8ff7169a165c2cc8b230caa2d5a7fbd01f0b0235045838ff71ee21fe43b9861d0ade13345a4905b16b21d9c5ab8f998b423e6280fcd41160e37e4326903516b2408480f8b56a06b35045838df90c9a1d9c5ab902186f21d3a80fc76b14621bbc5aa50018dde28c27fbc37f14ed3e66591865116a13e566fc864d1e1f383c5ab83751e1d383e3278b509c0f1dac5834e058ed62d52701c5ad0ad937e6522865316a135065a8864d0ca619443278a4516462d5c1b78d118b421d3a615cf91065d2ff6777875690ef0dc4519482d83de0872389c6ff0c0917ee3b38b588bf308ec7cc4509867e453227ec1bf18b913ee0e68bfc89ef0114096877c896317f420144a181b2126c0e380c0892b08ac09c877c891f035c62e4105857203fa040c0811c06105c7078413020911862278ff488ab03dc0c641f78de6151a040c0811c0a1044707840d020b1a1c7034081810213947fe40bd812a1e3c400858a813b03748944087847a3e1a040c0871b8a0204806408d811a455a040c3cf010230a4615809d1c1210747078461020a03ac028803f08aa192c045802d03ee3ff428484fb0d7e17ec25e8402813b140c7fe4087810e350424a8081013a37e4028803f00b6015c2478df1201a10fc05e87890f3603fc15c88771bf902f689380951ade01dc24b81ad0179123e0438d41091e383c20e8e09092a0f3c04091071c1a016c02b84a121ca076400487b91812025421f84b12002125c6b744a1831e06646b78497018112560718080891f1a1c04041058bf212542014087a03e02061e783e9079e381c20c8e090836383c7fb9035007e30ac614810508ba11b47fe84f701e60144043848f01023442247c64b1f2a17e429687f10805041670384191c12041427e8ffc810f0144250864b03ee021c0164105820a3ff211cc29f00590416818843f1c0e106c70784191c120f3c0288c2b1852140c32e8f950aae14b4706823d1a823f8c0828d6f00f24084242878f105a12ca082c0d5031902761e78051007e30ac614809d020a381c20c841b1c12383c1f48239206a0fac27b850309fa07cc389902b2062082c79f86650c9504167fe900d097a403463f89810dfa123c1e7846100a200fc6158c2908aa0414707841d1c1213dc0f9802d05420b5c1824105879e014401f82390bf2192c0f8802d041a0414389448f879e11846158c290046123c63f898122b2093c0718235221a155c704841d201a383c22a85f90c95456601f8c7f13021bf4105897904720c12247cc2b1852125424791578116192a800d0010a0613f426280e1031902761e7809d1c0e455623183e8813b0f3c1f58051007e30ac614841908363824707850307d208e481a871309ee07cc105809d0059454e1f482390056082a258c07900b6015c21f81d90f6e28ec058847b0962381c8a8c0e30989453e33b842b0cba192a8a6c2951f8e1f8c15f514b8df218ea65ac7391969452614f82a11e95451e2d08458a28b3c248a1c15b02ae3cf28a0c65d0fe244fe06b8088a27b1a9c3578720a2770dc44c6411394761e1c058800902251a4634986910c5944e63a686d70dbe2af259dca050b922cea89bc6110e4944d6151839306ad257679e895d079e1afc154802c9d7f0a8c1c98ebea263177c1f541a7a262069a899c4d90b7a15fa898c7b3114d3b0e1838f189d7f0c441774dbd9b7a3b0c2418ebea25f19cc300512d836215fa895c5c30ebd402e073900aa037049c80d45519ede20f42a84ab38e1a0ae4559512988c602923d5c3010f56044a079c0f501e5449e03c9020843309ec10c5021818e0252807c1030ac540267b787bd03b108662f8821891cf0524296902108091c4e010801b0026009c01483eb1ea2083415086e111ce1afc389900e822f045c3d6c7ad07f120e60a5855e8a9f153c8048838a24b118c2625123819e112c04a44bb8f1e20b425d5121825e0654889511f8df2171487b50d5942a284c3b28a108fdf08fc03a47ab8fde1eaa805c1272016435288ec5cf0ba219f488dc6fb0eb944660d58f60a22f01e488ac0c701610ba681e812285cb0b9417486bea227039c87241cb81d2072c09142df85be0b6435f48c584722042461c8c5118601d24b5c67d12d544460249024a21f004c00d8074a21b004400c8074a207070c88150139812404a885d03d21e544261e883e8a20f124c296840080bf01241e6805e85932cb45b4858716ed0b0e08682c305921afa882c3cf12761004301c67b0c05020e04080830c95440e29890f8a2030504298855e800f00cc0f087b90f763f943be800701f943fe06880cb1af502be13d80aea06700cc81943f7879a17c41fb50fd838a317287dc6dd0e9943e60a08f60a1ef19f43b14fc7867e0dfc43f4bf18b8a2fc2234c37508d13ebe87b8fc71f5d43de7e28faea1eb) (ReplayFast.packedGroup 6 0x19747d281551426165c2178735074e47a45408b43015a218c1a08a4f19462e5c26183b5076e36447df8d8490c719747d28a8114262d0c0568671048e0e044318373149e09fc3ed8ee319b9218e6658caf1b35191632291f70ed6191432e917f10c616843a490050d4218ec518837d039247c28fecab116be1f8c52351f193ee28343f189eea2ff1dac322865d1f4a218e8fa8a1290a71a943a5464590a645fc0c7876b0cba19d48fe91f10b421d3c3a4900506ce2bac3508a2f151a297c4318a310c0e19142e751fd8ed619747d291f1805e2bc2429c38122fe1dac32e8675074e1b1c90084cb10a647f42d0874f200a0cf49028b3f097a47c411e8688a3fb0e043988abf16c62a0414a833f1ee21b9c2d582470fea468c28a48538ed60e04900917f0cba19d41d386c71f4a2d8c2a586e70b562a0412391fd097a1a24303823d23e2160474988431092214c7c2870f076a3df28fec38123f9480632e8b6f1f4a480a8bfd20122960df45f8876b0cba481c017872f15e22b8452f85a1200a2bac8bf8a2ea40f2dbc57485a106ce1d3a902c4cb22fa478c42482451f0a3dc4514520396de168480291fea403452c1be8bf10ed619748fe8fa50b421d3c802833d23fe47ec3fc877322fa2cfe5518a410fc62cfa8ffcab514921f8c5b451fd96de2d0c5408247230147ee8db8f7114b932be6578f02a3f316f44ea511b8746446a8fbc6751e921bec8f989f8a3eb1bec8f9c3a30c7547c68f0919101420a4243ccee30e620cfc14a83810c5221e28f7c3811ee147b64f88fc713ed47ae1bf838113e147a60aa8597232217048c987f09eab297c7aa8ae0a3cf0e0419651918cba12f48c84b3b967628142e28a089677063c2e58b3aa3cb12f42158472a3c710941c085af0a29478625e842b194538161b9824d228a21541038e049e5f2ccc5b18b770846466442281d1103a2dcc1208a810ca2176439791991e5a2114335867103a22df47978b42a3bf195459651dd829207a28eac24d0541472614d810706120b42797d1c91e5d1e0e21185830996176432883df23aa1e0a8d0c4cb23412eee2658bbaa3b72b742c18ae8a3b310848d851d7885e11d28eac83109dd2a662ed8669084a21621cec7011531058e35a86b9229d058635682a3073a058c7d081611e792cae2c485851655474e33d8600a3a31b6c14d830b208a0b4c0839164a39f1b3439584c9233d18a6314869b0651473637a86db06161c8a8e5c5851d2545be2c2916ea393181c5db51c78de218028e2c7cb042d470e3388858a3833bc441f83430b0a3bea8dfc04f00a218128dec585237716bc5e24b1987be2c641664f69870a351225acf69096946e61cf8caa952302c454881d8a33f176c8cf4ecb8db63b2a8dbc37f048e0cb20a6c11b029946d67fa8260a3673e0c45548cd906213c242dc659067e1b1c10083df119a216c2f651b18bb619a442c51af92f20b328d6c4d90d7d46ae33488669ec7160c7b1425d848a0cfc12e83af119946a62b791a78c560cb28d2c3eb08e130ae6159198a347189c43d51a1a33646628cfc6ed10f54676428878283f30a7c0fc519b8e62210c424887b1f0a18a419851998b0645ea796c58308463cb20fcc24b03f1465e31a864904ed46562128514a2d345a40b351938142026c05d4d1b8996160c2118d1b1da514863738520a32310ac23a518da31a27ec1bf89f2805300a40b3518f81e6059a8c6c381070a2982781c65d1e05462e2c19178a31301cc0378290a2ff17648bf518781b602928c2c2cd230708d41054f2d9e5a45ea8c0cd4522fa3d043ed517f8ca6458a6ffc65910b137d611d82909b2b35f46f8819f1c650f461e8843c9b0f361c6fa819f1c9935ee6bd8e0d033235ba6bdc1950322367a6b6cd6d1af5082610482cc9af7389c6f7819f1af535b66ca8dff033235b26b0cdc11b96067c6b04d3f9a9234c40cf8d3e99570d74655517d899616bc212857088bb1174236864aa2f31b441ef917922f7132c211856ea2f341542f65177831a036c49b4d9d9b3a38c40c88e0aa2eb051408651739e5a15ba638c63f0c86192463851718282048a8b7c4cb0add45b6026804b03a545ae1ec84e2a2d300942715167827e048a8b2c0e90245458e3388243228d45860fd85eb8c9e1b2c2f5515fa126457626f84390afd456e21780a30cca11da0fcc20703f145668ac86bd0afd45662bf86a709be0b3c1039092a2af091c8a6c8a11dc60cc28a3c42522531dd46a251138cb618ec350874a8fc70cfc10090510fc62332883c34b048624aa872cf490c7e0a8286cc6ef0eb909f613e87d6834f19bc2dc80ad034e1d5a7f8cff121113156211858718a9423e1a2908ea0a30a541a29050a1531b4c3fb87f503a21f942f587090579423e14a824506521fdc81ac30312553f9e1108fe6800f04bc00349318bb624c2811c1292225239e85588e68a9f04cc2a7405f8816017a3d5c12b0f550b0e0a182c2a04304bc872479f82621e7a41dc1371075137639c84dc87af01441eb4495883a1252230c0c708c108661128218a03f423c5744819847e20623fdc5b10ff52eee3688bbaa00b196c8104105826204121fbc41707ed3ea61108fa89feb031c7fa4ff98ed24012756c6f51d5913ee24d84fa9f4b0ddc8a341cb8276072a7ccc63121b13e560a090a89e1f0c2c81148ab8cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebe2cb907c850313645bc85d90536225c0e882810f5e107c21a88590ce22d123d7c57f0b2e05d458c8b348503223c3d788971e4e1c042d285bb168a02b4338828104260bc408781a89eab2b741c68a6e9e8f0da418383ca9dbf16a45044daf8b2e456a17cceff05f13326778832e95cf063403f81668e1f1bec386c3990c750be61c58f46811741cc045876b05f22bc2045c70309ca2b9c2ae808b0e1a1b1c3b4870f24022d9456084c90a961b9c5418295067e1cc47e387f510f60de466442f98e1a346c17c470f95ce1c3417c86fb1b223e9468d876b01161b1c5b18a130992152c3874ae785f21c345738d1b8cc60de468d4469854a3ffa045c70d06ea4804386808b06eb1b7c33183750e95022e23482f901161c3437d837302be36447d28f551b5e3b7c3b58b7715e2284c5a185d90ca21cc412384210ce21dd47b44f558e0613942ae808b0ed62ccc5bb8b6307de0f7c2a58e8c9dbf2b741a18b3288d30be4386846915cd36be52f834315012cfe32484390876433c01644698b3211a2573d17f2401216e32d87488e1b216c045870d15ce0d9c1bb876915e6294459a8f9115812b9e386920090f33dfc43947dd970a284c2dc8b428e1b41cc36391db22561c345178a4714521cc426486e7052a28647e387f510f61764525470d85f20e9c42d912b06f6166438184e523b6157437d8d911f4a1c3457384c90a961b9c3ee865b0e921a9433a88788fbb1c343ee8b3f0e1a3d544fc4b3f8fea1f748f88245167e41447b48a5c90f3139404583a710b60dec32d83ef0e1a4634363885110f233de32c8aeb1dbe2a3243cc2f90e6e1b1c8f88245167e33dc1ef8ab914fa21e43ed8d4499ef1cc467b887b227e0a546d780ad14b9463656e8a9f0fc62cb2573d1fd15cd44ae42d83772256216c1bb86fb067a0be4045876b1b223e945998af115022d0c8c68a130cb21cc412284210ce235143ed8ee30c523b628f5c17b0afd476e17c917f8b7a416a8b2cf271ed144ce899863d23f11f4e44e87d2a2571dac527485b90b641ce0af82f890b71da442d505d807a00ec16a48cd8dbe406242dc08b119a2cd4579920114a2196c5bc874b10b61b7c56048cd919a0be47e0c65b1a3716643a748cd8ed60be4045870309ca36145998af1149e19d43988659048a47e42ae8b630a9633246c886fb231a284c5408fa51686108433891288e1b47ac895460185ee0f7c363885110623a2c5db81fb0e1a0b3407b84f286cb04ec8b242f98ed20be43638d1b119a2dc490085830cb641cc82e8a5106ca18045bc8fc11df1417632c907315822de41008e8b10ba1f648838a829f9b07ec8bc48cd805e0be2300cac10b06132c04586c70c022de41ef8651233245e442182bb11993f060fd865122f1346e17c808b1a361dac1b38b329a37022c59a90e505f31da417c4b5d87be2ae234fc5b716b90be60458d1b05f22cd4579869f06ee2b041bc8a511f23216c5bc469f96e2132c397808b166a1b1c5bc83df0ca2196c3a586df15820a5434f87059f8e2a0a34fc5d90fee1fd40e8887b0e0a17a2300cb3509ca2de41ef83ef1d1d0be668d82f901162b7457491db0d8e1bec30042f985f2346c0458377067a1bec8fa8a310c7616941be869f23da3e448fd8a9f14de1fdc1818b2d06f2441c51f469f8df618ec1be837706f247fa17ccd1b01161b1c7e686a105f2476c5748add0c032bac32883df084619d432d8a310b4a20a442281d1103a41745db42f98dbe1a84398808b0d8e19d4518863b22fe2ca455a8b6914f60be419f82950bb23f1c3fb8f8503a22edc30387050e0e182434f8b6b099218047e08b5d0a5a39ba7c8c38123323e448fd517f899619d432d8a310c761d3c2d2837d0b0215ac8bf8845067e074440e8a9f15722edc21183df0ca24176303905ca3db47b450087f90ee620a28bfd1fb1f2215aa7e6ca331a353cbe2ec88329a373cbc900833d1a353cbe9008d1b1b0a197c27286fb01163ebc3638a310b4a1dac5998b6f16ee1b147974d85a2fe3f3268dc6fb1b0a022c3b58b3316de2bc454082471a35482e2d68bc48b2b16543a850a78cde2a02852d0a50b6e429a852d0a5141129c63378a7084bb286453e82010ca617b2045c08b1ea6482a045d20b0cc2022c906876915e62b042d0874f16f20de4528865304020972907ceef050d4836322920b81164802904c38714bd480e9019207a40e16e42d88b3ca40f2dc42d78b44817f074c04280be94e319b45385205a40a2afc1a58a4ea40b0d341a78a28a407285450585ad140948061d38ff90ed62e128fbc38323d30dfc54151ab845e0a428cfc5db084a46aa8bfc3430682293a895ca5f070a27e27d2c5c1173d364637d8c05874644aa431c5c90ebd19163308fa48117218c27286750c8a10bc3b5865d0e6a165c4428c050e9e40143528367011522160af8af090c719143b5859702aa218c4428a13180a401435091f11b0b0df431d488590c619142cb84e50cea47e43b586c707023614264854b0cea47e42cb83811b0a0c9c217865d0e6a1bec8f4870f180a1d3c80286a501173c0c045825502ee00ac1f584768e1f1b9c1c08731157e2a045a182f9052a21e41238fc70ce202b43ed88850fea0a04387919f0426181c1828b7c9b0b2d8c80291fc90c7191438184e50cea47e42ae876b0cba3e945b1854b0cea) (ReplayFast.packedGroup 6 0x1b1c2148601867a0de41bb8a37152e2c3c14a82450dca1cb42ec903510d510a63a7800e87f7196c3a741f187f6003c21481f08a973bc442b452185360c1c176442986e2196c774874f15822de42c085990b422dc459a865122f208048e143fb8e1e07c60458b170df647cc007808b0d8e27fc7b4837d23e2299c0f88b0b09921b9c1fd8b0d0e62196c68d825f146e2a5c5879051052a3cba1fdc6e70992022c36385ab05020a5454b864515f60a5e3628b0e85031cc476a919b0fea468c2b8425f8dbe0ddc3a541f181163da453391f10df607c458685bd146107c61be808b13fe091c5f8918115fd003e1408601170a022c58a825f150219bc1cb8a1307262bc437286c703e22afc0078b63099216dc3ba8c64801f0a040458b1504be003c3008b850dca1c041c98af11502091c1cb837d0e6e26fc4dd83bf05120a5c33b84350b7605740ac848f09523cf4256908307f625bc7cb846911c907c6140808b162a097c1c98af11502091c3008b85072e284c1be800f0dca1c0c27281f10aba2d8c264854b0b6e3e3c4518f890a42147c1f88a81170a0e5c5098f8f114a3c9c1c98af1048e19bc1be83c3052e241c13f8677086a084c05381910e26129c5be868718a107c6183836915021cdc4df89bb05120a5c33b84351dce16ec0ae8159091e05d479e908d059a46140f89082852f284c5c28b430fba35147928f8e84bf003c1408885001e05541408601170a1b94363870309ca284c1c7825f157e0a5c2ae8b630992152c2db8ce5214e319214bc28104be2afc3008b8514260e3c007808b162a0a5c58c8ee70b760a240bd8a4f068a123c213ce871c520a660cc8d96852f0a043008b850dca097c55f8a81048e0a54509838f0fba45347c7425f850226fc4dd808b162a0c1c1b483cb03ca3e5a0d2d13f094d003e1408601170a1b944de89b901162c543818b6f099606941be8393072e2bc45408a131232091c7c788a511420c0c7a08ee322fa20a42b8856b06622d0c599861d084e10a42c08299052e19dc8f0865d232212f40078a4f011e1a2414687cd04be3f9c48341a5850218045c286e501162c540d28af10e722dbc5c289bf13760d640a989ad1e62422c50989191502056c0ab86430c923e3c01688a11e8220a48be8b33168645043edc4bd091e3cac2e841a58502022c58a8601170a1b940d28abf0d8e2dbc2658289149e0a543968a81071a41443fa887b0eeb17645bb41a5860e0da41e581d503c62a045098919071a091c7c78907114e084c3d981a505d5180604582810e1e2c52140c8d11f221d943ba808b162e0e5c50a8a8307262bcc1be872b0d8e0a045b284c90dce180456082951e2a46343fa46018eca2a0c50a828116ca152c272808b162e0da43ed8b3523da19542c4808b162e0c1c5b2854b0e0613942ae86c71cde1d1c44a860116f11f6e1b483070eca270c4e38737085e165c3ed834914a247842ea91588fb719741b487030aba332c3ed8677097a44fc2538ffd08dd1f6e5b28a15168a17542da8e9e85031d94363828115820d1c78a87f71f0a3c9c44d8deb048e165c7738d4516890a06123876501162c5c39586c7060e0da45bc864f05021f6c8f6874697d319c421088668fb7091c2c087451dce1f6c5a2477586fa022c38184e50df636447d2839923e219d48fc855d1616152c4ff8a6715fe02b4123872b1ffe32bc57d8655084202b43388b971a8a2fa43ba4caf8e6e165c6908caf1b753ffe4ff8a6715fe1d1412387db9a8a1f6c771832c9f2323443b28f911ed2057c5794f918eca23440458f911ed205547ff8b650dce152c264870309ca157450a872b0d8e2a0c1c58ce523f62b0414a88331e2947ee1b491ed1d053ffe50a8a8307163ffc77385810512294443cc34910f231127ffca1515060e2c1238b451ffe2b0478a87f71e4e35126f5cb350b1237aa7ffca1515062d14056838b06d20a245cb8a510692365a468c76501163ffc46891f1162e0e4c57951f187320e7c56a48d186fa1d9404586c711a22c5c5b88a83048e41f48f6c34923870a24528515ba19e211283ec5851da61fe47c28773113641f2468c37d0e56022c36386fb0732299c58682470996161451885a5239623444228843109228dc4188f850cbe0cb419887430d362c3c8678aff0b8a2c2c2a586c509de2bec1ee80a323c9433e21291c29fff1d947ff90cf02a63da457950cf81161d947c8870309ca433c37d870116e228545b285d115e615742a585ab226a0d648ad8e9f23b729441a88ac0a19f433c31d8b7115e6161439c913506b229444d68f310c86456c5608d77111e20fc8de91cb23322d142d291411669456e1ac908b226a0c1c789816923093ffe04587651f221cac3638fff22b6078c7b48b7116ca0a2426585850dce29447a38349188a2b0444a8295231b21ec2ec8b78a2b71c0c2728fff0aba1d948958b71142a2d942e8854b0b563abc1c58a82a2571bec839c75d0ebe19f42e74fff81161d947c887011ffe0484761886316e22b042c28347052a0a2452882451aee33244474fff8e021d94867907307163ffa867c63b142941ce3b287011ffe022c7c886c720e63c541a387f91f0a1dcc44d863b16e2161483ec7470c3a45ba839c70122962b0414d830706d20bb41e5828902d246ba7ffc63b15053e4658b8f698df618ea58cc16f1dcd)) (q (ReplayFast.packedGroup 6 0x1c3473184250dc21b6c90992230cea3394327872b0bb21b0435089b713662bbc7a78ed7243e211419e834f03a220748678a4d0482197c7028b7316613d3e2d285af1e9e2842913c70d1cc61b8436d921324463394327872b0bb21b041a18747112e484453f470d8db62c4c350870ca423091c8674e63a4221b6c50892270d42398a913c6db1681484690886db17e22d02908d211244a132c36d92210dc2484c9118ce50c9e1b042b5877311321d1c1a1870f1625489636d86a10c760e7c57752238b0a2d52910c5ab16c1487e3f485851891466e8cd8570a43b12f421586770cba1b8435286a31ffa06928c9c4bd085619dc3f884a323263ff47ff51298ca219bc39685d9084244a290dc4cb07be160c27849239246394a78dc59708dd3c4e396866d084221643fb88a51e360ca23bdc4230b06132c32883df0e5a176490088291776211442181d1103a21644188bb708a6114433384f10452106c06781330ef51fb63e387ec86ab1a847898307072605a41aa52198cfa485e1cc875ca37b3e945b6515ba2b646f290ac6db14fd0d561aa8520a4271b7c36d8b80a4231b8436d8b54a41f16ac5ec420984120c641414e638b962e7a672c6db16ea003c3708b508413165c1b480a304120634083828284130da40f281e704110476731811d19c946be341864a97fb0e6c31d435586aa44d48d74601860e180206ac0d5017521d62d48bfd10e948367938faaa4171b64390448b815a122a12cc25908a51dee3bd860ca40320a482a8f78a3ff165c77351fd886a17042bf51fb8de61c8a6d7c3e71b5d47ce2aa85cea31f02348c751f18b8640025eec6d717b947b61cd87a2a3cb0c4437a8720a3a7046c18782eea3871b5c43b51a383ea0bc28d0c4d10aaa15028cfc0d7227e19dc060519da4022e043b38b82a32f196c8c6c6d70e91461601f804b01ae17e28c0c367131945ee21584bd08dd456608586e105a9453626685a7050d40d681a888ea153194c8c8808f04c1420e2c08512a0cb039c81950598846216282bc34706862a7281ac72f233d233639988cc9d171b447454f038e6e3c0a137c6eb04dd33a62cb8ce89ef31b447bc4fff8cba47925dbc6d1176d3c8e3298f2289570bdc255495d80a225724d1c59f06f2198c4d14fe7817e035c0e94fc1851224da7cdc4bd09453e461b88be69eff0d1452c436b8dbe0dac3a648638df20e6c4314f5581ce3e6a797c2470651339637e8ce49e5705c48cb4eef9dc63d047774f258f36406a790c677094d165633685949cd719dc7354eef9e4215c2731c5c720c9313662687569c9732bc2d6920e9bff3f7c8c38437095137ae1ee85129b773e1445487f90ee613342d487570c4615c2310cf8511521fd426685a90c4221ea6c8c76516ad33de32d8f8c99cb0ffc2a3485f8cee217a657c66d0b5a1d5a137c66d0b661d5a132c26504de192a104c169041201d2653c0eb22e92f6e0568bda8863026c218847498a302b42dc8da897d310bc2cb9158965b10d42bf4ab9848e26e2435c5dd10d526f633b914091a3006c46847b78f6e076a4dcc3291efe1d1a4cdc9c7120f1d944df435786ae1ac431d48d180ca043244fc5630a8521ae26c8e6283bb2254447887b107e392a0edc1db00a6077242fc4bd1ec91e0e3c18af0823b04742b147d1848e2fa23c1c76515e5188631087568d8f0d9c44f4595884237fa1adcbf115fd0a5e4bc82f084bb217c49541f18dfe474a045c6610b29003e14b81f10dca1cb400786c70f06132c04587d10bb221ac2c085a111a20ab41ad83df0ca209743e88651084617643968a5f0cde0a245178243233a33da1adcadd02a629bc50085b11f1e3bbc2b5425d86b644d412091991e5a211433781d104b923462d085d90e5a21dc36f8a8d153e0d6c328824114ba19bc796486b801e234404547d186e20fec2d08aeb165a054c53e8a0d233216c43b988a71f1d022e3c181f10dca022c007829715aa054c4ff8a670b623e3c4508f4110523d4c57d4783852e003c045878306e23f04007829701161e0c1b88ae9133a266c1c983fb02de0f2c1878f968f072c34362c15f15a918061cb87e0852f1b1c00781f10dca21ac14b86c5120e16844dc89bd0bb21604265872d0f060a5443d87d10fea215c4178ab920a218041448a3e95731cb426585d910f6210c193917b1ea91e0e007886b0d8e07c437286c5120e16844dc89bd153e297432884230bb21cb4363866f048e1e0c433870710ae2eda4decab9165a26f41c68a7c937b0a548d049b9801e21ac14b896f86e21b7c519490790d6003c468829691cb198c3a747758ca61dd2435c00f0b3221ac468c37107f52216854832e90d7003c2cc81f10116196c5878459152e1d3c1bc8a370ca61dd41c787dd82aa27fa22cc37708b11b1600782970d8a07c23bac295068a414410090a88d8b2da432d825f156a1b14847828914911b161c68a7a8c030f7c82c8bb6852f022c58684cb03e2003c3638601052d10a639686c4852f022c586800f0852168457d81f10eea1f7458585a9052d1f760458a97052a003c21485a115f6108c2c084cb03e21b9439686c7161e176432883df10d621ec0e8881d10863de45db845308a220a490581fb0402182404784af0b4a2bfc51b8b11232e329a3bac00f0e27196c12f46c58bb6199c82b4429801e022c32d84cb03e2) (ReplayFast.packedGroup 6 0x133e1ca86a10c7502461ec8b831a2e2e042b28357136e26cc21f858702ae056c79e8091230e1f6a048c3d917060e5468b8b810b0e0d644d989b702ae056c79e843d06ae29340488e8506a22af4104897d112218fc357875c81230d5c526809107b22e0c1ca85651a2e2e042c38359211626cc4db815702b63cf4211843f074e10f40b781750b4613947a884cf06a222441048abc899f38a46ec812f03c21ee47f280ff01fa35dc267906a91230d5c526835120a62af23edc39506b2422c68b8b81087a0d5c52689b7136635646a885a306a23d4455e877b8412414a1ecc3d90b62380a1ecc753087a0d5c526877b17020f643ed858102ea3e6c4478d77157a082414e82d1233a0c1c58947db8ef60f641ab8a4d170226cc4db815702b63cf40a987db0672244c448834f07262c4a489c6cb16e922461ab8a4d1702195c50887530aca1ce462a8b31229e29fc5a085d3172e22421ecc75306b20f623edc77b17021f6c14e898c8fb729fc337833b0c9218fc12089b71366055c0ad908b005a1dec1ab8a4d1702195c0a98a110ea61cbc2b2843d16ea17644c68fef16aa488c4898f2d1d622d043ed8b30931b2dd4845843d06ae293455e820f06a20804729477b86ae29341b3877b16ea26c44c68be716aa480459849b196ea080489c477b887a0d5c52689b5136216042d0859f1f362cc45aa881b0cb22dd436883df240248543bd4f9b907e22742b6856b0c461a543ab443d887a29fa2fbc6690bed10f621e8b13070a380e0a98a10887b054c508843d17060e4453f443d86fa10f41ac905e887b18fc7a44361884a380a1abcb7506c60d5c89a8b13233a198c21e8b310ca21d2c3a786dd0b023be45aa81fb22f209821abc361072a0d5a795c5a50b5e43dc5a04361887a2cc432883611702057c331898d0e9e2db45aa85811f9a3be21b0cb1302a628441b08abd087a2cc432886d3069a057c5b68c551957169482d9220887b093421e82a1170510f621e8f53170110f6144876716250f668ce8b1287a301fc016436186c246e45c1436186c226dc32f835d13663e6c0af8b6d19560df414e8209049a1ce40a9815b02ae45145088f3d0b620f445a08e6b040e3cac77643d196622db4211820908f619b421e83d107b21afc3718757189a22845aa8f410216420c2b643618cea19cc5c18b7b02be054c5b68361226a2c4a7cdc65f136e26cc70243618cce1ba450885b104120e247cd875715de22847a090cf06c21d342cdc5811d2615b45aa84230b362cc2867c75323393e6e33383890dd216c43ab88a11e821fec19e8341068629345c089a317ea2d544148b3091cb1cdc8d6436f86de23927b6cf651ecf47d45084f65871629fa79ac38d14fd3c6e19e86d506ce0de45778a4d20a20a54122865304021fdc3fa87f903a20c0c3f28773215217b41608b4109da2f12310d051052a188276ac209007a00ec1694601853618023b0c3990ec13b0e2e7875a99cb0e647614c059bba13b47464b7388563e6a20dc73116e50826104800f08351b861c291628dbf19d47b2441b88361b8436f82090ed61c3c58347b58f6a15c25b9c5af13e7109490887f7108a27cc76a46df8dbe1b845ab49f38d3a15c23dac8490f6a06a2489c72b22b5235e217865d1e351f4639887d0905711bc0c58472903b4544344441b8dc2106c104870d801e2d6236dc38d13e51b061098f348c1b19dc2514595826e0344489452191ae12e220dc209001e106a279c1d1176d114e09a81e11eda0bfa20dc6df0dc22d5c3b2820886ab217c8c891e101b61512166ceb1032e36fa08ec5c7023909be0bc846e84131c3436d8209170509662d7921e8413096435286a30db62dcc10482cd04de2d048a78241085612f45268b130cba3394909864f0dc21b0453f866f06aa0df41cb839323262bbc2d283490eae487434b846f0b0226e21aac6a10db6197425e842b0cee14841aa8f6710bd0d563508ec30d4a1a8c25384a3039a44fa137c6db14fe1b6c5b98209059a484c20d8a4d162619b41aa8aef06920914354838d04de1d5c5b086970c020ca450887f7015a48321aac6db16e60d54589441b8db6096435385a50b5a1ebc5b642cd8db60b3212cc6db04b20b365b982891625096690986db0dc22d54598858916e62c4c672864f0d82293412c90cf0e8d09860af8b6c84b31b6c52686e116aa339459883df24261624327872b0bb2225c0e8881d1ef22edc90a81fd04b2106c2118b6d180a1b6c3708ce50bb2484c395864f112e2d54598858907be29340e88f7904b22d045db881d242a07f420d842316da07ec44a88310606114c5b98b1304c2024427980f7060e0b32279c6db16e62c4c4d889b50dc22d5436084f309e21074264855116c204e409b8b19060e388a229c6db16e60da4589441b903a216422884530cce106c067860d105612e212cc81d084209642ca52158c56096276cc2431db11dc61c7832c84131b6c5b98b13136626dc3708b5511421dc47718ce52426193c36092150e8e488c2c48b6d1662057c1048aef02aa2934508838f10e5485636d8b731626484c1448a4d219f0d241aa8aee9cc70a245264c058692398a5b9c70d0db61b7c8ce470da4261b6c3508b73244a1c341a18b6d180a28441c08fa5168229fc0568671236e3d3e90687f69cc7057c5774b738db61b845aa9215244e))) (q (q (ReplayFast.packedGroup 6 0x16041b08a1106ea0244577833517060ffc55e82951ded0ffe3488b1306d208244db89b323923e5a1abc691162602e45b681a90b262d542c0836114220dd40488aef10f2398a19ac0b90df646f20d4c361142202e45b681a917060d5c19a81a9170629fc337836114220244577824706ea02e45b687570d2e1bac5d48b610fee3b9c7938d4516810cd60d4869116260d84508809115de0dd44508ee310e6398a0d4ca7f06c228441ba80b916da0cd43d983ff168202b48998b610b6a06a405c8b6d07fe2d0453f836114220dd4087859b0fee3c9c26d459b8df6024457782471e2a0cb455e834319ca2c4a26dc36114220244577824706ea351221bc6e90ead0ffe8fe86af23790dd60488f6515dd0d8605c815516d909862cc885a817302e41b08b810c422d5419a87732332247208ec4cb192d02e61b08b81017233dc5aa40b984c22e0c2cd809115de2c4c1c1836117021cc427284cb023a02e41bc8377149a2af482882950daa1fd44c6887a8173166c272811d04c22e0c2d68b410b6228442d28b13099613941ba8b6106c22e040488aef0e6226dc4d98701024229fc05c8b7b0bb60ffc2a085631f2a233455e82950daa20cc7e343ff86c22e043538a32823b09845c185ad168216c450885a506ea2d844db89b30dd22dec05cc3ff1dfa19ec08e84db086e02e4256459b81222bbc1308b8316260e0c310859b16a918861b08cf71701166e1b08b81066a1dcc4148b310cc219142d08abd0e9e3c6c5ba437584c22e0c1b08b81066a1dcc2d483750b3629321bac261170616a41b08b81066a1dcc3108375162518860488aef04c22e0c1c183611702196c37587310736097c3108abc86eb0dd4598882922762d521bac3611f222e02130c3611702196c1304317848e351441b8ed284c30d845c08317149a1a340488aef0e620cd43b98375157a0a541308627084610945988b4117da218c5aa8a7f1626132c7e387f510f61b8c5cf85a50b37166c8024261862e29341b08b81066a1dcc1308b4112fa2d8415989b092fb0d845c083350ee645344b7c581200909865f8826116c2133419a8773244215c2431c36117023ccc3509218862f1a341b08b8101222bbc122831716263ba455e8295068a26344318b4112de1fd41974863862e2c4c1b08b81066a1dcc4be8b6110c626c6508917d0b5e2d542cd86dd0e9125f61b08b81066a1dcc8a68581184d25be0488aef0e6219f45f88b61099a21ec3719216923b3e44598431781222bbc122834112de18742128b41062e18cc5088ed312fa1fdc1048303157a24745ba498d8bb22dd24bec36117020cd43b98bf10e9248842cd496f86c22e0419a877323ea2844655896f0ae2216c26586dd16a925be1b08b81066a1dcc655859a8d1b0d845c0839b84be3e3455e86d516a9026e04d847686c30d8458986911ece0244577836116260e04348839b16620d0c39883350ee632ac4be85810e8225bc526824519ba1fdc3468b4123c61a648b18a7e92fb0d0c77f8efa92df0244577836116261a441cd8b310e620cd43b985810e8247845a084250b5e15c434c89f314fd1a4639d919c86c30a24526870f01222bbc5c18f3506c2161c59892230b022e0c32b809115de0d2434890511da22af2348c09115de09143fb8f8511521a345a084250cda1a44657468d86060244577824521522dd21b0cb8301222bbc1a483350ee60d845a0868d0c46108c5988a7f071a21cc3fb8eff1e4e16947d580a70fe11a3632b8349048a15bc2b6868d0d3a1d544dc49138d321a2c349869b0c351f460488aef06860d247318b128737024457787d106860d24589839b14991f462c38423066a1dcc48987d11421244e2c3865501222bbc4898747111e3bc44b7869d099a2d842e486f90ebe29fc1be8f2e92df161c21183350ee615a42d2896f16c21be41d1875e92df0cd43b9914d0c662d021cdc96f1422161c19a877307362d048a6886316c10e6e1cd909092df108c19a877323322d544d18b810b0e1f46907856d16c216942d786f9173e2d02267c7d114fd10f62ee861686af16e42db8b411dce2d8219ac43d17020d5c58983350ff202445778375157a3f1c53f443d86ae2c4c0488aef0ff20d0c21e873b233a3db4196443d81222bbc1238a7e87b3161c3a3435794fe0244577870f17060e343fc8289149a414455e896f10e62e0219aca4d14fe1fe40488aef068246da18bc09115de0e04130c6331421048e2ce835481230984048836717020d7c55e86cf067a0d5c526865707b22e0c26781531422048c62a8b31066a26cc4db815702b63cf4397843d0e72453c5a08b9714fe2f6c8b141239e561be4910409186ae293426783d9170602448898b810cae10f458983171972054c50881570e5e29fc8b18b412312123c88f8f8b024622466cb8e290fb7064470044cf87b20e7c5c1434b9b1e06446fe431786ae29341a5834f157a41d45c0409181222cc41ec8b831a2e2e041ca89b71366055c0ad8359211600b43ed84cf112205d44c6839506b2422c1ab8209053a0b54168831704152246845843d06ae2934742825b2306396a3edd08b136e26cc2c092231ea20f9c3ed8513021626323edc2091319133e1ac8d1717020e5421e8357149a133c3ed8351157a0a744be8d5902e222424bec29d06b205d4448c30705a11f6e74281791aa1) (ReplayFast.packedGroup 6 0x25fc58989989077036c1388df48f4f05dc189455192560c4c85c80db107511565d58cbf08963312189c3a706262b1a1ebc92b10461ab432186bb0c62428c85c83d704ee2ea411d8f770f4e052c09f8c1f1a4a0bd461d83a5031e402c27284eb16a90f5e1bd845517050c4e411892b11be4374189830b07ae20ec2a889e90a1120ee495830b10461ab431c86410d7218c42ee871b15ea1a1c026804b00a2245c4ed8901126a129c2a18fc712fe26648d987f68aa324ac61385098c6200545c84455910233621ebc2f707ae0e9c06f828b06f628745298a59145628d41bf82470c9e1b2c44082c10a12160422a43d7818a1c0c1d386ad0d761acc2ee86a504ae0dec5c1834f19b231bc38d80351996037c06b80e3188e2f5c6628961026e010c20c8c8b0442154441d851709060f5c66048df91be01a453f48e19fb22e1246fc3a71256237c12b8df491bf0e9c49586430c62238401e806b11be09dc1ae80151eed2386470892b17160c2c8a189e90ed6278a5c5c3631f312bd618a904094ff018c8a148e191c2237c8a149d984660872495caf514fe276486486430d7618c43528be712560b3c5c58b1b163e255c54e8c6b01d23cf45c98c6f040228f404c827697272a744ab86390c8218c482b835115b6451451e4b8f987a310c15a8c469717295c62183b5188d295e1db8a5692572e2c1b18b8b14fe24aa5c5ca7f13b21aec3528b8b06f605cc1694b8d845e25825c5ca7f21921ab435d833322860bb403491aa95eb17742f0909d15e92e0e58f8a59159a2bdc1a08b8318dd2bd65f3813d14fe1ab435d81b505d92a46038807303d129fe53f86ad0d762a441e182ec94ff29fc35686bb07760bb4548c5dd0bc22a42576c3dd0a212a46146821c94ff276486486bb0d4a0b3c5f3828914fe237c5158a9118d529fe5f386431e6227641d390c914fe31ac01d8a9182763e5a53fc6a513b21aec1678823159a2a4c1a48cd918de311c64e8687044e3314068845293b300f486486ad0c72190435d86310bc22f9c11a820b0512258417689d9024245141d24a578772327252ac6ad0d4a1c82411c6ad0d4a181c548871f104527862f0803d046a3e8c10545358bba177c29a8404836b037c0da49d98bba178484e8be70d5a1aec35290cd075e0b441ff836493a331a42f38c909047208c5c585dd13a22a4430389e090472a4430385dd13b2208c5c789e193c229fa526c503226127864f090ae90472a445c68609158e1ab435d85dd0bc21a9414682890416258452a82ed07260eec57a82cf0692208c52649e197ce05048648f9693b3276430489e094ab295c3048a5495230bdc5c685dd172630cc1838289149a2a445bc8cab0c122bb464b8a549957295c57a8c9786a20af2619cac717272e343038631184e00545c94c278d4a077c5fac91112b12e4e3038b918c7218c434480e30f212e3630386ad0c7218c42ee86a5171a27a44f28b910c122e4c34485ff0e3e038c7f04be78bba178484e8ff297b742d461e492b850a24aa5d4c28512c1214e318885297072e341008a588beb1bb42fa4b81806a089c7e4409b8c8218c404d4b7b8bc2177c8494b758c721904318914496db2a741008c86830b06142374b61846625823a7c5dd0e9d2d568988d0092571ab435d85dd0bc2087417683ff07490ebe2f0826b230506d60da81e8857b0a543698245040224ac1d782bc96831a943918b31a15e024258ec0ed21bd2c4e2ee85df08f602b41f9840917c52bbe15b82b91cad2b2e3868090958f467458b4abd9ff20242548c643078a3cc253fca7f163a1dac5c84a7f8c122c6c3b58b8c949b2b2c5628609158d2846104905d1d1127ce0078d9093bb003c58349b5801e02424d8c76716ad26363748e4a8dc71344371497d8ed21d9c4ee491d8aaa1c72489c3711f262fd41f648cd8c2a01d2462c6a10d4e1eca445cec51b7e120c76048738df213643d94375886a0dd2435c67700a2012c2158f748def19e437b91be90c71b5c619485b8cee18d42488688906f18448e348338cae3b623e8c03d118902f627480bc84ff090c13f47b3809a01442a3477789b21cdc35f886b0e9f177c20146e38db23baa34bc76b01211a461c791571f1d069e1c881a68d1b1bd43ea462780f22a42312c42b08c60f3c25346219d1e377c2758e9c8bef3f1c3bb91068b37469c34745918b5e1094123857122ca2112279c6eb1b75136e35786bd099f0e5c8e943ff85da0704178439b89a6164c8fe43758cfa12b2198c5a9099a36ec7778331114218943ab43618cb616421abc4f311490cd6772887285830a5436789b883531bac2db875681731bb42fb409181722db40488aef06c228441ba81a9170216648028a4d16ea194c19a835716620e6c14a86d320a208043fb87f503a21f9474585ed05822d541ee80f70dba222a1cdc0b916da06a45c08599157a0ddc89c435783522e0405c8b6d0b3240145268b750ca60d84508837501222bbc3308be70c8a10bc1cd8abd20a208043fb817703a2413a19ac33d068a44e20d4c33516c206a45f88356835302e45b681a90b2e0d845088b4107fe2e0c53f8b3106ea0244577824722522dd21ffc0b916da0cd48bf8b60866b02e45b681a90b2e2cc42c98b550b020d845088375066a2d043e886550d9a024457787471226133c447433581722db40d4859316aa)) (q (ReplayFast.packedGroup 6 0x313c10b82b702da32fa10bc23f189e021407b86410d721aec31885e10bbe1a9410b8bad0f4a31d416984b9197e3e6412d88c9118e05bc8498cfd0a2611dc5138a250b06288a3d2c08501ee29fa25cc23f0971085e10b823f810a329409880f7047e03340648bad17be29fc01c81770096128458e8c6b19fe30b45ba81951ea908fe0428ca507720214652813103c2021465280f7017606de53f8c7481771eec7b58131044e0ae417f408581763f942f08085175a00e403f8df902ee31d465f82bb02d6313c09780fb01ca039c79e804d185904fe4be894e810b1fb405d8c09010a2f7c03c809304ae04fc071823b058e31d412d823f197d02163f681b701763f9402587c9010a31d43d28c4f025e404c07d825704b6039465f8f3d078a23fa3f6c0cd018e313c5ef87a5828e0f240d68f8a836f0ab48518c75057632fc0db80cd097305b462741b7827e038c05d8c090d5a18e425c809300f22f7c2508cff0eb605843aa81b689730ab48518c75027e1a1c6808229104a00cc10084b9024a052c67c883b0e0e183a25cc2ad214631d415d8cbf078a04fc11d868704023404114882500663ddc381816d189e04bc30789a90fd908fe1e28290830b11ec25c413f81761f141188c91093e30240c28bdf047e2eb403c813f189e024c12b82c70f4a31d209fc18517be08fc5d6807901761f141188c91093e011c09f8c09006604bc5298c7504421df43dd81d9032e336c58d82dd185908fe11d80db047e0f141388290847f17846fc8c750462324405d87c5197e3ea412b807f0c8218c41379186830b02ec3e282311922127c7f2804b0f9231d40c28c4f025e08fc01c807d1e7a03940c58cbf0fa30aec07d418b8c8218c4138818b08de3f7a11fc231192202ec3e2849f0f9231d40c28c4f18122eb411f8cbf078a1f4412b8ec9058a239e0bd8cfc8fa3035c6fa47c9809608ec05d85e1007a428c1058df9055a095c5d69013024e2c74616418581761f141188c9118ea06145d687a582da32fc11fc25b1f5106160c18185047e32fa24fccf30bc2032c06780d117be2eb462781831bf2061465f8c75047f095c7d440bb817608c61188960842f05ac627413f8bba04fc67941b7a1fa336a09fc419218e206467c40d58eba058205dcc910d5a18e43d282dd19b628ac16e8cdb0f921ae435d86b30bba177c05d812f0266313c67c88e7036e43cc677802101aa206468040d5843203545ef40bb85ba336c3e480330bc22e0c3e880bb1a022c4c52c813f03da31d401e821517be031c5c54215809a2c7209fc215042e2f7c2f881cd0182127c67740bb97060b7466d813f009a1f2411f8b9118ea07b410a8bdf039a443405d4b91847e00f403a4b8b9bf22eb23e8c5e100aa08841128c751a020ebc6fc86870fa22eb25c1c13f009a2e0c11089e118e92e0e06282dd19b6011c3e485dd0ef22c4c68090b721ba1c6c63a8cf903da106410a8cf301b22f7a3d2c7a50d5a1aec61682f51636435a5bac5170bba177c28e840519dd2c6e1df8b1b17be2db606b90fc96ab3efc6274b1b831e06447f48c4e94b3011c1128778904b011c0228c9105c230b23e8c0f7197e20943dc808f0c621a943a58fd7189e051c1e480df0fa2428c7bb8f9918ea096c15d88c920811f4606f814719e61aec352830b05aa29643e88cef16c212e423d848317be06cc5cb47eda18a1044071881119dd0c0618087ed04052c4e41d8411153b14d46774a7f8d761a941d782d12199296618a90c6830b190431881851fbd294e1638257012528f603c85dd0bbe445423d8487080633ba51ac1511e7928ae67f87630eaa0582510c03b0bc2177c04280eb005921b6778886c943b154457b8f7f1599255e46f8d029187230c629492b8476190435c86310d4a11d428780db1e2d245e208840f1a49117e2ef845e91bf347c2f88c94918731042f88c669077105c20e8cf8904733bc2f38c788f4f2f6c63341b983723efa2a5c7d904c51426791854b20a105860b083d78d4a18c43a4817b0e950c5611e843c862718c431c8688858f17848c142c5975a1134679416182c22c5c49582c5047e17741888616858b05844958823058a0b1c58f8307078a0c4c66c42c79256208c32182c7062a0c1c1e28cd91e62154218ac2c702c224ac4118b1b147a0c548518b6c862b0c5449542c782c218e43208631051225644ab914512560b1c18ac30b158d0b1e0b08adb12b224ac411905719b205dc18a42c592560b1c1e283d712560b1c1e2816110460b148518c8716362a741008a3d12b200ec5ba43d792560b1c162816112b2061c18ac50907ad0b1e1638171062915467e9835106922a4a18ac8231256428c6438cd902c2190c3188bc104ee096c51e8a5914563cc47e842c7904633640b0892b0c8618c418382c7190e0c545e0827704b628f218ac95921310c4e8518a211599058618a816113d20c4c49586310aa2036c57a455182c224ac1858acd21ba0c4c1d388230aa2288441d8cd88aa305844f4909906250586189817102c10c561d38ac682c30c4c1d3892b02c220ec189803910461aec2f086a519b20d341a1834f062a37e416a43158c7219043188a93122e45145154161862600e449586430aa205843d3905f21720b7438d8315047e00e435686390c821ae42ee80db0d0e123c3c888111186129c4ed89010a86) (q (ReplayFast.packedGroup 6 0x5821dec04f0d5a1aec1e182f485ff019c35d85e10d4a0b44106827b98d6243210cc6b90d4a143c0a4803f1f2e12540f441ab81c2052401f804d03563e5c0f441af88f6480a09ccbb1090e2efa06ac5dd08f626046298483090e315c63185df07d210fc24f8b9d224e1e243cd913109ca117c35c86a501aa2fec287901b2206308206ac49f2262117c5268c5b173a031c01882190d0e319a059c085007e1ae431885dd0bc2177c35281af0166314c02889811ffa0fa421f80d508be127c24984bf173a318c8938ff5033e068c3c48c2118963dac29a8c5b2052343416e810902e63e641078c4300ea311c3a89205171e04e410f82fe81ab177c1f48ffd0bba24ec4c08051014e18e432086b90d4a12a4855853b1842035484c907681ab10fc27286410c622e7423a91270a0e1e247928bfa816702142ef827b093e44c41f4843f0ec62ec40638079224e1e1451d80b30f121e6c7fa818f09ca03843c98c2f027a05a460880d503d2337c1e083bd1952330409882b701fd1e4e89387890f36406c0b48c108ec7177c1f485318bba13de25e8980892b053c51a427b8f4a02120d7c0850a62125427b8763035e06060be81810f2506be27b87630c820fc431c80a7094e17740d78ce10f96051c06f881912ae325413d8a72903300fc78247cb8c820fc431c80a7094e32b460a8d1f007e1ab435d85dd0d4a29fc63e82d305722a9c552890911be18241178aa914721c8a0d7cc150c8218e405384a70d7617742f086a5078642744ab81af195a29fc63e82d305722a9a0d7c0df035e3efa3b1c6b90bbe1a9422f80e122620fa4272843f0ec6449c7fa87890f0a063c3cd8a3b1c1e05a4287814903d203541e483c31816328453f810518e50356356863906fa0e4406a47ab824e41923b1c0a7093e117c1f886ad0c72190435c87ab225a06ac0d881af095a2efc3b182c48f57127c5e0845f177a177c1f4913101c21ab432186bb0c62178435287ab02d205b448983c914fe42245d58fef0e3e2e9c63587450e122b223d5c6b90d4a07a40b481490a1d13de34387a4892b177c62b845f093e44c41f48b9d087e00c403c80c7012a1e243c28a3b01661a1c3cd84e50086319c208821918b629345fd901b18421254621813104561df224ac2e1188209ec16e8c4a843310443e580430d721a942a484950a1e310c85f8c3d045213dc61082dd05c2312c10c8c408a63021429887ab18be1fb62ef83eb0b3a0fa23d5c7ab01091f261a487468f5712bc3d2c16b02de1e4a298c3f1095e103404285810a6205ac3c9c6410c62177c23a83e88a6314c40658b9d00f2113425a80948a6316043208639014e12bc25386310d4a05dc3a88b4302ee1d1462344b98e16024224fc5df22a911666948d0b0a3a30da162c1610d5a1ae42ee89810a8e3eda07dc13d223103a602680ed07a1023e3c98092810b02146068175010a303407d80e90276127c047821700761ae43528cfd0a162dec22c40fb893e023c10b86410d7218c435280fb097233f428587c90ea23ebc858846e842f1ab435c8101809a01442a1408f893e023c2ee90ab0a6233bc6168101009e32443d28c4f042e1eac68085f1058a22fa3d5c101009e019c24f808f0a621ab435d85dd0c2e1c6c17847a5810a05a46064459807618c479e810d013611647d74101893e023c29881010f4a2f9a080c631093e023c2988c2d01f61a943e48751197e12e467e8085181a051401d86410bc2177c7d7846f013611dc016817d01ba028c2b180e50202313c03a820f0e061e4410b821f18ea329415a87aa8f9302140b98c0c8f6f3f6c5be47a581f60214606803b02063cf404d85dd103218e43188689103a13042fc449f811e021460685dd058a0d9424f8c910f4a42ac0a28cef1fe6206468085f10f9212e42af81030f6d1f2604787a5215633bc24f8c91010a30341628365028a3fcc2ee88191a0217c4616804b00c622fc2b08bdf03220c445aa47a5810a30341628365185a00ec67c87a516f601440b48cef189e146410b8a088f6f021460680fb00763cf404d8cfd0c621774352874916d62cbc2c38b7c893f021460682c5011e013c25c87a5028a127a3d2c085181a03ec67e86410d7218c4352850b0f4a313c0be817f08ee1d447d747a58d4a1ae40428c0d058a0d9461680fb0a1633e467e808f0c62177410b8a07141628242c185191402222467744b9810a303401d8b7a893f1ab431c85d1093e0b6c3ae449f8d5a1a944b082330e3e1582162c08f010a303401d86ad0d7603ac0a881c91f423cf211fc1450ac1085e0428c0d032206dc5ef420381d23cf20dfc631212d023e0428c0d011e05c45d6408f810a30340db8bdf0c821ae407d857f19fa33fc31886a5011e11dc0b98169197e1d446278faf033228f40858a3b1f3248143db41b7809628820c2c5dd0bbe101207dc08502ea3032042c0fb010a329407b8227036d03ee0428be7042e33cc0428ca5026200cc026823f030a1e7424f81bf17be010c3bc8c090f8a1e9463a82b901f60394005820307a22eb4893825b058a239c65f43d18bc2177c01c83d0837f06fc247449f818a032c06780d117be2eb4627807d2075061610b87c7030a127c5c68c90830b00cc10b8cf3047e021465281311ede012467788150bba177c0c28402847f10642068a9d19f1085e0428ca5047e) (ReplayFast.packedGroup 6 0x30243dc81e103b2063c0d8895f087e1e3c400858b0aca16343568639020a1d9c3b58161012247cc3ad4105810a0164318886512be19040d584bd08e9034e04280590c6221944af8641035614c423a40058c62021402c886512be19040d584750bba0bfc082800509ee2ec2002c2ff020a072c059812f010a0164318886512be19040d584750d0e10fc89884e5007e449c04a8077000a002481983a92242034c02680ed1e79034e2ee80d3077a2f1a1d4c059010a0ea45f190ab17e50ea62ee83bd0942343a17fc08500b218c4432895f0c8206ac23a8687087e44c427280b3007e2f048938bf70096128458e8d2f224230ea082c049016604bc0198631010a0164432895f0c8206ac23a80e3087e44c4272803f0822072c3d5877920663f9400480ff012a0ab45cd90cd009a2e842fc8105174d072e318808500b221944af8641035611d4071803f045608940e58ba71e0e2e920e5c08500b218c4432895f0c8206ac23a8687087e02cc7648257058e0bfa0d8c08500b218c44328a4d12be19040d584750d0e10fc89884e50166306c5de8d2d036204bc0668d0b009210440e580951d92002412b8b8d20660b1c3f541cb810a01644328631149a257c32081ab08ea1a1c69681b11a1610440598bbd019a306c0978033226213943c48c090f3644443dc8a59203608ac0f08c37039632ca0d8c08500b221940d58bbd0c62257c3208475087e17744c083bd215614d423d8bef1a5230dc0cf8ff4835705dc06d85e11bf2021424f8059149a02cc01f86390c821aec35282d5035606c48c285f9058a01340278051094e0ea41d98c2f178e30946148483057624221d9c0b3025e021402c886512be10fc89884e501ce406c810879d0f423f940c887c710021ee45f78bcd17a22f5c7d4858d069e07821d4c0b3058a021489884e517ca30c40c890228363021402c913109ca06ac059812f0bc237e45268c6b01fe3f943dc80db093e0ea406882c5036201f481b81da8753021402c913109ca06ac059812f0bc237e45268c6b01fe3f943dc8a5703c106c665683b3198906ae0428059149a17846fc81ab01b6127c059803f182a301c06881b1009a050429a85f900ea3044601821f0092103409a83b31f9106c60428059149a2fe45f380b30252021402c8a4d093e305406d895f087e00fc8c285f9178601440c88c11081a06c202cc0850fda0162101c5e11bf21faa0e5c2e10fd60ebc64583a905ba323a06cc76305c242ca057c04d0405016604286b90bbe1a941f5850f02e201642ef808507d21904318868708e901660598085007e1ab435c86bb0bba1a94189849f2262143c084878b009a02bc02c80c5019a01d45ca83bd171a08ec0e582ec80b3021401f8313093e1ae435291310a1e040c3c580af0bbe1784026802d00ee0fa421f80b30bba036402c813708d62fac5dc90bf05c20ef404a8c8119323eec3c481ed23890366042803f0626127c35c86a52262143c081878b015e177c2f0804d005a01dc1f4843f09ca06dc24a8bf717d62e541b2841d012a145c06c854c8397072c27d853c815f021418991310d721a9428781030bbe178401f878b009a00b403b83e9087e3434272849f016617740b98f9902a2083c1b2851705fe02bc27b87a4815f117c06480430f26449c3c487850efa28ec09b846b05ba0b846738c99032e02ba3c9c45f17822ee45d081370f951e2e042831322621ae4352850f1a1a177c1f4849f0c8617843c58793041e05cc7f84793816603242ee8085216224ec3d28793216644c4272849f08be1f045e08bb917362ec45d085190f9708a43bf47c1810a127c22f80b30192177c1f4843f224e1e2417f877c8f1717740428313216224ec89886b90d4a143c68684e5093e02cc2f081b702e61e2c7cc820e8f4b245c683841d1a251e4e09b812918691e2e22f90b317ee2fac5e68b95178e2f8c20e81370452033428c877e8ec701240238c9288d704dc09a8cb088bf00d40188ba085ff087c4b087ea858b034486d41b19786304460a84830f8106ae019803517fd06065a9860916a103860078aaa81ab34948708d1281a730ec2088c2e816702cc04280d501a62f2206cc78b1079034e06985df07d20364025803f097a125406040d38096190431885df06260fac18a80e107d242b42ad886508ea034c82040e18bbe0fa421f83150e060fac27290ad18ae012c35686310d4a316c390841901ae24ac820846b024a2e742a980cf1f4d0356042803f0bba03545269131215a0bfc0d880e10aaa24ec16240e1836203845268149007e331c0c081ab03d106068568180877b125c4c042ff8d0e06c206ac08505fe190435c86310bbe1a9489883e92052167406a42ffa2621ae4352845f02d2143a162c14901c21ab435281ab03d20b142fc871f0302331a162c5dd0096013c5f18bf717a217c44d741ab82920f247cb83c705fd0606159816103c62af206ac17d08e902ce04280b301aa021489880850356060435c86a5036205bc28742199a3e120c68941b18c62177c1f4864110ca05ac23a41ab810a00fc32086b90d4a117c07081690a1e05240d5912d02da07a45bd83c905fd06ae35c845f0d4a143c0d5847b029217744c086ad036216941628547200215820d8c4e50d72117c352850f035603840a48219077a07a40c781b11872402c60e4507957a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf475d84831d6d00f624384851d6500e6249874e8017002c0b8800b006200141ee86b90d4a05ac0bb817917f6317c28984ed0062311c5fd800b000a0f7435d85e10d4a37e401c8c3d05aa2f2415d80cb155a315c34387a68073002c01c80c50096125462e400b971a02cc03e8687007a42c40c2803100a6015c02a80c5000a012402c8c5b1882230c62983cd0a320fe408b8817001643c202cc6870d5a1aec318814707923efc4998f7705ea097c1d18506809302cc02480c70062031435686bb184201645e340b380fa00f4057c6ad0d0e2d0203ec03d0092031c0678031018a315c5f2807d195a345435686a50e4212e203ec147079206b40f4403d8092031c0678031018a1ab435d803d18ae2f945c68be700b30f240dc82f4807b01f402480c7018a1a1c057805100b22fdc5f38149018a001411d85f9007a2f342f3892c815f02cc5f38b8d0d0e02bc5fb8be30be22f42059cb8d17ce1a1c0a485dd015e2fdc4d780050bba17e44f089c90bce2f32057c149079206cc0f4407d8092031c01880c5000a0f742ee8bc9009601643438b8d11862f9c2fc803d0f4e2722024c031173a05a40248bb1030a1ae400283dd0d4a01245d8807d177e42ac2888031173a00141ee86ad0c821aec31886a502de05b423b8bbd0ea23ebc773877680fb2e640248bb1173600c45ce8053000a1ab42ee85df0b4a061428b8403173e2c640b0807d09da05bc5de407d9732039c00283dd0d721a9480d87970f0e04542d880af169901265cd8005079a01f45cc80e70166147406980e9172a067c243804881d300c48428b9c81a714742d28005079a0fc40188b9d031e012409c81ad172902ce03e8b9b00622e745df80b3172a06ec069814717cd034e5cc80e700622e7402a80c503d20e9c1e483c714fe2e9c635879e816701f45cc8005079a2e6c0188b9d00ae03141ee86410d7218c435280cb176a1a1c5e080b301d2034c2898477177a04142f38ba114fe0b1c1e490e303d205547d74105800a13b41f1880f0f42406a074c68717822e6435686bb0d4a051c0a490b114fe2e9c169872317722acc5d040d3806205bc5ce40b380622e7400283dd0d721a9428b8519177205242af80af82de144a03ec03102d22e72018c057019a032401890c3172a1a1c5c68bc1174a01645d885f100fa2e6c002805917620f340db84a117322efc0ca851d0f5a21f203ec0cd0062430c3438bc101922e545c68ba500b22ec42f88215000a177401e89c90bce2e82018c0d1018a00141ee8031058a062c025807d171a331464a80af0bc237e463e800507ba19043189099182a3ea412b826f014902be0688031000a17846fc8c7d058a012c01c807d1e7a03941ee818b00a61f0c3e3879d015e02cc61840af998a00e405787d1182902ce02980c5207100c62f085dd213a032401880b317d6034c5f180050d0e2fdc2f08df9179a179c35685dd0d4a2f442f880e90e3a2e1a074c6870e0e2fda059c0c90062034c5f180050d0e2fdc2f08df9179a179c01c80c50bba04140748bd10be2272c0594105820a0014064803101a62f8c1e6868717ee17846fc8bcd0bce00e402b80c50d5a1774026814100ea08bc5e885f1168e06ac40683e309ca4404518881717e605842d983f8835707b402a90f0820b0014064803101a62f8c1e6868717ee17846fc8bcd0bce00e402b80c50c72190423d84ad020a01340d591010282139403a83e3045e20145e887f307ed06ae01c80310bc237e40648bcd01a60414026847b17c600143438bf70bce015c06283dd0d721aec3528beb03562f4411782e100ea2f4c09d84ab178506ae00283cd0bce0fdc40987c5100e08141f182ad09ca13ac4c58bc2820b11ec0648be301922f1c00283cd0d0e2fdc2f38057018a17740828beb216214641fa8b671326204c2f8880717a20f8c11784eb17ce01d40a18bc2820b03240028055018a03a45e883f70be2205c3e6900681d3013c059404980a6015c02440d3818a06143a7849300a203a401c86ad0d721504059c5f917cd00c60188059892e1d3a018c63102ee1a940bc8751000a0f7402590990d72144c32084a10afe03a401c807d1e7a03945c686870bc237e406480530d5a17742a380b308f600c402c80d317f230745ff8c011822179c2f8851d16cd016661b8d29032a0162069c05300ae001427680fd0f2e1e743f9880b01a62d3c5ad858707c9034e00283dd10460fdc4e840319876321c0188c1f19b2344c0ca851d05763d52059c04b007201f479e814f0185021600283dd104617c44e840498092045202cc10f00a6015c002847b0936125c22c8d0b022a0f34024c7a910120fd2018cbf7094234ba002c08500b22194526895f007e190431881ab08ea038c3438005183e034c6088031045608946018f07180100c60598005010a01645268105180604d40d58b99019a00c4318886512be190423a8687183e038c21f8049082244447e48789075a449c60590fd1785041605981ab010a0164526800517320334018863110ca257c32084750d0e307c071843f007e46142fc8bc3009a0104028912717f230443c481292049001604280590c622194526895f0c8206ac23a868701661aec2ee86a5000a03340648bc1172a0ef45c6918517622e9453f82d3174e17c45d082b91575001604280592262139400280b3025e) (ReplayFast.packedGroup 6 0x7a603281e88cc31ae46f580048c8f1b2c5d745f380221adc15582a9049a39aa2ebc0111f0d165620c8594823b1cbc08e43e5828e0f92131c72b04c5005614a80148a9b0a7450842c1868e0b022a5c72b10650cc63758330862f0e2c18b42598d9a09622a3c6eb10e914c639792108a3b1b3490f44858c8e1212074c24501d10af61a282bc8a0f195c3e441b5878606d20d7c753035d14063b4870c89f71b4490d44f78ca2462a1e4c14707910dd62e08374896b08248e444b1841233c2255c20919690b3e10482ce85ab082416a42d184120b42221c4d1088512862de8872893f050c0a2872489271cbc8a3428187160a020eec72f03b910a63748428890f1b3483e44858c6e31c2241c72f0dc112061c88c5088ff18d459f405f806e017a235c011047a28e21aec01106ba0824085815b1dda081c7a844458ed2277202bc04b00a2015c25284450ba210d479044598dae1d42222c45900ae3b9c4e3804b00a20d8425285a500ca01344ce89650cee11ac2c3844488d7117c4d78423117a23dc1c88e7f110d111622289be88bf1bf48df445990d6015a223c4d10aaa0ea21b5c6d700ca0144026836a888b46343a4836b8d421a9c36e889e86c318bc31a84a680af015c4e3411789da039c093902681171a84353854280af015c4bb836b0baa045c4c4808b06c1110e028804d0aaa1bcc2a14361803e0fa4221855501221d941b089be88871364028804d190a1a842a1408b89b20144026808b0e02150a045c555012210bc32e91d708de14040bb808b120d045e45e801f09ca26d408b844307d610bc32e846e8887139400f896507da110c4df858908b1110e00f84e507da259403280630032012c02680670dae24b41ef844719c6029422181911b5a113469a44439a8611347094117936a1394032806300a2007c02580670886419c4b283ed125a0f7c08b81e91c7a38fc2418d80888722f44df8443088a139400f896507da116622383df1355111e028804b1d7236c42418eb4888b33a40af88d912520e3c43c44438b7216244b28ce902be236449483490f6223da1b5c8bd0b72110c222836b08b2111c05688f688b3259c2c789bf02d605b44b287451aaa113474d44458b72018c0288019009601342228db91aea0344094844709ca163c4b2844d1a7202940bb817102be268c6cf8441125226fc80d834305c1111e025804d1aea01446db8065131226d40fb89910abe14646de41f780a2013426c81f6888b014402681911c2e120c70c436f832e064c6ba436b80a2012c7238d890906391202bc5d3138e015c45e836b0ece1da44df9197136d0dae4e3806500c600740338947133a25dc2218447137e0dbc1b5844511b2082c486892d0402397a223c051009e012c02687650b0a26dc4c487d70e4e26bc47b8991015a3d62222c06500c6014400e804b00ce0dbc1b588d90416243449682011cba120c6c6444380a2012c4454411905241545db43f9897a197421586770bbe1774002840507ba129c7ff908721a10fde008885f047a12f433b842b0fe2128c8a080d710221a9435c86ad087a1564434854087eb217c11e84bd0cba19dc215919108de036c1ee80051e760a42169c20905a50f9685d81e887930f247c543bd85360ef21f1c0110fdd0ef63808f3887671c0429e85430242174a08cc5f3023212221d6c2eb1dc20bba1d4c6d90a1d0bfe37986d912390bd655e8ac685c33c7c0f041b9802201d42fc823d0e3d021e00880e3010e17e438f4115a13a0bc2059c011009a175a034ceab1ab2112c75240598d9a1614624916e802745dc008c01300b22514008876b0026209c04840158d9e0d1c55c40139216004c4a2801500221dac4d94011802226ea00ac013002202cc03489e511f627344a987a3002a197c46e85f7073e24ba035d051040221b2034c013002201ac03489cf200247d400a802f0cbe0dec0f487de80771f5c30886f50f460b6c38f40138e1e06e2008c013002241c2009c01114661b7408a40118026167c008803b00270454008c367037247d4009801102ce098636b826080771b7401d41b98166270a01ec03d1b5a36cc23f8daa816702cc0dc8769135223d4048865b20e2097c1bc8367121623542fb8926837306e4059c0b3137506e60dc8944858b0de483841b9a2760dc48388114827f1b5c3a540b3827e1cec41380b2827f06e409f82c511e904fe39d865f002a0a2409f42c592162354337872d048626a4131c3510caa176410082631dba0b846bb889706060b1442c42e18886113c2a5862c84c70d4432a885710ba214443387d9112a098c2238d76858b111413142ad8ce620da137c3591e6106e60dc873b002a19744b1425d8d9a16b490f413f8eca04fa10ac38d1e2904fe39d813e840b16143668655189220a20f6c3df0b1235dc2408edc83b319845ee41cb8d9637a20ddc6f10c221c720dcc73b016506de2758ebc83670e0c8284059853601620d8c5a91bd100fe8508edc807701ac01d803f209906b62ec8f368357195462a418b8d7a144a0c2c6a10d5e144a09cd0950ad5045e36b8c0e822b26d44c241058db21c72074cf23068a0972069c70104120a6c47240b381221d944dd407da38241f44478ecc80b30c1c76a405780ae16c42dc897480af22e42d688ba80ab16c44ce4053896217f4015821c8093449c24184b4807b)) (q (ReplayFast.packedGroup 6 0x26723acc7590c951d3636b874c85031334140495381b606e206bc0d70371253e0c981971add251626991fc926f10d421585a29267070487c492f84aa0a948d1492da262245a495c5730b45249e48b81891139247615281f51fd5245e318864108dd244e318864108ed219e39388670255242e57d8b150b122c1a484c0650abd241e103802c8e534574012427384e61ca2481c14b0ac123fe85580b084ef18c4321827691ab30fc80b82d705e109d613482750c9500a646a802891f70bbc23483e70315237e887910d02cd22064409205162904ae016872307b500a646f8dc10256371a012c025005119863528660808b28040228a0a83171aa40c540458b0e284a021c045008523d625484a508661012472c03701a22392432c0d110c9235609788d4919b233458a48e7811a00b2472c4131f91010e02380431ad508be027822f00e917d62fa86b11bc500ce01990c091bf04c409781271bdd029688680a491bb1e4425340cb91ba237c06780cb1a61237e6a380c71b05237606680d1019234da3e7c6f50f9d235609a81291b8503fe09780fe846f042c11b8cf4919b2bec2c38b0c846f08dc16a48c7809e231a464c30b05e9023e0479116918f08e401681ef05a90b862f086bb04160b4a07fc2e101fd22fe38182f4917719748bd481390262b0244fc7350e6e174244ec6310c8211ca445c047008635e2443ce270446388243ec2b70576393a43cc64b0afa463a43ac135170121ce0a086fc8fff1ffc1a9486d936a2d342d88a068fe7108c28a400d927a13ac004800d0fe5219e1f3802c90cb03246cc469d907e3bc46828ed28c4708242ee86ff20311866378869c8ad316c42c286cd10ca15a442287731e4e22644538747086e187c30c8b110e761d4c17a827d14cd15a62d88865099616143b286cd178a15a4315861d0c461d1c44b888f1e4e227421b81a910da2c0c580827d10cd21b639d8b0b16221d4c48782f490cf29ac5318a65121e29a2432c39114cd21762c291cb1e523112058c6410c72129a000c045022602c4000876e907b0374892483b81da459a2a7d03d20d9039e28c80e70a9d20de0a4855e906b134c21a85930afd20ce72d8e7905723792416c9f713f227bc2848a0c902f205c524482794f216a453d48258832154a411c5d10b9e19f486c469f8d3e28545b285ab16e106be37487fa80db1d4c23d81af0ba601b240fc04d009e0baa119c04f046601d2295c52b05e1207661185a50fdd01ae14a834500d50bfe30382fe903307242e848178b52291a409cab50b522ac2368c6d10daa2b1234fc8130d3e282a409c5b11dbd00fe1a2803e84b7096c2f38a4a90231bcc8d042bd96f20af4528403f852a142482886070fee1fd439281d10fca0bdc01f480f9f7a3ee2039c0730abd183e2f384170c1d20364f68391142d0fe652d839113e90fde1fb83f9137920267298e69057237623e7c20906161c7a328c295067e0ca2285c6bf0a160f7400244f5873e1e8a1aec29b06160b4a141cde10572396213cc72f22e506c62cf81b1170a16042cf84f5036209e41ae8af306860a0c4478ef10e0a2b04767869686bb06c42c98b7106ba09e40d884c70b3a160459a8af3162e19542118ed115821b3c1a3906b0e8d0d760d8859f170909e613c81b10b3a167c2c98581170a271c59a8b7104a609bc0a98b17142a483c3b9889905060d341a78ac106ba2942141cb850c8e2de213cc1b109a22d920d8c279101a13d426880910ece06c47568b0a836313d440680910b2609e43b381b11d5a2c320d8c2790b3a13d440680910ece06c47568afa836316a413c8593098e13d42cf89150ca2203404886a70d5e1d9c38e87cf0d9e1bac303865503622f641a888451086074440484f50d5e1a9c3908f9f1356292c1918282901331840d647cf9d5a2a5a328c80d09ea3b3c04845f586d2347213cc80d0b26167c48a84f509a21abc26386a70b3a16040488b6316de2ccc4058423101221143b98f830e3a181c453861112062ddc5be86510cce10dc2fa87cf04f22a02406c5930b3e245426884c70b3a16043b28b6310162dbc59988090ee6108c7fc8289149e19645bb90a70bb21f3c1218a80901716a45b7480996de2f5459948078aaa02421e9c3d307d5201632d86750d111fce891844b205d15ae2d8856a8fdf10446468bba8fdb0a6c16747df8ed202423ecc38d1f011a7636b861120f246fc5e5871d0296021a28fc69d06550fc637882ad0c220fc438e85490a3d1f4618881e3072e0f2a21bc667086d1f362d286fb14611f2e08584468f931fc48699190845b08b44164083810602923e3c23d045e0c123e2c42b210e035c49d84a68f871cbc82c47c1872a1e8a0f3c1e703ca1e923d8c61d0ad116ce33383f30b6620d23d6c6cf036112562e08ba289131bb41f986690b4e1094266881f0911004600884948f5700448a147a980222dea3d2c01111991e860088fc08f3f0044735479d80222fa2234c01108d11e5e0088e048f2700448af47918022452211cc011047117e600885f88f1700444ae47878022424a3c2c01120fd094e008825289bb004426e477d802224da141c01105051dde00887908e9300447cb472d80223d2a393c0111e7d1c8e0088f508e1b004479e46fd80222042016c011005901d600880748643004419045478cde151a370c6b10e41) (ReplayFast.packedGroup 6 0x27fc4fc8343142523763b28a12833b36240ce8df69057197c7a647c78cee12f40d247b3800a113c2248bb48a4f18e431883150d11136600283dd0146244a254c76b1425124e4d48adc890f131439390e888bf2a2401280ed11cd105e4f98b58878f19dc256425d800a105c2058d1283db26d45ab41b9931226ac1ef8964835f06e40d7817b037d06e62aa81af2262001432086b90c621bcc19e81b9137e26243d989ab0b4a193c1ef8965105612f44bb851d133a09741578597078d06e622f81af02f61ea42aa91310ab21bcc0dc8faf0e92124c5188d29090e058448c836306be1d9c0f68b0689271ea42aa86f30ab244c40dc8faf000a1a942968d0b01ae28ec4a98bef1a322ef42258048890f15543798559035e44c40dc8faf146234a4254920288bf00440d741b98c8218c4352908703710f1e3d4817700c6015c48984c484c315cc0fb425d8b7e13620d7c1af04c206bc157815f04b907b651b8a9715f607b458742af8b7a400212ec559055e097458d8ac8855f156412e81af01a60dea12ec3c50776207c3a441af835e0d9c0d785590aaa1bcc12e8359055e2d344c48d11140e2c1c5648a4513622d6431d8bf106fa2d4453b8b390bb2090c24942af835e0d6415789bf128e13d448842af8ab206bc3798ac9158e06bc12e83590aaa15241e38ab30a92155412e83c7035e0d6419e8aa70ece0cf40d7825d06b215242aa83c7154e1ce45278a1312320e241578677121e2df43748667189a2ccc32e89bd097a10ac29681a4855f284c1c489190aaa2d0c1578faf0cba117c5be8437114a3c9c7af8a80855f2d0c3368389099626348dd87d7108a084c5408f27055d0f1e19e8a1516e22e144fe8a51099616143668b45188a225441884ef07ba2de41ef8b350cba12f42158a39117509760a981af94d209741e385270ab21554379833d035e18ec2e2837d0f8e26fc49488bd133a26244bb84870c3e09623e3c63b07762b2456241af84ba0f1c29682ad0ab2155419e8af90f8e2d345ac8b570ece06ba3e3c3c704ba174c2d2833d0f8e26fc4ce886b040a25923e3c559078e097457c85d30a5a149c564837b041219dc2ac86f3016a28ec06b88dd0d7d11d63b38af084bb29a41e385c90b8e15642aa833d04ba2d644c48d1116ae1d243b38a2284bb0f1c2e485c7067a11d44df89c7133a25dc12e87670cae251c14488d888eb15643a48ac906f608241e385270de602d480c43c794d21bcc51885590aaa0f1c57c87c708ea2a723e3c0190036059a23ac559078e2be423a8581160511d61e3855915f212a419e85550de628c42ac8ac915f22a641bd820901ae2c041d287c70ece28aa1e3c6f3146215642aa83c708ea2a7258ec04b00a2129210dc21b005911d62ac83c70de628c40bd8b0308ea2c6c254c677016a15643798ac906f6082406b8a3b09512c0e2ac85550de628847d78ac906f6082451d8953160511d63798a3108ea2c6e4df8b13938e2c263b3894688eb1bcc51885590aaa0cf4564837b15322c043e3847507061d9c5b784cb131b2df44c68b42960719748158a790d112c0630887ce88eb24a45748af1159211d23e3caf316e2271c5c28b7f168a2b2452882450cae40d462243c7878e0eec8b6874888bf156437987c70ce6117c2eb907895f30a3c14688de95930a141458074958f0ccc31d4ac58ef60dea54eca9d16b12af6772843695773d7c5414ab98cce1ba462649fd8b5e14743278b78835f27f45678b090cce06ba559cb6f15631d9c5864aa98ece284a553cb150ad227fa552c38f15b101f63668585070201f254ec9b1160d2a665118a370cae2c5253cc65d0f4a130c050842c94e70dfc79746478c8e193c298889694df14c45414a6b863a01d2534c17b232d2996327851c94c73b943ec4a5b8c9e292a52cc5bf03ed01ae329806a8853196421184cb0851295e3368659048a41447898f850d262be2529c589166929360bd8ee688eb2b945708a2f0cae0972216c42d08e9035e02580d6947b05247c5442d885a469226cc4d923d528ee3798559010d28966c38a251c3606446df4a399056168a51ac091001e2c8a519c97906e60b5a515cb4314262e142408a808be71ea47d7440d8d7617ca024c40d0091189e0978626944f35ec6ca49ed8e5e2a6230cc65b0c31014e11e805291ff23fc4f641b58cee2dca09ec13d0369124e3388492823319a408c4049819e0122180c2270601189e06686268f3b0dcc3ce478b8e721e2a3cbc6650f2d28960ca81991ae50b361668e4c93eb284c5058585140d1e4659a858916b112a625289f5095201443c84a2392c22c5c57f85ad161928864c489bf0b0a267250bc091088a2b2a508cfb1162927764ee8a7693eb129429489ed8c8218e425449e58b8e12924eeca7b0b0a2a024e8c6d90e3d08ce175823303bd273e69e91271acd205e40b8a509387270c7628d5f08963af24e6cb5f1f962de24e4cb35165216a459349c39386356c2248d5c938711342278eba9377054c0af85d0936f377c6eb82b51b9d26ce0978dd693532ba42c38af08e7b1cf43a285e910ae3bc41954993899604e20e2c1c5172d2616211805892fb403488484a692eb2a0453d858714dd259e2bd916892c7281c5098589140102ee05d81e092c32c5457f8b0d0a3a2c1a4afc6d71e89257651b8351152d255e4b289bf0b0e))) (q (q (ReplayFast.packedGroup 6 0x139c2748dda800705542ea857d0e6e000c050846e800719dc00143b1936a07b4572834914890eae0488113936a105a04fc1710f3a02440aa89bb205a143482384e50baa11ec2be87370aca020c0d683a70cee027c1d5843f014211b422e83e70b161e1c427884b03ea20543dc8c5d090a12cc44491050c26181c37e8125022638b443281e0822728741fc87450f06293c5bb8509157d027e051809f076240342424083835a020c40c86ab0795020e0aa85d509321cdc0d684bd0105000e06d82752039000608980010ede1e5400184b68d57037418646858d561adc17740838d0a0a2404141c3838617423edc4c11e2d070618683ca81db0704076839315cd1ec60c7836514491e6e18c807481fb1e6c07e4499893217523cec4d307510eb637a83ac8db7082480c469181ba4072290c6cd0d961b3c5564481852a1a42237d14f0cba11bc7fe8484884f195c52d432189820c84187c6870e490c36187830d00e90fe6213848107f20d444064481868e0d241c789ea884f109c4fd839114c1109e1c786da875706342868fdf201a129a0d6c3ab035a1a9435c86bb0d661ab428586310ea2109c3d581ad0d4a1ae435d86b30d5a142c318875102c2001451c8ccb19a2139c4d8447589b23eba213c00507ba2c3458a8fb3160e0fc42c288bb0b9a34a21f8cb0f160e0f7c57d43ab8f5206b60d690fb07561d34048876915950eae583874d13690a5e686810b09aa34220eec29b06163b2c37a8296835b06b40af81dc863b1b6464241dd8f3a0c7423a81dd063a0eac1d291f71d090eae0ee831d074a0eaa0eec79d063a11d418e81dd04972aa450a41dd884e092c18e81ad03ba1d9c528838119ba1fdc79383f115762d121f8c737106a2d644de8a5283bb0c7412581dd16c62e1452785b707e1109e18e84750496077418e842712e60c741c081dd04960e947149189091e43d43ed8d96884f169452783f1848a0fc2125c1dd063a06b429087930046092c1d883a50186109c5798ae113f2120452f4427884e28541c190a51d0d109e1c084268a43077418e81ad0e6e16942ea8435105609042bd83f123c21a5c29087670f2114861d4840d82122b221f8cb6315e22e145098a810dd6298c8f341dd835a055418e8d85135206b447383f10a421e4c0ee82070496215420645219b0a1e4c011829f040e07e412582cf0762030c16d8a2a87e317542d287370af608248f081dd081a0fc40f6440d86862b942c48adc87e32d8c5788b8515021bac34882930dea1afa18ec1ad063a0fc40aa8b1715aa27fc1c783a51d090fc658a8ad513520d2451b81dd160e288c4da431d835a0c741f88155162e2c2c56a89ff071e16dc1d28e8687e306b42d283f10fba28dc56a8b1705ea0e3c29090510819148658586eb1f0a22a47c78a6687e306b418e8b1715aa1e744ff83a50baa0fc41c7847b1c523a0c740813701a2106429081e089371d9404843f1835a0c7458b8ad50e6e27fc1d285d5071e0fc424d82f51c52365c48581910af60ea41b28e008f3b05540d6431d962a2b544d48349146e0774583890b136a05548f08ce9063a17543ce473f863e29aa18ec31f063a183a30dc7a50e39183e26180748a8f38240c88d9a845308a430743ab876e0eac71c4515849600b21f8d14f04d246421d8c7371eb906b61d881ad07e226ec75183f582a61a7a1f8c3b1035a0fc41fa82f50a2a0edc4dd8e4c8a2b2c5451b8351081b3b3c54b43f59f66205c1a78fac87e30fc41d881ad122a0bd41fa880f0b9a349c72683b716162c3458b8b1515f62bfc5ec84cd0dd61cfc4218e4b10f60df41498cbc87eb197c206828b197a0df41fa83b7076a1ddc71243f596162c3458b854714cd020e06e808287e30ec40d6891507ea203c2e68e4d1a4e3a8c1db8aff16162c3458b8b15229a109433686eb099a1d0c39f88451086392c42c887b06fa090469543b187620fc4470876711990fc61d8861b035a0fc43a083f50a2a13942c289fd12c114560d683f10c360fd42e68e9f1c660bd4381865d087e22b474d84c30a2a2c2c57f87b120f62c4420383f31d291ec60518ac90d0e127c0c645159c660bd41dc87771ce50fc61fa880e876314547d781ad0c362d8c5b782f50db22ccc21189bb05ea2e142d484cd162a38cc1d883f08a2b2e145b18b6f0b521bac2668b150c3606b41fa85cd168638cc21283b10a29186e3a28b6316de2c545c284cd1016186c7d78b3308460bd41d586d907e315c437588430ee63e2445383f1086e2df230dcb63170a1bac4058b6f099a2c540d683ab07ea2d0c28dc4250a2b210465741dd9a1a042c35e84d709aa063416a807f120d06b60d68ecf05e906b651c81ad199e077423a8a39199e077474e8e3107720ec47388e8505ba382c28a8b6316de211c5c245158ece27f45b28ac1099a146c14a86cf0c35077648a8b0b161a2b5458b8b15152e3ecc37584cd052a1b3c43781dd0ee61ec43a341ad94720bd40d6851508eb11d457945158a2a2d8c55f8b6f170a0a541c183308a2b1d9c4fe8b65158223842668f9f23d200fc52891e1168a2a0c2128247101e14520d6c91516162c3456a8b17162a2a5c26686eb052a3e7c0d687f5042a299a51cc2f514473b3c4d449fd8ece2dc24f9d01f15e526a64d4898d15aa0d1c54b49a995e22afc19f8b14931b0d0c1a68a8c91cf) (ReplayFast.packedGroup 6 0x1eac00886bb0d4a1ae435986ad0a1618c43a880050d3e174466a8d291a4611d43b780f109ce0d245ab40078f52000e1fd807f0006057c1fa400380fe06b40af8003074e054c0038ea31c9a3b1c09b80dd01fe10fc076817106ca357c70d80cd03c21ee46049127012e36fc12b811503262db475840ed9d46054c0c680a3022a434c07640dd82a603741b2810b01060eaa06ec29d1c9a054c0c68d1d01ba0eaa07fc15301fe3a8c1448115091e1ec2076ca2501da0b3207fd135002503766f68ec7026e3a8c1d384e521a636fc06480ff03c20adc3dc8e7d1fca20ec80d8e1a800f06b400380dd0216098a06ec1ad000601fc0af8153000e05c41b2849901ba044c8188f30822706b4001807f02be054c0038365093203742618113142a27d446e81090f0a0242089c07f02a6056c0d6800302be001c0b88365093203748c880c3144e044c078808303d9044e24c807f02a6001c1b2800302b606b40af817101ba46440618a270382130c32e815702121e1404881db08ee121c20f8113211507068ed8b8482270df453886e50eae22847a0874516c642045b740dd91c2011423780dd02260d447198e0d144e064c5b68e8682272d8c5998b6f0dd6133421185710ee6229c7c7897481bb293c5248587147d01b66d48e11032238ea003c07f02a606b40af8003074e0634089806d1d3e38cc6f084e9226a001c74d80dd0d22118c28689f5169208dc07681c0846f383451385190182125c74a4007826e034420c80ff03c2001c3dc87bb1fca2a6c80d88251c1a0bec41d8e72822701fc0d6829d1a3a02440898237052d01b60c6807f02a6057c24c806d01e20c845ab8b8516c61bac5b7811513ba3e3c4508f4122fa0c745a1432186a22ad42c28aaa83db26d40f6835115550c7600190d30fe23eba036c07f093206340ad8157035a000c286806d03b70f9c01682511e61045650989ef06a227da036c15321a6056c286809d02be2384022846f12ea0e448068393094a01b451583511481027e26a83e880ff045403f81db063a06b411b809e863b04540ed807f035a0a5c04fc31d013e26d20edc07f035a076c11b8263813e0eaa11bcd0d02161af40c68cf5046e02843cd41db80fe126408a8003035a0a5c7d78ea30762027e2fa81070e9101fe24c8115082e098c03f89f31026205c14a8245065e1fdc0e88817101e22ec1ee8edd139901fe24c8417022a000c0d683a71d4638cc04f818f03b61efc438807f07561c0c3b686ab13b901fe0d683a70932105c0018e33013e063c0ed87bb15361ee44258e9f026e3a8c131843f022a2454272858d0b160c8c03f80911f9e154c1908e91081e24ec74a407f882e334c361876516ca2bcc5a28ac1099a1b9c212829510f601fa191c47b097a165474d409f8932105c0018ea3022a06b40128323013e03c41d589f50ede091419087b708123a5484d838f157a1dc2190c311226d027e20b8b97013e367c50a8b45015a2a0a04fc321013d0c8e24c84170006335c4de82638932105c08a8003035a0c8c4f98813102e0a54122832f1f0a226c1318d771f59098e24c8115035a000c19188171392238441389f3048a204c284866f04c62732191c4171d462384249846f052a1adc75184931f5e01141c7848506431d947568090863b2d245ac85a9169904560aa811483870fe431041158386045476783aa822b06b400181c30512105c08a84b307563a7c8ae831d0f5e1a9c357913d0e3a0c8c53c431d9d460fb4748840109ce0ab474a8b4916720fcc5a94115835a000c14484350afe138433b873707560c8484689bd022a3f7c0c641c3800606b41449047182610d4259858f063a070c04844b3a14a2d9450a85b516890c76884831c8387105c0e18af3170a29445608b790c26091414a8307840222120e1c765013d000e1fd800280ff210c2b84003800617440d6839702a612640c785cd00fe070c259839702a611ec0c783a7031a0a341e583070fb6105c74e8e310b2a3a62259c17107960c1c1888417136a382c8058dde894f2a0c3b28a80800705542ea84b3094e464425e8002894f12cc0aa85d50af612640af873700fe169425384171c623a7423d81ad074e12dc04883211d32004c247859506ca3672259c1550baa11ec24c81ad02be01fc1d39047082e3a7471881370f2210fc25e8e9901a228b42594791893206b40af904702aa01fc2d28ead012212de20b809f096e1b0c3b28af3166a294450a8a83052a1954122838b1371184e32791de822b1abc89e8de30646043203fc07f022a173430991911f5d1dbe5748af10b0a2b9235bc8e112ea1aae28487650fa2024208ac7370af6184c08a84a78db61bd41d541158c2605542ea807f031a15f44dd85a5035a04540aa91910ba9045633b80eb021a050c0378365013e31743c8876501220c8489b86f5094e1c8420286a900560452309c07f031a04243a481ac8a132bc455f8b85052a0e34242448187220e3c52f409f94262d8c5788abf170a2a04375848081071bd475f407f80fe05c4041809f0ba2173440c81c3038e14247d7842b0cee22ec7fe84a68a1312640d6902d0026028418688fa896f2afc3b28ac089330a240d6448596de0cc45b1446f957e11b655a8587153d027e041809f0005105e236841706a23f52236cabf151a0d245144417949e0d1457843f9980a)) (q (ReplayFast.packedGroup 6 0x32042c00d018a1ab435280850292021a062c085001a11ac18940bb955e2a841ef8ac2810b1ab43528721001a1a9406f86ad028e186a024c00518de179c66c4033806608ac1128c88806732dc1118c9a801b021405d86ad0d761784352871f0d0e00cc00682d1059e37e40e0810b01b1003635686a5010a1c7c343803300a20ebc006804b11fe01340058041003600141ee90cd009245d427f8555124e102c02880050bba26444d7897712ca0fcc2248d02809343340428033017609ea019c6ad0d4a021438f8687001a02ec318874b018a4334019812f028a035c564874912a623fc3a787ab11020122097c00507ba245c63586610be9031635d82d1059e05144f040338d5a1a94042871f0d0e18c400283dd0c8200cc0bc84728067433404280bb001a00cc2ad814518d617d2019d0cd0d5a1a94042871f0d0e003405d86310e961e9406b8ac90e92031447f8b610e9e42f41d78175074231ac27287ab1102311c6038c9d18de04d4113803281b306e4002408588b2021407180bb062242fc11d817104ee0a42059c8bd128e26fc1598910810b0c2c05d86310d4a00343a5823b0e36052c002803707ba1904866808503ae421c37e823101b2097405987eb0e7a002c09784d91bea0e9c7e441d7810a1984352800d0296001435684590372021a042d0cd0476003438d814b0176001401b83dd0c82190c35d86310eda021484386fd01b209740eb845908ce08c488780b3221a096c3f5800b1bea0efc19d8597025e1d8c0b341d7810a433405d80a304ed02163b690cd0476003438d814b0176001401b83dd0d5a18e432085dd0bbe1a94042822f21d6101406b80d904ba098412d84590062038c11884c501661fac2568df5077e164c411818f025e075a130c0db014908be05d86310d4a00343a5826110710216144800d0476052c05d90cd04ee036c37e86311df21db4352874b0e361ab42ee8953045e252c4a68785010a33623b6c23b001a1c6c31c8631074e1db483086888edb02ec866817904ed09862d18261074117d60028aab16ba2a7a1d0c5e10bbe0e8205dc1730175102e62f8c83196617d443a43af800a102c2098d02817705ec00681af0d5a1a9433080bb125a1a1c1d740bb82f6198400681af0d5a1a9405d83af90721c7a05dc17b0cc200340d789090c6246341d7871b0f523ebc62f85f5017504be097812917f117d61dc8cb28177317c6598c1b190617d401880ba8ec7063c0eb4135825e04d460141cb932226fc4d5899d0396259222cc00d0e360c4a006c00d14a90f465c68762801b00340a1830b0f29096e13b825b0009003600686ad0d4a1a1c38e43a18f0e168a072c5cf07421732006c1db000a0f743b8800d122e03943b687b31646139c2768c1881cb076c00281b90f521c0c318817707a211640728faf0f2234821f8c1bf1f5d00361f8831b2386076c00283dd0c8218c40bd817908e600347cc81b908ab1eac20b43f183b600141ee86410c6205ec0bc84730ede00341db83f0809300141ee8455198a2eac5eb804919811e5607586b3021a05d40d6400d8ee21c0c0028ccb198a2eac0068c068f2324f460d4785923624141a389548edf1dc4381800518b6315c3b78bfa8ee3001420984151a291dbe0068b9c8edb1c0c0028d211a32306c0068bbc8eb3104c006473d800a0f742ee8c5f188e230c3d387451711096e61e8c47173a096c633426d84da418a0c0c091001e0602304c091135618244d746dd80ce10f2114c70904511b0e33f91ae8d7b227c35e43398e720ce43ac46bd8ba23d6c2ea46b9897e0c32010c02300320084127879e895327fc25480908d6f02447038b568583195416046ab8d2a1c2c73a408d8cfe1a0c04646958e121c1c737434b8696388a311cbed0c451a4621a90028c8f19748eb46358c9e1cf2311c6dd18ed188633a86770ba5129e25380908c3306bc39045438de644f42a1461393360242301c5fd13b117d62fa8135136517d671281311b9114ce67d86a10d4e15020dbcded036e3b1a294c5330a51074e090839703a516562ac8074856b21f46e682b51ba9154e2a98e6e8aff02440078a7681c30384048441988321dfa2a9cddd0572395228fc1331b890c960338065064a207a28cc6730c31142e15c8d3a8a131ddc2ff88eb00e90f1e0258051078d13862a28688896f176c33587c287fb00ac202421b8dfe07c430183fd0435126612184250e5e126434a86991db632ba24cc4250e5e0a1c72588450d26252224bc6571291124e36c87231e85121e14d82d2890b082439f872088df1cc414a86d51f85118e14989b88813176432343fb936a2c1a1fcc51f23510fd6329820110be181c4308f2287db1b3c0d543e58fa6441a08cc3f302310cc614a8330835b1ab40d642d58e6e134c311426384c60b548fb920887830e34531887e87631d9c56a4283850639ca191c64f06430dfc00a431d885e439a16acad517662c5a166cb1d0e910b1e31a863d0d110a5e35386af0e3d098e5418b1706fe2bca11bc85b1e4107b6139829083d30f041f241db8d4a1ae45768004838300141ee889c81eb03d44b341ad8d4a1aec35c850a822b1aec16382d48227018c0f440ff98fe0f5487340ed8c22276206ec6f50db5023e37a87210d520bc203fc29b05a1007600c801d01460954179400780f2023a001c0070006) (q (ReplayFast.packedGroup 6 0xb3c10d85c90b4a0b7c381828905e90b7e3728703064e105c3b28abf0782129a167c21b0b922e145608295068e22fc5bc864f05122944122830684371c0c2e4860105e907c60f8805104350b0e3318379027e285a14fc36720e109ee1bc8f44802f0a6c76780170abd09de37986d909a2026213ac6c1060909ce1c785b1157109962ac874884c3133434e4223853e088a12ec6a30d6a143a12dc1591b5e08ea11fc2090de60c6c6f1871f0ab21e9211dc24f0a2901e65b683ca8017367c6aa8e9b1d2201e40054237845a3c3a119c67711e908c635482ec845f08b4178422b8cbe02c2114d05715b60d3454942279d5e3a9c2758de6844b31b421b4223840e0b3a10fc6cd052a0d1c3a38059111e18ac6644219877e0f1419d400180020ce2010c0010041085e00086c2811b0004046420f80021af2105c0010a51080e0008492803b000400e41ed800207b20fec00105c9037600080dc83f300043e341e1800209d20edc0011055075e00086da8383000422f41bf80020ba20dcc00104e506b60008878834b00042a7418980020ef20c3c00108b90606000826481a70004069417d80021a320b0c0010dc50526000919e828f00048c7413580021e7a097c0011e7504a60008f02822f00048a74115800212aa07fc001221503ce00080f281e3000416f40ef80020b0a073c0010ef5038e0008f4281bf000407740d9800240fa06bc00105e50226000808881ab00043ea40c780023c02062c0010a5d02c60008f08815f0004786409b8002192a04cc0010d7d025630382f723f5021e3b38568810b197483c4077800219dc31b8649034901c631b863f0d11017e14d82f080b71a543558ea080930e245524041918e07e201cc6a90dc1002e209800a806f08dc2524033a32203fa003c0c7000d00c6188823280231bd446a400d897e1f12002c40f01cd000600680110002001403280370066001600887a901b2000401c81490062003400283dd0c8218c42b18661021605fc0be8f990f5611dc0244039802206fc01880110f521acc0d68001000a0f740628fae806300c400081490022003401bc56302d21982018c001002200141ee80c500221acc0d6800d0bba02bc0088037177a003400280110d6606b40188a34806f05ac000403188961a1c68c400b8896033c25d9122800300342ee8031009e014436e8001118626ba000c031001a1774304800d00621b74028825d009a002c031804f0082012c0088005006e0f743208d2d18762fdc01c81290322000423d90e904064022000c00d0dba013461d804b17ee0644094804f002234b4028825d0016010400284611782080c00040318022003400283dd0bc2017c038805b09b2026c38680770cc200c4699856317f60214105814b09da319c1708bdb213e2ab203bc145201d00c6008805b00be10fc038800d0bba19840c080310022003400286611a66158c0428141183e30ec2769121022e34bc8558d1280b7021c038805b00ee0044330810b0f52181c04a87ab1f32012204ac01102e61982043c5e10bbe0044038805b00ee1984081802d02161ea4303818701321eac024c5e1041e1a9400886310ea2105c02482c880ef00342ee818080b701c402f8011000a17842ef808709ca198406c8c670062040c085802d00ee02c45e0844f012a1e243c78c09100620043dc805b00620034048858d0ed6078202dc00500b604a41f08c3b079a14d468940b18bc2177c01680110c621a940c380990ea2115466c408780e2017c008800d0aba33ac6998085010e347c2628ee707e1021e0068005089228d2038c011000a0f74058866100e242644894071801a017c00880b10cc2021c11f81450bae01c42628749037e037a058c01100be00342ee8d33010a02be0c08d2c810b003421e405f802200342ee86b3035a060404286b3002206b400280370c6217746968c671a4a00c420a84e7026e2d444c387a9169a0f5c5ab8faf08ea161c07880af20121dfc02f85ab0a2e344c4448d2e815f178410f81fd0416321a042c011000a0f740428687122d02163598011035a003485c81bf012217cc0088d210e1632ca01cc04b00a202c4008800507ba245c00686dd1a3e2fdc224821912b500460088065001a021401c859f0ac50216008800d00ca00e42b085630b3a00340318087098a2fc43094039802200ce00686dd00a201342ee82171322182406a401182ea18c4352817b0e9605ec00887ab001a1ab431c86bb0eb605840198a7f05a231ac0488765157d00ce31c86ad0eb6003417a83bf0512021408a8416802305bc043800d002200cc86580ae8067004453f80e3074e021c343803904ba0f442ee85e102f64274019817904b604d406b40e38022021c343800d01c6432c59840e3802229fc35d82d3010e00e41e88687000a00dc31886a502f61eac3a5817904ee096c4408031026a31bc66c8229193900460ba86ad01c618e41df875d010e0f14429812f03b60e842b980110d72174a071c08701c605ec4298147217e062413b8df4828f021c09781db02f608ec07181790742051c184860e828f3e646fa412f81c617e206fcbf105e90366006831481af001401b80311f91021e0068526810b18e4356875b02c233543aa8cba801b00340b48641010a00141ee8631010e035c23b86610371035e0b5800c818b05ac489408782de) (ReplayFast.packedGroup 6 0x54c3328023079e04bc01480a3049a055c057810d008610b42d0816f00220f44051836302a6123c065843f04ae0c9c69f8a271ac208d404b8d6d0f1a0adc1da87fe8087028c1b184570d0e06341e483c320960f32014c363077a0f3c011824d02a6055c33280af021a422c051802908ae1a1c0c683c90786412c8028725095100a633280a3085a00443328363077a054c011848f049a21540f7804302be0f3c0978157015e043484580a3087e095c2d0816f08b6032c10c802907c20e542e992031c8e3524720888708261e621f0c41f07ad08663328363077a054c011824d02ae0f3c05785a102be107c42a81f304320f5a008c363077a043405181d5031a168411a801087af04e44ff8a1313ee282c506864f069a01621e8d1d50ba508d6126836310aa0ef40f9821923aa0bd4145877680230d8c1de824d021a215411a801106110436051815702ea04340a190ef22ea11c434383cc879f18f41de802b01461a0465184790b3a0faa1e6c72506110ef60518363049a3fc21d9c5891ef50ebe41488431062480415d84fa87571ddc08f854287431954290874686af267c4d0898306ae10da1b3c971131e269c20889d28673252c4a1893f082224e201ec03d088213ac6de426d81b609b20ebc1d7053614aa189c31313e90c6e3388a04862b105c51342818b560a02189c58122650c260488307801e04e2182c8eb0e910bce43481be85d31cac24b42e586fe3d3c539421b8272003c10d413f82720b7c007809123861bbc4fc89ff027e0ddc1bc89f713de0b941bf89f085cb003c04886d700d6283209fc00f0122076450086d70dde1d3409f85990c5e283440e8a0a85bf003c04886d70dde054c1b3815f03b204fc5058a010c5e2074506413984c22d6409c8ae5073e09845ac813915ca1b1c167c26116b204e457284f50d6e04e4572826116b20d6487242618366281c09c815315c906ce1308b07136204e4572815f169a16c40d988a11e820b3c52282df1646108c4b7856c85bf04e47a98ae4859f06cc452830302722b940af8b4d04c22c1c53b866f1a22090c5a885d90f86441c5918645155506ce09c8ae502be2d342d881b284c329dc1c8818f0cde04e4572826102be470c048886d0dca1d5c4528289148a2d4453b824302722b940af8b4d1a2217643e18f91164509865ab813915ca09842c082cf02be168a167c13915ca29dc1c8818f0cde1d4c39c8d110512057c32e8a45169a16c43b2849901222ce421584bd10be0fdc0fc90790c0e174429c852d0a7614dc4988b5284c30984555898904f509864c4813915ca057c5a685b116ae29dc1c8818f0cde1d4c1678faf051229141d582df035210dc5a4826116a50b7e53b82430cba04e457287391a2222944508f2704fa2d4c2ed89ed0a962ce420f88bb1ffa07e2167c5b114ee0e4409c8ae51f36223c6bb913514890b0e25e865d085e41e41fb81f911ae16ec49d41b394ee0e447c784370dca2d4c28c8090827306cc1618b0706860b3c5ac82e90cea1cd409c8aab04120c9c17282df0df227548fc85a5169a06ac591865d028d0b7e0d982c305be1cec09c8aab0d6e0bb661f90431d9d0b9616791f516b10b7e09c8aab06d20b7c0d982cf16b21cec09c82e515550ba63658b5085cb0a6c37d86750e6a08244c486b723ea3b3c2ff875b0c220c2c0d780ff1de601d417882e1828a08b41ae42df83661cec16f86b702720da455542df82721f3c55542cf83663f74161c98902722aac13dc369096a1d220d9cb5702721c4c5554139827206cc5ac8a77071a2d44144908f148909861888265226d06ce3878139960e1cc468882610272196c5ac827b148a06cc1228f850586463428c8b530bb6199c0ec85990c5a2c8c2118b4c8587098409c8a1684f7098409c82c284c32c1c19f829516ae1d9c35b8b5920021e8c2d2837d23ea29dc503826114e62ce43fb80ad0ce2483209ccb0723ea04e40488a07070209ec59c82cf169a16bc2128f710ff21dcc2b6858116a21f8c8028a44859f2c1c8fa8139140e0b7c3fb8f27012209ec59c8a771ebe0b3a16fc38120a20b3e68d8a4484f71b2414a8bf116921b9c5f88b490df63e945cf8a77169a16941404139940e0e0419f82950dde1b5c13d87f90ee60b3c59c8ba317e23e942d28b49169a13342b88139084616044318b22859f281c36b827b0fee1cc468881d91646108428c8b532362091c53b427b8702414413d8a4484c32c1c2fd8b07140e0e041a18d410dde2fc47d28b5116922d343658261111e34443a3858106aa3f1210dd0010121038652c88bc818f038404885c70b7e17242d28b7104362c5c06382cf0dae0b7c5ac84d1100e167c63d83b3079e188a16fcac103b22cd441488491f0a1c12167c5c90436031c56085bf0b8e03845b88091170a0b3c2c0858516b2134440386d918f60ecc0dd8980859f2e1458b833f16e22d1416f8a82818f17242df85c701c2086c0908b17168a2dc40488a83018e2e141a182cf05bf10245bc42cf8b0216143e58b58818f0a6c18582090e66031c0628542843716fc2e48b710b8e2d1407080910b4a470c5c2821b16b216143f487731132470c5c286cd0a0e29441cb831103c60db41e5421b81c2232c04840e1843616942e485c719ee003c3818b591672111430080e11f220a245918a450afe0d141c68a568437))))) (q (q (q (ReplayFast.packedGroup 6 0x184c0228289088603840f18153017e2364167899d1252169432b83490a3909267b4824917ea2c24124cf6908f6018c026804502aa078c2e680be848700547b48b130e76184c7b48051055a0a244d788f7015a1cac028804b138e23642dc8391086e195c1218da11b46229423e91b0844b0e3c1c58900802b092400a8225073209ea163c5870d1d0abe2ec85db1395089600a86f7049208941cc89af128e23dc15786750cd21bbc1a1911b009e011448682c5815a015e14a82e4802b092416289c70ece251c47b828911b2195c163839712520df402b85810dea013c00a890c858f1d9c4a3804d01050b1612482c38e76184a124c2c3058a09241638cf705be278c3ef895085bf14042228958858f277c4aa876913d1092612489be858b0e6416180cb0c260b0e4df805f94d241c2027c04f009a017a112c22512ed0a7e1ef8051009e16142088eb50be2399a13cc04b00a23c8420f886b12d224e42ed8667086e0a2445088ed0a96233a11ac655046a330c4ca8289086e23c446988a50473090c25b423597b21bac3b988a70eae10dc33788f8844b08e413c804b00a22c747908435053e0b0c43582ad06fa08d44f289af138e26744df8965044a2642161c04b00a23c8421a886b163a17141cc8947137e072c1a182af805e24a214fc06300ce470c162829084f308e4028804b12ee00dc4358f210c0e10d4125827919ee09241b3427984f226fc13dc0910ed6251a13cc3990c25092e02580511e4210d4435867706c200dc3a986130c0e0144027806719ee185c30286a10e960dc43ef83388493019c37b8617100908e6028804b0b4a12944bb423580ae174422185a28203134408042298036006438c4219934e24941c688f284070144027897f13b619ec715405f8616017a0f9d02d0a1a403429e41ef8dde3bd20f6cca7031906f61048239013106a633a8128831319bc0d4413f9de6477209ec22915ee0cfc58f412f84522b32089c0f10e410336265859080ef1ccc2d088bb022e12f47fe8076819303340648d5521a6367a086c1d91f1a0c2207cc2f303b902be05a85d105861752022c0af13f2011407c9071232e14641bb83790b3e16842cc8a0f13ee27bc09c813f1402282c14a86d5048a10a450a40f9808a032e67b8308808b02bc4fc804513e2032c07c8a0f021a044c4ff812f13ee0c2406fc2090dde1cd43d1900106160a6c3e78ecf01be031417882e10abd04be5098343061204e414a8f150fea473c5049001055e2cec1898a0d0812282a089c0cb0732032c02287a306110436022830901960df43d140f98196011418486791e1627c40228a13015e27e40868a0112c6195400a80f913ed04360228309015e27e44f88247142603e44fb8f150fee3c9c13e8085097a0c6a07cc0cb008a0c24104803a819702bc4fc89f11426011409c8309142a0e3406589f7068e08543fa8f85113622a41d98a0101f2283c10a87f71e4e0e34337824704f903e605789f9052a284c02281390d9a1cc42ed86e9086e21ec08e85a5098e1ebc50540cb917a092c13d89fe808b02bc4fc8045142a27c41c68a130ece27fc76890d50db2077c30382891059011650980450b3a2834327870f13fe1bec33a873513e2032c4fb80e70312134c1aa8ec2819716742ec80af13f222f47e385f70fee27bc8f08a050a62282c12d8128808b284c506864f015e27e438789ff06861cc450089f106fe091c06589f71f8e00543fb8581008a12a44a286d9007628148ec8a0e81971b2c39a80e70312134c5048a0b0f9a37a2057c15b015e22f4065835904de18dc1288f9304061c3c86a40cb93fe032c14f84f50495032e0579181095102be09c811305be284c45e8309021a283432790010b4a19d406589ff0d9a02bc377815f01f2282c3b988990e8e0d341a789f713de08243cb87ef1401044e184829f1426057c5058a1502721ce439d810d022627fc097813114020a244f7885d0b4a0fdc90141318caa2612097c73b021a285408989ff025e27dc1a8913513dd04be39d810d142a044c4ff88bd04f5044e184907115510436509835913fe25cc27a830881f3057c7498a0a81970c241ca89ad21b102be0af89f4815706f408940978d0207b2023c2c70c19010e0238c58805313e404c40238c0617f41fe40218cbe0082008c6d90dea1422005c24d04de002c2ce836302a6028c01183c90021008e00583bd049a0d8c0a9908b10aa07bc0f980a30b3a00440b4813d147a40b41784011881a0632005c36302a60f3c097815f07a20ef4011824d06c6054c0ab8665079e02bc051815f025e04348458011027a063422d84570b42107c247885503de07ac01491d500160a241eb400b827a028c0658363031a16842c0810f06fa054c21f92030272010c26587b500162d0c5a2876705122bfa005c363015602b404b83b70015025e541856d0ee6229c126836304ae0c9c657866d0d26025c1378b14812f132c005874304f209243c087bd0ffa1e347eb835301f2273a021c0a306c62ad45b7800b069a0a245864029827a028c0658363031a16840a982dd025e057c21f8257111600a40219203072a308c25440439c8e39044438e271b96352420981310f3100a60518363027a06342d08153025e199439c828923aa0bd4344870301be481c7238e491c82372c3ac8d4880230d8c0af83bd2116) (ReplayFast.packedGroup 6 0x456440b9800204aa059c00110cd02ae00081e6815300042eb408b80020f8a03ac00115e901a600087a480cf000409a4065800211a2031c00108fd0156000879280a300042a6404f8002094a026c0011fc5012e00084dc808700043bb403180021d22016c0010e59007e0008726803b0004391401b800200b200cc00100e900560ca8d7e800300544c88001003626742d484cd0032019c4d786670bb61bac02191c3137e01340418311003e24a440f890d072e1b3c63280448037010c00c91c300ce005400089bf132226bc0aa80450b6e057c494838f086e2284771801f121a085447b40198612007489d8042802b006400a80010ea61cec00d81f70c25006e028804d002a14fc0008765100e1cec46282cf133a2884265801b008a015401888a11e823b5c143841f078e25da018c0010ea61cec3098067135e010c0328063009a10dc1be803080370054021804b03c6074a00ac01b0a92010c00a806903c6075400087530c2601140338443135e06cc374804f0b7625dc0d388f6809f16942e9899d10d625945dd89aa8037010c03480010ea60144026808b0c261bcc754401980d226fa00ac5a5008600043a980690c26019c00a815f02aa24a40228289071e26fc4d788d9066a10da00ac0010ea601a43098443002a019c00c84bd0ba628840a989af11ee1ba44ce8929071a02a200cc0010ea601a400c84430c25006600a804f00c6131424880190b8e006c2dd81670456010c1ac873900d200043a9892b0efa2344104829d018a387c30940a992ee000472584cb04c102962ce8d0c80d3010c1b5887680cf0144156404f80c619dc2624043928e00040218767137d010e000805f0fbd007e37a804e8003000400f89c70a92029403380690085029637c810080871bdc4d785db19ee26fc00a89910dda010c435863312ca011490785ab108a210c0e88991099a26fc39785651356072c36585eb067a21ec0fd82930562456448640698a92181c38380690121010e37b89af0dda12bc4bb84250b4e010c08c40678dee152400a806319ee19d403384c5133a12840af8129208e09044d789bf12ee2644494890d052a0d1c19787f71f0622ac021c6070149007e000801f138e02ac67b86f709ca0054257806300a2012c45789af133a26fc1ba84a102aa1d1426289771322011421f815f0cd20fcc37685b50b1624a44d5801d109a1bbc3d180d506fa0a4c19587f70fea20847c18f89091a02e445585230152182c0888042815715940558cf712ad02ae37b89af002a12bc5f689bf01ae12244358976803f000400f89c719ee014402586f70156275c4d28375094205542c9897b132e23041f98db5015a23f2055ccf7002a018c0558067098902ae33a80150b3a12f44ce89ab02aa057c2c781290d96193c00e892904821bbc3d180ab01aa0df41a184628157128437b8051009601343d1870f015625dc4d788b512820fcc6da8e150322390a033c39b1339007e0008015003e019c05980bf01c233dc4b640e18dee00542578bed13ae1224435897a817f03845f880be81c32c9c5f68996816702cc06bc0d70886264206bc27b13220e648a540b3802a12bc10186f712ee12244d74067895e01444b88bed0c2612f422182ad135e25fc2448998803f00044e38015087e018c2628cf7003a110c2b286ef174616940e5870f005e013c4d4401d8c2626fc387827a80030c2400a806300a2012c0009011003a13148cb89c706ea2e8c2d289bf232e014415689af133a25944d5829f059d00768088001138e076400a87350dee19d480084bd0b4a007c06b80a3003a09044bb8067133a128448489bf059e251c46c834f02ee05c40e14067937e10944d7842713da211476b8138803f005425e90010f460764257831d003e019c072899d12ee40042d286f7016626fc4d782cf11ee19a42454067803600642b3401f863a0194031806723da1f0446f401d8e6a0054834801c8003271c8fa80f1003e00542b285a308ae11943d19001000208a200fc01500c6006c00f859903b213145f8890909c60382078c051009603c41ba899c81e3005403184c50b2e2672070c7350dae07bc07887a2817f018c00a84c50cba04344df40a58dee1824034c6ef0209005600a80bf01c201a411a8f6900a2012c1258f210c9208640a980a5044a09bc121422591660e1c13788b48433012c028824b1e4210d410c892904962c742d28225014a0e341c188e911660a240f18f4711c63fb41f6423580d202fc11a8249049725fc4778391071a22e40a98920849321ac4b888ed07220e3445b8153123d08d600a8f6880d300547b48068840721ac4b2406981c202fc00a8069014b0b0c025805112fe3c844808435134e21ac4b886550c92107c58e85a5006e181c39582ad04060abc4e983670cd61b2c22189990dda37a42668bd9067a2114421885910f6091c149833b126901a607080bf002a25dc00f886b163a169412583e90ece0144156827900963c8421a80370c0e1cec032806300ce08d419c83570512161c052893700d108d602882ad088608d44ce40e1817e0054070424387220e2447440e1849203844bd8b1d0e1e207c18885a5049627a205fc015017e090c124c9bf0cb6097c02f832484870054070870f103e0c4430940e199ee470c18440bf802a090c7b4824916261cec23d8063009a)) (q (ReplayFast.packedGroup 6 0x1bd4475806903ad079e02f8b8503cb017c2db8b6283c7017c20b412f80be0bd2006c65d0cee003409741df868209147be41d98cb208e20ebc04313a106fe0a081be81ff1c5407f40cb86e601fa030c6fb0c7647d439a820901ce0a6c1858ecf019600ec03084f9045e0b4a0eac6f50e6e082406982f32089032e10491f50076037a02fc05f0195074e0908810839701940be411182ba15ec0888254837f1bd40df41338a16352a030c6f505ba0bcc03081fc82271bd40894107871e0cc2077c6e70d920a5414040eb8216355c0d8850c815f0dcc1b48290804b05cc012409381d603ba028c343015d003e0e5800f00a2054c0838f61017e0772028c6f300a2082414e873904ee3b3c10582ad02660c2c049400f839641d4048810b001d072e14e82d103960c6401841cb805e0a741689075119106ce18f8107096103962e680e50f45035602283fb012203548fa8b1681ab33dc7fc40b382ba1bbc06a85bd128a02ca0bccf9d143e197c0a4417595de394415d8e7082cf3a8c6f682b71cf900a68ba85050051050e0a190148277197423941358aae00c2088c2a5013103063af85cb20e502260608677011103e6788824f00ca0bc2064c4df07b502be32a8423058d007e00f83990f45024e38081d6811b06f451e4083837a3e2a03cc1bd079500f62ad8018804f12cc036402582ea000a011c92b0319007e05a828d051e0c4437a801f0366040435386a90e4a01a40bb8883023e014c0498541093a085a00fc1bd0512020c18886f5026a008c1dd828f072e00f407c80c9003e077c35482f1051a470c03c802703da009449583150089009605791930b2e2a24012821d080244ba013c0c906221bd400f81df0d520bc414b828f05120a3409a8023072e020c0bc901d015e464c3d7872915121004156821c803f03e40de828f05120c4437a813500460eec1cb80c9010602d48e180690d0e1c540a2801f0f42072c05787af07a6235a00fc6f5016a009c17882a5011a007c10b408d811a095200fc2a5054e007c2bb85a2804f184405a82e313b20364015802703ea138c2ba821681f306f4147831100460eec06480030e4a479403481751161032601182e70fae0e5c37a80b5051e0a241dd803d062204d44c58bcf0106470c0de83a701f2000c392830f0cfe1a0c04480c90ae61742064c8f5082e12cc71982831cb2399473980c90442114a07cc933004500f637a80b50412044407c402386221bd409a8083051a0a3c8e181d30cfe01a434386830c220eb4434811f0276050408d8167004643b44ec802b123a0fac10788f5008a0b3c2598227007a12045a241d3862206f41e586f5026a077c39281c1028206bc2af41bd83ca00c20d9c10123c9060615a880882cf1a8411840398aaa1cd413b87a305b200e20a5c6f30c3104f60798166826742741168027037a45d2049c1f50c05022e26881f280f7052c045404d847a0132031c18100c645aa03bc38b084a16bc20d86990d161a4c34d919a806b00d403d809300ee00d403d809302662d645608b8515e6193c02c41338856197439c81f9097a19747fe8f7302f23ffa049c153012504be25e86770cba1382049c03500f604bc0498ac1170a2bcc144855102662942049c03516b2024c0978ac1170a2bcc58b864f06422a0a099c24507e901ee01a812f006a2d6404981330da22e143278747027a2944005828900f504f66bb8ac082672e144478ac11de217643278133027a290c0058ae314ea3f1c1448b04827b225c528800b14de2bca099c8970bb22d1421282e9150504be2d091971595024e2c085851596465c5c2407b827a04ba02cc585043d00d65ac81d9006a06cc5c24035806a2b04265858323320f7c369884510861dcc0e8883111323de427882bb074100d601a81d903aa2b0456f813300f6178c09986d303662cdc02c87731132024a02cc1b3166e04cc126873905122bf41a68153140646ec02c8b21083e076a099c58503dd01ee01a8adf0996076456086d300f620bc418883f112a04cc0d98093166d04ce30e856e80f71b4c0d98b370c9e01ec2f68851112a024e3a3834d226a2bf203dc4cb0da613c415d81b306c615941f785a31d1d00d60ec81d515821b4c2b281e30bca074c4478035164a06cc59b8b2b068e1d1a01ac1d3111e20bc40d81d503c6179c56081ff0bca00d414a81d904ae1b4c21181f716b2132c2c18f6309f604cc2778451019e0aec20e81e70ef23024049807b1855079e0d989e683a72d640e98b3483c7078c0ec8ac110ae079c7bc8b5883ef161c1a383a083cf2c940f381ef83662cda0f3c295068e1f9a0f1cac103b2078c41f919916b1078e2b28b2503662cdc3278b2b043d076659a813914a22b0410084f683ab2d6459a8bb710ae074e41f91988267132c2c183df09f604cc27740b38db200ec20382a5054e02ca0e5c0f315cd07063508ffa837b0b6c3f641b393460de44af83088233400c82440ab855a1bc4308820903761c7c29680731de60c7c37e400f801e0b3a041cf1d01060c4407d811901561c920d3c345078106568da827e800300040de417780020eaa09ac0010609002e000800a80230004008412b8002096a08cc00104c90446000823e821b000411d410580021212080c0010b2903c6000873e8007000400140e180020c3206bc001038103160008a78817f) (ReplayFast.packedGroup 6 0x65e39c83f6832707ec10381f71776305c20841918caa0f620c4c7671505006e154801a815f07fc0578a3681ff1c4407f41878b5a146a028c38100a105de2ac8176810310ac040417988da08f200ac1a1002900761b9801c827f070409f413786be06ca01bc03702f1046e01b91aa81af0e440c440c988720322068ceff065a187c2cd4097806e025a040c65d03f101f6007807c80ff0c2c03f405d810201746cf81971d0d02067148d7d034638ca026cde9040a2d2a00cc019009901760cd8298809b0a3c15a8037803e0c24768839701ae0a2400f83990936294456083510776007c1cc827b00ba0a2408d8045077e0df404889b5138227140268037032639cc3858e9e80bb035c08d801f008a0e640c38ac101220a241cc83bb037a0c1c4da89c1138a29441a8804d0006164c2e8404d87760efc02d8683037a1a1c14783a70a2e013464f8e231cde39b4044813700ba43fc20c404d87760efc02d8683037a1a1c14783a70e160bf417d8e2f199a3a5c04488e501a2366c7468fc90322013408f8080834f39c425c8e9c830f035c0a6c01f0935035e11e801f0732035c13d866f008a007c144818701ae0e4c0f18091060e08d40a681d5106a08820c3c3990472169400f8393012205361be801f0512053437281ff034e08d20a6c22f14be080c3ba81fc826b151c717411b803e024400f839904f60a24022837d050e046c1838135072600de132887f1f0a22a40a68765006d053611c81890461046e144839303c5008e0f68597004503867fe83d508e5035e1cc823880b32cf457080591545033603c82268117037c11e401986d20db41ac80190e1e007c01b80cc8033006404540cd86b2038200cc01f0e1e00642d2833d01221b941b48287078209ea045c359003e1c3c0704037812203341434031830e461a00cc761011600dc00c80311ec103360668709057900de01b81410033022c1dd81bd05120d6400c801f01220c240de804504f60994247838b023601b201bc08b078a0eec0de801f06120d6406b8037029a011206bc309006e035c08dc69f106a12ca06bceaf097239ea045c11b003e0a3c184835902e605ec26881350a1a14cc816808b04ba00c427e853d07ce19743f884030ce6035a08dc173003e0c242c781350b26022a018c11b0061006600c8fe6844316e40488765044d075637287fb0eca08fa0e6c29719d9070600f8cc68327057c34f418b84f2297c1108387045903c610480f10e3d017e00783a700be08d2012c1690049014e441805302ed061677982b0829b1204541838b15e503a670d8eb103263932066ca5116f203a45794079846a08fc066822480af1d9c02091f514a1010603c80570082003c1d386fb02720c2451885a5084e081428e8a3f148219742e2800da0f60032057c05700f31d9c5284057808a003c1d3804100ae02bc3b58a47012216ac80085cf14961b2c6f48123147d0106524804100af057c34b849514321a5c5178045001e2904056867100c2015c514404182aa2922007c07900820cf4007407980f20d3406fc767158101e6020833d21c901063b3804106862bca00bc0d3002e0752020c34f068628bc03c898d00820c2480080ab01bd010602080af80721a5a020c98d01961a5a00ec10b09aa135c020801c80f31dac7fb8090808f057c105401980f20f14147828d015e0eec19e801f0c660c240488155050e006430380470c6609ea023c14d008e29440748b78808f007c04886e50eca0f0412d85a5008e08c20a6c01f01c309940484047824204d47da87e0806f04240a64019803e0a3c1468309006e042400c403780f205ec00f828d038201e41dd83c50cee217c18480e1008e071c01b897d030a2f82023c30910be011c166900d030b06140c584ce81c3217c286902d1eae40341778037039a011a03cc39700f20a3c07041c1872e0a3c0e082b5837a03841e541c18522007c184801902121a1c1dd83c50236053c0a8817b097a0bac0f884db03820874289802b07d10ac60398290855f13348ca425384a6257412040718a8a01c2155c65709050a9e36786cb151d0a7e1af800e852f0df4342417582ea08d20ebcafb166a1d9c114419f82be09ba0b8c6f503ad00560cf8014813b05c404e850c81530514054428795821d9411e4283856604ba02fc34302e9008e02f80228177017c05d428180be2842024c05f009109ee02f84a684f3017c536427780be2202137c05f1351099602f878284c3017c466425f80be277212dc05f101501d602f807484a7017c902424f80be0b22125c05f1f5d092602f89188487017c5bb424180be2c5211fc05f16dd08f602f8abe8477017c5be423980be2e1211ac05f15e108c602f8b62845f017c543422d80be2b62114c05f1665089e02f8b42844b017c540422180be2bda10fc05f06f5086602f8ab68417017c2d1420780be2a82101c05f143507fe02f8a4e83fb017c54241fb80be2b0a0fbc05f155d006e155801a825b3a5c74e844d1aa5049e0968e09024e3772096c12d0a3d07ce0e1813880c70a24031805f01960bd203fc6ff00fe0d941d28f1880c71bec07391b90e6a19d432f820900c6134c0a340638e6a0824073867506e61bec10380f300c5032e18580cb021607cc16582ec83e70c2c1b987ec82eb017c5278341162903d60ba89b68127063407a809283df))) (q (q (ReplayFast.packedGroup 6 0x1eb4586400b849a0d8c14581d502ae197c39c829f02a60a8c27a800b011201d4049808f0496011c034805323ba025c1428100812f011410791711449014e32f828b00ea44f402980bd041e00940b38e7d036e0ed454a406983aa0a2c02140538e4a01a408f817700a6236c24e81da811f023c32f81d5049a0d8c145815300ea0a7c00584f50496011c7518621041e174c05880bf093a05da049c65f03aa0a7c005828b07de01d60f7807502e1023e0a9829f0016018c02281d509ea023c5b885ab012604c411c409396ca058409c408f808a16c458687670055023611e8651046902160f28044810301f4579407b8f9e181c8b08eca80f301dc5334071952e161c36783ed03221694447883f1de20fe41be896a80df16ac585406d82c20122035c0eb021647341859153090d018e03183a703ae018c8fa801280c701ac0318b3480d71c3c57d406384521d4c0a681d680bf0f9406b40238e6e008a02dd11d073e174202ac30b0536032c11180ed073900fe07183a48077017c51b824106922b52018c193043100ae1248238805313a46d240218536018c1b99158802700a4009401d8b3a1f22009c01b0cfa3d2411a8013003600ac1d386fb1f4a2fc433e8f4901820df45cf85a50e6a0114048823f0462089426680ef047a039c1128247003a05d43f9812304510076010801c8057004c184401b802602443b5802b0002006c022823f044e039c2638591044900ae000804500360c9c1d3826f005208fc11383170449006e00d802980261a5a00dc02f0469004e00980012002173c3d1837d0b4a011403084f5007200a400d822700f204e200dc00f000204e400d807d04be2cf455a8671058900a680085a5000208d40078aeb15d204e45328ae080271cd41d380012002018427a85a50b8a004c11a82a7001a00a456e401185160042014c00f03562ba2006c4bd022e0204215800d010a09a449d813a802713d403087a306fa40042d28001008a0e9c13780130516004409c801b0b020d54125401b805200ac14a899314f60c8c11f4013874e09bc3d1837d200217142d280010dde011410f800d0036092c0098029005604fc01f805703fd006e02286d9015e006c014806b0057297411e82f9156900a653e824305f22da200dc17900d6093a009c0010e6a0e9c105824b00260ee4738809301b637d2006c65d0019004e000820b049638c2004cd93000e353a000c70f000200a42e183c902d605b4004816902be15cc2bd801301ce09bc1e686870c8e0fbc0f9400182be00a42b9857d0af617042de8013001219d439a815d0036015437780010372087a00dc0090612002400980290b7a170c2bd857302be05742be85c10cea1cd4377800104de04e400d87250286024c0e180db107a00ec03880308037057c39a8009002600a42de85c10af615f42b9815d0dde000402d86150c221c5c203801b07de0fac0d4802b043a01b40c680a304a901b64c5808e803709bc09c815d02b203240e1898b0036085a02dc7a3005215ec00987350225000610480ab020a000438e840700de0f6c06283ee80ab00241844015802a01b2014c0090435008e09486910135006e086892e8027002433a873523f215740398ef30e1e40043d191f10dde477400981a9085e006c36f80a9012e0a4407882690045006e00981a9001219d48fc855d0dde1e8c80087350e2a006c19b857b0131006e004867523f2157438791f11de6477400990010e6a1c540348145035210bc377859700760442009c0090cea47e42ae84950f463bcc26280130fae41e432f811a8027002433a91f91de6157424a84c507de101c06480090cea47e42ae870f23e23bcc377900100e61cd4148865f0d1203fc03d8715002608ac21d857900360362009c0f90359002637d867503c600a451885bd0b8600242c9815f02b2057400981a9016604ac387821f031a028402d8255054a07d417890f300a9016e4818055813a01c2009c7350cea078c01480090b2628c40af857d003200ec10f8012807706e40f0818c801328c42e180290b260024046879c801319d43ae8a310b86078c33a81e90b7a057c0ae80fb001206a4095892e801305b451885bd01f605ac2e085c303c607a40148cc70032164c2b28a910232067c09381a71a1200ac106803b01860024736403b8aa604b454f4009818635346e980cf001100a60b481e30736164c0aa8109008a05740b9870f033e00a402a85bd21ea016c2c9802900aa15f42de810921ea078c0b4839b02e61c3c0cf815d02aa011408184d300762e5c09a403b8a0a140c05c85610076101a09ac70f0e6a04d4061834b1eee1b6408940c385ee1c2c9058090805319d438791f90051016e06181a28053078c0cf817302aa0d940f6815d0212040c39a81cb00563ddc032802905e207d4048821700b5072e01581ca83db15f451841e389a6039a0cdc93b094606d488440fda01a183205ec5a50d3e2cb4259401583360052004c4e9089a02f42c5800901fa213200ac0151ae206646f9419d808a1a7c2e8806d833a01b20eac1d5226a04ba0eac24d06c60a820e0c225015a089a013c18f09661754013819d86de0672013c18f0baa009a06fc0df047906f60d8820a834722444a7906f1be1066e00a819b034635a20d9c01f1622184413a8a6681bf037c54b41a186e630fa095c12b0251) (ReplayFast.packedGroup 6 0x39740028dfa804b006c0108002803f006c001800b003e008609b8082803f0114118823d03fe0904112805f0485006e022801b0272007c010823f0462090411a8049020e08f427980cb03be02ba010c01f008a2ac41d8838f0ece2c2c08384f3152e0074449401f8002006c09c86d90d3e011411c8b71162e2bcc007838100a2034403185810cba02d403a86f5098610c409e401b8002011400d823916e2020458b401b808a006c0128ab1010e0076065803a8037000434f8045047e08c411a80490042041c11d823d09e601fc19e8892801b00040228091001a04e400d801d047e0904015801f004208ec48780cc804308d412083890996199c13986e9086e018c3fd8187114200ec1138f4123c216042b5401f80020074015823f008a002c14f81ff048208f4010823b121e089c12185d9003d00860ff8241071210dc4528303044a441c121401d808a0074012800b04a60082012c04504de00860438ab0803b011414f8ab1010e16142d88767067a2b541c78b0f1f36215c03d401b800204e4379804504722dc458b807d001e2bcc39c800b0082195c12c8b45002a082414e804b022e04c403140158002004e01a8b78801b000402280910db213444038161002609bc0068af304722dc45608b17052a47bc36787f70fea3e140e887e511360644031859d205231ec5bc80f707ba193c2f48095057d004e26880a50002042c0d0806a801b000402281610db209bc009800d00da08fc11a802b11263e1445481bb086e08ea009c00101bd003636c800d0b0231ec1ee804502c21d9c56a8b0f071e0a5417f8634801b01140b08ab10b621d9c56a838f01a100263b382348003002400080910e1e0052000c70f23ea004c28b8001001a44aa009c01b17e2006c37c870300262ff41414013803a006c0048013047a1be426881150412000411f8235008a089c33a8735044a01dc3268146803b1c3c381801b0df21dac00e8045001213440098001152e2c3408a8ad517e22bfc0108078803b063c5fe80d48037007411840138036004c00ec76b0e1e2c2a009c01b0e1e007400940218c9e2c3a00ec3470df21c0c00082830ed6007431d8045161a16bc1be80d10e8201e2009c70f005e004a00ec76b06b5004e56a82b30025006e1188bf100361c3c120401580720052004c01d06121c3c00a80090482006e159801a803f194c2418224803b000418490010f461c3c00a85a506fa0acc00e800b00c2004c1378b0d0502034456a401d86121c3c00a82b3008a00243d181390002109c030839f002609bc02c82591619002680085c50029001e003801f0ab9001e01081550aba001c136818504e209a401081510cbe005401280cb00121bd433b80b50d12026c38a843300ca0072004c24b041601cc41c80a901ea204c01840078aba008477980730522009401e80150316082c1f7824b1de601cc41c855f106e04940a28141031a0dcc1358009039243f400386110d0e08ca003c14f031a099c13581510cbe095c23d81f1016a019c0f5800680133a9441980ba800f063c38183ad21fa0024013830102660ae40038d64804f373c6c58e1d0c4e352a012c4bd0cba01cc01281b50fe202dc05180e0804b01cc779842b097a00947fe86fd0276028c8c44025885612f40e38f20804315747798073002a20e402281e70042018c01385d1036a21cc0124027897a197433b87370b2e191c0a488bb0c4a0faa012c7f107ee00dc0e64021887e15741f78243004a0054022824303ce10fc1f783df02be0082012c55d027e20e411a824107be00540228381004e0ee40124027808a0e0400a83a51ced00961d28e368043082c12585d11d79007604c80f309c500563d1800d80021cd41cf83a30026005480080610b9e0034031801d161a09041378070803b40042d28061000208b45698a8b15a22b5c1538de904ee0ebc0088ace802b0e8c009839f00020244022837d15aa0c24586824114ce2c2c037824701de2a5c010803b05f20abc2c0826106aa2bfa001c0250006005400591891ec1000e00e8025007a40040019193172d000e34f8139008a018c105824b00060cf41af805301161b541998eb107122dc40268238804b13d42e84015a002011401e801506660094513800b187e094a00ec03d0db200740729001004e00fc80081b100b5009e01386d901c5009e00e80e520021b6402287390d5e2e5c1798026803b00f427a801d005a06c4012850c805b1b640128510803b007401e804709ea174402780250db240a41d4806902b600b2034c64901f900b60348e3502ae1ac4016878b0c1901a612882a91c69013e0278163013d007601e84f50ba21b6401f801d037a016e1998002808f13043438170807b1ce401e87a302a6011c36c855b037e020c247819c808f054c09f8153007a01a487c80450f461ce42e8869f07ee011c12580e8807b054c02d8069011212f42608a3d0016023c01e855f028a0ccc3be403d80d2022426086d90bfe00f2047c0690112400425e8092811301a4005873900b640041fb80630d3e022404789c30127082c0de86d9007d023e33b8dfe811319dc80682ad033501a6005815300d2039404481c506661ce436c81bf0ab60114041829f04a6289a044c06901ca054c39c86d9037e156c022808901060052044c153172d01a6005818480a72c5c1208b0b152e)) (q (ReplayFast.packedGroup 5 0x2a00ec001070a369c056800a803700040b98003000e003c02283a500262e5c00a8447025d00560bd857302de0172009c001008a057c58c85bb149a0e94247805c80230004001801104c60e140b280448023000c0aa800302be00042ed85ef000e003c00183a50ece2d9457986ed00220c2409c84c908de2b0411b91d08023000439b84d300222b0406e8696802300045bc876b0bee02440088a50801b0554001400b8ece2d12003c00302be0004003812f047208941c3866f000608d4123800504de02343fb8f851e4e22a413e823b086e055402283a5010a3eac0e08199163229347144007844a000c0048235000207fc09780070536037c2fb8242800f000411c873702fa04e412185f7047a037406987cf1d9e131c11880070c0e18442a482270b6608ea004c15f0005001606980ca8007000409780010e06000c00286f300120c9c131800b161a2c5c533866f001a09bc54b829510fe1fdc3fa8f851e4e22a40d985db0dd2005421b400b800200241938263000a1c0c001800b047e08940098001047208ec37485db044a0c9c1318001048e08e4193800d04de023406f87f5052a0f0400ac11d0b4a074c09c400d82420032009c001047219bc12383270c221f3c04687f71e4e09f2005c0010ece2dc4000800b02422de401a800d84120c2c3e7814b00aa0772005c0c703a50026000800b001a0024579400d8e06054c001400b8e06003400140058e06000c00580010e06000c0028327002600541318767047e08c412d82250dd613343ec866f048e0f0445288a3114208f47938f891dc60ca414986f501960c2c0ff888d04fe084c05387d7039e0bc411d810f03b2149403183f30fe2089a00ac3270076032c137401380020c9c131824116162c3453386eb0b5219bc3ab88a11dc6085454b801d1dc6090431480cb146e469c2a5400b801600360a98ad4801700143b3815304690016000800b00020c9c1318001000a139411c8b17001a015c0078b710b0a31145b2801516022dfc122888f107e453444b8f270606195c0c78a8303b219ac0ca400d80022dc427280cb0025001600280110271002e0a98af2800b000411c8b1700ae04e40a98af300021bd45bc8a830bee2b04085829b061630fc1ae8a3307fd000e0008091008a003434f85d10036002c001800504722dc458b8b6500ae003c00f8ac10d9e37a40318b790bb2065c54182ab1689007e0108090800b0034048801f15620244006801f0036002c022802504a6021c3b380010122003400d800b027202bc36c825300062a4401e87390ba21a7c54b805300c61674587821104023964730817f030637448168033034a) (q (ReplayFast.packedGroup 3 0x1e2dc84370365001600181550002002c00380050ece2dfa002c001002201141c2800700061d9c0af83a5001e00040098005025d004e000865f0ce62b0409790790fae184414580bf05ae010c24f802304ce0602007c001001e1bc4097400f8002000c00380110ece057c579804116f217dc5608209074a01141c2800f00260c2415687d70c221c747fe8979124606bc8e8401385aa000a008c0010312001a005c001000e062400181550006057c0088001074a000c003800f008a0e140098b97001602b46cb8001008a001c001800f070a004c1d28b97001602b400a801d02e6006c1848139035e00a46b1400b8002) (ReplayFast.packedGroup 2 0x64000812f000200140038a97001a000c39b815f01ba0e942698016800f00040028a67162e003402280071616035c4508ee3072209040018f150d89001e00180d30002001458b8a67001a01141c8866f0482000c54b800915aa091c10a87f71f0a3c9c454876501221bcc0038aff23fe3b9c03185810581)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31976 : (runProg 6 (evenMask 217) (s31976,get4 s31976 0) p31976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h88 h91 h100 h112 h114 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R Z4995 u48 48) u112 112),Z882,Z882⟩,⟨(R Z1813 u100 100),Z6118,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2660,Z7248,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z207 65),Z3841,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1155,Z1155⟩,⟨Z1983,Z6382,Z1983,Z1983⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7735,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4252 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1418 u27 27),Z5603,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2176,Z6622,Z2176,Z2176⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z691 78),Z4558,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1556,(R (R Z5850 u48 48) u112 112),Z1556,Z1556⟩,⟨Z2348,Z6938,Z2348,Z2348⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z5075,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6174,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z7420,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3882,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1271 121),Z5361,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2022,Z6498,Z2022,Z2022⟩,⟨(R u121 Z2930 121),Z7761,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4380,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1438,Z5662,Z1438,Z1438⟩,⟨Z2212,Z6674,Z2212,Z2212⟩,(R Z3101 u128 128)⟩,⟨⟨Z724,Z4632,Z724,Z724⟩,⟨Z1595,Z5974,Z1595,Z1595⟩,⟨(R u78 Z2394 78),Z7002,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z1023,(R (R Z5141 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1925,Z6298,Z1925,Z1925⟩,⟨(R u117 Z2747 117),Z7465,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z332 u87 87),Z4116,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1313,(R (R Z5402 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u120 Z2066 120),Z6542,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2946,Z7827,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),Z4436,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1502,(R (R Z5735 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2238,Z6754,Z2238,Z2238⟩,(R u64 Z3172 64)⟩,⟨⟨(R u77 Z743 77),(R (R Z4669 u48 48) u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1638,Z6022,Z1638,Z1638⟩,⟨Z2441,Z7038,Z2441,Z2441⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1100 u24 24),(R Z5233 u87 87),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1962,Z6336,Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z7558,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4188,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1375 91),(R (R Z5535 u48 48) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2128 121),Z6578,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 Z637 77),Z4482,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1533,(R (R Z5799 u48 48) u112 112),Z1533,Z1533⟩,⟨(R (R Z2293 u100 100) u112 112),Z6886,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4726,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1734,Z6072,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z901,(R (R Z5022 u48 48) u112 112),Z901,Z901⟩,⟨Z1817,Z6132,Z1817,Z1817⟩,⟨Z2668,Z7252,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5312 u87 87),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z1998,Z6406,Z1998,Z1998⟩,⟨(R (R u120 Z2906 120) u128 128),Z7739,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u78 Z479 78),Z4272,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u91 Z1423 91),Z5612,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2182,Z6636,Z2182,Z2182⟩,(R u64 Z3070 64)⟩,⟨⟨(R u78 Z696 78),(R (R Z4564 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1563,(R Z5855 u114 114),Z1563,Z1563⟩,⟨Z2365,Z6943,Z2365,Z2365⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z5081 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z6194,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),Z7444,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R u121 Z1279 121),Z5370,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2027,Z6506,Z2027,Z2027⟩,⟨(R u121 Z2934 121),Z7779,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4396 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,(R (R Z5680 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2217,Z6690,Z2217,Z2217⟩,Z3105⟩,⟨⟨(R Z731 u13 13),(R (R (R Z4650 u48 48) u112 112) u114 114),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1609,Z5988,Z1609,Z1609⟩,⟨Z2413,Z7006,Z2413,Z2413⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1044,(R (R Z5165 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1935,Z6312,Z1935,Z1935⟩,⟨(R u117 Z2751 117),Z7480,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4128,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1330,Z5415,Z1330,Z1330⟩,⟨(R u57 Z2086 57),Z6549,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z590 68),(R Z4446 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R (R Z5754 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2242,Z6790,Z2242,Z2242⟩,(R Z3205 u128 128)⟩,⟨⟨(R u77 Z747 77),(R Z4674 u114 114),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u88 Z1649 88),Z6042,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2446,Z7078,Z2446,Z2446⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u88 Z1105 88),(R Z5242 u87 87),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1966,Z6350,Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z7688,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4204 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1386 91),(R (R Z5559 u48 48) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2149,Z6584,Z2149,Z2149⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 (R u77 Z679 77) 78),Z4496,(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨(R u78 Z1538 78),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2316,Z6902,Z2316,Z2316⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z809 u112 112),Z4732,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6081,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2581,Z7155,Z2581,Z2581⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z916 u114 114),(R (R Z5039 u48 48) u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1828 4),Z6142,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2697 120),Z7262,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R u88 (R Z1229 u87 87) 88),Z5338,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2005,Z6418,Z2005,Z2005⟩,⟨(R u57 Z2919 57),Z7745,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z500,(R Z4292 u114 114),Z500,Z500⟩,⟨(R u91 Z1427 91),(R (R Z5633 u48 48) u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2186,Z6644,Z2186,Z2186⟩,Z3086⟩,⟨⟨Z710,(R (R Z4596 u48 48) u112 112),Z710,Z710⟩,⟨Z1573,Z5868,Z1573,Z1573⟩,⟨Z2380,Z6987,Z2380,Z2380⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5109 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6210,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z7449,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z303,Z3971,Z303,Z303⟩,⟨Z1293,(R (R Z5383 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2031,Z6514,Z2031,Z2031⟩,⟨(R u121 Z2938 121),Z7791,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4416,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1473 u13 13),(R (R Z5690 u48 48) u112 112),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2222,Z6716,Z2222,Z2222⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u77 Z735 77),(R (R Z4661 u48 48) u112 112),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u64 Z1616 64),Z6002,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2417,Z7012,Z2417,Z2417⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5177 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,Z6320,Z1945,Z1945⟩,⟨(R u53 Z2759 53),Z7518,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4150,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1337,Z5512,Z1337,Z1337⟩,⟨(R u121 Z2112 121),Z6554,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z4460,(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨Z1518,(R (R (R Z5768 u48 48) u112 112) u114 114),Z1518,Z1518⟩,⟨(R Z2267 u48 48),Z6839,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3209⟩,⟨⟨Z751,(R Z4690 u114 114),Z751,Z751⟩,⟨(R u65 Z1692 65),Z6050,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u112 112),Z7092,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3809,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u88 Z1116 88),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1972,Z6364,Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z7693,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4220 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),(R (R Z5570 u48 48) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2161,Z6604,Z2161,Z2161⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 (R u77 Z683 77) 78),Z4512,(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R u78 Z1542 78),(R (R Z5822 u48 48) u112 112),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2321 u13 13),Z6908,(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3331⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6088,Z1765,Z1765⟩,⟨Z2623,Z7192,Z2623,Z2623⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5066 u48 48) u87 87) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1836 4),Z6150,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z7280,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3878,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1254 57),(R Z5346 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2011,Z6430,Z2011,Z2011⟩,⟨(R u57 Z2926 57),Z7755,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4370,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1432,(R Z5641 u114 114),Z1432,Z1432⟩,⟨Z2198,Z6658,Z2198,Z2198⟩,Z3094⟩,⟨⟨Z714,Z4620,Z714,Z714⟩,⟨(R u91 Z1586 91),Z5958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u78 Z2384 78),Z6995,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5121 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z6222,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z7457,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z322,Z4080,Z322,Z322⟩,⟨Z1302,(R (R (R Z5397 u48 48) u112 112) u114 114),Z1302,Z1302⟩,⟨(R (R Z2055 u48 48) u56 56),Z6533,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2942 121),Z7804,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4424,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u77 Z1487 77),(R (R Z5710 u48 48) u112 112),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2232,Z6728,Z2232,Z2232⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z739,(R (R Z4665 u48 48) u112 112),Z739,Z739⟩,⟨(R u64 Z1625 64),Z6010,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2421,Z7024,Z2421,Z2421⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1082,Z5192,Z1082,Z1082⟩,⟨Z1954,Z6328,Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z7528,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4164 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1368 91),Z5519,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2121 121),Z6562,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4468,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u78 Z1529 78),(R (R Z5773 u48 48) u112 112),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2278,Z6852,Z2278,Z2278⟩,Z3257⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4706,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1703 65),Z6064,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7128,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3835,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1140,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1140,Z1140⟩,⟨Z1976,Z6374,Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z7701,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z456,(R Z4236 u87 87),Z456,Z456⟩,⟨Z1407,Z5588,Z1407,Z1407⟩,⟨Z2166,Z6610,Z2166,Z2166⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z4546,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨(R u78 Z1546 78),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2332,Z6933,Z2332,Z2332⟩,Z3351⟩,⟨⟨Z859,(R (R Z4972 u48 48) u112 112),Z859,Z859⟩,⟨Z1789,Z6102,Z1789,Z1789⟩,⟨Z2645,Z7205,Z2645,Z2645⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5001,Z885,Z885⟩,⟨(R Z1814 u100 100),Z6126,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,Z7249,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z208 65),Z3854,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u88 Z1219 88),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z1984,Z6386,Z1984,Z1984⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7736,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u78 Z473 78),Z4258,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1419 u27 27),Z5605,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2177,Z6630,Z2177,Z2177⟩,Z3052⟩,⟨⟨(R u78 Z692 78),Z4560,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1557,(R (R Z5851 u48 48) u112 112),Z1557,Z1557⟩,⟨Z2353,Z6940,Z2353,Z2353⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z5076,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6176,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z7434,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3883,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5366 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2024,Z6500,Z2024,Z2024⟩,⟨(R u121 Z2931 121),Z7763,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z541,Z4382,Z541,Z541⟩,⟨Z1439,(R (R Z5665 u48 48) u112 112),Z1439,Z1439⟩,⟨Z2214,Z6678,Z2214,Z2214⟩,Z3102⟩,⟨⟨Z725,Z4642,Z725,Z725⟩,⟨(R u91 Z1598 91),Z5976,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2395 u112 112),Z7003,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z5147,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1929,Z6306,Z1929,Z1929⟩,⟨(R u117 Z2748 117),Z7470,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z333 u87 87),Z4118,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1317,(R Z5406 u114 114),Z1317,Z1317⟩,⟨(R u120 Z2072 120),Z6544,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2947 57),Z7834,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4440,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1504,(R (R Z5736 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2239,Z6756,Z2239,Z2239⟩,(R u64 Z3173 64)⟩,⟨⟨(R u77 Z744 77),(R (R Z4670 u48 48) u112 112),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u88 Z1640 88),Z6030,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2443,Z7042,Z2443,Z2443⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,(R Z5236 u87 87),Z1101,Z1101⟩,⟨Z1963,Z6338,Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z7589,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),(R Z4192 u87 87),(R u88 (R u68 Z379 68) 88),(R u88 (R u68 Z379 68) 88)⟩,⟨(R u91 Z1378 91),Z5541,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2131,Z6580,Z2131,Z2131⟩,Z2999⟩,⟨⟨(R u77 Z639 77),(R (R Z4486 u48 48) u112 112),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u78 Z1534 78),(R (R Z5800 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6892,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3263⟩,⟨⟨(R u78 Z787 78),Z4728,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1736,Z6074,Z1736,Z1736⟩,⟨Z2572,Z7135,Z2572,Z2572⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u114 114),(R (R Z5029 u48 48) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1822 4),Z6134,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,Z7253,Z2669,Z2669⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3866,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5327,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2001,Z6410,Z2001,Z2001⟩,⟨(R u57 Z2916 57),Z7741,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4286 u48 48) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u91 Z1424 91),(R (R Z5618 u48 48) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2183,Z6638,Z2183,Z2183⟩,(R u64 Z3071 64)⟩,⟨⟨(R u78 Z698 78),Z4570,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1567,(R Z5861 u114 114),Z1567,Z1567⟩,⟨(R (R Z2370 u14 14) u48 48),Z6955,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z5087,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),Z6196,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z7445,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z296,Z3891,Z296,Z296⟩,⟨(R u121 Z1280 121),(R (R Z5375 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2028,Z6508,Z2028,Z2028⟩,⟨(R u121 Z2935 121),Z7783,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4398 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u13 13),Z5686,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2219,Z6692,Z2219,Z2219⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u77 Z732 77),(R (R (R Z4652 u48 48) u112 112) u114 114),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u64 Z1610 64),Z5990,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2414,Z7009,Z2414,Z2414⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3743,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5172 u48 48) u112 112) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6314,Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z7481,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4134,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z5416,Z1331,Z1331⟩,⟨(R u57 Z2089 57),Z6550,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z592 68),(R Z4448 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1511,Z5760,Z1511,Z1511⟩,⟨Z2245,Z6802,Z2245,Z2245⟩,(R Z3206 u128 128)⟩,⟨⟨Z748,(R Z4676 u114 114),Z748,Z748⟩,⟨(R Z1655 u128 128),Z6044,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2447,Z7079,Z2447,Z2447⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3805,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u88 Z1113 88),(R Z5244 u87 87),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z1968,Z6358,Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z7689,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4206 u87 87),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u91 Z1388 91),(R (R (R Z5566 u48 48) u112 112) u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2151,Z6588,Z2151,Z2151⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z4506,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1539,(R (R Z5818 u48 48) u112 112),Z1539,Z1539⟩,⟨(R Z2318 u13 13),Z6904,(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u64 Z3277 64)⟩,⟨⟨Z811,Z4905,Z811,Z811⟩,⟨(R (R Z1762 u100 100) u114 114),Z6082,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2582,Z7160,Z2582,Z2582⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5040 u48 48) u112 112),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6144,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2699 120),Z7266,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3875,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,Z5339,Z1235,Z1235⟩,⟨Z2008,Z6422,Z2008,Z2008⟩,⟨(R u57 Z2920 57),Z7746,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4308,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1429 91),(R (R Z5635 u48 48) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2187,Z6646,Z2187,Z2187⟩,Z3087⟩,⟨⟨Z711,(R Z4600 u114 114),Z711,Z711⟩,⟨(R u91 Z1580 91),Z5872,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u78 Z2381 78),Z6988,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5113,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z6212,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),Z7450,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z304,(R Z4056 u87 87),Z304,Z304⟩,⟨Z1296,Z5387,Z1296,Z1296⟩,⟨(R (R Z2051 u48 48) u56 56),Z6518,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2939 121),Z7797,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4418,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u77 Z1476 77),(R (R Z5691 u48 48) u112 112),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2223,Z6717,Z2223,Z2223⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z736,(R (R Z4662 u48 48) u112 112),Z736,Z736⟩,⟨Z1618,Z6004,Z1618,Z1618⟩,⟨Z2418,Z7013,Z2418,Z2418⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5182 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z6322,Z1949,Z1949⟩,⟨(R u53 Z2760 53),Z7522,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4156,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z5513,Z1338,Z1338⟩,⟨(R u121 Z2115 121),Z6557,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z4462,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R Z1521 u14 14),(R (R Z5769 u48 48) u112 112),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2268 u48 48),Z6843,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3211⟩,⟨⟨Z756,(R Z4692 u114 114),Z756,Z756⟩,⟨(R u65 Z1694 65),Z6058,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u112 112),Z7118,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u88 Z1117 88),(R Z5263 u87 87),(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨Z1973,Z6366,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7694,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4224 u87 87),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u91 Z1392 91),(R (R Z5571 u48 48) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2162,Z6606,Z2162,Z2162⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z4520,(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R u78 Z1543 78),Z5837,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u77 Z2325 77),Z6913,(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3337⟩,⟨⟨(R u65 Z845 65),(R Z4935 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6090,Z1782,Z1782⟩,⟨Z2634,Z7193,Z2634,Z2634⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),(R Z5071 u87 87),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),Z6154,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z7287,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3879,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5350,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2012,Z6442,Z2012,Z2012⟩,⟨(R u57 Z2927 57),Z7756,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4372,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1433,(R Z5642 u114 114),Z1433,Z1433⟩,⟨Z2199,Z6660,Z2199,Z2199⟩,Z3098⟩,⟨⟨Z715,(R (R Z4622 u48 48) u112 112),Z715,Z715⟩,⟨Z1589,Z5962,Z1589,Z1589⟩,⟨Z2391,Z6996,Z2391,Z2391⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u68 Z1013 68) 88),Z5125,(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨(R u117 Z1917 117),Z6226,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z7458,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z328 u87 87),Z4092,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1305,(R (R Z5398 u48 48) u112 112),Z1305,Z1305⟩,⟨(R (R Z2056 u48 48) u56 56),Z6534,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2943 121),Z7805,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4428,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,(R (R Z5718 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2233,Z6744,Z2233,Z2233⟩,Z3158⟩,⟨⟨Z740,(R (R Z4666 u48 48) u112 112),Z740,Z740⟩,⟨(R u88 Z1634 88),Z6012,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2438,Z7027,Z2438,Z2438⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R Z5194 u87 87),Z1093,Z1093⟩,⟨Z1955,Z6330,Z1955,Z1955⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7535,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),(R Z4168 u114 114),(R u88 (R u68 Z372 68) 88),(R u88 (R u68 Z372 68) 88)⟩,⟨(R u91 Z1372 91),Z5520,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2123 121),Z6570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4472,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1530,(R Z5777 u114 114),Z1530,Z1530⟩,⟨Z2284,Z6860,Z2284,Z2284⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4708,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1706,Z6065,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7129,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3837,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1146,Z1146⟩,⟨Z1977,Z6376,Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7702,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4246 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1409,(R (R Z5591 u48 48) u112 112),Z1409,Z1409⟩,⟨Z2171,Z6612,Z2171,Z2171⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z4548,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨Z1548,(R (R Z5844 u48 48) u112 112),Z1548,Z1548⟩,⟨(R u77 Z2334 77),Z6935,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3352⟩,⟨⟨Z864,Z4977,Z864,Z864⟩,⟨Z1802,Z6110,Z1802,Z1802⟩,⟨Z2647,Z7212,Z2647,Z2647⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,(R (R Z5005 u48 48) u112 112),Z888,Z888⟩,⟨(R Z1815 u100 100),Z6128,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,Z7250,Z2665,Z2665⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3859,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u120 (R u88 Z1221 88) 120),(R (R Z5301 u87 87) u114 114),(R u120 (R u88 Z1221 88) 120),(R u120 (R u88 Z1221 88) 120)⟩,⟨Z1986,Z6392,Z1986,Z1986⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7737,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨Z476,Z4264,Z476,Z476⟩,⟨Z1420,Z5607,Z1420,Z1420⟩,⟨Z2178,Z6632,Z2178,Z2178⟩,(R u64 Z3057 64)⟩,⟨⟨(R u78 Z693 78),(R (R Z4562 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1561,(R (R Z5852 u48 48) u112 112),Z1561,Z1561⟩,⟨Z2354,Z6941,Z2354,Z2354⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z5078,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6178,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z7440,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5367 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2025,Z6502,Z2025,Z2025⟩,⟨(R u121 Z2932 121),Z7772,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,Z4392,Z546,Z546⟩,⟨Z1446,Z5671,Z1446,Z1446⟩,⟨Z2215,Z6682,Z2215,Z2215⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z728 u13 13),Z4644,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R Z1603 u87 87),Z5978,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2401,Z7004,Z2401,Z2401⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5150 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,Z6308,Z1931,Z1931⟩,⟨(R u117 Z2749 117),Z7471,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,⟨Z1326,(R Z5407 u114 114),Z1326,Z1326⟩,⟨(R (R Z2078 u100 100) u112 112),Z6546,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2948 57),Z7837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4442 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,(R (R Z5737 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2240,Z6779,Z2240,Z2240⟩,(R u64 Z3174 64)⟩,⟨⟨(R u77 Z745 77),(R (R Z4671 u48 48) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u88 Z1643 88),Z6032,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2444,Z7043,Z2444,Z2444⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u88 Z1103 88),(R Z5238 u87 87),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1964,Z6340,Z1964,Z1964⟩,⟨(R u117 Z2789 117),Z7594,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,(R Z4198 u87 87),Z387,Z387⟩,⟨(R u91 Z1379 91),(R (R Z5544 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2136,Z6581,Z2136,Z2136⟩,(R u57 Z3000 57)⟩,⟨⟨(R u77 Z641 77),(R (R Z4488 u48 48) u112 112),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1535,(R (R Z5801 u48 48) u112 112),Z1535,Z1535⟩,⟨Z2295,Z6897,Z2295,Z2295⟩,(R u64 Z3265 64)⟩,⟨⟨(R u78 Z796 78),Z4730,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1738,Z6078,Z1738,Z1738⟩,⟨Z2573,Z7141,Z2573,Z2573⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z914 u114 114),(R (R (R Z5036 u48 48) u112 112) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1825 4),Z6138,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u56 56),Z7254,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3868,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u120 (R u88 Z1226 88) 120),(R (R Z5333 u48 48) u112 112),(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z2002,Z6412,Z2002,Z2002⟩,⟨(R u57 Z2917 57),Z7743,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z490,(R (R Z4288 u48 48) u112 112),Z490,Z490⟩,⟨(R u91 Z1425 91),(R (R Z5625 u48 48) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2184,Z6640,Z2184,Z2184⟩,Z3072⟩,⟨⟨(R u78 Z704 78),Z4586,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1568,(R Z5862 u114 114),Z1568,Z1568⟩,⟨(R (R Z2374 u14 14) u48 48),Z6956,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5102,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6202,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z7447,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z301,Z3923,Z301,Z301⟩,⟨Z1288,(R Z5376 u114 114),Z1288,Z1288⟩,⟨Z2029,Z6510,Z2029,Z2029⟩,⟨(R u121 Z2936 121),Z7784,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4400 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u13 13),(R (R (R Z5687 u48 48) u112 112) u114 114),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2220,Z6694,Z2220,Z2220⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u77 Z733 77),(R (R Z4654 u48 48) u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1612,Z5998,Z1612,Z1612⟩,⟨Z2415,Z7010,Z2415,Z2415⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3745,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5175 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,Z6316,Z1939,Z1939⟩,⟨Z2753,Z7483,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z4142,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,Z5417,Z1335,Z1335⟩,⟨(R u57 Z2095 57),Z6552,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2952 57)⟩,⟨⟨Z595,Z4452,Z595,Z595⟩,⟨Z1513,(R (R Z5761 u48 48) u112 112),Z1513,Z1513⟩,⟨(R Z2264 u48 48),Z6829,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3207 u128 128)⟩,⟨⟨Z749,(R Z4686 u114 114),Z749,Z749⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u112 112),Z7086,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u88 Z1114 88),(R Z5245 u87 87),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z1969,Z6360,Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z7691,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4208 u87 87),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u91 Z1389 91),(R (R Z5567 u48 48) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2154,Z6592,Z2154,Z2154⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4508,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R u78 Z1540 78),(R (R Z5820 u48 48) u112 112),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2319 u13 13),Z6906,(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨(R u1 Z814 1),Z4907,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u114 114),Z6084,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2585,Z7167,Z2585,Z2585⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),(R (R Z5041 u48 48) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1833 4),Z6146,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2710 120),Z7274,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z250 u14 14),Z3876,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),Z5342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2009,Z6426,Z2009,Z2009⟩,⟨(R u57 Z2921 57),Z7751,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z515,Z4310,Z515,Z515⟩,⟨(R u91 Z1430 91),(R (R Z5636 u48 48) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2188,Z6654,Z2188,Z2188⟩,Z3092⟩,⟨⟨Z712,Z4604,Z712,Z712⟩,⟨Z1583,Z5954,Z1583,Z1583⟩,⟨Z2382,Z6989,Z2382,Z2382⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u88 (R u68 Z1008 68) 88),Z5114,(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨(R u117 Z1911 117),Z6214,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),Z7451,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z306,Z4072,Z306,Z306⟩,⟨Z1299,(R (R Z5390 u48 48) u112 112),Z1299,Z1299⟩,⟨(R Z2052 u48 48),Z6524,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2940 121),Z7799,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4420,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u77 Z1481 77),(R (R Z5692 u48 48) u112 112),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2224,Z6723,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z737,(R (R Z4663 u48 48) u112 112),Z737,Z737⟩,⟨(R u64 Z1619 64),Z6006,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2419,Z7018,Z2419,Z2419⟩,Z3467⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1070 u87 87),Z5186,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1951,Z6324,Z1951,Z1951⟩,⟨(R u53 Z2761 53),Z7526,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4162 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1339,(R (R Z5514 u48 48) u112 112),Z1339,Z1339⟩,⟨(R u121 Z2117 121),Z6558,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z4464,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1527,(R (R Z5771 u48 48) u112 112),Z1527,Z1527⟩,⟨Z2271,Z6845,Z2271,Z2271⟩,(R u64 Z3221 64)⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨(R u65 Z1698 65),Z6060,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u112 112),Z7119,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3530⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3830,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u88 Z1118 88),(R Z5267 u87 87),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7695,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u91 Z1393 91),Z5585,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2163,Z6608,Z2163,Z2163⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z4524,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨Z1544,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1544,Z1544⟩,⟨Z2326,Z6914,Z2326,Z2326⟩,Z3339⟩,⟨⟨(R u65 Z849 65),Z4938,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6092,Z1787,Z1787⟩,⟨Z2635,Z7198,Z2635,Z2635⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u87 87),(R Z5072 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1838 4),Z6158,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z7407,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z264,Z3880,Z264,Z264⟩,⟨(R u121 Z1268 121),Z5351,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2014,Z6494,Z2014,Z2014⟩,⟨(R u57 Z2928 57),Z7759,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z526,Z4374,Z526,Z526⟩,⟨Z1435,Z5646,Z1435,Z1435⟩,⟨Z2207,Z6664,Z2207,Z2207⟩,(R Z3099 u128 128)⟩,⟨⟨Z722,(R (R Z4624 u48 48) u112 112),Z722,Z722⟩,⟨(R u91 Z1591 91),Z5970,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u78 Z2392 78),Z6997,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u88 (R u68 Z1015 68) 88),Z5126,(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨Z1919,Z6294,Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z7461,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z329,(R (R Z4096 u48 48) u112 112),Z329,Z329⟩,⟨Z1310,(R (R Z5400 u48 48) u112 112),Z1310,Z1310⟩,⟨(R u120 Z2059 120),Z6536,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2944 121),Z7812,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4430,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,(R (R Z5725 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,(R u64 Z3170 64)⟩,⟨⟨Z741,(R (R Z4667 u48 48) u112 112),Z741,Z741⟩,⟨Z1635,Z6014,Z1635,Z1635⟩,⟨Z2439,Z7028,Z2439,Z2439⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3783,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1098 u24 24),(R (R (R Z5201 u48 48) u87 87) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1957,Z6332,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7549,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4182,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1373 91),(R (R Z5525 u48 48) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2125 121),Z6572,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4474,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1531,(R (R Z5789 u48 48) u112 112),Z1531,Z1531⟩,⟨(R (R Z2289 u100 100) u112 112),Z6871,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4722,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7132,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3839,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1151 u24 24),(R (R (R (R Z5292 u48 48) u87 87) u112 112) u114 114),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1978,Z6378,Z1978,Z1978⟩,⟨(R u117 Z2846 117),Z7727,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4248 u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1410,Z5597,Z1410,Z1410⟩,⟨Z2173,Z6614,Z2173,Z2173⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z689 78),Z4550,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,(R (R Z5845 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u77 Z2336 77),Z6936,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3353⟩,⟨⟨Z877,Z4981,Z877,Z877⟩,⟨Z1803,Z6112,Z1803,Z1803⟩,⟨Z2649,Z7238,Z2649,Z2649⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,(R (R Z5014 u48 48) u112 112),Z895,Z895⟩,⟨(R Z1816 u100 100),Z6130,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2666,Z7251,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z3860,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u88 Z1222 88),(R Z5310 u87 87),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z1995,Z6394,Z1995,Z1995⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7738,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4266,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1421 91),(R (R Z5610 u48 48) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2180,Z6634,Z2180,Z2180⟩,(R u64 Z3069 64)⟩,⟨⟨(R u78 Z695 78),(R (R Z4563 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1562,(R Z5854 u114 114),Z1562,Z1562⟩,⟨Z2356,Z6942,Z2356,Z2356⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z5080,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z6180,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),Z7441,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5368,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2026,Z6504,Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z7773,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4394 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R (R Z5673 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2216,Z6689,Z2216,Z2216⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z729 u13 13),Z4648,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨Z2412,Z7005,Z2412,Z2412⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5158 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,Z6310,Z1933,Z1933⟩,⟨(R u117 Z2750 117),Z7476,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4126,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,⟨(R u57 Z2949 57),Z7843,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4444 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R Z5738 u114 114),Z1507,Z1507⟩,⟨Z2241,Z6787,Z2241,Z2241⟩,Z3183⟩,⟨⟨(R u77 Z746 77),(R (R Z4672 u48 48) u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u88 Z1646 88),Z6034,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2445,Z7071,Z2445,Z2445⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u88 Z1104 88),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1965,Z6342,Z1965,Z1965⟩,⟨(R u53 Z2817 53),Z7608,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4202 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R (R Z5552 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2147,Z6582,Z2147,Z2147⟩,(R u57 Z3002 57)⟩,⟨⟨(R u77 Z651 77),Z4494,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u78 Z1536 78),(R Z5802 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2306,Z6898,Z2306,Z2306⟩,(R u64 Z3268 64)⟩,⟨⟨(R u78 Z798 78),Z4731,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1743,Z6080,Z1743,Z1743⟩,⟨Z2576,Z7142,Z2576,Z2576⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),(R (R Z5037 u48 48) u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1827 4),Z6140,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u56 56),Z7255,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5334 u114 114),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2004,Z6414,Z2004,Z2004⟩,⟨(R u57 Z2918 57),Z7744,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,(R Z4290 u114 114),Z493,Z493⟩,⟨(R u91 Z1426 91),(R (R (R Z5632 u48 48) u112 112) u114 114),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2185,Z6642,Z2185,Z2185⟩,Z3076⟩,⟨⟨Z705,Z4588,Z705,Z705⟩,⟨Z1569,Z5867,Z1569,Z1569⟩,⟨Z2379,Z6982,Z2379,Z2379⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨(R u88 (R u68 Z1002 68) 88),(R (R Z5108 u48 48) u112 112),(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨(R u117 Z1905 117),Z6206,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z7448,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z302,(R (R Z3946 u48 48) u112 112),Z302,Z302⟩,⟨Z1291,Z5380,Z1291,Z1291⟩,⟨Z2030,Z6512,Z2030,Z2030⟩,⟨(R u121 Z2937 121),Z7788,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4414,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u13 13),(R (R Z5688 u48 48) u112 112),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2221,Z6702,Z2221,Z2221⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u77 Z734 77),(R (R Z4656 u48 48) u112 112),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u64 Z1613 64),Z6000,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2416,Z7011,Z2416,Z2416⟩,Z3460⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3746,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5176 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z6318,Z1942,Z1942⟩,⟨(R u53 Z2758 53),Z7513,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4144,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1336,Z5511,Z1336,Z1336⟩,⟨(R u57 Z2102 57),Z6553,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z4458,(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1515,(R Z5762 u114 114),Z1515,Z1515⟩,⟨Z2266,Z6835,Z2266,Z2266⟩,(R Z3208 u128 128)⟩,⟨⟨Z750,(R Z4688 u114 114),Z750,Z750⟩,⟨(R u65 Z1689 65),Z6048,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u112 112),Z7091,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3808,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u88 Z1115 88),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z1971,Z6362,Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z7692,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4212 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),(R (R Z5569 u48 48) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2157,Z6602,Z2157,Z2157⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z4510,(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨Z1541,(R (R Z5821 u48 48) u112 112),Z1541,Z1541⟩,⟨(R Z2320 u13 13),Z6907,(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3325⟩,⟨⟨(R u65 Z840 65),(R (R Z4914 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6086,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2613,Z7191,Z2613,Z2613⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u27 27),(R Z5059 u87 87),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1834 4),Z6148,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7275,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R Z254 u14 14),Z3877,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z5345 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2010,Z6428,Z2010,Z2010⟩,⟨(R u57 Z2922 57),Z7754,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4312,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1431,(R (R Z5637 u48 48) u112 112),Z1431,Z1431⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,Z3093⟩,⟨⟨Z713,Z4616,Z713,Z713⟩,⟨(R u91 Z1585 91),Z5956,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u78 Z2383 78),Z6992,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5120 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z6218,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),Z7453,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z316,Z4076,Z316,Z316⟩,⟨Z1300,Z5395,Z1300,Z1300⟩,⟨(R (R Z2054 u48 48) u56 56),Z6526,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2941 121),Z7800,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4422,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1484,Z5707,Z1484,Z1484⟩,⟨Z2226,Z6725,Z2226,Z2226⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z738,(R (R Z4664 u48 48) u112 112),Z738,Z738⟩,⟨(R u64 Z1622 64),Z6008,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2420,Z7019,Z2420,Z2420⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,Z5191,Z1076,Z1076⟩,⟨Z1952,Z6326,Z1952,Z1952⟩,⟨(R u53 Z2762 53),Z7527,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),(R (R Z4163 u48 48) u112 112),(R u88 (R u68 Z366 68) 88),(R u88 (R u68 Z366 68) 88)⟩,⟨Z1340,(R Z5515 u114 114),Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z6560,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4466,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1528,(R (R Z5772 u48 48) u112 112),Z1528,Z1528⟩,⟨Z2272,Z6848,Z2272,Z2272⟩,Z3237⟩,⟨⟨(R Z779 u14 14),Z4704,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z6062,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2453,Z7124,Z2453,Z2453⟩,Z3531⟩⟩,⟨⟨⟨Z175,Z3833,Z175,Z175⟩,⟨Z1127,(R (R (R Z5270 u48 48) u87 87) u112 112),Z1127,Z1127⟩,⟨Z1975,Z6372,Z1975,Z1975⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7697,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z440,(R (R (R Z4228 u48 48) u87 87) u112 112),Z440,Z440⟩,⟨Z1394,Z5586,Z1394,Z1394⟩,⟨Z2164,Z6609,Z2164,Z2164⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R (R Z4528 u48 48) u112 112),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u78 Z1545 78),(R (R (R Z5841 u48 48) u112 112) u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u77 Z2330 77),Z6932,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3341⟩,⟨⟨(R u65 Z854 65),(R (R Z4945 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6094,Z1788,Z1788⟩,⟨Z2639,Z7199,Z2639,Z2639⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5074,Z970,Z970⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7418,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3881,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1270 121),(R (R Z5356 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2021,Z6496,Z2021,Z2021⟩,⟨(R u57 Z2929 57),Z7760,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4376,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1436,Z5652,Z1436,Z1436⟩,⟨Z2210,Z6666,Z2210,Z2210⟩,(R Z3100 u128 128)⟩,⟨⟨Z723,(R Z4628 u114 114),Z723,Z723⟩,⟨(R u91 Z1592 91),Z5972,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u78 Z2393 78),Z6998,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3733,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5131 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6296,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7462,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z330 u87 87),Z4104,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1311,(R (R Z5401 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2060,Z6538,Z2060,Z2060⟩,⟨(R u121 Z2945 121),Z7824,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4432,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1501,(R (R (R Z5732 u48 48) u112 112) u114 114),Z1501,Z1501⟩,⟨Z2237,Z6749,Z2237,Z2237⟩,(R u64 Z3171 64)⟩,⟨⟨(R u77 Z742 77),(R (R Z4668 u48 48) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u88 Z1637 88),Z6018,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2440,Z7031,Z2440,Z2440⟩,Z3473⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1099 u24 24),(R (R (R Z5228 u48 48) u87 87) u112 112),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z1961,Z6334,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7554,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u88 (R u68 Z377 68) 88),Z4186,(R u88 (R u68 Z377 68) 88),(R u88 (R u68 Z377 68) 88)⟩,⟨(R u91 Z1374 91),Z5531,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2126 121),Z6574,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z4476,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u78 Z1532 78),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6878,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z783 u48 48),Z4724,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1729,Z6070,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7133,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3840,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R Z1153 u24 24),(R (R (R Z5295 u48 48) u87 87) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1982,Z6380,Z1982,Z1982⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7733,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4250 u87 87),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1415 u27 27),(R (R Z5601 u48 48) u112 112),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2175,Z6618,Z2175,Z2175⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z690 78),Z4552,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1555,(R (R Z5846 u48 48) u112 112),Z1555,Z1555⟩,⟨Z2342,Z6937,Z2342,Z2342⟩,Z3355⟩,⟨⟨Z879,(R (R Z4984 u48 48) u112 112),Z879,Z879⟩,⟨Z1808,Z6114,Z1808,Z1808⟩,⟨Z2658,Z7245,Z2658,Z2658⟩,Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31976 ok31976)
