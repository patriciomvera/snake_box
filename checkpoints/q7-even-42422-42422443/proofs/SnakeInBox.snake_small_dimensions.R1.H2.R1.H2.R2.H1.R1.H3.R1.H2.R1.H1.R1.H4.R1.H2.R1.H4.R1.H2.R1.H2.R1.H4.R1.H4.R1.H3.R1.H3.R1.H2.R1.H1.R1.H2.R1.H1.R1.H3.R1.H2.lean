import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 12483231802) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019320927797406) (lf 10335535130) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 2072813)) (node (node (lf 7453250302387237781643) (lf 15301927012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 9298194957620464107604) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 104465953177656) (lf 44535388872717) (lf 44535388872717)) (lf 1135041811574325428)) (node (node (lf 12147925139) (lf 119857371365406) (lf 12147925139) (lf 12147925139)) (node (lf 3959840787) (lf 124807321092158) (lf 3959840787) (lf 3959840787)) (lf 65427317907527) (lf 3326211)) (node (node (lf 12684894363) (lf 8486484154289517969454) (lf 12684894363) (lf 12684894363)) (node (lf 833265998702641304) (lf 9530228750) (lf 833265998702641304) (lf 833265998702641304)) (lf 57731139018789) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 981879285692973100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 125358016593996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 972865486751203360) (lf 117111747322053) (lf 117111747322053)) (lf 140753327947952)) (node (node (lf 96216999387275) (lf 1144026464464650316) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307602444) (lf 1026940569861783642) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1654926) (lf 107764756545596) (lf 1654926) (lf 1654926)) (lf 16577781943)) (node (node (lf 118208171532435) (lf 100067101294636) (lf 118208171532435) (lf 118208171532435)) (node (lf 93089501971846011145191444) (lf 5903597691702104670220) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1108004270018969750) (lf 3227925)) (node (node (lf 34636831121435) (lf 125356405981236) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399648939) (lf 1153022669609173012) (lf 103916399648939) (lf 103916399648939)) (lf 108203214782563297027211302) (lf 3293529))) (node (node (node (lf 1368199) (lf 954862085975212084) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777987) (lf 104464611000356) (lf 15503777987) (lf 15503777987)) (lf 2056437)) (node (node (lf 3288604689) (lf 1035953267681312868) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994319) (lf 1130491477735243802) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916739) (lf 8560181070686570725444) (lf 14295916739) (lf 14295916739)) (lf 2072701)) (node (node (lf 3825475609) (lf 8412679162496524402732) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930803) (lf 7231862344203410636812) (lf 34638441930803) (lf 34638441930803)) (lf 52232909840411) (lf 3457325)) (node (node (lf 52231030431767) (lf 112162400469046) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100906021045) (lf 6789194535126662774806) (lf 139100906021045) (lf 139100906021045)) (lf 1049465172316979368) (lf 3408231))) (node (node (node (lf 1384601) (lf 1026920779524898870) (lf 1384601) (lf 1384601)) (node (lf 11879653541) (lf 139654889193596) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 104464745218086) (lf 15638143177) (lf 15638143177)) (lf 8389599349)) (node (node (lf 10134659219) (lf 8043564129339985739806) (lf 10134659219) (lf 10134659219)) (node (lf 855780147877691534) (lf 1130506872374657072) (lf 855780147877691534) (lf 855780147877691534)) (lf 12544308434414017740820) (lf 14093884496544902398014)) (node (node (lf 50031738707979) (lf 112161863598126) (lf 50031738707979) (lf 50031738707979)) (node (lf 7010591510958326464662) (lf 675618015739559950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17248755873) (lf 3391803)) (node (node (lf 855771350710796430) (lf 963870383869182006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216672799) (lf 6789122479731647971354) (lf 69823216672799) (lf 69823216672799)) (lf 1941707) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 9298077849736501100602) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 96767761055776) (lf 13624713411) (lf 13624713411)) (lf 15906676941)) (node (node (lf 9887797105876965343236) (lf 16912539772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6862972516324592599178) (lf 9372081013107238862932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 107764488110136) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8121147479)) (node (node (lf 14295670933) (lf 138549069316126) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 15235334214) (lf 12148170899) (lf 12148170899)) (lf 103367511432038389123694614) (lf 3211529)) (node (node (lf 10805747853) (lf 9371972905825460846638) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399027) (lf 693635711844433940) (lf 34638710399027) (lf 34638710399027)) (lf 130307766132933) (lf 3375445))) (node (node (node (lf 303109) (lf 837765197128482862) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 139651667968076) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 6789194542823244169252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 974965)) (node (node (lf 96217938911371) (lf 116557159006292) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511117) (lf 1135033558257041510) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010118275088) (lf 127555966140476) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 13872496543863466164312)) (node (node (lf 7895918115861830975622) (lf 8486340038001930223660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 81373255860236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 66526426865689) (lf 3227927)) (node (node (lf 52229017165847) (lf 139650057355316) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029082) (lf 855765299369590804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108012517094375590) (lf 3473755))) (node (node (node (lf 598033) (lf 1035926879268028468) (lf 598033) (lf 598033)) (node (lf 3288670247) (lf 14630715482) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 11006509092) (lf 7047028807) (lf 7047028807)) (lf 2056439)) (node (node (lf 10805715087) (lf 1144040757645852677) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 1130506871300915232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 770128) (lf 14430134419) (lf 14430134419)) (lf 1711436586065690684)) (node (node (lf 10805780631) (lf 9298140892434703007788) (lf 10805780631) (lf 10805780631)) (node (lf 34638307680279) (lf 6936804511016068513804) (lf 34638307680279) (lf 34638307680279)) (lf 12765696388194831515674) (lf 3309873)) (node (node (lf 88521357615247) (lf 125356540198966) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091061) (lf 101165136543766) (lf 16980091061) (lf 16980091061)) (lf 893003) (lf 3359083))) (node (node (node (lf 1812045835) (lf 954865384510095418) (lf 1812045835) (lf 1812045835)) (node (lf 15637815465) (lf 8412679180088710447180) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 7010609521500759752752) (lf 6107521035) (lf 6107521035)) (lf 8389566565)) (node (node (lf 12013723795) (lf 7527091324072197799966) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227708629008) (lf 1130506872911527992) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 119311307415701) (lf 140754603163894)) (node (node (lf 14698143899) (lf 125356003328046) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651826838) (lf 720654011073822734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2097312) (lf 3522875)) (node (node (lf 158331889238032) (lf 8486529194683838267446) (lf 158331889238032) (lf 158331889238032)) (node (lf 140200551866551) (lf 6936804518712649908250) (lf 140200551866551) (lf 140200551866551)) (lf 2056395) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 1026907585385365534) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 981886981401952314) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 828750298675085344) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906480301)) (node (node (lf 13758472331) (lf 17046757502) (lf 13758472331) (lf 13758472331)) (node (lf 26941055082509) (lf 9371927891819419615318) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 118759604551736) (lf 112713499443340) (lf 112713499443340)) (lf 8523800631)) (node (node (lf 84022336846697872777953286) (lf 963857189729648670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 14496325720) (lf 12550824099) (lf 12550824099)) (lf 119311441649815) (lf 3178765)) (node (node (lf 87971266199692) (lf 9372080992216517935150) (lf 87971266199692) (lf 87971266199692)) (node (lf 32439015923739) (lf 6493992585651732906004) (lf 32439015923739) (lf 32439015923739)) (lf 8707908163813707907236) (lf 3539285))) (node (node (node (lf 1351813) (lf 963865983540641799) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 126458065109076) (lf 100616656707747) (lf 100616656707747)) (node (lf 1630279) (lf 101166076067876) (lf 1630279) (lf 1630279)) (lf 974947)) (node (node (lf 6420178585566483398790) (lf 117656670634070) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 124804099866638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 108864402407486) (lf 1728595) (lf 1728595)) (lf 1024123)) (node (node (lf 1253401) (lf 119858310889516) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 84671790792716) (lf 134702322458773) (lf 134702322458773)) (lf 119311441764505) (lf 3244321)) (node (node (lf 17044242358287) (lf 9298113875234985246772) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 6789095455934860443670) (lf 1548349) (lf 1548349)) (lf 66527500738633) (lf 3318163))) (node (node (node (lf 1384583) (lf 12214902838) (lf 1384583) (lf 1384583)) (node (lf 7046766629) (lf 15301804132) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 6789194543922755797030) (lf 5973352521) (lf 5973352521)) (lf 2056419)) (node (node (lf 11879587985) (lf 94568603549726) (lf 11879587985) (lf 11879587985)) (node (lf 97318524477583) (lf 137999447474208) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 2097246) (lf 1744981) (lf 1744981)) (lf 9445872513900345131196)) (node (node (lf 14563877013) (lf 6863008546213539004462) (lf 14563877013) (lf 14563877013)) (node (lf 101717107957911) (lf 103363488743436) (lf 101717107957911) (lf 101717107957911)) (lf 137453651968154) (lf 3522869)) (node (node (lf 105014032031895) (lf 139650191573046) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148527) (lf 104463671476246) (lf 34638576148527) (lf 34638576148527)) (lf 909387) (lf 3482023))) (node (node (node (lf 10403029131) (lf 13691297868) (lf 10403029131) (lf 10403029131)) (node (lf 3154485291) (lf 9371981929517390020684) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 11811815472) (lf 13758980235) (lf 13758980235)) (lf 7852564533)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 15235219512) (lf 11879686313) (lf 11879686313)) (lf 972894631594852500) (lf 17249067261)) (node (node (lf 14698111115) (lf 139649654702126) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136297) (lf 96766553096206) (lf 66524279136297) (lf 66524279136297)) (lf 811075) (lf 3359043)) (node (node (lf 10805829785) (lf 1144014369366933558) (lf 10805829785) (lf 10805829785)) (node (lf 105015642808479) (lf 8560117997202043240474) (lf 105015642808479) (lf 105015642808479)) (lf 1941613) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 11543814188) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 9372080998813587701818) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 107762877497376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 17248919785)) (node (node (lf 7527046280383705464964) (lf 1026932874287022156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651620) (lf 9298194958719975735382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756131000460) (lf 7231979464182001549372) (lf 129756131000460) (lf 129756131000460)) (lf 17114783975)) (node (node (lf 100615985504407) (lf 9298194927933650157598) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538930286629) (lf 15571116136) (lf 33538930286629) (lf 33538930286629)) (lf 1108004270019068102) (lf 3326221)) (node (node (lf 103364831641740) (lf 112162266251316) (lf 103364831641740) (lf 103364831641740)) (node (lf 94905178115550791936065562) (lf 96766955749396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 61029942616135) (lf 3178841))) (node (node (node (lf 319495) (lf 837768495663366196) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 119861129461846) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512067) (lf 846766895268331556) (lf 13490512067) (lf 13490512067)) (lf 811059)) (node (node (lf 5435957263) (lf 1026940570868416602) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 1022418280415428628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 127556100358206) (lf 6107586627) (lf 6107586627)) (lf 2072827)) (node (node (lf 5972893719) (lf 138550008840236) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 1153009474932572172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14564368537) (lf 3162407)) (node (node (lf 52228882915343) (lf 9372080995515052818484) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 6936696430122569564182) (lf 68723570810925) (lf 68723570810925)) (lf 15638257865) (lf 3424613))) (node (node (node (lf 1646725) (lf 963870381587218437) (lf 1646725) (lf 1646725)) (node (lf 11342766245) (lf 138553901154406) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 7231952430489609371686) (lf 14564270279) (lf 14564270279)) (lf 1859763)) (node (node (lf 1812111379) (lf 9371720695450234617886) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969082534) (lf 15235055652) (lf 855780697969082534) (lf 855780697969082534)) (lf 48933972254741) (lf 2089087)) (node (node (lf 7969822190145161576596) (lf 9297978763947629002798) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 17181016076) (lf 101717107859607) (lf 101717107859607)) (lf 52232909938719) (lf 3178809)) (node (node (lf 720663361889681550) (lf 918834387595395126) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705583) (lf 10066984982) (lf 69823216705583) (lf 69823216705583)) (lf 614443) (lf 3473779))) (node (node (node (lf 11476787339) (lf 14362402902) (lf 11476787339) (lf 11476787339)) (node (lf 11611234467) (lf 981901275053113428) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 103366441533496) (lf 14698504387) (lf 14698504387)) (lf 16980549813)) (node (node (lf 10182981044251920580612) (lf 837756400163045406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691421747) (lf 138001326407740) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 3162371)) (node (node (lf 120409073901723) (lf 7896161322331974303790) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107974313) (lf 7010609502809062080526) (lf 101717107974313) (lf 101717107974313)) (lf 1859779) (lf 3457357)) (node (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (node (lf 860289795624386718) (lf 104463939911706) (lf 860289795624386718) (lf 860289795624386718)) (lf 8389501005) (lf 3506557))))) (node (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 17181130778) (lf 4765294659) (lf 4765294659)) (lf 1941709)) (node (node (lf 1155085) (lf 15436128358) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 9371981933915436531796) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 855785090578890808) (lf 59928820162573) (lf 59928820162573)) (lf 2023543)) (node (node (lf 14295408787) (lf 125354929586206) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 16845881406) (lf 12282405043) (lf 12282405043)) (lf 103367511432038939215151174) (lf 3416479)) (node (node (lf 10403094669) (lf 981880384332185646) (lf 10403094669) (lf 10403094669)) (node (lf 101717040758936) (lf 17181032462) (lf 101717040758936) (lf 101717040758936)) (lf 107598678076773038304280644) (lf 3260753))) (node (node (node (lf 1089541) (lf 1026915281966759980) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 126457528238156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 10738188320) (lf 125908377215173) (lf 125908377215173)) (lf 15839592624)) (node (node (lf 96217938927759) (lf 963886877416013908) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292621) (lf 1035947769116541018) (lf 97318390292621) (lf 97318390292621)) (node (lf 1622158) (lf 12617121852) (lf 1622158) (lf 1622158)) (lf 16577650871)) (node (node (lf 118209782145171) (lf 8412535047308448284716) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 639588118269378572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1108003719927611542) (lf 3277077)) (node (node (lf 52229017165851) (lf 126455917625396) (lf 52229017165851) (lf 52229017165851)) (node (lf 105015911276699) (lf 103364025614356) (lf 105015911276699) (lf 105015911276699)) (lf 128108608413863) (lf 3359067))) (node (node (node (lf 1630343) (lf 963869285229969460) (lf 1630343) (lf 1630343)) (node (lf 8486322021408760414342) (lf 139652339056726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 855774095462613028) (lf 15503909063) (lf 15503909063)) (lf 2007267)) (node (node (lf 5436088337) (lf 125353252028516) (lf 5436088337) (lf 5436088337)) (node (lf 34637770711055) (lf 1130507970409906202) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 13154107460) (lf 14295916691) (lf 14295916691)) (lf 1711436586065756268)) (node (node (lf 5972959257) (lf 9371909854331165917228) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 90169349013516) (lf 34638441930791) (lf 34638441930791)) (lf 12765696389844703002698) (lf 3522861)) (node (node (lf 52231030431759) (lf 116560447045686) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685107373) (lf 96767089967126) (lf 12685107373) (lf 12685107373)) (lf 909421) (lf 3424615))) (node (node (node (lf 1646745) (lf 1035927978779656246) (lf 1646745) (lf 1646745)) (node (lf 12416524453) (lf 8412670172889455689804) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 101166881374256) (lf 1663051) (lf 1663051)) (lf 8121131109)) (node (node (lf 10403094675) (lf 98966650126366) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 124806381568048) (lf 1450033) (lf 1450033)) (lf 12544308436063486509076) (lf 14093884496544365527102)) (node (node (lf 10671579283) (lf 116559910174766) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925158) (lf 6789095451536813932558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2097368) (lf 3440955)) (node (node (lf 1318945) (lf 9298122883533751631926) (lf 1318945) (lf 1318945)) (node (lf 69823216607263) (lf 6936696432321592819738) (lf 69823216607263) (lf 69823216607263)) (lf 1941675) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 95666437472263) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 9298113878533520130106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 7010591498306157215776) (lf 14161584323) (lf 14161584323)) (lf 15906676909)) (node (node (lf 9887797121270329483268) (lf 17046683653) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1417261) (lf 8412697199984778100822) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 882806688343162936) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447)) (node (node (lf 7822230218758660702340) (lf 139648580960286) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 811088) (lf 12550856883) (lf 12550856883)) (lf 119311441748167) (lf 3227913)) (node (node (lf 12684894357) (lf 1035923579860729902) (lf 12684894357) (lf 12684894357)) (node (lf 34638710399003) (lf 693635712783958036) (lf 34638710399003) (lf 34638710399003)) (lf 128108474179749) (lf 3424597))) (node (node (node (lf 565253) (lf 11678031918) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 7231916400593078714404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 958563)) (node (node (lf 10671480971) (lf 1144030862511161428) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577741) (lf 1144052852273938552) (lf 130304007577741) (lf 130304007577741)) (node (lf 184723389906960) (lf 17181409340) (lf 184723389906960) (lf 184723389906960)) (lf 13872496543863466164280)) (node (node (lf 7896026202252887867526) (lf 112161729380396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025198314593222676) (lf 6789077436038792790028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12691760790363645214744) (lf 3490079)) (node (node (lf 34636831121423) (lf 9371864822732938641460) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150619963546) (lf 9932767252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1908841) (lf 3490139))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748677) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 138553095848026) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 11006623780) (lf 5436416069) (lf 5436416069)) (lf 2023651)) (node (node (lf 11879456911) (lf 1144040757645852679) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510375) (lf 1130507970812559392) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698569923) (lf 15570108496) (lf 14698569923) (lf 14698569923)) (lf 14020088513050675347516)) (node (node (lf 12416393367) (lf 9371927868729675431980) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 101164465455116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 104576584825607806998102042) (lf 3375413)) (node (node (lf 88521357582479) (lf 126456051843126) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091053) (lf 828744801116946454) (lf 16980091053) (lf 16980091053)) (lf 892971) (lf 3391851))) (node (node (node (lf 2885787659) (lf 963872583764852794) (lf 2885787659) (lf 2885787659)) (node (lf 15637881001) (lf 8486466156383682871372) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 103365904662576) (lf 1679563) (lf 1679563)) (lf 8389566549)) (node (node (lf 14161207443) (lf 8043600158137004769310) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 882806688678707256) (lf 11879702701) (lf 11879702701)) (lf 134704738771093) (lf 1153061709118619838)) (node (node (lf 12550627475) (lf 126455514972206) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 87970459942926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17181638816) (lf 3277117)) (node (node (lf 158331889188880) (lf 1035927977907241014) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911243935) (lf 828746999200677914) (lf 105015911243935) (lf 105015911243935)) (lf 2056363) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 783720902088310828) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 9298140900131284402234) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 103364830920736) (lf 1613893) (lf 1613893)) (lf 8523735143)) (node (node (lf 11611021453) (lf 963882479369502796) (lf 11611021453) (lf 11611021453)) (node (lf 33538393350157) (lf 8486529212276024311894) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062962225558880396) (lf 12348801080) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986798679)) (node (node (lf 84023517438318590189256710) (lf 9298122870339612098590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 15235481688) (lf 12550824083) (lf 12550824083)) (lf 135804250415255) (lf 3195149)) (node (node (lf 103364831690900) (lf 100067638165556) (lf 103364831690900) (lf 103364831690900)) (node (lf 94905178124558541550665770) (lf 90169885884436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9003056068993060733092) (lf 3359063))) (node (node (node (lf 1613957) (lf 1026916381478387758) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 14228062292) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664485213765386246) (lf 1153022670682914852) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 974931)) (node (node (lf 1187857) (lf 1135024762768031830) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 15234875406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 12751339582) (lf 5839167571) (lf 5839167571)) (lf 1040507)) (node (node (lf 1677910037) (lf 125355869110316) (lf 1677910037) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 6789122472035066576908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14564384969) (lf 3277089)) (node (node (lf 34636696870935) (lf 9371900851529957670964) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504365) (lf 6936669408524805292054) (lf 33539064504365) (lf 33539064504365)) (lf 66527500738601) (lf 3514795))) (node (node (node (lf 1187973) (lf 12214255623) (lf 1187973) (lf 1187973)) (node (lf 3825606697) (lf 138553766936676) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 96768163708966) (lf 7047094345) (lf 7047094345)) (lf 2056403)) (node (node (lf 792721505079378060) (lf 7895981169550786134046) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015240155279) (lf 140752723378208) (lf 105015240155279) (lf 105015240155279)) (lf 48933972369477) (lf 1153060609606975676)) (node (node (lf 12416458905) (lf 100067235512366) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091751) (lf 104463000387596) (lf 105015777091751) (lf 105015777091751)) (lf 1126020317460381850) (lf 3408183)) (node (node (lf 105014032031887) (lf 7896125297933001785398) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 107762206408726) (lf 34638576148511) (lf 34638576148511)) (lf 909355) (lf 3359091))) (node (node (node (lf 11476770955) (lf 14228168788) (lf 11476770955) (lf 11476770955)) (node (lf 3959791659) (lf 9372081008709192351820) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 17181311024) (lf 1663171) (lf 1663171)) (lf 7852433461)) (node (node (lf 1220629) (lf 7527109338470707314718) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 12349038648) (lf 11879686289) (lf 11879686289)) (lf 1098997070630109332) (lf 17249067261)) (node (node (lf 14698373275) (lf 7896125293534955274286) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136281) (lf 6936804512115580141582) (lf 66524279136281) (lf 66524279136281)) (lf 811043) (lf 3227973)) (node (node (lf 1319065) (lf 9372080996614564446262) (lf 1319065) (lf 1319065)) (node (lf 140200551833775) (lf 7010609509406131847194) (lf 140200551833775) (lf 140200551833775)) (lf 8389501029) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 918828890909671468) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 116561923440716) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289283) (lf 1153029267484344352) (lf 117111747289283) (lf 117111747289283)) (lf 17248919729)) (node (node (lf 1171471) (lf 1035940073407561804) (lf 1171471) (lf 1171471)) (node (lf 90673421184014633310388236) (lf 1135024762164019286) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624729743) (lf 104466221613116) (lf 13624729743) (lf 13624729743)) (lf 17114783959)) (node (node (lf 118208171548823) (lf 9372080983420424912926) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286613) (lf 2097251) (lf 33538930286613) (lf 33538930286613)) (lf 972895731106496662) (lf 3162383)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 828743700665794580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 65427989127239) (lf 3211609))) (node (node (node (lf 581639) (lf 12080685108) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 125358687682646) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430052551) (lf 103365099356196) (lf 14430052551) (lf 14430052551)) (lf 679987)) (node (node (lf 2214731789) (lf 1035947769988956250) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1022420479438716948) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 17181425726) (lf 6107586579) (lf 6107586579)) (lf 2089211)) (node (node (lf 2214797333) (lf 139649520484396) (lf 2214797333) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 6493992581253686394892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 977398781112287384) (lf 3309863)) (node (node (lf 52231030431771) (lf 102266795671606) (lf 52231030431771) (lf 52231030431771)) (node (lf 1423205656064065580) (lf 87970996813846) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 15638257833) (lf 3457381))) (node (node (node (lf 1253521) (lf 963870384741597238) (lf 1253521) (lf 1253521)) (node (lf 11879653543) (lf 139653412798566) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 828753597209968678) (lf 15638012103) (lf 15638012103)) (lf 1728691)) (node (node (lf 3422724115) (lf 95668115193886) (lf 3422724115) (lf 3422724115)) (node (lf 792729753094504590) (lf 140752723410980) (lf 792729753094504590) (lf 792729753094504590)) (lf 12544308436063486623812) (lf 69826438225983)) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 666610816484802574) (lf 105015642841239) (lf 105015642841239)) (lf 69825364451359) (lf 3277113)) (node (node (lf 855771900802187414) (lf 9298077847537477845046) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216705567) (lf 140747555340310) (lf 69823216705567) (lf 69823216705567)) (lf 109412288176133264657432618) (lf 3506547))) (node (node (node (lf 13624270987) (lf 14630821978) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 9298140914424935563348) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 846777891324133432) (lf 14698504331) (lf 14698504331)) (lf 16443547861)) (node (node (lf 10182981059645083369476) (lf 112160789856286) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 1130522266342981692) (lf 3959857203) (lf 3959857203)) (lf 48934106587159) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 9298113871936450363438) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107974297) (lf 103363622961166) (lf 101717107974297) (lf 101717107974297)) (lf 1859747) (lf 3490125)) (node (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298414) (lf 855768597904474138) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 8389500973) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 139650460008506) (lf 55528894275619) (lf 55528894275619)) (node (lf 97322144410151951708749891) (lf 90170691190816) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1941677)) (node (node (lf 42334217707533) (lf 1089656) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550758563) (lf 1135023662652391508) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 8560145035292481929272) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523817079)) (node (node (lf 12147957909) (lf 126454441230366) (lf 12147957909) (lf 12147957909)) (node (lf 12550840499) (lf 138001460740158) (lf 12550840499) (lf 12550840499)) (lf 103367511432038939215151126) (lf 3514795)) (node (node (lf 12684845205) (lf 9298140893534214635566) (lf 12684845205) (lf 12684845205)) (node (lf 101716906541208) (lf 82473304375316) (lf 101716906541208) (lf 101716906541208)) (lf 107598678076773038304280612) (lf 3293521))) (node (node (node (lf 106501) (lf 1035922481221517356) (lf 106501) (lf 106501)) (node (lf 8412526040113556504708) (lf 13691191372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 17181179936) (lf 125908377247941) (lf 125908377247941)) (lf 17181802672)) (node (node (lf 10671497359) (lf 1026937272199315540) (lf 10671497359) (lf 10671497359)) (node (lf 103915728511141) (lf 9298194960918998990938) (lf 103915728511141) (lf 103915728511141)) (node (lf 13557612686) (lf 118759872987196) (lf 13557612686) (lf 13557612686)) (lf 66528440295513)) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337364) (lf 6051198665889813790732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1777753) (lf 3293461)) (node (node (lf 18144022421519) (lf 12080578612) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911211163) (lf 846758100114833428) (lf 105015911211163) (lf 105015911211163)) (lf 1108013067185963206) (lf 3391835))) (node (node (node (lf 204817) (lf 981883683739484212) (lf 204817) (lf 204817)) (node (lf 1384489) (lf 125358956118106) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1153025969217847332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007251)) (node (node (lf 5436219409) (lf 1144039658738401380) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169894) (lf 15234973722) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698602707) (lf 17181474884) (lf 14698602707) (lf 14698602707)) (lf 14020088513050675347516)) (node (node (lf 5973155865) (lf 8412697176895033917484) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 6789194529629104635916) (lf 34638441930775) (lf 34638441930775)) (lf 12765696389844703002650) (lf 3457327)) (node (node (lf 86441664369572614550798350) (lf 117659958689846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 6936804516513626652694) (lf 16980091067) (lf 16980091067)) (lf 893027) (lf 3457383))) (node (node (node (lf 1646761) (lf 12483338298) (lf 1646761) (lf 1646761)) (node (lf 15637749925) (lf 8486457149184428113996) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 828759094768107568) (lf 6107537483) (lf 6107537483)) (lf 8121131093)) (node (node (lf 12013707411) (lf 6863008537417445982238) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 140752723509296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311307530389) (lf 115457101795695841518534718)) (node (node (lf 10671579275) (lf 117659421818926) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651925142) (lf 84671925010446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1769632) (lf 3473723)) (node (node (lf 1297054836638023696) (lf 981884782378696758) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911309487) (lf 87971265249306) (lf 105015911309487) (lf 105015911309487)) (lf 1859787) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 10604290078) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 9298122885732774887482) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 7231952427191074488352) (lf 14161600707) (lf 14161600707)) (lf 16980484301)) (node (node (lf 9731940491) (lf 17046741118) (lf 9731940491) (lf 9731940491)) (node (lf 24741897609229) (lf 8486484176279750525014) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 12348686392) (lf 130305886822541) (lf 130305886822541)) (lf 8523800679)) (node (node (lf 1237015) (lf 8412634118803669221406) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1859664) (lf 12282388643) (lf 12282388643)) (lf 119311441748119) (lf 3260681)) (node (node (lf 12684894349) (lf 9298194936729743179822) (lf 12684894349) (lf 12684894349)) (node (lf 33539064487963) (lf 87970862596116) (lf 33539064487963) (lf 33539064487963)) (lf 9003074085041039229124) (lf 3473749))) (node (node (node (lf 1155205) (lf 954858787440328750) (lf 1155205) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 119860995244116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 96768029491236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 958547)) (node (node (lf 11745222795) (lf 1026938371710943318) (lf 11745222795) (lf 11745222795)) (node (lf 130303739076749) (lf 15234859020) (lf 130303739076749) (lf 130303739076749)) (node (lf 184723389874192) (lf 107764890763326) (lf 184723389874192) (lf 184723389874192)) (lf 13872496543863466033208)) (node (node (lf 7896026205551489900678) (lf 116559775957036) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 82472767504396) (lf 103916265447573) (lf 103916265447573)) (lf 12691900403601495359512) (lf 3178785)) (node (node (lf 52229017165839) (lf 8412670159695316156468) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224218816401005428890) (lf 9932881940) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 66527500755045) (lf 3539291))) (node (node (node (lf 1106053) (lf 1144013269854748679) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 139652607492186) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 127554355527716) (lf 5973286981) (lf 5973286981)) (lf 2023635)) (node (node (lf 10805715085) (lf 138547391594616) (lf 10805715085) (lf 10805715085)) (node (lf 97318524510351) (lf 10738229280) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569875) (lf 2097232) (lf 14698569875) (lf 14698569875)) (lf 1711436585663037500)) (node (node (lf 14563877015) (lf 98967723868206) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 828739303558807564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 137453652033738) (lf 3424565)) (node (node (lf 105014166282383) (lf 12214796342) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135011022429913260) (lf 103364159832086) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 909411) (lf 3457387))) (node (node (node (lf 1812062219) (lf 981886982274367546) (lf 1812062219) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 8412697194487219961932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 846773493277622320) (lf 13758980291) (lf 13758980291)) (lf 8389566517)) (node (node (lf 12013756563) (lf 819742001653530654) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 124806918438968) (lf 11879702697) (lf 11879702697)) (lf 134704470204565) (lf 140754603163838)) (node (node (lf 14698111123) (lf 11677925422) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 738668410522861582) (lf 1515577) (lf 1515577)) (lf 827491) (lf 3350935)) (node (node (lf 10805829777) (lf 9298194941127789690934) (lf 10805829777) (lf 10805829777)) (node (lf 140200551866543) (lf 101165404979226) (lf 140200551866543) (lf 140200551866543)) (lf 1663147) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 810742499852582956) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 8486529196882861523002) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 846764697184600096) (lf 55530505183301) (lf 55530505183301)) (lf 7449927727)) (node (node (lf 13758505101) (lf 981896877879017548) (lf 13758505101) (lf 13758505101)) (node (lf 33538124849165) (lf 9298185951520720978006) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756131049612) (lf 127555697705016) (lf 129756131049612) (lf 129756131049612)) (lf 7986798647)) (node (node (lf 84023517546408279848181766) (lf 9298140884738121613342) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 1859678) (lf 1482805) (lf 1482805)) (lf 118211661586583) (lf 3244301)) (node (node (lf 103364831690892) (lf 102266661453876) (lf 103364831690892) (lf 103364831690892)) (node (lf 94905178124558541550665754) (lf 1153011674492731412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9003074083391570215076) (lf 3408215))) (node (node (node (lf 122887) (lf 95666438078510) (lf 122887) (lf 122887)) (node (lf 127005875314855) (lf 138552693194836) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 7010609514903689986084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 974899)) (node (node (lf 1140973581) (lf 1144031961552699399) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 140752723230734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 1153040264614051902) (lf 6107603027) (lf 6107603027)) (lf 1007707)) (node (node (lf 2214797335) (lf 126455380754476) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 720652911562194956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564384921) (lf 3293473)) (node (node (lf 52228882915351) (lf 9371909858729212428340) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860085) (lf 84672461881366) (lf 68723570860085) (lf 68723570860085)) (lf 13282196222757367775272) (lf 3375461))) (node (node (node (lf 1253509) (lf 918834388467810358) (lf 1253509) (lf 1253509)) (node (lf 7046832169) (lf 139653278580836) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 8560081975002093977638) (lf 7047159881) (lf 7047159881)) (lf 2056371)) (node (node (lf 1204243) (lf 8043555122140730982430) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 1022418281489170468) (lf 105015105904783) (lf 105015105904783)) (lf 48933972369429) (lf 1153060609606910140)) (node (node (lf 14563942553) (lf 7527091332868290822190) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091735) (lf 9396011020) (lf 105015777091735) (lf 105015777091735)) (lf 1126020317460381850) (lf 3424567)) (node (node (lf 105014031999119) (lf 8043699250522946633782) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 1153029266813255702) (lf 69823216705591) (lf 69823216705591)) (lf 811083) (lf 3391859))) (node (node (node (lf 13624254603) (lf 14228185172) (lf 13624254603) (lf 13624254603)) (node (lf 3959808043) (lf 9298122900026426048596) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 7010609525898806263864) (lf 1794251) (lf 1794251)) (lf 16980549861)) (node (node (lf 46732801155093) (lf 8043618172535514284062) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 101161714303032) (lf 797232803100295312) (lf 797232803100295312)) (lf 1098995421161226388) (lf 2105599)) (node (node (lf 102815008776339) (lf 8486421103894734667822) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511025036863824265240) (lf 101164599672846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1876195) (lf 3227975)) (node (node (lf 1319057) (lf 112162668904506) (lf 1319057) (lf 1319057)) (node (lf 140200551833759) (lf 103364428267546) (lf 140200551833759) (lf 140200551833759)) (lf 7315693645) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 954857687928700972) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 117661435084876) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 10738073632) (lf 125907840311491) (lf 125907840311491)) (lf 17248886961)) (node (node (lf 9961376916589078724614) (lf 112159112495180) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 90673421238059478307651596) (lf 9372081014206750490710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1654982) (lf 855787289602146364) (lf 1654982) (lf 1654982)) (lf 17114783927)) (node (node (lf 118209782161559) (lf 95669054717996) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 2097379) (lf 31339638464533) (lf 31339638464533)) (lf 1108004270019068054) (lf 3178773)) (node (node (lf 18144022454295) (lf 117659824472116) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559979) (lf 101165002326036) (lf 105016045559979) (lf 105016045559979)) (lf 108203214782563847118798918) (lf 3227993))) (node (node (node (lf 1171591) (lf 12080701492) (lf 1171591) (lf 1171591)) (node (lf 127005875364007) (lf 126458199326806) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 846766896207855652) (lf 15503794375) (lf 15503794375)) (lf 111830139851395718072385586)) (node (node (lf 3288473613) (lf 119855693889626) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994343) (lf 15234924564) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430150867) (lf 1153049060707205182) (lf 14430150867) (lf 14430150867)) (lf 2056411)) (node (node (lf 3825410069) (lf 8412634126500250615852) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 6789140486433576091660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1794139) (lf 3326247)) (node (node (lf 34636696838159) (lf 7527109351664846848054) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399665325) (lf 720658410059857942) (lf 103916399665325) (lf 103916399665325)) (lf 15638241481) (lf 3506533))) (node (node (node (lf 1384593) (lf 963870381587218439) (lf 1384593) (lf 1384593)) (node (lf 12416524455) (lf 16912449656) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 8560118003799113007142) (lf 14564270277) (lf 14564270277)) (lf 9224480056518695862450)) (node (node (lf 1812127763) (lf 7527055295275178770462) (lf 1812127763) (lf 1812127763)) (node (lf 855780697969082510) (lf 1022425978204897318) (lf 855780697969082510) (lf 855780697969082510)) (lf 12544182333624451366932) (lf 14093884496544902529118)) (node (node (lf 50031738740763) (lf 8412553062806469427246) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 6789077437138304417806) (lf 105015642742935) (lf 105015642742935)) (lf 69825364418591) (lf 3309881)) (node (node (lf 855771900802187406) (lf 9298113876334496874550) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638307647519) (lf 10067099670) (lf 34638307647519) (lf 34638307647519)) (lf 1941731) (lf 3539315))) (node (node (node (lf 11476885643) (lf 14630838362) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 1026937271326900308) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8560136028093227171896) (lf 1679437) (lf 1679437)) (lf 16443547829)) (node (node (lf 10182981059645284720644) (lf 116558836432926) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3959873587) (lf 12617277500) (lf 3959873587) (lf 3959873587)) (lf 52232775721031) (lf 3260675)) (node (node (lf 10805797013) (lf 963865985822670894) (lf 10805797013) (lf 10805797013)) (node (lf 101717040857256) (lf 846754801579950094) (lf 101717040857256) (lf 101717040857256)) (lf 1876069) (lf 3178833)) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298398) (lf 107762474844186) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 7315497005) (lf 3359103))))) (node (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 8412634134196832010298) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 6789194540624220913696) (lf 13356277955) (lf 13356277955)) (lf 16980484325)) (node (node (lf 9887652990688889487364) (lf 16912523388) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758539) (lf 1144030862041350228) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 1153025970560024632) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8121147495)) (node (node (lf 14295441557) (lf 10604183582) (lf 14295441557) (lf 14295441557)) (node (lf 12148170915) (lf 15235317828) (lf 12148170915) (lf 12148170915)) (lf 103367511405016791359471638) (lf 3383707)) (node (node (lf 12684845197) (lf 1026916380605972526) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 6789095454835348815892) (lf 1531963) (lf 1531963)) (lf 107598678076771388835266596) (lf 3342673))) (node (node (node (lf 172037) (lf 810743599364210734) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 138552156323916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7822338331541218279556) (lf 6789149506826970382372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17181769904)) (node (node (lf 11745239183) (lf 1035944471454072916) (lf 11745239183) (lf 11745239183)) (node (lf 97318390243469) (lf 9372081016405773746266) (lf 97318390243469) (lf 97318390243469)) (node (lf 184723389907016) (lf 12617236540) (lf 184723389907016) (lf 184723389907016)) (lf 66527500640313)) (node (node (lf 6715326495144419672198) (lf 7896044227642150830124) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568007182266614972436) (lf 6936642381429482881036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 66526426882133) (lf 3162391)) (node (node (lf 34636831121431) (lf 138550545711156) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 104463537258516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1108013067185963174) (lf 3440987))) (node (node (node (lf 335889) (lf 1026919680013271092) (lf 335889) (lf 335889)) (node (lf 2751782949) (lf 126458467762266) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 107763145932836) (lf 5436416071) (lf 5436416071)) (lf 2007219)) (node (node (lf 9731956877) (lf 1135033558861054054) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 137999044821018) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 13288325190) (lf 14430134467) (lf 14430134467)) (lf 1711436586065756220)) (node (node (lf 10268893333) (lf 981879284820557868) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 96766418878476) (lf 34638307680295) (lf 34638307680295)) (lf 12765696389844702937114) (lf 3260721)) (node (node (lf 88521357615255) (lf 119858981978166) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685058221) (lf 7010591492808599076886) (lf 12685058221) (lf 12685058221)) (lf 1007725) (lf 3309929))) (node (node (node (lf 7379454317793767374980) (lf 12483354682) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416589993) (lf 954875279242330188) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 8560118009296671146032) (lf 6107521091) (lf 6107521091)) (lf 8121131061)) (node (node (lf 10403111059) (lf 100066161770526) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842846736) (lf 1022420481854636088) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 117112149942421) (lf 141304358953151)) (node (node (lf 12550660251) (lf 119858445107246) (lf 12550660251) (lf 12550660251)) (node (lf 9076626847213796245654) (lf 6789122473134578204686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17181638816) (lf 3506491)) (node (node (lf 158331889238040) (lf 9298140897932261146678) (lf 158331889238040) (lf 158331889238040)) (node (lf 105015911309471) (lf 738675007592628250) (lf 105015911309471) (lf 105015911309471)) (lf 1859755) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 10604306462) (lf 1138823) (lf 1138823)) (node (lf 99517145063587) (lf 8412697184591615311930) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 101165807632416) (lf 14161633475) (lf 14161633475)) (lf 16980484269)) (node (node (lf 11610988683) (lf 17046683655) (lf 11610988683) (lf 11610988683)) (node (lf 33538393350181) (lf 9298140915524447191126) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756131049668) (lf 101161378644024) (lf 129756131049668) (lf 129756131049668)) (lf 8523800663)) (node (node (lf 47832447049751) (lf 9298113863140357341214) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 127558583386192) (lf 12282388627) (lf 12282388627)) (lf 135804250415303) (lf 3293449)) (node (node (lf 846764701211852940) (lf 1135002771931463726) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576115739) (lf 720657310548230164) (lf 34638576115739) (lf 34638576115739)) (lf 9003074085041039229092) (lf 3490133))) (node (node (node (lf 1220741) (lf 963865983540641797) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 125358553464916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167501956) (lf 7231952429390097743908) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 958515)) (node (node (lf 11745353871) (lf 1035945570965700694) (lf 11745353871) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 140752723214348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010118275088) (lf 882809986878046270) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 113643491687329514818043960)) (node (node (lf 7896026205551422750854) (lf 117659287601196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702859493557) (lf 1153003977374351372) (lf 134702859493557) (lf 134702859493557)) (lf 14564384981) (lf 3211553)) (node (node (lf 52231030448159) (lf 954862085102796852) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227823600260169882) (lf 17181081620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66527500754985) (lf 3162463))) (node (node (node (lf 1253511) (lf 837769595174993974) (lf 1253511) (lf 1253511)) (node (lf 3825541157) (lf 126459138850916) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 17181212708) (lf 7047028805) (lf 7047028805)) (lf 2023603)) (node (node (lf 11879456909) (lf 1144052852273938439) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155303) (lf 15235022880) (lf 105015240155303) (lf 105015240155303)) (node (lf 8043744303020015894674) (lf 15570108510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153060609606975724)) (node (node (lf 12416393365) (lf 7896017207143898185774) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091763) (lf 7010609501709550452748) (lf 105015777091763) (lf 105015777091763)) (lf 137453652033690) (lf 3473717)) (node (node (lf 87421577519247) (lf 138550679928886) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 846759199626461206) (lf 1564735) (lf 1564735)) (lf 1007727) (lf 3285391))) (node (node (node (lf 9597722763) (lf 1026922978548154426) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 8486484170782192386124) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 104465416306736) (lf 14698520779) (lf 14698520779)) (lf 7852564565)) (node (node (lf 14161240211) (lf 9297978755151535980574) (lf 14161240211) (lf 14161240211)) (node (lf 11879702673) (lf 12348842040) (lf 11879702673) (lf 11879702673)) (lf 1098997070630109380) (lf 140204511772862)) (node (node (lf 12550627467) (lf 138550143057966) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136309) (lf 91268994875406) (lf 66524279136309) (lf 66524279136309)) (lf 843875) (lf 3547567)) (node (node (lf 1319071) (lf 1135007169977974838) (lf 1319071) (lf 1319071)) (node (lf 140200551866527) (lf 828747000140202010) (lf 140200551866527) (lf 140200551866527)) (lf 1126029664382959786) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 837764097616855084) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 1135009369001230394) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 104464342564896) (lf 55531042086981) (lf 55531042086981)) (lf 8523735087)) (node (node (lf 13758734477) (lf 1026932874152804428) (lf 13758734477) (lf 13758734477)) (node (lf 90671650296583557193433100) (lf 9371972927815693402198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062962225558880396) (lf 17181376568) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986667575)) (node (node (lf 118207768879251) (lf 8486529181489698734110) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579237) (lf 2056286) (lf 31339638579237) (lf 31339638579237)) (lf 135804116066455) (lf 3260685)) (node (node (lf 103364428988556) (lf 7896044232040197341236) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550600218) (lf 6789149498030877360148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892455) (lf 3424599))) (node (node (node (lf 188423) (lf 819754097153851444) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 139652204838996) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736550504451858438) (lf 7231970443788607258660) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 811091)) (node (node (lf 2214731791) (lf 1026940570734198874) (lf 2214731791) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 1022407285298987028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 12751454270) (lf 6107619411) (lf 6107619411)) (lf 1007675)) (node (node (lf 3825410071) (lf 11543707692) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 87970325725196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564368585) (lf 3309861)) (node (node (lf 34636696870927) (lf 9371972909123995729972) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 6789122477532624715798) (lf 68723570860077) (lf 68723570860077)) (lf 15638257893) (lf 3391845))) (node (node (node (lf 1384581) (lf 954863185486839862) (lf 1384581) (lf 1384581)) (node (lf 7046897705) (lf 15436021862) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 7010591501604692099110) (lf 13490512069) (lf 13490512069)) (lf 1859795)) (node (node (lf 1543675923) (lf 8412490003615593103390) (lf 1543675923) (lf 1543675923)) (node (lf 105015105872015) (lf 1022420480512458788) (lf 105015105872015) (lf 105015105872015)) (lf 46734814781461) (lf 1139548161054703804)) (node (node (lf 14564139161) (lf 8412535048407959912494) (lf 14564139161) (lf 14564139161)) (node (lf 135802505339063) (lf 127552744914956) (lf 135802505339063) (lf 135802505339063)) (lf 69825364451415) (lf 3473719)) (node (node (lf 7010483411371519295630) (lf 8412634131997808754742) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576082975) (lf 108861718052886) (lf 34638576082975) (lf 34638576082975)) (lf 811051) (lf 3424627))) (node (node (node (lf 10403045515) (lf 14362386518) (lf 10403045515) (lf 10403045515)) (node (lf 11745468587) (lf 9371909876321398472788) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 846777890384609336) (lf 1663115) (lf 1663115)) (lf 16980549845)) (node (node (lf 10182836929063844724740) (lf 8412553054010376405022) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 140749837197368) (lf 1466419) (lf 1466419)) (lf 1098997070629994644) (lf 2105597)) (node (node (lf 102815008776331) (lf 9298077843139431333934) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289750265880) (lf 828740403070435342) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1892579) (lf 3375437)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 846761398649716762) (lf 140200551768223) (lf 140200551768223)) (lf 7315693613) (lf 3473789)))) (node (node (node (node (lf 1597603) (lf 963864887183458348) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 119860458373196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182403) (lf 140748226428960) (lf 125908377182403) (lf 125908377182403)) (lf 17181802728)) (node (node (lf 9961448981879765196806) (lf 1135019265209892940) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 90673421238057828838834188) (lf 8486529214475047567450) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13557612686) (lf 8560145037491505184828) (lf 13557612686) (lf 13557612686)) (lf 16577781975)) (node (node (lf 100615985488019) (lf 98967589650476) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661720085) (lf 2097403) (lf 33538661720085) (lf 33538661720085)) (lf 9076770979996205891734) (lf 3195157)) (node (node (lf 18144022454287) (lf 119858847760436) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559963) (lf 8560117993903508357140) (lf 105016045559963) (lf 105016045559963)) (lf 108203214782563847118798886) (lf 3277145))) (node (node (node (lf 1237127) (lf 918833288956182580) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 14362280022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036163) (lf 1153024869706203172) (lf 14430036163) (lf 14430036163)) (lf 2023669)) (node (node (lf 5435957261) (lf 1035953267547095140) (lf 5435957261) (lf 5435957261)) (node (lf 26941189316623) (lf 15234940950) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698586323) (lf 891820483728162884) (lf 14698586323) (lf 14698586323)) (lf 2056379)) (node (node (lf 5972893717) (lf 8043744281021662281772) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 6936714439023520940044) (lf 1499191) (lf 1499191)) (lf 52232909905947) (lf 3375405)) (node (node (lf 52228882882575) (lf 837769594302578742) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107381) (lf 90170020102166) (lf 12685107381) (lf 12685107381)) (lf 15638241449) (lf 3359079))) (node (node (node (lf 1646737) (lf 981884783251111990) (lf 1646737) (lf 1646737)) (node (lf 15637749927) (lf 17046683768) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 846767995719483430) (lf 15638012101) (lf 15638012101)) (lf 2007157)) (node (node (lf 3422773267) (lf 7822203200455068467230) (lf 3422773267) (lf 3422773267)) (node (lf 855780697969049742) (lf 124805710479398) (lf 855780697969049742) (lf 855780697969049742)) (lf 12544308436063486623764) (lf 14093884496544902529086)) (node (node (lf 50031738707987) (lf 9297996778346138517550) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 82472901722126) (lf 135802505322647) (lf 135802505322647)) (lf 1576329145188270110) (lf 3359035)) (node (node (lf 855771900802154638) (lf 8043744286519220420662) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672815) (lf 17181098006) (lf 69823216672815) (lf 69823216672815)) (lf 2056429) (lf 3252619))) (node (node (node (lf 13624369291) (lf 15301910628) (lf 13624369291) (lf 13624369291)) (node (lf 11745452195) (lf 9298185950421209350228) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 855785089639366712) (lf 42336231399437) (lf 42336231399437)) (lf 16443416757)) (node (node (lf 10268876947) (lf 117658348077086) (lf 10268876947) (lf 10268876947)) (node (lf 3959840803) (lf 15235252284) (lf 3959840803) (lf 3959840803)) (lf 65427317923927) (lf 3293443)) (node (node (lf 10805797005) (lf 9298122879135705120814) (lf 10805797005) (lf 10805797005)) (node (lf 101717040857240) (lf 104463134605326) (lf 101717040857240) (lf 101717040857240)) (lf 59930430971941) (lf 3211601)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196232862) (lf 10335420442) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1941733) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p27568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcea3a7c7bb0fa21d3a716c02d00620bac13b82b28faf1f9c25887d69a4f349c31e4e2b85020f941704e2384f6388a714c05300ae0bd2613c0310066309c62e858118b1389e25f84f49c4b0c2c1b14e2387860ada710c7d10f75387e35d86bf05a60ffa70ec8f11c370f844dd4e198c26167270bc7830f9e1cca385c7df0e16012a6fac4ad1bea012a70ac8db07b223c2709c6690be615b419c833704060ec42c286c51c231ee43f387f48e4f1fac3934dfb82a637ea3eac7f30faa18f2702ce05124a0ed448f4e05876e0ee44ca470d8e1a012a394c1e51c0a1ca23f6c79b0e3f1fb438f4e0f8e6207aa706c14d024d382e53083d912dd1d563f387549c1319c4703c7e70faf1f5c31e479d8fbe1e72396c72d0e371fac38d4e058fbe1cc2701c0af07f9380650183d5139d37fe3bf87138fda1c4a6fec1551bf703440334df98086127a40ac3b7076a20526fbc09305691cd63a481eb0f621cd2386c70d01f21f3c3914df58e161f7c3c04df382ae019a6f8ca531bdf17ec4994ded84e60edc1cb4deb826e05142824de999c219ac2e486c299b71ae466d4de7872e37742a544f786d60d8c073814b025113c6278864509ed3796206840709dd378e0b38cef878633ba6f0c181182d377e18983111af137763b4876f0f59376e35b83d51b3919de35c86768f2f1f9c3cb4dd98ede1da26ebc7570f8b1f443e24d5d8d6e0f546ae4dd58d6e0bf41e983928ffb1ff43af86df8d661b7c31a83929ba7348c3f74dd18cb217ba6e7c68d0c261b726b9c7071ae5373620d80209b97099c1c24dc988d6123a6e3c45f00cd37162d5861e9af71afc66b83ad19b20c441898d7a9b8709bc14e4d178d7e1b4c36a86471a2d354e6a9804a99af1afc2f68285050e335a3aec7b10eb9370625b85049b5314bc6d44dbf8b4617023e6c6030c3d176e3e685da9b7b18146ddc4750bdd36e634d86e8935f1afc4d7854e9b6f1afc0b985510a9e17b44d7c65b075d1fc633589ae8e071c0c3f84db5861635926b6c6b508ca17e46b64db3850217ba6d8c6bf05020fb4377864f075d36be2358dad815e12826d5c425091d366e0b38d9a9b5312f428e4da78c8e196c2794da58d7e0a041f683a70c9e1bba6d0c6111b41368e29284f29b43025c15a47a38ffe1e8a6b9c6b50a8e15142e88d728dc71acc3714d9f888633526cec6910dc11c1e35887fd10021c1c38187ef0f4a151c2a285c90c5a1b0a6cdc6bf06160f9c1d44d998982130c0104d978d7e0fbc3774d95814a0bd26c9c26905e9155635f81790aa91486351812506d5146e290864d0a35364630b86b30d220f7c36f4d8f88ee11cc0104d8d8d661b0c6b18d8b8d661a3430986de8b4315bc2d04d898aee110c34f85a89b0f14bc2b24d6f88d635ba366c5f90cd61b326c2c3f30dd5360e2bb857b048136061bf86dc8f931c1c3e485da8f57176c3f787ff0f911c1638287aa9aff14e40334d7d8fe61e926bdc47b08f200826bcc47108da008268ec6dd1a3a1e926bbc65d00fe103c07780209aeb1f0c4014d738c661b726b8c5790af600823bcc7d10ef135be30884189adb200438187a50ffa1c1c3f786c30c5a150a6b5c6b30dbd35a614082dc9acf15d430584189acb1a8c09283649ac7355c3fe4d618cb6148a3e1c7e70f8535563728d550589357e04b82b69abb0bf41c946dd8d661b7233bc6770d9d356e0ab83849ab31e8c6abc7ff0fdd1d163e887449aab1d143e888048eb70384085437786ee012c3ad8d538f9e1c3219ec03104b207e411143338666191c19e4d518276036407b81e70e3e1fb43974d4f860a0e9a6a6c1270d4604a26a5c30306c933563508cd49a9300bc0a780669a8f07e41104761876e1d826a2c5750af210a26a1c4190bde1af40bd4d4188ae123a20cc6bf04f617ba001c46b0bdd0006001800109b2106269fc04104ba019a69ec25306e934ee13b86111a7311bc2f74d378086116c0334d358312063419d42438082090c00580669a671ac46978547072a1e8c3178d318e0e1b2e3f786ca9a5f1ac43af87670e0e1c143f787ab0a8a151c31685c90d9534b6359869107c21b92695cd290d961fbc383875f0fa60e4c2eb863c9a5317142e5863d0726349e3eb87e70ec5349625f8d018d7a3402691c7ff0ebd348635982fd0d220e6c67e86de9a3f073c1b54d1d8e06200268dc12503c1346605782dc99eb15b433885f719e9345e2f183a69a2b049428e4d13860a0cea2c6c5750b193446351865c9a1f080c17182989a1b0b8c14e4d0b8d7a11bc2a94d098212064a683c15d0735341620e80209a071af42628d0188ea1532673c6bd19cd33fe2ba84250b2933e633685fb07721b12679c6b319fd1d863598cf90e0e1fbc67987610e06200467fc6e10dc618a42e186c499e70e543178cf299fb200467dc7f30ec133e6359875f0ffa0e5431a86e099ef0bec1c94cf58412161a679c3970b961b12678c6b30f461e9438387030fde200436185c30db933be13d83aa99db057413a85450c760e6a675c71b0fd61df2674c30b0801339e23a8555898a15523e5c6b30c2e09c436f837f8bb620043f987ca86fb0dfc030837c99cb19842fc86c499c70bf41cc4ce18d6a12d42a14cdf8d6a05741cb4cdd8ffe1ff266dc6770dad33662a9865b0759335e2a984cb099a008266ac577047a16a2669c69d0ddd) (q (ReplayFast.packedGroup 6 0x87430585949db319ac7098d5919c13b5e2e486c29dab05cc6bd4ed388de3aca685c1731a153b461e586d69d9f12cc26d4ecd873e0ff2765c3ad05021002764c705100e1b82763c6850cc233c2762c5f30cd21b0a761c27b1a9d3b061428ebf850e366275ec21105613aae25a8eaa9d7711bc2a64eb98886127275bc40b084d3ad634c86e89d67184404b849499e333c42a185c90ba21b0c6b186dc9d6319cc7034eab8cd61fcc678854310023aaa757c76f0f013ab666e85431d57174436e4ea98b5610c42d24ea78b563a9629286a89d47358c36241fd83fa087a750c78f0ff1373608483071b9a13d274fc41709b612143bc878c9d3b198c25b85271b093a6e0fa856a9d3312f42774e9784be08fa74ac0e71a993a4e38288071b9d3a466be85429d1f10c424e4e8d8a4e140a745c6070cea1b3a744c6a91d0f1e4c3f04e858faa20026c2c4171b093a0e03b80b09d031c0c3f14e7f8cc616b43554e7d84f60eb273dc3bf075939e614083a68e9339bc2a3439787b60e5c1ca404b80961d241734e778b5a34ae2fa8d2a9b0b36146704e75843a0cd2739c8011ce335f46704e6f9ab21b12736c5fb0d8939ae21284ee8fe735f438187f29cd300640584e678cf616326d5c46b0c1236aa731c46b0939395e2c18e1989b61e3c3de4e138bf21b0a706c6090cf610942c64dfb8cc237b62fc8de91ab21b0a6f4c4b71bcf11942a14d9d84c2089a6c2c4db0f161e9a6afc5fb1b19355623285469a5f13142a64d2b882e160a694c2750735348620384449a2b149c3544ce188ca3382683c6b11c2533de35b8de699db1acc6aa4ce387ae33b266cc6b11a55327e1398d2e8fff00f473144f79c8e13da3f9c6b11bd1171e2e38d288fd71afc66c47e78d6e341a3f2c3d51a411f7e2b78e568fbb1a8c68a46eb8d761baa3edc6bb1b091f6635b8cf68fa715bc70c47d184ce37ea3e7c6b3193d1f1e35b8dec8f7f18446af459d8d663672000c44d0001160e2b6858281ef009c07b420b8ade167208ac0290415021e012808681130094044408b804a022a089c0370225044601b8114813b00dc0884035806a027204fc035013d08be01c822e845b00e411640fd804e03f207dc02701f503e601380f88f6f1adc6714435807610d2219c03b086510de01d84368dc31acc370459f8ade167a3d9c7f30f6d1c263ff8708880b1ffc20247938ffe1efa3c1c7ff0f251bf63e786fc8e2f1f3c38b47478f9e1d1a3bac7cf0f051bee3ef86fa8ee71f7c3b947218fbe1c823b7c7df0ee91d463b787508e871dbc3a1478f8f661e3a3bdc7b30ef51cae3d9872a8bb71f442ed47b98fce1f923a6c7e70e991e2e3f3878a8f0f1f9c3dc476d8eda1e1a3d8c7b10f8d1d263d887488e771ec439d47378f621cda37cc7eb0df11ebe3f587ae8e731fac39c463d8fba18f23b8c7db0c791c3e3ec863c8e131f4c31e44058ee21012025c70f00951c06384804a800b1c0400246fd8dfa001237fc6ff00091bee37d80048f4b105c2fa866f0912020c15b87698406161a1cbc7690ede202437243958ab60f6c0ae83950c761acc1cb85d90c6a174c37288010fe61e942a543938d6e0e4a1cdc6b707350e5635b839487331adc1cc46c38d621b0a364c6b10d9133963588ce48dcb1acc37245478d6a151a2a5c6b50a95150e35a85428a8b1ad42a245498d6a15222c2c56d0b09161e2b68586807f00fc7064e658c06189271ac6031c6933be35f8cee9bc71afc6f14db98d7636e26a6c03f1a991d6e017875a9a9f1afc6a74d4784b2351a11fc041047d09060208240888b010c22246ed8d761bb2374c6bb0dd11bbe35d86ee99a71aec6694221806208822a8c6bd0aa1153e35e854e875f1afc1d7454d8d7a15322a9c6bd0aa51b4e35c86d2840315ec10044118af210422d4c5770b5104a601f8128825700fc095412f807e04ba096c03f025902c601e80b0813300b404c410b805e042a093c03f024d163e2ba858e8b2715d42c945a78aee169a2d2c5770b49087e018821e844f00c411342238062088a112c031044910a60198428884f00cc213442d806610b2215c033085510be019842e874f1afc1d343a98d7e0ea21d5c6bf07550eb635f83ac99f31ac467c45918aea16422cac5750b291b5e35c86d68dab1ae436a46d18d721b42367c6b90d9d393e3588e4e9c5b18147164d838082360a6a2c0331a8934be1db815d1a5e337a37cc6f90009398e058807900f701ec2f74e61809603dc38f87089cbf11142bc840d0cb939762f38287050a197472dc4c70992008272cc199032601c404c4e578c26167a72ac28107ca0b72729c5f704120a62728c30b07ce1482727c6b50d662a9a726c6170c262632725c47701560202724c46b0941391e01f804106d539165f28bbb03622daa3afc6b10ebd390e66e87b49c7b15bc30a86951c7939063348e3f84ea38ee1ec8e3a988b08246224e3d8456167a71dc6170ffb1ac43fe46cb8cd217cc35886ca9c7319a42f986c58d621b1271bc27b05651d063e887409c6b00b401984989c670db41994c578456315a363c6b10d8d33de13a8cf69aaf08a417182c48dd70fa43754c9f896e155c2a247fd8d8a355c3fe4c99993e160464c4d318aae1b723afcd310ebd38c624b88708a17142c32e4e2f8d6e09d41e883929c4700b40188e228f7700bc0188305077e) (ReplayFast.packedGroup 6 0x2b5e18d831d15ad3e461be8f910705299e02e805b0709299603180650709298e5338a650b5a298a82ac4610b81414e05284a0a0a317642a44e578bea105c72b462185d61882827c6f10dd141361e786eea09719d436b417182e205b40104f058cfa3c126dfc45b1b7d4126305858ca08f0534288812a9b7f097c6df5045880e10aa821c14d0a22410622c853a8a2f11d425045158a2a145c32e475b828e1d6a81fc1f9043d40f618586a106c940ee1888285074d3a5e2d48e970b4940e62ca82650b1940de2f185bf0c4540d6304841d0b2940ce0648e82a06311bc2a8502f896e152a816c3e919a53fe620b8ff882a709ac0a98384a0573f5c3f0502984c6089a813c7e10d593c267848de8a04b3a8c36e5023829204a2810cd590a91407e361901d9d021aa280dc2f90d2e1c2280cc20b0d5210c42928518a02f110c7a58e0f0a4616a401f825f003608fa80ac14b0259383e221869f0a3134c63478d308e171c2c70750138aee000a808c4130b053e9613c827d1f4933fe33d8cfea01f05e42a7500d88ea1272805c26105e94026092851aa00f1aa4743820aa00b35ac2e9839289ab1d343dc8e07064a1354356500386160e9a800c5b70c3d3ffe35384da9ffb38843d44ffb9fee12227fcc583090a3fde3bd87bc9feb09941134ff388be10ba7f8c2f90e113fbe22f84289fdb1aec34e8feb860619727f4c27307253f9e0fc823e9d7f196c7e38ebf07593f96237847908513f8e32783349fc3087430582b08f671ecc3f14fdf99ba35aa7eec30902020cda7edc2b9056a084413e80209fb312fc7774fd799ba1b727eac66d1fa70ed4362476988261da2782c60b1e093f4633586c29f9f04a41fa812a822f006c00a81171f0d3f3607580e90cb93f2e13f823905b13f2600d80170192072c0a480b1046e049a24cc4990bc212427e3c311050a0eb27e2c0f706ea1d743924fc3802e007c21480990cf63f061098fbf8c16163a39cc7270e720274116819b057602c27dec5e30bda1252000c0010111162622f86030b113eee2ff85c09f7319f42ca4fb7897e3ed60b4854e9f6718fc32684f29f630fdc3764d618d4604946b085209f5f1a8411e85a69f5b17842f682b086d319e436b436186d2193c1b04fab88d61252387c7c50e1d16262c484289d67031c75940ed81da19727d4c0d701f13e9e06c80f89f4b0c2401046df8d6e3e8c2ed8765100a1b7a7d1c6310c723e866b58f9f99fa0e4a7cec26104453e6e33f8109066e0cec7ccc2630441371e0198dc69f2f11447cac0c31be93e4e35f86b91ef738144d389390766280a759c06f0131380e2358eb29a6f380c1fd41cd88d61284301849d039a188c1358f7b092a031c69b81530ac93e3e2ab8ec69f0324dc1db8a009eff170c6b54f798e121f823d8ce110b0512ae31a8392839b11ac25086030f6207347c6432d86ae0d4c2d3414f829e0cb41c244a780da00d2024c4a7009212aa3d8c46b0c0615dc2ba8f8f0c9615dc2bd860308d63dec31182670f623de401e8f7d0156075424e8f871a423dfa7bcc6030c461ec42bb864b08d6127c6a08f788f633e0473147858f621e127c0c46b1f0212827c8c14f06753e0632586510aee11ac06582d31f0202c4690806f09253e3e13585c108be123a7c6c0cb05a6387c3ff4f8b86aa04b27c4ce810d8d07360e685649f0f396c28e4d758d1a362c6ba87d29f07348424742c784ea0b1a690c4571a413e06133804308d63dec21f843b00ce052c28e86450cb6195c25e8f811f0610ac2494f85854e08827c1c5ef09420a8c7be4f81808615d42c785ef0cba07ec25080791cb53dfe04b84929efb0b4c06582f4928317cc2fd89409ef700cc01684929ef315e432b84450942075428e4dd18d7e0a046e883ac9eef17ec3644d118d7e0c2c6884f6386163d8a7bac14902593dce11d85a89ee3185c3724f6f8e9a0c927b6c2f91e013dae1408f1e9ed319843634f0d89663c327b3c66b1cd93d962fa8f249ec70f9414083ae9ec311942444f5f8d0a1b827aece5d074d3d6e11e836a9eb317e43644f5781ce04a27aac5d10a853d4e17c834c9ea309ec1e183a68dd71a743754f4f84ea337a7a6c6851e313cfe3d687051bb2201c79f4ced8c2e33b27a5c69f088616927a4c2090ce216127a3c3e10b393d1617c8e069e8717641cd4f4187c61b8279fc3db0dc61b842e9863507353cee1f18f3a9e7b0ed43ec4f3b8c2e1b8a79cc66b0d8d1f6e34e87da9e6f1a1c7034f35861a0902799c3d704ea1f9a798c27705693cbe13b85ee9e5b05741cc4f2b84120c8a794c4b50a893c9e1f686ee9e4b105c2c34f23843a0cea790c3bf060a3b2c78e4f1f877e353a78ec3bf1dfd3b960848ee49e37363c2f74e758cfa39d278cc6c31ac61b8278bce5d07593c562358eb89e2717542a14f118bf61b0a787c21d06653c3608785270a093c2e29384da9e1317e47374f07828e049a782c21d0b1d3c0e34f85a69baf375c1a54f018ade1a547034eff860a0ea277ec7070dc13bee14383aa9df31c243f74ef7821e370277ac14d025935de19187510c791b9e3738d7708313bce0b983fc9de3173436e4eef8cfe04242794eed89e613c4775c67b08513ba625e84f29dcf35642a34ee58cfe0cda771c15307053b8620d84ee9dbf0c1419b4e7d878639f276ec149024d3a362598e8c9db7))) (q (q (ReplayFast.packedGroup 6 0x32342408b4aa2c317843114d398c0634e27a2c68b1e89457e0a5906ca2bb018402d82f4a2b7033c04c515986660cdc130867d044143360c182b6976f099c17a4b6796d62eec0df8c2296bb2d746088bb7037e2d9a5aed0cd179606b45ae5157812e06628aacbe1182206d45db4ec3877a3b0a8a9c05d00b60e0a5e0cc6503522f028a8c281075534162a785510cb617b41d6448d8cfa3412245c48b091a17ba3a9c56f0d2a08ac3a9514d896a45328a7ce210ef21e928a6c4650a91452e38487b49aa7354c0938105066d452620485eea28f1024216514584ce0e0a8a1c215066945060cc80cf1cb144fe5bd8c13034a2f32682c6090b1a34142c7513d842a008284ac3e52129449e88d9127084d44ee20484269d973b2c1d451398d12149c35651378b5644d6101858ea2670544085513186163594728912f84ba0902896c14d02513d6e3508f5aa1ef43dc2a64af395e62bbc3844c9199222e7426c8c88899f12d42a4440f881e133a895c179135f26bc2f68550a25300fc2915127a236019422f821f0b1d449624c8495006635e2891c6b5096a1f52890c3830671447e0b39118a23b02bc0ee4d05842a341288dc5952072087a88cc30b07ce0eba88bc28107d60eba748cd31096e155c74888008eaf181431242c584560d2c16287450ead355e3118d570b4d3f8e31f8fe29d7b09e475e5115860608448845113829604a2888c23d0d423ebc1b185ab06da1aaa887c0a5094544360708128a217025c0f78194a21309fc11b8200a20f174c6b551058be619a42c251038c0a025c3df8495042235e2266c4cb02e2153c2a884cd08f60082880c23b0401132e26590ff88f2153287ec46f012e184424b50fb8062015c017805507060cca773c4651dce3b127c8cf91066943e61088200a1ef195c2f750f588020fec879c16721e30c1473e4769812e3ef424c87690f7d43be877865b0a993bf62ad815d1df943be2a8854d0c8a132c19a821102e137563628dd31ba943b6302827b056143ae33186691509375e1158dd721d316b471e433d84ee0bac30282d9067a0ac2861c5f3076a19b417d8e391d461fbc2e990c2a1cf09ec80150e584ee438e30285ee99ef156c0ae86e30dc2174c2e8863319ed43863628d631e8d437e67c8d631e75437630284750831436e2628ebaa1b30c2c1d6474988ca1d223a1c7430ff53a8e7518d6a9fd33f546e98f3c87670bec1d98fe8a19f0dbc34586aaa0eb15dc78d4f178d7e3c5a7aec6bf1eb93f1635990ce9f2f04f47e2414382863e5a72ec6bf1cb9397e0218e5e99c71adc6715035878e40d2767c66b1d9d037606e9074a11f1a14847411780aa045a7d1c5cd1f453c3634b8f0c872f156c1cb4d858cde36126a8c0271aa1434617e90d0894f02e42534035817200d273fc6871cfd10162b8840484470994111436987920da2830c45f20c1435e34d8f269577177455d50018bfe40027b9c6a11ee53e161308f849f17052c7c547df8d1a1f7a3e9c68d0fa519de37b86769fcf09647f3504588ae41121fac3f519a5435634c86ee9db719f476d4d478062351a869c0af05c1434613983d50725433e2b7837f1b1543360d281a916ed432e1f49002a1570c248554ddf9af2377c0b583aca19312dc3448e068fdb04fc3f650c785d63cc2862cdd90ff61b1a861cd23072540d633e821d0f7e40d413e827900420c24080833aa18341e42d250bf9bba0e6285ec5c30b963e8285dc6a10b5137ce1338df2a173098410f47538faa1d4c1a545938cf6164a276c60d0dad139e27384ed0cb942de31190b58bc21282111c58b044542ce3028622a163032c74150af85aa17ba009c01308511d1e3a3873280ff01fc03e85eea15b19ec84450ab860e0082854c01f0441429e23586030bdd42962fc84650909428e18383091b1d428673e8419213f05bc0b58d70a13b180c2358e4905430a8484dc0cb0ffd19de3008676a1330f9c78e504b8c0e412a84bc2130401124624884950c12411284ac30b1cf1424e2bc857508551cae3958806a123180c1348dc7091d423e33090249f5309d43f2413382663ea26a9c14b06aa049a3cfcd530f3e14b2846c4a31c9241e2845c42720f2102424e50898bfe163a076c0ef01d933fe3048cfe845b07dc11642b988b2019a157c2af0bc60ae2675cceb0959421e0ab8382a10b055c836508388be10aa840c45b0889412610f9049044541fe22e853aa0fb055c83dc4610a7541e62038457084d41de05f8481011110ce2238432a0eb04d40ce8729022541ce0e38f56a0e33f34094506f8e5e07aa1a7c357069e1972836c26b07090046004801100cd41ae003800f00cd41a62048428a0cf09ac2e050658b4e34827d3c13b1f4d418e03980750bdd41862c58428806b06b401a503f84b240fa386c0270e19417e013813f08a21c3282ec1d31d05416e0a68f56819b00b40668066a0b317fc30f42a1859a17ba14bc2970b960a82768c13501ba0674394809c8fdb03e43f6852a9c3b039c01f4ae78482005c0584ad584d6098c2c74abb8bce2aea55ccab9140a27441e9890a957338741ea83db11cd2ade55b8ad515ce0c7c55c4ab1816e2ac255dc2b715760ad2462c60f0c863b42045c0bf011523064608d8b1189415e063806f01613e76018802d056d2b5e0348086957715d42bd8f9c956f2b5c55d8319156d) (ReplayFast.packedGroup 6 0x35763f785d31a46357277bcd631d891eb635f83ad0cb2429a2b9c68b0a4e156477b457185fa1ad40ae87ad230a41420f3c5710ae6079c5664f798ebe0e4a262cf790b8a17347ef86c288f713142ae879708f5472e33e8732a2f719948bd49278d160dbc49351b980be474a77cc56d1df23b12208c43f08213dbe7b787f49e1b0f7c90947338a4e19948e546fd86de0f5417e86850d6e482c7d191b8898b15747864345898a498c67341e78dfa079a0f4c68b0a4e44e41a2850483cf1ccc022c1e7008a07a27e6cfcd025d49b61a086aaa4d70ee4751526984ee3f82828d0510735499e13983b72472374c1c9526586260ea268bc3c51a2d39de3328e76a4c71a7c2218e0f1c3a148a3f3c55b07a60bf435b84b502ba1eb42a585d90baa349c3f3526186de325a7bcc6b10faa381c40087f51efd3a4e7bc87ee8f5b0f4c17e815d0f591f3e2ab8e930f9d231633284b31189497e35085a4a3bf12cc8ef51cb8e121e243f091caa4bb0f8c6b5525b8d42140a92cc2fb0d0a3e861ec861704ea3e8292bc6170ab63472916c3c52459495670387a70a85494e6d685ed05b9494669187b4a49f0bec79b46d18cf20f24368522f876e48bc7b34cdf82ba337c3b38dd90e0a1fec36285c9099d493605781dea497185c84752498bfe1632923c60505653dfe7bf86c2a48b16b43ef52439e963a9c70752418c0a0ad291fc5ad1e9138ee1db82730bf638ea76bcd7d0e063b5c267523d87b2484a91dc2fb1d5309d41cc45038d12149c25987970f72140c7548d14a4730edc7b347d9876a1f6291bc2fb1df23f5291acd231e5948ce0c9819900e205ea7a7c3d71e9d46460b98e7c8b3b0c348c8447b9006167223cc5ed08f211ec7ce80208de3180437886cea463080c191522f9ba61f1a89ed167227948b691691798c8e45e2682c1731a0915560b983051cf63b2c2f68554a45b48ac3229178a45705cc1d692298bda154a913c031005e0cea912c36d082e19943c3878b1e4a34ac10186a7066603cc271510d828e4432911c4430d3e3a5a910c6131f89487e73986e0a43b0ebc32786eea2f3180436b47a58ef238842b685f522f21e9268ecd1d19c1486e2db8f4a9a370fc468d4e9d8aae3a72860c5b7218216322a2c15d0ab63cfc2a24ff39fe6187a90cc179222d3c4e6be8f12a41b1acc90652178aae3aaa90ac5571d921f3a909c6171ad5484635085a69fbf3f7c3f7520f87e2352a69dc6bd1a75482e3b1920aa41b3e8c31e8e071bb2482e4019004a2fb362c8be88009f47175c7d14e878b5a39fc74387dea18b0efc84a47d9a18a1f6284cc167213148262ad8eaaa40f096c17a5205a13a3992901c1731e39480626a87f4a3ff0f1436a4cd782e6335a8fec5b70c45365e34d8d96a3f747dc8b68e48a3f30f1c6d051f78c063eaa249c46b0925368617582771b413fc60868ff0a3eb0f1c182827b21421efc1088ddea3e705748a64ff186da352a7bcc68b1fe13cbe181810506f60cda462c6891ef23452307c60f118a3cba217c45d085d47c634d83f6a2cf00cc0188594a27b44f48b351ef81921ffa8f6c3ef1bc50fde1fb86ee9b0b12d46c24b5d9c3a2d728f5c2f915e545ee259917aa3d31fd43c584daa3cf384479251e582e60a0473d51e3824613240784fff9a56105c7ff51e18b6e3eba79bc56f1e6d343e2ff86231a1e163a8efc527239734548e584daa3bb1e2c33586b10ada34ac20b8e070d4a136a8edc5b71e0947663298657214d39763518e5ca3af059c20051d58296372a6a4cf050c3a35228e9c05d0b8147460b38f1c82d305a48d751cf8df21c4273dc3051cf547360bc9118a39716ac209858ca3930fac1d551c787d644728d5c4172355063e0c784e0a34b15940c98525234947160d88b80a38716ac7d751c18082010c2d451bf8bda0aca8dec15b232546ee0ad8544a3731a2c17c84d4a36f02bc25151b582e643c26ffc15b0a9112a66ff84a8a36707e41205197877e3b52494c17319cd249e17c919681ef036407b47af804e00ac270477d924e3d2c494455f8abe1ebc3be51b1879e43528c1c56f23051bfe39d86fea2130c3488451af88ea15428d6c4751b5946ae2708f61031f03cc041818ea35312d427051a7882637228d2c0f309bd468e2098083093146862928564a33f17dc2c1519d878e025c7de8da09fef3fdc7b0519b8f5e157a8ccc4db0f1e1dc28cbcaef09a94656262865c82b3047429a81589a930f1c33e8edb1e0a08747918e7515aa117c15780931a91464e09281daa3230c3c0104d158cca345287bc475099a09fc87b51398cca44e2785c4b31e1545f6332917ca31f08f41b1518d8d4208f41b3518b8c1a0da268ac6891a2946260b49030a17f42fc8a651879d6606428c2c7630a921754703502795e6409a8c1c6931c0d460682184a2a2ff08a41b68362a2fb15bc3439122a1f30c1c87c517b8a4e137a8bcc26f0bb545de071810a8f5b1adc3d387ad1c0e37642eb839a89ab199426a442788ba109a8bac08f032945ce1e381f3020a455a87cc27921f1102e2059168a29315d43058edb229245a2857c46b215e12828b8c49d0923126422b8490a2df05ec071819899a70fcc669516d812a024405851679f72459c2c7516ba156450a8b4cedb1e0a459e22f8426a2cb00740bd40ed81da05ea791c67d1e45458e1f58f6a9697)) (q (ReplayFast.packedGroup 6 0xbac4cf82b1056a188c68482650b7207cc066447b87aa1a2c0898f0d1b1611ec51889630b6e154e17590b288f70f5434581131ad6170c2e98f0d1b160bf4692847b091a0e6c6ec87fb045f1b0c117448d87aa1a2c0898ddb05fa14fc262822e88f7182c523896705d647f223cc2eb24d1079e0f781e688e318041b441138226109606b833d8c020cf21a6c60119b50cf637b86d482e31914680411390021c0c06b83d50d160bf41c381130cc21cec94b81711c0a0cf44968fdf1c2624c449590db231224bc23d88d0867b198440187b90d6e04241a68933067a24c494d892b084a383475384f0867b1984400870310061ee425f92a31c2624aa0b8c1710226198417e868b07aa201471080d7067a11e4246929b1fbe286c2388a2e891b11e44008703091a3b14522448d9da6123224bc7031c25123623c866110021c0c7098ec5144111e633088010e06200c3dc83d50d160bf433e860b1e0a459c2d586ab06da11e4246929b1fbe21d481a8a1a88f3035c23c448d8cfa182c8b3887d1c2640d450f44799cea196c87f8ebb22d10cf60b881130e760ed433088010e060f5434582fd13363f7c709899f1da626620b8c1130cc2200467d880301ae0f5434582fd0d6e05c419e929b08f204241a68a21012e065c0ad839b0bae4a0c70384b7147511e617e868b07aa198494d81710e760ed44028e2101ae26844cc84718be61da219ec11302e2198440187b901ae1a2c17e86b7067a19fc084834d148a21fc44084bf1fb213d4292845d0d5a3f941b690ee869b19842f98e32867b044c0b8873b076a201406b86d9070e0cfc4d0899f0ada17cc25f9299129a0cf47da83fc82e31cec1da866110061ee406b83d50d160bf433d860b22ce05c41b68479107a0d3494d899919fe109404b92a30426125c2388d98869b035c17e868b07aa1cec1da817106da0d3423cc1091e1d0d36692899e82e319ec30591670cc2200c3dc86ad0d5614942d58f050b1e38342c6883d0426266420f85f9220e267c25f817109e611e42a9411584f208fa089c115069a044c89a88030f72200406b83d50d160bf44438889148228d425b85571a2a19943f39123243e04cc2d589090ada289c0ad81ef14a6064c048810109191e6e2038428869b045408991351002035c1ea82fd148212dc2ab813302b6057468481ef121104ce67d8d7d1e85045619f837d022644d4401868b05fa1adc52089a7096e155c1b7866715ea381a089c113226a0bf434583d5100228d4332917d224629642b6921b14a5044e27c913509a2044c94189a68227200467d88030f721d543a683d50d160bf41b786670766433c1a6834b0d5a115412681390a561e843cc879b0e4e1c7c0998327022a3ea4799815f022544d65259135100634943dc80d70d160bf435b88871112290451a8665227212cc23d836d06de381c48489a70ada13347da8a53060e19148a146218c0a188289acd03149511e60818478a17b19ec89a84bf0cf61d343dc90bd064d38ce33f81090ada20144018e210f72381c2588eef09ea14942098e32a023188c24785ab20213dfe3f187e10e0633747bf50fd884a43f2951c67b1c1a10942d58ea509dd38ce2c386ad040638ca6bfc67b09ea13cc2118d7ea54313cc27a853708513d0e7a1854aa53f15b42fa9294a53b0f546ed8d8b0aae156c489873712314a6e2fc91079e32384c262853f0fde33746919106831f063c2445299a52a118c2a65297876e1cea94ac6b70c2e09d42ed46d38cf21b4a949c667219d1f9623287ca8faf0f5417e86b707361f942a687630b9a1f5a948c1f308ea340c24e85631a4a4102947d28b0a754a3622e84f4a51711843e64e739ce61b92944ceb322b611dc250527f882613d2868c5ab0b0b198c2fa858499ef14bc2b14809a4fe269a08ac1f702291bf61ca8cfd19ed08be1ea8ddb1b16155c52084bd0a5e383c52c40d781ae4a2437e8d2507621cec1178387051643441e68dd91012376c941928a951f1574547528b9496155c520528987621cec117927e81af0ec439d80d7045e269a943c27705d60b62942c4310fa54a0e25e852f1ddd1d9e6ec88090ece1c1425b85570dca4a062e8854aa4ff0f1c49c46fd845e1bf41d88a350e771a2c3308d5c81af199c06b4737897a1cda117c22f0cce1bf439d520b8c021bdc312473b879219dc4cd47378a5e383a117c6772415045639d8737045e39fc08a520b81ae0f2437e899aa17b1ab427dc0f31b45035e1d8868b07aa0bf4906920b0f721d543a686fd06de433c19286ad069a035c22a84fb0fd91bf637e83b10cca42f434582fd07aa483425a8a4b24fb12c468046fd879219941d883d50d160bf490686fd096a12cc4cf8d03133949ee2218522a17b1a2c6aec2fd07aa42f43628d5d2309441e883839a8e1f15bc3878e3ca33315b420b91989f53185c7d4447b87c211ea93cc1650152077293bc1630242076a048c09102ca065220ec6090cfa163420e858f042a123472d90ab0202058c09080f0a3bf024423884949af318246bc91df004149d60a3812aa2d719f47ee8609092a123c048841d22d600828efc41d091d3d4e33291de9ce31c0c76b838d0d8d1e561b78f528ae715cc2ac8e710f2949ce13d82f4a27b17fc33e913ca4e31534937c64d0dd1474e300861e9b771af46dd5185a17a3a8a7efc4b50989) (ReplayFast.packedGroup 6 0x16ac85982f105e6153c8a28ee300c60f1c084867f0a7245cc0cc84f309e2023c7e18d988a9f0ccc19b8fe70c9e169a15bc3c702123b6c15b8f23083e3e9223cc0cd070e0cfc70686c108f20df44628db30a9e0f3463c454f819a11e44d48e0d1b6623140f38a370cc20bf435b868b0c0a1edc521854f0cf62b3431e84b7149a43f45148ce50fea1ee485e85ab25252b362b785c514b61b142db87f51bb6163a2a7c0cd0f6e290c23c89a91c1a36cc0f38a370d6e29542a784b712f7349452647b7819a11e44d48e0d1b6623140f38a3705fa1edc52a867b097a1984297897b09e628a40798f6f19c91ede0668479135238346d988c51c721fd43dc92931cfe16ac7a58a5a8a9f19842b68e931c7111e606681e7146e383433082fd0d6e1a2c33f8e33148611e4566893b0bf609cc36287f70fea1fbc3a08d230f6e056c6a284b10a9d35163848f370ada296c52a8d0f8b6e343a566c891111a198430282eb078e38bc7358ebd096e13345264479821219fc448888d0d6e0ec41db84791276181413b82eb23f20ad475e808f1b3239ac25b8a4d0d7a3f6427a845d1a8a2b32735cef914a938ce0f380cd250628da717c27705d60f1c7f04e0d819a079c51b867714c1373623285da8a9f12dc2a78a4c8c7b199c31e87d50ea21f8c6e64ddb8e9a48c26e6c323226e1aaa6d9c3b513511bf61ed86fc9aef17dc91f4d398d7e36ca695c66f1e49045e35e8d38809f013c08b4cff8bfe47f266dc66f1ec92c6e3358e128c1f1ae43074b118cde34aa585c66f21d52bde18691008fd717dc7a446cf8de61b3a36bc3c502e60eb432386d70fd51b9e35f86e695eb191c6e64acda0d2439215bc60b078e042476d821d056e3c8c20f808f215508be2d6822f1cfd29ee2db8e0c92f712f42978e6a8d9f25ec367863f0dd125ee2f09270921f0f3c376447987620ed41db89a908f224ea462c36f135111b624a849908da420c3e648798c06187c84886248e6715a42b181f3251d1b4e13283328da315a42b1928b1bf915c60f7856887a729848c58a2883cf0f4c25984b503ce49f451c447b859e481a1e9c6650ae21b4c1e9868b0d6e0bf477c847b03ce1ccc3fa8e131e221b0c36885f10b8a1bd446285ab0f9a28848e589988e6719942b886d307a61a2c35b82fd1df211ec0f3878b0f2e1ee47038f010f5e136c35686a9089e0dcc1b885ab0e6625ec58d8b110ac22c2c7ca8acc8e6728ec4ce8a3d1e0a1ccc49746d38cca1a2c17e857108f6079c29386d30dea2c6a399c2fd2362499a369c6b71df2381c3fa8e130d8e3c441da86d1947621dc43c899d143a40d449745718ae211ec332868b05fa1adc19f86d10da60df44d3836f0d5a1f8c3ea86f515ed1b4e368847b0da615b42b78a5314b217fc2db86f50c3d1b4e0f386d1148215c423d86650d160bf435b88c50b561bd43e68a272332294c2ff91ca8da311ec303c6f10c7e413a2b8c47b03ce149c37a833f14821804368837d24c22672246c3c90da511ee06681e708f612cc521447b88f6079c33280cd0d160bf435b8a431452149c24685710c0e29822b8c5ff019a079c52185270cca0f4c709890f135111ee57a80cd03ce29ec17e847b0c0611f4332868b0d6e298477c83d314aa26a42b8867d24721ccc3fa4af5819a079c5214a7b8a4e290a23dc6650d160cfc8c58a4306fa26a4293847a92f700ec01b8506921f1fd433e87338f161ee47a94607819a079c52184b30d160bf435b833f0cea181c399836906fa26a41b78aee9103181c8b347e7a08a16923ebc5b70b211ece05784a48daf178436b41e79a06079a3d0cdd30da91d96227804a83cf16140f3473ba43624122c2c6f51b7110961b7894c87a71a2c1b783b51f121ab20f3c0cd084a293425a8665019a1a2c1e985850e7617142ea86c30fea1fbc3c587a30f5e133c0b0815f111e079c485473b8cca1a2c25a86b705fa3be40668e070fea1b1c7098f11076a15c6446889114aa28a44d4903512750f4e1e985708dab0bf47174585819a2982246ca55233228a223dc36f204d109633280cd0d160bf435b833f0c021bdc3688e8b0daa0ec41e58a4d135224ec1be8a55096a0dbc57b82091aed033621280cc8227056c8d240d78d3e49ea066c3d50d16044c6b585c31e1a035c17e80cd0cca11ec246873b252e0ed47ef893112ce267c13b91f90c0a0bac50f82b11fc2384c10191e71489123623d80cd0cca0f5434581131e1a362c6ed8a4b14b225bc3f38557091a242223dc0cd0cca044c1ea868b1ad6174c23d40cd819a044c6ed83870eca161439d92971c0a24b44988557250624ba2c2c7650226376c1ea868b1e1a362c2c2868b0226376c1ea8f0d1b16292c52c896f0aae4a74246c48d14811d9608983d50d1635ac2e987650cc211ea3b2cd25146916165408a7b12f6155c2ad8a75121e123622191b6845f1ecc2c240cd87aa044c6c5822f019911ee8d7847502b61f5a117c6610cc6199c52c8a5323b6269a066c11307aa1a2c78680d705fa11ec066887510e628bc51a89632186181470182eb1336286c75e929b099a28b2066c3d50d16044c6b585c31e1a035c6928e03019a1d946ec8e210ff608bc3028967148a287c13b82eb0562188c10190d0819b0f540898d8b0d1635ac30285d31e1a035c17e90050736056c2468a4b10fa291c4b383b504ee)))) (q (q (ReplayFast.packedGroup 6 0x281a198c8c11b4619f432289e910021c0c58d923912463ed40f78a6d128a09dc1e387bf0662455a491c67d118227a433e8a451b46200438192391636079c33e86431526275c69d89229527368c400870324722c6c33e86470c7e391c54990db112e24f488a84cc9527368c4008703247219f43218a931a7624ca549cda310021c0c58d88030d0a19f44868a690966149c2ae850493d319146c58d01153d23063428da30db219f432f8eab1fbe156c2ab8e0d03ce39c44008d8b118222fc48b8a9302aa27a2706c6851b463aac2ad867d0cbe383448b88f71b1a3b0c2fd88d69c1b368c33e865f0c8e38346c58d8d100217e476b815b222e36bc5034e0d9ed627fa1c4c67d149e37fc33e86450712340452243898d0a368c33e865f0c8e3aac2ad8389050239e41d783b102b61b1c3f787a31c191dc64818daf14410e2633e89fd0d0a368c755855b0ade19f432f8e33096a1ac436186c70b920e241c587710e0a133a719c4b50d621fd43f78f370f460e3c706c4cf08c636b44814dff8cfa25a26fbc67d14a91f7e3438e890fbd376e4998a451a7628826ebd219148937460f389fe9b87079c4e445058cbe18fc3cb87b90a0a3fc43564dbb819202c26d1c67d0cf2294a6b3d2910ad13586822849e9a8b0f844df4d2b940e079c4eb4d0d8cfe27da146c28d0911335e6708ffd19b531c624e8b5788b21112025c04b04a609543554b478c0a37da076c07f01d92bce1498b5895e301dc0bd4acd820e13c24bdc64d1a0123162ab8dec912319ec2c747d584fe36ea3dbc6e30fe620020aac1250d4602bc1f88d1b03be1edc3ea8237046605547c390090a3a01f421d865b05ba1f441b2415582aa019c22c84a28fab0fc46b0852121a610fc141859c8f6f02bc06892528ec710ec25146d78a5e12f43ee45af8c02180c50442cb84b607fc165823e8a9f1174019803d019637ca276c1b517910f4e301862286d32c4420b8ff6869b04c45308479140a0f141b4834d146d0da623c8a05111a22440988a610b5e293425a83c50dae059c8258a550cc60cfc1b483d3145223142a784ed0fc2191489c8e7f1486498c52d436988f228144468891026229842d78a4d096a0f1436b815b20962954331856d0d6a45343d38f450c020da44d446d788f228140988a61078a3f1c36b917907591b5e0988a6108f228141e2904b14aa0cfc2f1827b06d224ec112837d118a26a41048c308b5f335c36b45558502059c8e4454f8d160cfc1be88c523d626a225dc1090cfe0cea1b9c173235d0dc67a891d71cf90a6e2ac8dec8263198414d8a291c261fd43dc874d0fee1de43f786b108f22814345833f06e216ac098837d118a26a435682f906e6290c7a58a5b1cfe16bc79b8a550bfe12ec4948a4c897717e44478465096a12ec51b867b0b1a163c2098203214a122419380bf20bd0dce2938a371a4a293425b8af28263198470987ef0f461fd43dc87f71c4217e4448888d077e0dcc1b686ad0a4a11540988a430a4e28dc692854f149a3bbc25b8dff1d7d04c63308e130fea1ee42fc87f71c420dcc1b68763077e16ac3bc888f11163d2c2aa8a5b149a39fc2d7846514aa17fc2c68ad508260e0c852848902621e8605f8df48ec716ac33e867f14aa28dc2d6876286e70efc2d587b90f161b5451b83730cfa29542d692250ec7296c89c84879e96290a1b9c6d5146e0c141df8335066e080c0798d2b22f6295452185ff0b1a155420991a914990dc6330829b1452384c3fa87b90fee388423c8a050d164a4c35486ab135214941b6837306e21b5451b8b1114aa158c2ff84868dab0efc084867f1dbd121e1df85250cc228a470987ef0f461fdc3bc85f91122223476a8a4d08ca1b5424385ed1cf6056c8a68549146e12c47774487945222341df88911daa29342328305111e222c850893b0ec6121c0428df51946332c149861d18e1121e2438b571bea18740628b468ec73acc250429b8cc211e4502868b08d61edc3fb87f50f8a1ee4301829b0d5214943d0429b9c0624ec2fd846b0c06123c2098fab012a020c23c8a050cc21edc3fa87b90fee1d047108891111a223c445868b0b56188c17187d5077e0a6c1b6916b14aa16b42c38a5b04061d8c7f192070b4d0a6e30185ab0c46025423586bf0d5a149414d8f1f0bde0734578429b860a0efc171808304de0a04142829b176e45641288c8d0312050c60747d58bf611e450286bf067e0df446289a915e20ee46e190a68f6f3c44762893b1ace29523d0c479140a4a4c4d483bf08d61afc448888d0f420a046e8909f0bdd1e8694989a908f2281435f8891111a0cfc4b88e3d14b6404c14292231486345451b8ec11ddd184630891f48ec70a0430186bf20251b562268451214918f60418d0c8a9f11944bd4479819a11e4706866112e218f42a7893b0bf60edc3d086c48c7b0f440f380cd146e198417e868b1b6626a436a8fe90ec617cc2e385f90f72295425892a31451153e23c80cd112222340f38a371c1a198419f868b0cfe04241e382b714aa18f41b68333066e080c32d854f220a38843f48da30d51153e51b888d11220adc52a85ad0a9e296a31ece0d019a079c51b888d11220adc52a85f30ada042433f847912e20f44330833f05fa1adc3458dd714b6153c35587e90fc638843ea8583096249fa2a7ca37111a22441e381090cfe) (q (ReplayFast.packedGroup 6 0x20043a287031636141438b83e30fce27ec50f8ec3074e180c7de826f0bda355c04a90110b760bd23f3c7e713f2436c4fa47e782e60ea238bc8f1101a3b54480450592b625944948966872f185c4b28d0312cd022e14686850662197c32380cd01160e5c2f98e391c7e423c3fa87ef0c261ee466e86e1079e0f6c46d88e7222224121cbc08b051a03341c38d0d0db20cc433e86790cfe18fc38b85050f0e1ee41cb83fd11de1bf44f387e713c634542d6850313d91f9e86d89db082e2c4473b8caf0b561f9c4f643978cf20a3468685050f2e0e1c34286d9072e0ffc5528cd508623a346cf8a40954b19e41468d0d011614143dc87870e2e1a1419886e1100233ec55285ad1cee34544848a2714820e5486d8a4a954b19e452c49198f721f0c14683310c8e18fc922917f1cfd0e5e48c86450cf20a34342808b12120e5c6f449198cf20a34686808b0a0a1ee4342861307762a94489861112312a96309828d0d0a19e432f86470c8a1bf467691111a022a92676c6171a022612282c71710063d7a045c28d0d0a0cc432f808b0a0a17cc1db88d107b63c62282c6790a0a1c5e1ed89088a0b197c33c8331051a343404580cd0d0a191431f89091272273c13985050e2e1ed4588919f144e104c3b5c6031b911c5e3d18cdd0dca17446808a4b02ba12d42a545058d0a16ac2d68a590b4e3ebc114896f1e8233b440282e3051e38841e98cdb144d0eee146852709661412045cd5d05160ec4686831507761dac38b867912120f6c14583870db2376c5138da1012e0ffc659808b16a5376e1468685066219e43228ddb12de495c6f4cd011495376e20b85f50c0a190c32090e505d609dc2318fad056a080c0418ffb19b535761468d0d0d0a0cc432f86450be63aac78c83db1a022402686c28d0d0a0cc433f8d3b1a1a376c32f867f06620a3469d8d0d1aba38846f485f30d0a19141d8892d11fa1da41ed8a1b0dc235b46808a2c9abb1a144028d5c9bef17cc71f89629bd334341468d3b06621a1433f83b71bb738e43f78cdd1abb1b841ed88fc9a1b35746864dd79ada3d1a6aec67f0cf228d433f8d5d11f9370e1e783e31ed6258a6d1c7cd23ee399470180cf1b2535761468685066219fc32f85f31d8a3c643f783cf07c60f8466e8dcf12c6243633f86471cf2270c4868a30835732dc0d58b809a7719fc33c8a34928319e4484428d91ee297c3c2828c8f4b0edc6ae47858cfa19fc2dac46b0c0612748228dc8851b19fc519828d0fee250458d8a24851b28941468e2106622c442d589410e8a17cc3588643126e181485982e305d625b43c284630b691e1630b856d1a761e922dac61708321284500809b07b20b1a146c9411c420cc466d8b1104a2105c3bc85f30d6215b4322828d1b461de42ed84850912184c22980bf0b6a1e142564da388ca34045244d3b877a4a54500428d8bb20a32695c0d708863ae47b981231b1d1e8622987a089571b8c37085d30955126e2f6849b05c1342e04b910b1f7a058c88144e1896a105c2704c99993230d2549c6450c7e148a536c4171fee336a534c6450c7e44a428c4a0f92da281e79d8906928b1a3c90b454187b24a546b586e30c6a150482849418cf2297249ec5591bd1235e5888e110d8922e625a91aa9133110474b47bf8c8a3ed2198c67d066229423b8c6911ab90cc633f83310cfa28ba2cfc7f50f721fdc3e286870cbe191c31f859f22fe1aaa198c3310fde33743b88a930d0a19f44b48617140d184632f864524850cc63228d010c222a4c3428da3066219f432f88990f7e283c91c8944913318446d18a9316361a14198867d0c8a0a2c44c8eab0aae235c7018d2b14d2049406b48998cfa2912308cda315262c6c342867d0c8e226414590f12322059c46b88b71172184453648998cbe19f46d18a93077e2c6c34283310c8a1efc5228d0b02e6226444b8d7a8f7f2c6c75585570d863c444a08f1512791dc654986851b460cc433e865f0c7e47043df82810ee22c6c5458f1f07d60efc87d8ed5148a3c4446b4a8b87ca4254486c32f12191dc633e8da306622a4c3df87f50ee218fc69d8dc3151615742814a8ba3ca2a2a6e1c6471bae240a69dcd0314891dc63428eab0ab634ec0ad89e90ee134ee323911712052a7e0ad89e88f7f2a4c3428da3066219f432f864713fa1efc11e8a9f22221f8c3819287247224ca54fcfaf0b561a1432f83cf07e2240c9048a451efe34546818a3a952737dc1988a158dea3ad24f4d14d13af356458d490d8c8e18fc8c748d79d56156c4868e0311ad0cc619889d70c2e1a1433e89e90fde3374503cd911ad627241f183d9120642644fe49e98cfa368c33c865f163628843618e031be1275e47b8df6924710fc29149178d0e3f7c6c58e71100123de31f88c18dea1ba2377c6470c8a0efc91543899d022c6a198c67d12d218fc1c486ef066237da1f9c6031a710e26198867d07121efc33e83f314a91efe6e189fc87130fb452a43319b4619f432f86851bfe0cc41e783890502479473d83eb02b62914755855b1dae245c4008d8a87130f3c3428da30cfa19145278d8b10021c0c58d8389140e1efc75d8a0e8f7f3aac2ad8daf11ed0e2638183cf0d0a368c32f83891ce23f7a1c4cda324722c6c33e86431bb50cc66ff8389066223046d1867d0c8a3dac50a8a0f1b1620043818b1b1d76) (ReplayFast.packedGroup 6 0x1bbc25a833112f21e4c4f6420b8cf20e5c4a8820b1426458c4c2420b92a20e5c04586790aae274c105834722c614144bb4347868e1bbc105839712a2274c25a83310cf225e48b1898c868f0e5c4a889d30116155c33c834684170e5c4a889d30116155c33c820b068f458c4bf420b8dde12d43c98331051a16b432f820b068e0a041f590d304521f7a1a3c20b06620a342d686ef0d0a15b433c865f0d521f7c3f187e10452448c66e8e511b160d1c4ac420b8c260cc414685ad0dde1a142b686790cbe191431f85250e2e1464218820b0f821f0c3e2912310061fa45138daf12b2278e342926d1b151e4e198828d0b5a1bbc32f86450c7e1e4a4e9c28d0dde022c2ab84b5066219e432f86450c7e257c5068daf141225e44ff85ad0f2739dc72b87b50a4a1e4c942851892f3197c3228f4b1c1e16ac2928e5692a30e5c377808b051a1a1435983310cbe25e44e984b50aae3be476287f50f7225444ff861113f1254614683311d8a1fd43dc87f70f8a38842f986ef0d0a197c322863f0b5a184c6c68e770fa6491435483cf08620d1c292859f0a3224644a849d393f625e68b1839712ce0cc42f986ef0cbe3b143fb87f50ef21e2c4bc89e902b607bc1df88b892f319fc33e89790b6a25823eec7dd06e925e619886ef1d8a1fbc3d18647222e056c26784631b5924666d789d2921b384458d4397872e2434377808b0cfa19fc48c85572132271c6c888010e062c6c2da8a1e92330a3448686ef0d0a0cc433e867f12323b143fb87f51c421ee484c89c50c22272c73b85b513812466146890d0662185c1ef88e4921b022c14683310cf2191c32288f50aae290448689cf07ce04946b2852101ae0db41148e8714b124361468685066219e46c8880510061f143dc90e90c22296247ac67914950e5e33c8a03072e022c1468685066223d41ef89fb1376155c4fc8ec51d020eea47ac61711c90e5e30b828d06620f3c1cb88e58d0a237e77b8d6a8f7f33746c846ef81160a3434283310ada19fc32288e51a7617cc47a87bf0dde237c30b83d91ad64a6440248df91be157468189788ddf23d433f86ef13ed1efe3df88f58cfe28b448688f5051a022c34283310cfe197c322863f0aae2464092851d01ae2a4c2928a31086226f62d68e890fa5246633f8a2a921b19fc045890d0ab623f2486c67f145923d633f89c311ea34ec1988ef71b2123d6472867f12c523ce30b925c91cb0aec045867f11e623d419f8a2d0ab6155c47288fc91eb0a3433f88f5019a270a47ac8f3011619fc51689f70ab6458c47e48f3811619fc3df88fd0aba340c51548ef8c8a18fc70784431e96367c29985350b5229a412f8011014e128a475c3b10b3e38e2472c963138621cc43a815514551f9e14f80bd05311f762d98729849e44121ddc65f0c8e19143f341798f463ab2045c78501160a3419886790cfe19140bc83bb144e28d44e781711496361474e85250fba2902088c1350e520442470ce431ced1f9e6b2836d0d5a1c5e29287dc877705c414683310be605e404586850cfe197c1dd87171386286c439887513ee28b47738dfb1e320e2c51581551bed1c5e1dd828d066217cc0bc86850cbe191c1a28eab138e287c52389fb16363c643fa83cf07b21ee4888896687770a340bc868506620e1c38b83451d56271c50f8a4716360eec3f786171fad1c5e146817901161a1433f89c3143628b41f38d6d11de243436e861712c505e6146867f019a1c5c4fb81790fce1c5c04583310cfe191c50d8a2d1dce35b40ad8d91222e258a0bcc28d0fce0cc438b80cd011619fc32389f710ea0cfc90c817911c21fbc66e8d9112c5238671c83b121f635ea3f3cd3b0e2f0a3434283310cf2191431f87170fce289c5258d851d3a34742928a410c2614642218a588fcf1c5c14680cd0cf2280c3f3808a8e2f0a34066808b0d0a0cc432f87170be6197c78c83df0fce46b44ad47e78c8a403a38bc6851d5617cc0668f19079e0f7c4fd8f6b12cd07a670b84ac8117022c3f38d0d11c220046be867903d2338438b8a2691c3238404547e783d219e43f38a4a91c307a414686850cf2373c36e861714b224244b78f471516273a3f3c6ef01151c5e301867d0cfe190c32090a71f5611ac6e4828122da3582282c97f1e2a2632045c1e901160e5e33c8a0283d30cc40f483459dee373a0f4c1e906620a34342865f0be63c620f4c3971a1a0a343428eab01160cc4322863f03d21fd471c83b10a0a470438b83e11a02271a0f4c3971a1a0a343428eab011618fc1a288010e062c6c3f381e90a091f9e1e783e307be239490188ea83d30f3c0f487e707c2271c86d8ce702e626f23f3c7e711ea3dac47047e7a1b6339c0b988f283d31ee43cb87e707c223fc25981e88fcf140c4e24345872e343414686851d5618fc28285030fce3d1c480834511fd1f9e4e383451389141648283e113950e5e0458645072e2464282828d066217cc342865f0fce23ba282c50513fd24a621f849c92330a3434283310be6197c78c83971a1a0a343428eab079e291c477cdcf1232200a1cbc28d0d0a0cc42f9865f072e1f9e1e78f188a0b05cc9148e7a872f343414686851d56022c322839710061b7430b8d01077727ec5458966872f18fc3238e471a1a0a343428eab066217cc045865f0f0e1ee41dd9111072e409436e83b1100a))) (q (q (ReplayFast.packedGroup 6 0x27b612f824093cf1fac4f1c7870fea33e24efc1811ec5276e7028a6093ab177431142e984a6030417449d38aee15e42888444937b13a44bf498da13e0eb2385c029049e1c2a191c2fb076a0c8a4c2cadb15ca0a44557497f88ba424a4bcc5610a3125de130822092eb110c85d497386360c7461d49418aea250206bc91701ad254614381772231250625e867b1a2124660688bb6922f015472883e71b6a097484c8384921b117c84540d787ce1a8c1858e4702ce445c06b48f7896e3e3a47ac043007a11ac24f48ef9b5a365243ac4590939035e09283e7223220bc14391311cb6035a2a5c4670a9521ce439887500cd23ae0708f068573010c15c48e1876e09cc1ec88df8c2e18a23b3c68f0ecd232e30982730bfa3f12464c5fb24d507461b181d106cd1b960588e831df504ce2ab84b70ece04cc1cd88010ba61b9245ac2fb0cda3de243ec68f0aba1b9242ec68d0dc9216625a8eb08ebf11dc05584a48c7315b42f987ab1c7118c63af83988c5718dc31586310c7233623dfc7bf0fdd1ff658d8e1119b518a63fe86290c5e3e7a314cd6b0c521ff2418c691200920be1888285075d203e045833b066e098c77147e999ba1e8c25b8557250234c23efc68f20491f7625b85570d1e33c23e3c3dd18ad1f0e76485468f5f3f1c7cd47938d7a46523c2c08b006200bc19c475982ce39ea39cc08b1fba04047cc8d128e4f0d344e846ef8116015c018802f00aa448233fc8f103ce239a33ecdd1139519e63818fd08cbf1bd43e646119406079c4e745b18c06123a2c1c4b702ba152a237c3b70f8e02766e98e38811723dc33f808b013a28da1a3c41301b50cc61db893a851b181486341318d0e406206dc60308de123a04ec08b01b60274198865f0be604c43018ec50fee38848d385828263027404583311452037e4868b10813b184404e865f0cfe0cc4146808b026219e41a38315146e16cc2d885ab096a2c6c19787f50f161ebc06f8f4b116919e62d985ad0b620c5453888cb11922a0c06fc417096a17cc58d89e90fee1fd471087790f1647748528f6109c2136c06f80bf027e3982308c17101162932243c5ed091d027609885ab011619fc3088a37013a121a308c331051a16b40458a5a8a831a2474645299432079c4f9439781960b4490341318116036e33c8a60813b022c14681310d6212cc344852706620c5432f86430c8218fc7628ef90fee1fd4710878b0f2e1ee48bd8d15227204f406d85ab0fba1d641e985a50e4e10c4283809d033642721a3c08b142a28a2164c8e11b150b1e2d687d281171914680808a84170f641ef89ba82871fdc3fa87c50f7249141a18e7e8117022c14683310cbe050c164820b0ab6155c1a385f31d8a203c40688ff058e24142d686131b1a0f3c2cf43478116082c2ad81431281082e164814301160a3434283310cf2197c525887d10f624042f9855d14720b1c523820b0b5a184c4b3834712620e5c4fd909507ca23aa1cbc3db076e3a8a1a3c65f0662022c0a189010cf2292c164855d147221ec43e82c7148e184c2f9834713f60f6c6c642c981160a3419886790592156c1cb85290416292a1cbc08b0592156c33c8397149514a604582c90ab6259a1cbc28d0592022c2ad83bb0dde15740a186850f0a0e5c3098a3911de291a1ddc3e1138d0e5e6b588010e062c6c50f4347851a0cc43428ec3079e237a164c14305922402197c527031d0b260a1828d066219e4164861711ce0f7c47289088593050c473828d0dde022c2ab84b502861a1435983310cf2197c48488db11fe3b144778ef90fea1fbc48287b919ba16b44f142c78c8a34aa105c6851dee23ca0a1c2c702860a34198865f0c8a18fc1058717024a148c21883970c8a049406b8a4684170b1c146820b019a271a163c143068e082c14686850dde0cc476287f50f720b1c164865f0d6612d477c80cd0c2236bc197838f13d22702197c0cd122e272a164c3f107750b1e198856d0be61bbc25a8ec50fee1fbc3d18cdd1a460b1c14683311d8a1fd43dc878b019a1bbc342865f0c8a18444a9871709b61aa420984170b5a1dac4ba42c78c2e15020a1c28d068e082c06686ef01160cc432f82c7015e39240a185270aae36b42518431072e063c4ea8a6f07e208f424d418f882e2c6c7508ece82870b1c0578e49051a0d1c19885f304160334377867d0cfe197c31f8dad0946118c8a382c91232277c42e8859082e2c6c25a89e90fee1fd40ad8e210ef21e2c0f78b11214a063c26d8fff0b66050c1978c0c8593010c23b8473015e0fc424d8229046e08f422280590042047c0f08d4b02b60db47438a8d13d229aa163c529051a1bbc2598527068e0cc42f9820b019a1a14359856d062a197c3c9861704ea0f646b5880510061d1494a87970f72381c2318d1522720c0417f849d094216cc218809b0156029428382c9058e04dc39c87591a791e4e045855712cd14a6146834704161bbc198867d0cfe197c29483d912c914a651c85f3096a239476285d10c2e1fdc3fa882f106238843bc878b0b6a25cc20b8b11214a122426d85b10b6602fc2948df4868f022c33c88f50aae0d1c52043978d0a26f21a3c28d068e049454984310c8a1c5c19886790cbe035c1cb850587e202bc0f781de872f1a147268a590b5a401a1a3c8f50cf20a3410580cd068e1e144ed43478cf2) (ReplayFast.packedGroup 6 0xd2435980550066015c41f886b0fea1ee444083810e7e2294430884706de0ee426a86ac8e7f00c4019873f104913563a6836f05f2135419284d915d51cfe43587f50f72124c442866107ee1a142d586ab107e1cfc41d8881907e22141a4803100661bbc44085ff1f712206452886103ce21ba435c4930e3617ec44286610d8a0ec440f84930e3633e441d485f8b56209241fc3f700aa014c02b80590022210c3f78cdd1b9e20fc8f08882907f2214421883f0b561fd43dc8349114a22fc68a8d9f1159210e249871b0bf6221433086c5076242542f28782907f00c40198faf117e20962ff85908e3738b440c4493910e1c6c24988708e37221c33a887f0e3622123e4c6ef10c91c6e71688190e3e015c02a871b070600bc01887c907920cca3e4c41700ae01541c1883b006200cc1048c2f0e7f0dbc428471f86921cfa38dc3490e7e1c6c02b805500a60164008867500aa015c1c2802f006200cc6258bad1986324c20b831d108d0d2638f83490f911e0e67c86c5076e20e21a4c67707ee1e0c1a488770aae37ec44347c99a4a21ea3c9c5571e111e0e3c1860d11851e0e3c1867711991e0e1a4871f11620fdc3348d25118a22f2307c4651d210d2601680330692126444e4349869238d43068896869300b401984990cc615b41fb86850f26149429783490fc21fbc356836d1c5a19dc40d889f19f21f2441f434991260fdc3598cdd0f06349444a860f096e37043708dcf0e1204341e7889b05ee0d247ad88548ddf0c14377479b918e20944f388488f2700bc01984f0847b0a047b1830b1b3e08f435090d309ed183601880330cf617fc2ca4493805a00cc30684928e6315b470443f78e6222343cd880d0f260fda410c02f0066389a3cdc793005e00cc278819b005a0024003879b10420644692817a9043158437447498bf21d220d8c1b903622ef240fc5e521f51f26017803301161e1432d84f48f373c9c3c9c02f00661d7631f864d09e91cc644688850e621cfc43281e719a62142398c7310e7f016402a805700a621ca398c73f078a221c39f888d07da0a0490e83c307620fb47b5873102e6056c02b805507060fb400680590eba12d479c87ef0f4615242318f2721aa1a6c222849c8ebb1ac442f8845117a208449387f51ecd1cfe6d2888c8e631a7418590951ec60fb402a800900ae0efc0b3838506ca435c094472f8bf629aa390c8ad0aae22da307c8930aae22522eec56d0f921cfc72945518cde395a24dc1ef03b50046008849b0a0b0494282449b802210b4033849b001a11148db449b87e2335411e849b1b5900462168067002220321c4c3891a29153e351808b06061e4a008c54f08ea34bc307854f002241ac21680670e4215442ee460f885a019c71a8cd31142157439788928aa3157423a8d010cae15441b9815b10d60f6c307881f245e22cc33a88ad082e1c6c4218a0d19e9183e13b860f1a8622cc2f8860b0cd622b46c680df238622ba397cd030a9d1c9620b8cf48e43334c21680670a9e11d469288ab0aba34bc451471f805e00cc29784f08ceb19d4440471b87921792386c3db05f60ed48c245e581160c0c91345dd99a622322a7c42d00ce334c43d888d0ab62032216c043007a128a1bac4570f350d0e0ba8313222d07ae4b880fd87b6256a07cc75b09ca13ac32e406f8d3a1ba2028c5f51ff101162ee80450c462c1c55a845d0aea15dc2e08051085a2b7409d8045160e2ad44de8aa508fa01bc398878100922b8c06ac0c103d501be39085dd160e2ad44de8aa50bca12542168add027625fc2688033094201bc6b880d501f101162ee8b07156a26f455285e5092a2c1c55a89bd157a01140c38b07156a25fc268842d01fa2c345598ac51f4e1c7438d8ad281fb10b409d8045030e033c5838ab512fe134422e89bd0066195c32c803d00de2a246b880d501e205344e9806715762c24122826901fa1c342238449161d01160678b07156a117401985e5008a153c6fc8df281fb10b4023c0c3161901165838ab512fe134456e842d027615ec2ba8f85137a2adc07e871f0e5e1c943ae80cf15ca011c0618ab115da01bc544804506ea2b7c0cd834301620b4c5804ae5960e2ad44bf84d115ba10b409d857b0aea3e144de8ab701fa1c7c8374add960e2ad44de8abc9507032c5414ad3833e129a172c1eb0e8e0b920ebc2e106b2075a55dc03b00722b7255ac42d03c61592558c0c315612abe2f2849c885b2c1c5578acf156a2a344ea856115a62b940c5803d0192062455d85dd006617942ba857b0af2019417a8495085a040c05680209577179432b85750bba15e455d8eef092a10b2569c5610bca195c2ba864309e6411424e4ab5955e2b3c2b08b0718ae2b3a557caaf15a62c1c606845d137a2a9401985e50bba12542f286570cb215ec2bc8ab5007a01bc010817f01e2274c24e4c0d960e303462bc45f15cb179432b85750bba15e43218ae4981b177430f4ae5a12610a4279818909292b6e2fb83b71c812abe04d8a8c954b195c2ba85790c8610b4214845d09e52a4e0a49072951b17942504a8b88b2274a544c25b05a2360a541c2d320b929c65228209126129be43f87eb103129ae1398f788a5314a45444a698bca1774247498d8e4e297a46bc66f11ad179e2f386591319284e3f58a0da4a20eca504ca611b66281246bc5f311ad)) (q (ReplayFast.packedGroup 6 0x2b4040403389c618b426e402f87ca0a0416c402d8172027a008c511208e007422240098cd639bc2674007805a0024008882b10ca001c3c282f7060600bc1e88850800f001c446805700aa0e0c018c69d118100be004881f076200b44328011105609d41a2802f013a0e4a017c009006200cc0178fb910fd014e24b87e2805f17fc43f402d89a6002641d800700122232005c4b70a91002602b8055070a00440298009001600c40198059068a1ac4336882b110a0fa42d5802d10fe18342ff871b0b2a21cc12088830c7e191c017885106ce0d8c2c28fce805f1a1c017803305f20dbc387822b18b2135c5cb402d910a0fa42d5805700b215f42e0841510ca0f2430e8619005a20644f18a6e805b00b40188e3687930fa42d586eb0792214471c8e812525105634c859087d30fa426a886487d311fc43f859f0022002c02b83e91106169c816823e87d30044415800b00ae165c12083e90829167e008882b0016015c34c869d0482220c20ac85106de105226ac0111056167c34e885107a213522cfc47f10fe16462f98011105641347f444d5802220ac79e83b508fe027443f447f806200cc41243e98d3a0fa47124345868a221a20ac22b184d0f2620a83c887830c2c1b5439b8ce23caa1a2c0070c0e2232194cc29052a2d12191c31f063a2d22006c08b1a25001e006888706520c8c02a802f005a00c402b800707620a3c149881f164a20ec1c2831b1679001e37b83230cea21fc2fb86010d720ca4171871f04e20a2c30b8011005a001c0058031130a0d1441d881f07820a2443283d90dbe118c2f743458cea21fc1918031041230fc1a283c510c90d1638f83770d0a2212194c323068a0ec41948675103e0e6c145801100aa00bc01880571c5221fc1c2820918520c6c5c84415805e00c418c831b17290f26017803118660c7c5d0439b868a0ec440f883a868b00341a2888686ef0bec7d04345868a1c7c19182710c2e1acc3008675051600440168031006638a441d887f0bee08242ee8b3b1856118c23f8e30868b0ca41e4881e8647003419188870c020d1441b8818868b1c7c13a83d90646207c017802d1076221417d86852426200467d839b02b6065a191c00d0646221a194c00d110d0c8e1e58818809b0ed4011404b8d0a3a8a011c3d90fad003637785f909aa004401880330f76003441a80230afa18342ff85910e7e1e94454882d103a16542d588a7077233e434286171d460f3c1ef859f10ad008e38f87bb10321eec00684d5106a008c37785f900961e9445283b919f21fbc66e804d0d0a230a026cd9110c2185c81288f31022245c1a287208097012c1dc883a809709c430b86ef09aa1acc71c86390fee1194710804b08fe33d44208d251089012e71c87f70e821bbc13885f9053e082441d40238dde17e4011804d102e012c437404d902a38fa025c56d0c2e17e435982710f0638ec3fb88391c421d042ed83b9041233d423f829e80471bbc2fc80110046202c4138813106620a440d83b919f20824139838105f61fdc3fa8e210e821d343dc8cf50fd60a643f383230652105412b813d00960dda006c01110561eec377847d001a134c2fc8617009a208c4378271076e18a2026c4d50f761bbc23e800d09a6013440c86690ada022c2fc8e3b107e0ec42f2884f10421a441ef87e510d920fe3348e3b04e2185c04586b30c721194410886c809b0044416881d114a2b6c434400d809a0024003800d0c1a44f2406c6850d591eee01780310f76022c40683bd1a2520363dd880d10ca00cc76d86ef0bf2004443f8e41105520361d8881e8f771bbc2fc880d0e3e1eec7f4883a906f3e7413d88648f771eec43248358cd219b43d2481b80221a1441a480d8dde004440683d9105520363028011101a388c414480d8c2e0f7c1f1886504f6214440680d7239a21dc307887a8faf09d446f462987b218a23e4c3b70c511e96420860d108d1c6e2ff873e89ab1c6c42884d50cd60044442882b10ca1a1471d83d91032484c4008cfb1e7a20ec1e385e489ab0c2c26a85e50f0a0ef41d8836d0cd60044442882b10321a1430b85fb1ece3a8c3fa83e30f72203489c891710ed1356442883b0f4a2c6c67c881909aa09ec7ce83b11e711e963428011105600c401987f50fde1ee466e88f3101a245c43b87a510be34523ddc6051c451e96016803310fe21dc24c894510e221ec20b83f7008a437440c479b87b23cf238dc0110e3620aa39fc03100661f5a38fc01110551c6e6c888010e062c6c377ce3510e1135630186051035134e04587ba89270be439843f7882e0d221c0c6910f490d2667c8e1119e90d1625f900e80231c7c1a4871b07ee124c442868500aa014c016803300ae01641c0801110860d1475587f71c42134c2d58faf1176126444d8417065e011467a88af0a9e2122269c3f70926221402b805500a601641c080110d0a210c3f78cdd0dc20f3c3fa87b90fee38841a48661068a15b438d828b0d821acc8cf86ab0d520db42698e0705ee44443c2879a87030d24249871b110a0e0426a884f24721fdc3778e3510a91bbe710832f01be39dc42d85ab1e96218a26ac38106921c6c249802d00661bbc41b82090ffa126442a438187ee221406687c9092622141fb8685069215b4359871b107633e41dc836f05f248021a4c71b07ee124c44286610d0a) (ReplayFast.packedGroup 6 0x17b424e409d888e0272127c89b049e095c62641f18c8607c24aac01b02f512fe26184bf2465121e2f18486929f128425184730889249e0ce81a703522fea172cbcb03462ec2060c0c105c9245e049806691d301fc010489b9862094464a407d80fa05ea01ec03d113512968358098802713d4430801300cd02ee1308267066502de17084a4816b02dc05a80bf01722c8205acb35016a2da205bc0bb018602dc59148e1807a031c03348df84c2099c19c43d182120f4477247b18cc2280222bc1f303ea019a16dc20b1319034e04680d2850738e433487b080f70a0c03d82da881b010c22b806687a3098c19d41f9808207e2153c40d09e907e6408802103f20cea12ac291126504ae073812a80fb01f416d42538bd2128207cc0f901160f42126c2a722b5092e125824d04aa092462e424d849631441268c668497092c12b825318a91c2e0a0870a91bb053400348cd932e26d41ec894e918f3bec010481d86162072443c88711d20f7c46e488787c60f844aa422b86de08ac44343d18a1a0f420d8ce45036206740d18b60918733345ac8481198922fe20d8020917b358c78848bb84ee15d430585ee916f156c45b84b50fe63ce440087ef0dc61e8c7aa48b78ab612d476383e107b60f8c90489451e721a343f787a31ae6056c4b689cd1ec627fc6cf89f8916b3ca46ac8f668f9309cc3e448319a46337417e83d5106122ce2fd88e08f3f115412b86a70f3d22c60fd821e915f191c32d84ee915b23fc4858557120122ae00a811f0161162e2c590a920c122a635892368363067c0d848a784be0802452cc4119020c745d348a38aae3382450c10d1c8a06740d28b64913f2d342408c8e913b2fbc5c5831d17cd226e0658066912f162c7fa48959896324c18e8bac9127010412f8066911b0dd424e474f8cde19cc4db439b87361d3c67a43c9863e0f22015c02b005200945a048878d220d2a442c5fd1065220e3098e909103125c902487f83de15923b8c66d076a1dc243dc307044121de32e84ef08260112432c8651ddd05d61898175075121ce5d2831d187921c61b7868b0d5921be20b8e1919b521b65ed8481165d21ae59c8c1b0902307a434cdad07e217b4170823721a521961df87e290c7023c0cb4861a51a13ca42fc279212d217635186a11a41045613b811490b70eb47e38659062620822a4c3b50a9121662e885cd24a9082e105895307aa256a42bc04103f21332394c2570e512156181833490a3076c69b81d8909f0f647b8484984c20cd2423ca9b131e367c4f748458c262172421d0451cc5210623290211c2520fe26f86ad107703cc1b6833684b309648d94839a0c6026211ac2350b76484241bc27d011e0594725425b84d2096c2d348278d4247044ba823b0dfe1eec23b8eb88dff1a848e08826807300e437f822c906b1934777421d877a43c413d83051e46182c10e90cc90671ad46e6482d8c2634c2415c7f50d8920a673e841906260b822c3c5f31c723844014802b0cd2161a15cc9f5076a266209cc139027e2e12003c0070571209e0038d2a904b001c68546d1800e1b4215bc007056d208e0038d7e9043001c78d441d800e107240fc0071af11676003859c903b001c72e481b800e465a40cc0072281205e00390f6899b001c2664815800e377a409c0072145204600390aa9017001c6f947f1800e3f6a3f2c0071d811f8e0038ebe8fb3001c83a47d7800e3c5a3e8c0071f0d1efe0038f5c8f77001c72d47b3800e2bd2373c0070dcd1e960038e588bcf001c3e842e1800e363a16ec0071b310af60038d3e8043001c0104067800e019a121c481165907c632b927f0089050e2f986631d8a050c6c64155800e1954189831104f63c6a08dc007057a05546d680af0bda0b7417084a305da0bbc21d824303e2046c0ef44e38cae193432986451f990d5e00383bd0bce3b0c18286bf0116042427186d5001a13cc32e826306ae421a3c2c6b510b11e0e1da88b482671a3c099473980361ce2375c6690dd503f61f180fc8e7f1994785454b88d6414a270c66f09c10da62fa8368898f17d453642478cd63b5a02ac47700a9004622c8010847b0f9411e422d848e08b225cc4b90a95104626384108e5b0c3c8f1472181163cba38fc08b1dbd1c6e0458fec866b022c19a433b81160cea19bc08b066d1a06045868083930724819470f8c064042377c08b1aa511b6301846c8dd71ac477c46758cd63f7a31cc66b19bd18b62ff8d488c530f6c77e460d8d3e405a2f2c08b1a0d17760458d348b5319b43ec459f8bfe43022cbc6f50ae10e0e003846104d237f201ac0350e5a0e0a2c8c90911e20edc46845498e0633ec17d8fd50b960e4a271c00721e20ef4045810902de344c1088d9889bb1efc70940eb86d60d8c075911289af120459844d597be2e0c0d28c2489a72cdc60e84811831125e022841314d111fe08e851c882b11e448343e98f9a3994134860308d647dc24780cf082601146b78d3905e90f461ad865c8673022c19c43c98b0213644d64383835a07921a2c4e902a241fa160c3611e6a0d9215ec0070d3e110c2d487b30ebe08e46c78e5b0242148a0a4c6850d1a2a8a093c6610cd629e204fc6610cda1fc204ec44b08a63302040c2c1057e318202ccb7116de0af45bf40578302052407381c7024e2a4c8198077212a340c0bd40558506))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec7c281890bba2b641e48abc894b033c252486790ce20f41da8888984f24b464f89f694f3099419a404180823f9c53c47cf92e225944b387cf12d5307e12f836694174004606498f931e282a60ec2dd09e5306e2fd895c983317fc88d464b91c6241c1b788e686cb192c1b24b7d8d7e2df430d85ee84830d8481e8240886b111c21a827d9d5e12b2007c017001e005413e8820981b189c7dd862489173bb422f84f083e31a8c1b3417783e2122a0bac17502ee00825fdcbfb13192f8e5f18998980b29744d3836f139d2ebe5d78c97063a313a5a9cc4118de0a445a94b8d8bc61892552d0b50c4926462d189ec92bf257c0a08aa492bf303c09e8b8c92b326444ac895e97f71a1434889cc8a3f12f428f42c18d460b02491c0210f76248a3e8c51b00861f425f3c63f0c8a1472212c953084a25b2285c50f0a15087e132821e97cb28041b789ba97c728941b789c08917122c2784ba997522982438c66710e12f6e359861704e23602594c31d16512f5e53484a097ab266c519836f13852f2e5e58960857b0dac1b28a6505792f2e51483df13812eee2b7861510652ee600f84449763267c4e3836f1491278634789e09757056c42044938d2e124a576c6a124be169c2208aec975325bc1ef89ce974b180c24a42df8bf224aa152d109046e0a9468f82de93c31a444f04ba3938e28b40f38a48958715bc56146df84ea0f6436f433986060ce2446d147111910f62dc843c8d53198435449e18d0a2782542c68f0d26296a4eec3d5138d263e54280cd13b918463088a5c92b32564066898e9743198426e4b9d9ac63da25cbc68524252e5624c8d211cc51fe638287f91eb12e4e3368748972313047704b8b9006200478987848c9744bc1b5413385f604ca321c64b0c852e1671c8def0d8922a633688a8887b10f492f4b838cc240747b44b7d850249ca5b8c2eb0ead2ce64278cfd167121ce4398c7a96df0a141888200967f2cfc2408c3696d717a424e4b278bc2187a12ac25518d10a9e5ab8d21054d21de5f181b51771195e6078b8d063a3012321c6430cb2195c43b4323964e0c8c59f4b4f948227e41da899c8dcb45443724a3191a224241dc88e28e3f1c7c4c28a3084ab326461a8255169d2da62df85bd00cd2d9e22a845119952bce6558af318e52d861818336857f31b45be82bf18bd2d562f18622841b08341004b4991c624241da88f08493185c81240c184920302450c60b11412d16324865506c92d061ba8cff1a412cee32684ee96730f646944b3781163faa4d6c66b0cd219b44d64a8d830613c24c4c20f0669261e2fd8a8c8a5314a4555495d8cc23d324abc98912ae25740668986966b1a1481586aa8cc7198c3554b319fde188a35bc56d0d6e0bec8a58cf4965f4a7c4b1411784fe045a1c8c3911c0d2cb635e8dbc964b267c1dc893096472ea4641831d18852c862f0862483d7022c0f5441591ce10544784b0f931a27ec4e380cd14912c1e0ab8dca924f2f748e28c0091d325544c280e711d11ece30191df0f650aae2fd82aa8b4b118431144498b761692155c2730c6106861558927176a06845e8424b849e40fc125409d813a1122580c4610c4d2bd62dd8f4a846708cc1b049b18d46483a332c6670cca26c2576c23b00410e8618983a11041067e5c0819f18012bae0e18b6a95cb0bb4177806695c70bc4179806695bf0f6c5014acba2c21272561c6b30d1a3a146e74ac1887e398a546c5f312650696154918680db2d9c5468bdd034a2e0201ac06d00691bfe5618ad1158206ec56541558cb2055201ac0c3006903ae32d80ea8c1b1bfc30642838be60a0a56ec0d120151ce61df87388b1709942c5441188e6104245cc5f511711b9e1d186e68f67196c3d9470d8cda1c3240bc6bd102d20562f68814958f2f445fc81b5196d2b0e56381a3035e2b0a563cb0503422b1a0d6c1ad035e2dfa56dc1ab16ce06bc0d48bd0951b06a40d68b5e835706ac6114813834606b45b241eb89462a342508043102503f60f580fd07ae281243dcc63063a30b201dc03b10f52b4e75b90790a452aee22e908a951b128c546850a92eb17b44ba4ab799922d542408cc2956b15840c84ab39d6606524f1c141026a2f2a0fed03f03fa0d8a10cc21913c52ac686c840086332e8c5ce831917252a9609d8b9c936b26d455281a303522ed24dacbe5177606d461148a184261652436ce8303210b0e4368bd48567119400441f786ea41a424f40978326064404b83cc822b04547f382b2807307dc01c41b1989226d45d540818362228202cc08100b20b0c6374aa5980206745ee4aa397fe06745ec4a9b932a266c4c981e71349231e038809890f700dc5eb433386660cda0bad03b02ea231a199c87b06650b0e1618c528c23184451a4a3190220cda33ec67d14612a26070927494f3204c19a4a6f94ba28cc51280df14a129b622e913a80c301940304a6b80be016c29d406180c214ea450c8a1176904ae0a6812a889311246654a6984d200f2155cbbb182e06cc5f2408181020162151c2a3055617ba506c66d1349279e4f3893693df0f6c70d49e7924211e449249e38cf63efa4e9c3b9125526f64c989b787722482227c5e1237d11262278449197d26d618e8c8c85530644154819292ab005c4aa499785c212724c2c01922c925fe2518459129d25d610082e09137) (q (ReplayFast.packedGroup 6 0x11944ca815d0a7a151c7738c01162e3cfc4d089a90c1619ec34d80ec8c1f269c7bd80911c062d2415c85590c1d1ae635c8880927b12d42328e9e8ff31fe449e49c988ea145c1508624889b14e456640f986be03e4886443f97d206d45e243eb876236842c8434394a226841b789c880ab23b402a41758ce612d434882f9089902de05783eb068640ec0ba843f016d2b3e5e7819d182929ee33d8021083e3062159c5f905651da60738edc8b4718fc59d435b964e127207cc35b01f11396272865c891f20bc16d434188b626442d18bb8806b04ec01a4223803e088a163c11d0d4614c428e42578842126206cc31302d639f2048cacf134a25644d38091013e266c0f785650a4a03640b4899e81b312d406c89991c061dac48f841323d23c4206cc945133a12d434286b10bf22c6c4208b7d0fea16ac3c587b91e96137c35689a301b2095c6c68f3706823e5a048c48f097a26742cb89a91f6e267c2ab80911346373c40287c50ed226644d28dab13420b1c41ec4311cc502463b4899912b2269c6d7894d012217cc53d89a08ed33edc4cf848f097a26742cb89a90aae25644d3860f9bf62692048c48f097a26742cb89a91f6e267c4ac89a703de20f430b8d310c1e201440089991c421c0c6d589a10cd238e41d8809105ba1da470281671f8d123e2478acf8b2e26a2247c9a51f6e267c4ac89a703de198424785650a5e26744628d3113322ac630b88bf9b5e025a247c959134e198434281ef107a201440188011c421ee43818e131332180c95191df134238e42f983b10ed238140b38fc70326205408188bf091d25660f786f70ad1255e59f8c38922f0ebc0c0900291eb17e44d686c48da71184033826b0da51d0e9378d00853317ec7368743053120ae2fc866b05f60ed43c2882a91bf3a3c3e948599cfa33a4677444d889a216239cc5b70b4e40fc8444043a4be010c576450395620eaa19bcf5f0a06200a074c12f01d20cda237c4bd0cb9106e1838ace856b2b8c302827b078643b415a8265122d025e5d1876b0836104c47a846b174a19dc30180971b560a2c4ad896912de1afc48888ed050a008439c83491299096e320865309e5025e8fd85971c061dac20d91fb1cc611ac3018d4120a619dc21683871b5607bc2b2852f0a7213a45ab8067046a16ec4ab895905b60f4c12d864f11be025c48e815b08dd2e8e701891c8ecf05743b348438bc6210c6e44ad995b2258a5bec661203d22b64fd83b7126119965be88ac8ca3199432842df8bf60b7a198c331140921d62308b2710e92df65968b7d14992e2e2ad8b7d8aba28e259bc64706c52cb62ad855914852c761da899e9633022c7c8467d8cfa295a19bc8eb202a0cda20cc60508312c562ff8b690c3d24a6170892900412ab6348861715592c4e2ad8dd6961b059c8e34239899208e42ba43d587aa0f6c6a288f893bb27744fd4b09943e24c44cf83f7148905560aa837095ff2e8c4fd4ad992b6254c0f3896c959f084419a4ac587b2259a55fc3e312cd2af61ed855b0a8a057423286330f851e561ed8f5e8d171a2c3ca45d982ba19ac17d83b50d8a00243f785d924692abe1f18960955b0f7c739437f9e8209c41bf4aa7821e273a53ec66b0cd229f2422c8071089003e0ae8d32800300040074a9d800247ba547c00116f9142e000850a8fab00043ea41178002045a151c00105452a2e0008b2c950f00048714a6380022cda1d0c001074123a600088e893ab000483840f9800203e203dc00100f520e600088389053000441443f380020fca2a7c0010a9d0a8600082a081db00040764821800220824e8c0011add26c60008d3880ff000403f49978002426a4bec001215d245600090e49227000486e44e78002139a488c001214d23b60009062869f00041a7451580021452001c00100051c6e000871a91730004688488980023e32373c0010dcd1ffe00087fe8833000420c45ef800217ba32ec0010cb921de1ee89d090df048c3e8485b8cc219ac5434859971634b22afc55f09591f262f1861e8d6f1adc3e441318c2616b4098482594ba273c23c8a028417082c4124175a07605d2412cd8b242625aa3f6c60504f6125a3e4ca9d0ab22a9a332c6e11e763d7c33247759226155c48a46518ca21b823b9c66d0cd2268236fc1f921f11ade2ad8a8e87c30f844e741a390ee068c0d48bb287ab23e41ea88ec8ccb1a3c4be46518d0a1a3c48846438d0a1aaa2e7c3e112a512a61ed89f68897112c25445798c2e1b7a2bbc6710d6d15d6216899684570be411544fd824a26c20aac60502a903ae32680ea89b3198433244af8cde22e2115c3df0455125e35f885a889b173c42c43c9878e2092023c5fb0f910116337886e807300a401c40018eea125c02380450ca2190c589844d00022c644ea83c9155a15d40be8ac500d22c34254c481017e12a483b43c9808e06341e48afe80030114589844d008e2c3426c8aad090202fc25787810efe1dcc389800089b315dc0228b13089a011c2bc818902fe2af456284d901b21fb427c9081161213f458a4775808e158458e4575962619443218045157a13642ba8481161900060009077157a01a40be8ac4808f15945678b0d008e2c545578a8b157e04d40d481e5008a112c02381e88e5f1dd425645758aea15dc531465984d6053a2bdc3b70e5d0f2602286590aea) (ReplayFast.packedGroup 6 0x44344758a630eb5071e42e9064833b12f40ce4161818607920afc1c70ed103de16890b081ab0ba43a380d4808f0f6c02340f58c0a14e429b8a6f0c45021e37b86b880a315f42da8050810b3d8c84a815b07620022028ca37004b009402883c304f628a4232898d061639f40ad914d0f5218148a7405180a22812035c46708d21be2028c02500a203dc33880850afe03d43f7806b07963f4c539406b81ea1fbc3c4877700a202142c080f7040e15fc01482fb004a0a2c338857d08ca0f1451b84b51ec2138409f84db090a02fc18f845502be1c043898ad7010e01ac85f415f8796233a07aca3701ee01440128085145211943d18581040a15fc01482fb051619c42be856d0d6a12d4670914d0e12057c0b0839b01ea140427f84050c1a136c3c6878b0ef21fd47b083c5017e2b5c46791ce81eb0e6c07b8051004a021451487a3229a05840af82fb0ce215b435a84b50e1211942c082050afe00a4145857d01ea183426d84530f1a1e2c3bc87f51ec20f1405f8ad7119e1c543b786fb080a166c21b40f581ee014417d8a290f463384338856d0d6a12d4384839b23e61a94028845501ee0bec1c38671098e03d409f81450f221d445048324898f14b48cd879887370f2c012408595ee03dc17d86710ada1ad41cd80850e110e6e01280f70f6a0e6c66d8a36878b0ed447a439b87360f2c539439b876a1b2a042ca290f46014423285f5146e105c66d84c719ae47cc02287bd08aa13fc3bd8485017e157a012ca29078a28dc25a805101ee19c420b893b04120fdc39284c719ae01143de8025010a14943c7813f0e32276c50c88cf05f615dc1cd84ff0f3d0f165148a3701ee24ec1fb8a61078a0cf22a8c5590b050da60208e0e852b0f0c8764051946e28a407b8b110f7a1e3c1b484b50ce204fc3c387f50aa2119402884510a4a02fc01282950de233e438c88cf1be91c6637b85628de32c441b487b50f46453425a86710aa211940288451017e1bc214ac0f716220da43da87a3229a12d42a884650ce2014422880bf052a1bc656b87190d831db42564295882e03dc10382450afa0a2c113888d188d03de2be89ab136611943a784b5052a0da4588855100a202fc3da87bd08a21e8c3c7914d09c204fc07b872f0e450a564d582950fee16ac37842958b5626cc2fa841708ca38843bc8cdb090a094422989b3082e17d43bc8f6108ca121405f8e2119b615f43a7884b109a12b46fa86c10efe26e4389813f0f121e2c3d187f5099e1b1414a8ad6827f12d420b84e1027e136a378c6c11d8a26e2360c6f723a512c645c86a3096246ec3df44e386c23a541b1417588d626c2097c55b02e9007637a801c825b3b644fb401d803a280c374863f0de1007636087431402280c00e8597025a1984097401d825a1f6c00e8afe825b36e44fc401d8dea280c23e8c011f621f6c00e812d0cc22944097c29b11e104b67d887db11f226fc0878bde803b443477a812f025a138c27984f1003a018c7754c01a3e212f4297869b033a147466988ea97df14dc0334be98c02482c37b861f04d23a2c2b1804120a92f162d58b82977312dc2ab8ac2841b08c410647f18032005404787f097670d4c42a45479e52151c2328a1a95ef12d451b47d795ee1f5a5d1d16f03290b3e16782b087970f2c19e4b95882200825b4c0fd1c2a242a5abc379042e2152531c6a314c52d4e0b3827b092d2cfe0b48966967709dc17583f11a312c564e189f708f228ca576c3f103de44740b188688833181420c82eb1d7a0b82464c6670d0a2322020c4430081197620f8020885b10b432e46d3885a1b4a05bc42d016d29ee2168a7a90d310b44344929885a24a2572c42d16290ad621682b482ab10b40aa47ed885a1fb2571c42d1839248e2168922959b10b45b4471f885a1c7a1d0c42d074123a621688e8951710b457247b3885a1eca537c42d15c525d62169124927b10b44ba4457885a115a432c42d10c9125e2168496905310b4414411b885a046a1abc42d06ad0e0e2168382879310b41e446d1885a1b4215bc42d056d208e216882290f310b443c4821885a208220ec42d0839207e216881e8b3b10b42ce481d885a2072316c42d0c59206e216881a902f10b440b44cd885a133240ac42d1029202e216880a8fe310b43f847e5885a1f923f1c42d0fc51f662168dc68faf10b43ec47bf885a1f5a3ddc42d0f751b9e21686e68bcf10b42f342e1885a0b8216ec42d05b90086216802080cf10b4033469f8d1e4852306c5f512790b961388bba833b3ecc77484f10a3219ec1ba4115a2aa0b940d4819d17dd010634f85251b123d2c41391c104be16ac23087371cc614d403388c12436128c24e910f014e031c06585e10c1a3f9c08a920b0c8a196c84384010f7e01041d88a6e8f7f100453783b10f7e3dea537cbfb14de2e0c49c8ba916a50a8e75a82a28cc71bd437642a39c9211ac35d87cd0dda39946dc82691efa0a8c5ca440b88163b6a2f2c66306da1792408c6050c3d197604588110cb9294669289fa87eb0fd41f790d51b2e26862358e630c063e0a1fac1ef07de365c1fa91ed02ce076c0ee8a89230d21f64ce89c506de28fa433c61710f9183e4338f7b151609e426642b9932a269c7bd80911c062d2415c815d0c1e27a44cd460f934e3dec70182b901222d24307899d1342156c2c289a89343))) (q (q (ReplayFast.packedGroup 6 0x2a9c52044238d7e298c18283ad1a9e2ecc100816f0f7510561438020881709ac53c4391826207c21bcc26710910bf61308f7c82630de41bd8066808b14144b14031806219dc48482fd010e01144808131120619ec2ff890711ee23fc7748e990aca041c21181f5159a115c0a1c62304c22242098c0310cee242417e8045120219a476287dd0fee1fd447f87c50f7212f439b8907120a050c09886a311cd0bf6485808703cf1bd42b14087806214940f386770a5e14e448488ff120e1a2417e890b0dea021c47d85f91d6a2df448285ab20b216b448142fd806219dc48489070cc214bc47f853903ce011448086d9118a23ec8fb846b012a019c8fd89a107e608d420a41e78a6e00c2077ca6f0ead021e73287cd14d23922022cd250063011448488fd0cd600c44818907010e16ac2d6890503ce03bc7a588fe83cf00c44818907010e16b41c84087808a2424018890311fa021c06f88fa81b7115c2b5403181b6102c47882fd120223f402289090cd6241c0f388e70a9e23fc01880ee8817036c17e881b1201036e47e8045121219ac20582fd120203bc06d440b85fa240447e840b19a6239c48381e711e205cc6d8440b91b61bd447e8db90dd21bb447f869d079e12cc20542fd810e23ec022890911fa0bf458d440b91c6239c17c88fd008a242433586b11d6a2414325875287130fe437642fd88fe236c17e83890d76021c26d88e3043a102c8a4871b04de0fe424a44db91fa1fd425a86f511fa0114484866b0d623ad437489050d3a3db4473447f88fe0e2217ec38911a20bf4138847f11b50bf61c4808711f6011448488fd05fa0f3c23f88db1636125604388fb008a24242fc87f717764354482447f808a242404388fb11fa241c4eb808711f6119447e84cf02b6334c6d8867e85fb0e2404388fb08ca011448488fd05fa11fc58d87ef0f46133c0ad8db088ff021c47d88fd008a242458d88db0712021c47d8045121217e43fb8bbb0723285448242fd91a2011448488fd0cd623c42bd82fd0062239a1c4c08711f6119402289090bf21ac447e890b0712236c30b839111e22da413a847f11a216447b3862b0f5511fe043804512120e44478838911b623ec2fc8b691fd2238c13a84651e0a242c04388fb008a24242fc85b7244224121c8c38911fa12d402289090cd6021c47d8391175621621c8c3890722236c0228a310116242c47e8045121219ac04388fb01de27a426e88ff02b6239c40e8e7a8723236c485808711f6011448485f911fa19ac3c982b30d9a23fc0ad87f710b223441388bbb0e750e260228391071216447178b4887230e44485808711f6119402289090bf223f404288e70d2211fc24a84cf02b63f1c7908a310c1620a224ac8fd010e23ec02289d7121111fe25a866b0d620acc3668afd02b61fd470382f71d950e46485808711f6119447e84b5008a24242fc866b0d620ec43c986cd11fe1fd43dc8389077e021447188e70d223db44828f4b0b56241c32586aa871323f402289091216021c47d85f90d9a1fd43fb866b0f2623fc1598465096a1ac44788347120a367c20a43478ade184c34683910bb501160b8804481b7340c47f4045810e23ec47e89030796234406d890b0d9e1bcc480848d096a238c10480450a4a158a06dc08711f623f44818417079623445f488ff09661a3c37b848d11c61c942bb87b511e21e8c91688a31201021e043890b0d761bd4440408791fa021c06d8901068e18241c483eb82ea47ea1c4c9090cd61f7447f8f15120a11ac30486d912121274724841508620e242d587d31aea1f0427f870307d63ce21c4c6a30c460a8406586410ca6163c2c68261081a14d423f4347810e242406d890111fa19ac3ee88ff12063b143fb8f150f8a11ac48288df0b5a241a0b8c6f71d15036e06d8003208a4032077c9070a4e1344485890911ee24041a3800311f6384c1c487f50b561e2c0b8400388ea1af430490311d76372424a807101de000c40f908d04fe415a1a3c90712060cbc76288fb0fea1e2c1a3873e82e323dc48084b309b6104c0b892488447088c83046a59c3e3df41698605132d07060e181c116bd19c65b281bf1769183665b81bf16fd0c7e4b98c31063e31e2156c605092d0a5614a867104f6183415684968ce305fc30644eb89d6329a337c167032913ae5d6831b1925139689984eb09c9183613d9240887f10fc63d4529931e14a22fac6b70eea246a2e1c34f0801166e00a801b0d4621ba2c1c3ff07fa46341b38583129d10f621e823508ad164e2c9859b0ab6157449f459b929615644a1459391b223542ab88d28b070b5c57340898fce022414f41798d1e12dc0bc87ef0d92170c2e48e908aff110c020851a8afb0f347bd8caa8abf01bc1fc400f8bf21194007402589a20092296c3c316a5140635e89c8874319541d0430986121eca22ac67b08a910160328404827f19bc09f44ff8db22da2270c3c70fe1015603f8054898f007c44c42c78dea15a213cc1ef1619083613c820c855f12f41634255855e0952152c30d054905de12d81768953370c2544241a0764254120445588462b3492443838706158a21bcc87196a1a9c65e44058cf6108c824859281d712f407543c5837232721cdc63f166d0c962ff82a119fd0ba634283d9173a484a145c5650a161272103c461112508160ff899083cb) (ReplayFast.packedGroup 6 0x22c8fc860504ee0bac1e386d309c20ac418484c1042e004a353c3bf02121b54353915302ee1e922f3ca650c4a179c583856a85570edc15546df84d2117c22b460d91422e52305c3cf1ed50e2e1c6838b0ce9146e49a89a307721d0a211c60d17a1107e83c86a30a36117456944058dc61edc6b68a1a859f0efc655421d97be33440da8c028433182c10e80d91cce0864202841f08ae00840b791748427182c13d83112076084c42f82cf06e1084613d86bf14c6108c10887ba8da70bcc5a34309821207cc29c81991dde023c26041fb8c0a0adc084808b14de3af48ce84e109822b8c95081fb01261b4c31141fb8332065c0f78984822719ac25a811282ef0424184833b07a2180c6d591f71b923e6c04a842103f6019c29c81768983042426084c30dbe0b723d7c305077e0d5c3d748098ed224ac4988ee712651ad615c899e83ab07548c041c3849a17720ddc1c316ca06ec5bf41c3838606e45fc4671924e1ad4338419f9026067a3f8cf630e9d05e62ab81788ecf0e541ed87668abf198c37a855e8a9345ec41d91388957152440083b50956374c67946bb8a2e1aec53580b08e730fb4331469b8cf61ce234ccc091786069c63743ef91821bd42b481f50cc60fbc1f686f50d321a6c2b187150fa639a463847db971a364c3e447d38dea25fc2b147cb8a722a2a1eec8ff12ca0f744e243eb8c060faa11cc2390af5090e5ec824317a50ea618583a88f8b26f43a847bf9a0a183a3dec1a103b600c234ac3fd07e610020d1c1a3159e2fda294c01700361b7a162c6150d2a0b12043c0870a5117d604385f488ff021c23f47b3810e2822307c0870c1d0ae604382b88f57021c60243e1810e0f823d4c08715bd1e7e0438e0a8f33021c5d44611810e18423c8c087169d1e3e0438b488f1b021c7bd44d9810e13623c4c087108d1e1e04388088eff021c585477b810e393a3bbc0871c011dd60438df08edf021c5294769810e24e23a9c087144d1d4604389ce8e9f021c4b74747810e285a3a1c08714b11cfe04389f28e77021c5544733810e2aaa397c08714051c960438a988e47021c53043cd810e0f3238dc087134d1c6604389488df7021c54a46f7810e29fa34bc08714691a4e0438a808d03021c53a4673810e1a022e3c3130041095655c83fd04a9171675985168967218c16e43d59f1644345b04393810e292a186c08714b90836186820c863f2a6c17d83b5096619cc18f86890b8a0e4c1ea45c58b96175c45443d58d6218c41cc85c51a4d0e4e1c9815b235d0e4e18f868915360bec1da86b1096619cc1c985c51c0e1fd4363439387aa0c7c3448a9b05f60ed42598fd511521fbc2eb8d230726181c4a2898c87ab2a6c33984b3063e1a2437a82fb076a171c17d83b51faa22a43f785d71a46243c1c9431f95360bec1da84b30ce60c7c37a8eb507aa1a5c2e388a90ade19f22e3c90f0b8d0f5625984f913d615bc34988a90bf21ccc4ec431f95360f5418f89f1128a27921eaca9b05f60ed425986730dee27c4347920d02d20f5237bca9b063f1dc44c640418082159218cc31f0631135e30d807e88872ffc26b8bfc84730da46c4844304711b9e2928b7c8d67022c08482dd09e90cc6043833114c115f6043857c8cef021c412462b810e29021c4c6f500de2dc41c440a987e2148411b87bb02ca02a468d42e58bfa0b922e7c62b0b9d10564178415075d181e4ee8a4c8c03022c76186e721e11106186859d0512110466a44b1861612c2280c56f0c2620ca238c6b319ba3bc4384446f958a27ea236c6a308dd0f2e6928bb0867b16ac2d686fa82e3419c60f85c0810f181c043847d0cee05c437b8601067a3fcc461818d0ad1021e33b8471079605c437b80870ad607bc0188601067a47fc1d8818d0dfa11b44fa40878dee15a437b83cb08e207bc043855b19a111c623883cb02e219dc2804547812200c2280c05114a912360ae855b072a37742a343cb8a020f2c0b886f70e320f3c246899f148a24c430091ff13f6371450947198e320f2c280895902e21bdc526803113f60f6c2468931148a267c5098c450b56367431347198dee345a280c9590dee180428047158ad22c841c18b268e272ca45a1429796963222104c20919ea468c14b41e187e202bc0f0811f10d11c062ab8505125d1bee7d78a468de709cc17d83b307320f3c8de46e59eae44340c8444b8eae3aca034c06908951ade35f86b708020c2c1d685e30bda1ffc25046b787561b9435b4113822627a2099c3db02ba04ca378c27104ea2492376c82714ad1ba616e8823020e040c33d802105ba107c277903917dd1b3e5e38c0b0352320a365c6f514511b260b29174866b0c1c87c8211066a097458c46bba35e15940e48516835706b40d546b9877e05f435346b78bda128235ac1b503722d7a353c305101d06fe5ba8c93037e2f22276cbed09da324a34ed057059a0bac33f468d960e159233fc9111d6518ae1f188768b9f173c4b84609860e262218ecb7716b60c745b6458d875e061c1d3457b904e16322bbc9711b1615dc4b5857b0b1a16464b2858f8aba155c59f80308b1b362422180412446128c28d8fc90ac915ee6c5896b0aee15ec018855d104e25922bdc5770af625942ab8b3e8af7362c413896a8aef3d7c4b6454f8c3217ba26dc5fd0f95125610d845500cd0d3e1a7908688ff)) (q (ReplayFast.packedGroup 6 0x1b642bb827b223e3cec01840ef964203bc8ad40f981f2278c60840339fa21fd43c58032827b13940cc40f9828204dc0a2813d15a22ef407c8b8e837b108c0e08b81037a2f721b7c87b17310b9e39a82e686d30f345d143438a6a081a057c0af0946143c0f5431f846a019a18bc021087215d2106c59b0a3224a421d820d08ad0c4631d82f70c6a20fa0a1c4550bfe2b340a18066857311c43f042a3880e147a087cae305ba040c32e84ee803b0d5c353400f8d7215a2001c003079600742cb801d0dea000c0078be30cc60fbc10a83f8813f1bd4151401d8572192c4c680030f5602dc188809f17620074087887d13c237b45f186031b56380c3b58343130e2e1420990e1204a1fdc14189210ba61d04124c5ab0b21043e00e8311131a000c15c864b0a5e361c08791f708d60fac0c6869513de3272087c003033a062c653401d931a0c4404f8bb10572000c3d5810f003a12f41b483eb04910c4615c864b131a000c2ad83ca84932f8c6b68248857326343d580b7013e2ec415c8be3118a0c4443e42499b9e0922188c20900050ae64c6809f1762000c3d580b7041221f408789e10aae36ac1a185f315624092104c1ef1b0d027e69280038006165c325809f17620c5c188810f0411027e0018d03057221f439c809e862f1614001431197aa1eac54d84cf17c9027e5ea87ab15360c7c5f2404187621efa001c003131a2f543d5849517622fec904803101220c440f78041062e273412483cf0c26239404f4317892a2f5404881ef24ee2ec425a8bfb062e0bec5f28167105e1b7a18bc7ab0dd6027e04f834286230be41b787710cea28041ef827912d90ae60b483d50007340c4c68d2502d2000c105c6bb235e01dc28b40038c96000c681887d0aba349423a86bd201a245482285b50b8a2adc5f140039a4a11d435e80031176153426585ff0c8a1f5489340b78cc2283204fd21b049217fc10583b1003a1afc2c2898d013e2f8c15c8281136202dc02a849708e6192c0ad83110ab6355473c8705079e211215cc98d0f56109418b815505710c5e4d28ba11325027e12487ab13a205d43e282b91b5610941ef891f013e357a105c585131a082c1fa8be28417486c124898d17f61eac18b8f590fde33746c5820b079e046c55c43f58bfe1eac6d5809f17aa12d445b864b03de37242b284130a4a47a43634317a43609242ff87ab0bf21afc7ac87f70fde33746e785011b16156c13783cf0c9617bc0b381ef08ee11cc4179277004109264d189cb06de295a104c20910fa14f43d583f50122263424a8bfb0cda1e4c2ab8be313a236ac13c898704920482104c87d096e14f43d5864b0ab21fe45f1865f07de263424a8bfb13a21eac33686b11b560d0c5c289870ada161c3fb87f50fde438481287091c421d043cb88531242174c30b83170e5233d46f582090fd61f9c3b2465f8f5621f432587f917c614f44d286890eea12545ea865f0a4e2f123bac64b10fa264c3d589a50cc21fe45f1855907de263487085f313a236ac3ba410f803a0fbc3d5887d0f1e264c40f864b021e15644d2866110361a2425b898d1e8e200c3cb85090862398c5f1481f8f1e024240dc7ab118a0a6c4c685970c951e3e00e87ab0cda0ae44e88be3118a0a6c4c691ed0c950ae63d583b9126e0dbc3e2400f87de00742c2800f10f900763d582b9076a2f92007c6630b2e0f3c3d5864b07f21564007801c8713206c5b88389080205543c780fd1975206e40d83e906fa15f41f78c970c961eac4c6855b17c6375c3e243e987d2380c2be481b86fa359c5d88c9690271a74225442983ee39a4214463da2ee4994085459187a618f47d5412182420f3c1fa874f12da15dc33088010e0616448798f11123916461fa8121079e15dc40087030e9e024467c852d123904860b3882f03de16440ed81210dbf10840ee459187ea25c4895874f09fa16444b6896712ca3aac6fd8963117e25820f6d0f30eb215a40f687da892311ac73184910b8f415c25043118622171a1c4c3ef07111106185844087230c0c1c846b58dea29522afc6f51485072e0e586de8983183c35a43bd878e1302184c3c7061108461de821087ab0fbc2af40e987aa03a2296c6050a591b8e37a872287430c441d044a78372129a1f6c3ed1ad1115603184548c6f0f8c43344db88ca185c37188011afa150c31b863309b5202e584839283d7094c0f540d5828203523e5c30b122d0a961f882a48bb33c7478f903b02de207c42145cb87b612aa267c15d0bb20ed417d85cb0b920e646ee84ce8f6f46042b2452383de02a61f880a88a3b15ac945880a89fb1a143478a3e804b29dc5488025152d0e368be8801071a091a003c151000d03e607c88ea86f73e0418640a9860613f409286a30a4202a412e837b03be148c28e80a3000d05160a0814518411e7e5e78c9d034e3052374c5111de91b7e06488ab20451ace82b81948b17261c3614495931a1eac5d88bd5128a21f2210c0ab12510bbe50e8a2b133a24bc1fb8a3a856f227c64540d18ac20adc068887510150ade2b082b704d6189a15bc5611602115a10dc7b90d5a297a10bc79f0e5d08563b58e650f9a1b7c3b58e650ad610843e540a1856e04246d585ff042a086c069821705de188c2c580a10d65085e41186e90ca623b403f819081a707cc0fa84948143028406940138212) (ReplayFast.packedGroup 6 0xf3c048851b0f8a0be416240078f1a01bc060811d027a059c0c980070cde3acc3d684870aca13a481b8842800f02940b3800701fe039403383ad0aca116444d4007814a059c7e382e10aca001c24e413d818201bc3c68f93043e05bc0b590b11d0601740d4813d044a0f3c2008241008633fc30c82270fad08960d480c1043e3a0c533805d0f1a05ac0b7822500610906060905723ee00c40378041047f1dec12a851b0ade1854114823f061a1c8c1c987690d0a156c23285fd06fd08fe11480b7164a0b7c70987f71b1a0b9449d42299332274c3a9413d8352030410f8e8314ce017402f90b10f1a05ac0b79057006201bc08e8f930ad6089420083a3181a1a8409e422584aa1e3481d83a7200600843278003047e1f1426387c70a3506a6060821f1d06299c3c6806f023a42c41d2805d11620a142f1805b00be05ac0b7815b20ae010431191f7033245dc53d85c104721b9433282411012000c0d4421f8182415c3c6806f032a04760e481ef1b7601e428140c18f1a42541be8003019204742aa80c11c3a1592060c78d1f2642541be8003019204741408555057608a41d382d7150619fc06041a986520a4c1478b3c81f3089410f85ff0c450306020803100060df403780c101f2301c59982931276156c592871881f306a45e08b2b052626342ad89308183304407c8b4d18b6319414980c084531e3484a837d0006032408e855500620e8c132411d8aaa00c484a819311d60452064c78d0aaa42541be800300de032476583131dba13b401840c983e603243c6909500060df42aa816f02d605fc0be805704fe15848fb81e705460194176908b0452050c7d98b4108920472151c1f30192115c20687d9062e2b2c352903a84ff1e3484a8555071109966078c81034e2f2212ac94d0e9e0ee448e422f828a128a114c52f0451007e00f852884533ecc6d44211854600c20f2c4e703c9082e0f7809b00de158c297866519a107e605b86c4838b28144b88fe9135105b613288a682d3134c55b81a90485045e2d2853a813705a46818d670a2e46bc04d805b1d0613343ea861b0c32018c00f900d045211147d78ef31f95026e6b391af0a2e01dc806822902b611d469286bd06e613346808d2f02da132c105865b0c9a41047ab8817022e09fc05389150aca17fc30c861b20f205f446381e30302026c16c885703f208dc3078254813700c404d83cf07fa0b5c8848faf06ce080c1b68211038a1b2c35a8a5b045e297a0e2c4fd0aba071439586e08423084451f42a3a1622b6a14ac61923721ffa13dc417090908ae05b86c680df165c1f7806e83cf32440f3421d8f1a31e2037c2c70b0a01bc0be910d00621bd410e41e789e20a5c50d406f83ce161437a86631d6a01bc1fc82d30fa5079e16381f30456079a127c5bb0b72019a115c6f50b0a1c5431388c11d6a41ec31f82a7093908a64bd88c0842728ac50e8a3b11ae18aa108ca1d147a08bc51d41c1879a1e920dbc1910552456a0cec66114f905160a18374823b348424e8e6320d103d630285530ffd036644e8b23036e0c7203dc24f1bea06c2005c00b21e20f0c13d807b2196181435c83350c0215a203dc00b04f60f0c06c86bf0c0a01ec20d882080f70f0c005827b00f643c40b791b521e6353c04580d90d7e03d487a85c30422103c54340f58786002c06c841880f70d5c005c27b07861b4c302800b23da03d403d83d481eb1afc39c87fe80f70bac1f6400b8a5a01ec00582ad028a244c4e883c3038203d401880b7023a000c1be84010b9e320208ec15b00621a1413d9003079e06745c586510e0e3c642fc8a1e821f1a8c25e80630a62041c08e84f105463bb207ac3c301ea0a3203dc00b055a1a1448989d1078609ec03d830b223e39f40ad827b20060f3c0188393052a1d4a03dc00b055a051448980030e3601ec296803080f71d4417c83930d0a18141e186bf07c2156c7af88030eaa1ee4345834b10e24a4c23f82290a4a16ac7818743045616b43a7876f05d619ec109807b021d086613c812081eb0bac30281c104322a3422685a5056a03d210cc3c305d643b435f89150c0a2744204822304322cc2156c2ad06190676297856502fa0672156c913001627441e180b7144a292470987ef0a5a1fb43d1803102b6156c6aa4145922627440a2830d055a0c2c73e815b06e3289451989e914910ab60058913028a0c3405b8a33149212d4156803117f64822156c2791bc60dc41e782f717f613120a2c9d1028a1d4c0a2800b0d0a0f0c156909504f200c41f083cb0ab6487c34b43cb92260e4a156c155028a002c3428913078609ec185911f200639f401883cf02b60e4c14ac4650ab61f0a0a2c00b0d0a136448983c304f60a5470987ef19ba0ab40aa911f2006051401883cf171623cc2ad8d8b04722602156c4d91c261fd43dc909500061aac2d58552852b002c342891313a2286c14a827905590a564e8800b0d0a09ec14a911f055b00c49048a1e852b274400583cb0d0a0dc417b8675143d002e0058722838309ec1e182ac801709ec05b81c11226297c5268e1308ca1fbc3d18727061639f40ad914d223e002c13d83c30da6181435f90950ffe0f0c5218a370a5e1d8c157856514de0a521e5c3c3079e378c8738886869b0d3439f42198cf60f0c7e0821883832744514414586163d441e783c3212a)))) (q (q (q (ReplayFast.packedGroup 6 0x13a424c82a70111018616281510dea0184044846b0d2a0ad43b54061855a0b1c535803108fa2aec15382df0c0a0bac08b814d00c226d4018406182a20ab40188a6b058e11f455d82a705be0bac3028117029a154c2d585a5011e1bd416282d707fa026c030814f0a4a056c4c2859d0b061a0c164847d0bf22df41b842df9d66231c3db808085af1afc00588391d6642d2156c1510dea0b1c1628a6b09220ffc0448abb0d7e002c1539057216a20e2153c03102d205343724151858a01840c7815108c211645808b271efa127a0c7c06f00162dc41ff41518a7601bc162815108d61a54156876a82a314ec0a68151058e0b1404d80610062063c26a86a50895063e0c882a703320e7c0c742c981521a5a163c061058d0b1603082c5058f158443a8456858b00c41628adb14d61ef474186630136053c1638abb056a11ac73183f3131a2ae42da8d2117162c1419242c780622b6c3de80770ed602240b481870132002c332879f03061c7c27584c0858b29ac0308031029a416c46e910d0a761184251835b0dfe2b2c34e8ab4854f126414741df8f6e077a0c7c06108ba0d14217842708ae282c00c8985036d02a6030818f08ba115c15a82a70ad211ac3018e0300de29ac03086e31cc642342da8d2119fe2a3c47782a11efa1ddc0548b04854f063c15a809b054e022215ac45d0a76422c156ce031cc616d46908cff23c24572153c06f054e0d34399418f81361dac04481a5031e0a9e186861107261d4431581550ae62ab410dc219006106960378722831f0224186862b01360e4c0abc4650aae228c74887a70c26496c3a1414f82ae0a8c29d845d20fa01846ad808b2492421c04d90410dea03441b685250ed6127492f808908c6053c516818f0dc61a4c4418680831f0a9c5168e1314561fd454287dd0435053e3b5808909462b2c045924901361bd41b682ad033a2c6c3fa878b031e27a4089815b029e06920c7cb1b0fea1ee4526880d147e063c55042ad81361bd4371839309fa1dac044925f0116492415680a90aae2bb484c87250df628fc10b82c8855b331c6648ccf1986308c68e84030186166421a42a78efe067437b42a58bbe187a0ebc0cf1d662edc0eb803102520202151c15701a241f453590410a76189c593845d0a3a022446188111d66127a0ebcb7107e23acc0eb4293915a0e4a147c8c3011108465458210848f2c941c942418ede29545228a3b0ee61e4a090ceb325122a9204fc3210c5e0caa035c12112b501060208b2480733d8c84a81811849002604f8e030062057423e86fd1116223c49d8a3704e648e43358009116a18e41238dd50fee18c42e8846708d22cb41eb87c10e8218d417f83011cc63c5403580390862168452d4045933627dc5158771009a01144e1422f83de0f3c93b9193091e0082114c7230eee09e43cc4225904e1d0a10fc15b0fe105ce11e874e82ab155c072c09b072503364058a2c8153026c2fa4089811201bc514400f801e39ea044c0e501121d4c0aa8173019a02a440087030fe6087c0d48a1a815305cc0aa80a9006202246e78f47144608f44e041a9a18a00720b9c0a904810556054803102aa156c0664155819a258430b80e50ea60b7c4958155015200c455780890d7e289486f8405211e26643d788650762022c78e86d50bfe2b543f1834e82ab02a40188aaf01ca022435f875302b605ac0b9816f02aa287c2ad892b05be2584512861721be3cec3428661211e10144cc880310020ec40458305003a4a0c36a81090f7235f450e836d03321e94356902f166a3acc02f852508c616ac7d9849f0086397a0aac08902e602a4018822502fa02240b780a91b7605542b081f303ea05cc0188aaf0ea6287c4b08617080a08bc2784155811205cc0548031155e1d4c50f89610ad2156c30b820b080903960058088815306a44008703011202a41f3816704f21b640f78155043e0efc55980e4843f1d4c05b82288353022405483e7079e09e40908b971b222762054c08902ce09e436c80a9051e2f2c06b89af043d02a60d480a9011209e4909812081530224348868f015227020d4c7530112059c78e88010e0606a40448cef1e3a08a63a982291cda24aa147c7530112059c6778f1d045209e409086170db22f2c4cc82df01ae19b43ef8a1c835319b44cc40a981ae2872044ca25011202a44b084ff172e20046be8cfb01522584044803113ea026c50f855b19c5022604481a9143a1b5c092841f033602a44fa875312c2289430b83d9116616a4472892b0a8e3b6c51041a9851e286c04d81a8851f026c347819b015227d43a98a1f12c2155c427880119f61e6c2a388b3125609fe184813c83531d4c4a28a1e815306a404d80a9043f28742ab8a1e8153087c13f40a383de0fc409281df0146464c05486a324f232ac2be82a50c424a1c1a187d084ff06a4120c09b006208962ad8a1e835327d43a98225006203340ae83db0b963cfc3b08f29143626640d4892a844b2bb4044421f8a0a022604489c0819b026c50f408993ea0334512406b8b9201ac3888088835338bc009413d878e022c0f7809b021207ec36483bd10c103fe3c6800701cb059c0f781d91f8e12840c980e105c1001e037878d0182047409e8d9b02ce04840018fc70326001c171915d01960bd43378eb3102a1eb42d8856504de0d142748af50c7a) (ReplayFast.packedGroup 6 0x3da43fa87ef0f161ee4691887f0a4a304c1e1830321320cac16484b50a92137c18880fb1aa23aa20cec0890bf21fd43c587f7066a0cac1568275027d044e15581ff030e07bc00282f7079202240ce811307fd06760c381ff05560bdc1e4808908ca07bc0028389060618b40ce87dd1c261fdc3fa82ff13ee28bc59d8b2e85ff1e2c3bc84650bf212d44f4815b095e27f451d83470472293a17bc925126e0f544968685128a3aac49787010472247449a923d05d20f641c642ab83fe061c0f7808b0d7e002c18287590bda24b44a2828b125d07fe0c380050bf607fc84c821902ce3bfc1e783df242620043818fd11466198478841ff830e0aac33081ff05ee0edc45983bd1cda1fbc1c788f713890bde47b89f883ff061c15586610bf607bc002838903fe27dc36184b50fea1e2c3dc823913fe3cdc8d0831083ff0aac34286610bf60edc459827315fa39b43fb87f50fde1e2c3dc8cdd05ee0c0c29186a3024a258c204857f096a0f3c4b58e070a420d94280831103fe02248ec871685ef07bc56c80af0ac90aae5008a3311662514335896d147e0e0429189cc830f07bc00281091a1206640ad8167010609fc0a8818705560edc13980490c5e0e646ec87fb1eed0aae941892f11ee24da0c3c00503de34240ad816702120664041827f02a20aac0c3892485574a0c0f78d0902ce09fc4fc88f706f509260bb8088830f17ec00281ef1a12056c0b381090332020c13f81512506061c3f787b10d89061e3f489f882a30cd418e83310cc20cac024ce6d0fee1d042fd827305560a7c17b8203097500161d883c7077e111c124841d063a0cac002804901f70f0c2af85230559012613983350cc239b43f78d230bf600c40a8808906524a0c0044005878e107418e83b1077e111c19a86611cda1fbc3d1832b04e6348c18a84f9089600c40a8815d0aa23cb41fd80891e5212e41b8837308c611a418082ff0592001437c8ba502121db438e8187009203ec5c4444b883a09241e18aed055910761248447077e0f1c1d8841d124a0f5448e86fd086910761248447077e0ec420e86610d0a39b43fa87ef0f723374225895b08aa0c0c57680310ab63d7c6e783cf222227fa22ac95b0d0a23dc4fc9283047227dc33e92091b1600c41e7811a8897107422383b10cc209241de86fd006207bc22589531b5e159404480af0f262712225c3b1088e1bf401881ef04e610743308e6d0fde33743fb86850bf609241c4838f2506148c0928963081215fc75583cf12d61b6c8c9856f0a02176c0c3808908c645c21c7ccdd0d0a2bb420489650fd2163c25b838f08e110761248447077e0ec44b68a010dfa00c47bb87ef10622bb44e64249877e0f1c1248335140222cc49b4249888e112c12486890d0e0ca420bc23906fd09261d884470cc20f1c225831d1cda1fbc69183bf06563d3c01881ef0fea1ee43c587f704e217ec0458249059204fc30191df0b6a3d4c2af841d0b5609ee3738564827f0b241b9837107861de40448bbb08ca0dfc350859f0d6a04fc06f841704f616cc3d0848884930ec42238661078e112c18e8e6d0fde348c1df832b1e9e00c40f783c306061fd43dc87f70e821de413885fb011604249418329096e09240448841177611940ad837f0322343c04182d7053e12242c085e4849304241e183030cc239b43fa87b90fee1d0413885fb0c0636ac16b82490bc9112e1df83c70762112c174892488971984342861705760efc1d885fb1cda22cc9258ea30fde155c1e782db09fe1e8c4fc81ef23264a0c0ad818713ee45348fb8088888f29241d883c71262198473687ef19ba0efc1edc42307ae27ec459896715da00c41ed8f5f1b160fe411c8a46886728444a388b3130509f6219844704f9112623286fd119600c4291821688732924123c4b70aae091a21acaed006110be0d28dcf0dc23cec7af873b0d1e1e22202c87f00610c7e2ad8089080a35b430b840883db09e4018400f801e0c142b483bf05021ae40f683a28613152c18f89a0842b08546d1407d95e201f20fdc8370086058c08f849a82272c6c3fa878b022505460ae8151108104f67018088803f026c18483c70212007c302808b027a07ec29b886104b62b8c25f84b309c2135c10543cb935a162a1bbc3cb13f20ca43c8837712c90906237842280df01bc120422f80de08ba114c06f045108fe037823e823b01bc08e41c580de0712213c06f0a05085e0378216804b01bc012442580de1a52211c06f14990cc60378330883f01bc5b4441b80de181a20cc06f1571103e03786b6810f01bc043440980de15da200c06f0b250146037805087ff01bc58a43fd80de1eca1fdc06f16590fe6037866487eb01bc42d43f380de19da1f8c06f0f9d0fbe0378ecc87db01bc42843df80de2fea1ebc06f161d0f5603789e685b701bc16d43cb80de233207ec06f01f90f0e037898c877b01bc23c43a780de3c821d1c06f1d950e26037877a86ff01bc52d437380de223a1b8c06f11150d5e0378400869b01bc1fd434b80de0ff21a2c06f07fd0cd60378a5e865701bc502432980de290a192c06f15210c8603789a8863b01bc49d42df80de2a5a16bc06f14a90b260378a36858f002c07f42c580da060433842ad80de25c20d5c18103563782123cf591ab2379a0a8c63b1e59053e1c98247163a002c4fd41178306)) (q (ReplayFast.packedGroup 6 0x18ac06b83ea80270034315839300121a5c25a81a5061a001438d86670026035c018855b15860892009c00d0c560e4c0048697061a06940098031047214143a1821722f900361c980090d2e12d40d2830d0d0a001438d86670aae149c00f8751001a1f8468a85ab00922b0c3a186a11f5e0cdc00e821680930c340048697000a1c6c1c981a5096a155c293801f0ea20bec00e872e801b06942ab8cdd08e2003417d872e803f1a1433382f9057221c200ec1a50aae1a5c1868685001a200c3cb854102ae10c47318088801b06942ab86dd105a185c0b98742801306941868685000a1c6c3338393071200340058769003a12dc2ab801f0e8601243b7856d0bee00243a8823d046a1d3c30b8bdb1a62118c2328805011238848fb809505ea1c3a004c5f70ada155c25b82f9092600244018bdb1e8e086a024c1a5061a1a1438d86670cf616dc34d90ad0c9a1a84101875100060be4238874b0fc20c9c27d8870803f06942ab830d0cce20b45dc880510020be47108d7d0ea235dc3b78dab01121194172821f205d0076186871b034a18ac29782390e8615940f781f303ea00c40a1855b0ede373c7218d76801b069418686850e360fcc39782fb001a18ac29786d7097a00c42ad86fd02ba0ec43c68b390c0a1d3c1758f31011e1a8c1068564801b1cbc17d83f3034a0c343428667096e04cc5dc80310e861a84004800d1c0e1cc42eb85cd0ede34c42ff91e10b6e20143a782170e8a355a006c1a50aae1cbc1f9830d0d0a1e9c401902f109e056c0f0874e801312dc2e885d51d0a34c2002c005034a0024941801d003e18ac0aa800d03520fcc3978aed00621bf40ae83b11e7e021a006c1a50e9e00341e7821707c64744018400d801a0ec4941862b011602a435f83050daa0f44024869f034902a600683b1034a4a0c315874f0c2e34c44008d7d02aa007c0548d0902b6021e8178465049100360d292830c561d3c30b8d31100235f4402874102aa007c3b4800d042e021a006c271003e04241df86d5001a02ac08e891901a6351c15f40ab877e042400682031a1206640ad8083205e172414f4087834a4a0c31586171a62200467d8805003e1da413883f30e5e0e547d18031010e221404440a9803e0424045856103de13cc6d38345101e12ec07580d31a8d021e941887f0a6e14e4184404982b61f8c432834f1e3900760028392801300141c98005001200c400e827903de2bb42b28087015e02a200ec0090062012400291d1042e00740f7927709f2022c5818cb3182e077c2b280c308420c1c145850b08d629b46588cad080609f2024c009006200740f782390aca075429985350092059c0e9834d0d4607aa024c1d90092029405583bf00ce0d3435183910262096411883390202248a024c193032a04044708421041e182412e8267060e09ac5aa8200803b002401880050d2e07bc0548564801300140d2808b0336156c0048013060a0efc02488011afa3ca400e815b074e3c747b180e9033619c408e86b28093069479d8f470e9e182c217401d9e5212c40ad83a28027069425a85450ab6066c3d487470d0a487c04485af196e47ec58b897c80131a5c002c005009200c400980090ab6007406f80fb218a044c25a87f31d8e20045074113895228cc60d892c81f7156c07d88b7096a3b1c1bd40fb8ab612a461340a18ab6028206fc005009200c400980090ab6002c09e80a1957a04b2002c005003f002c00f400580124a0c27e801d0606001425d8109009200c4009855b0e42022c05080891ada1b841e780df0ac2034c41a825b1a8e27541b540df8062064c0cc8f571d662b6a050c00502ed002605083350cc200741818013009200c4002832b02ba00240849283003e0f440a883fb0662020c3a481990112095c22b4009809200c400980a10656057416489e9011204f418e83310bf60022050c335003a004c0248031000a022c00590c5063a17ec156827101420b247e887f70fea1e2c1f5813e81430cd4330928307f60ca46f68248803b0f0c00980490062156c00e800b003e04f476c83fe803b012401880130ab600141ef8eab003a10641ff86e11ada092200ec0310ab60f7c7558305003a0e8c4e1816b16260224301817506ae1762009ca49000a198405080df212a004c49888ad1cda1fbc66e83da80270014050860523f20bac717827701120ac40098203145a1ff452240df81be002c1eb40df88461a14330804900620eec7bf80a1000a022c49883d70bf61afc18283a31ed6257435c816b17161bbc2b2806d0a4a142c16986a90b562b2a050c6610142108c1eb89c712ce002c6c888bd12610286211804900622afc3428303014218b44b38a451dee484a050c049006224c42118abf0d0a19844b388bd2425012607d8049024e28b408990990606108c52480a112620f243168089148a384c06f87ef067a33744b38241172d028607d8423022642644fd88b315da259a024c113213203ec0f78005021234240cc827f02b6020c4568931014201244fd40a18226426413f8303000a12ec07d84230cd2198455080a10865044e07d8113003a0f5a089c0fb084628b41eb89c7001608646c88931100217ec33c40fb83fe061c08983f5066a022c1e182c90606426419883c90c5a022435a8e13065e067415d80fa83ff061c08983f5066a07bc0cd8005062a) (ReplayFast.packedGroup 6 0x107c1a28dbb17e60f145bc40218052186404d8009004a16ac010804f04be015403e807f00f21594292852f015101e62b0807880fb01f412d817d0ac901f629c820716d6094c29780a706810156010804f04be000418a8029079a1e3404d8009004a13442d58081010a0154320865304b62bec57c8ae109de041c0628451095a117c836878108ae2ba43ce8ac9028214aa02ac08504be186402a856500f307cc0fa84570fb20c5c08184f080ab015447689ed087a0652010c001062a00a41e6878d0c32026c00480250b561954187882105c201f40408085004201e425040219b4e041c457845f061e196c32786470512008453d8441172237940fb851920ce170409482d504650216297808480fb0c3c32a88210c9e191c04d80ed00fe2bb4144404f8052000418a808b009e07bc576816302ca15941708289210a153c32481d0809f00a430c809b0012009400085ab062a02940278619014a026c056807d0c923ecc03f818306d101f630c80a50136261427b834500fa130c07180e7091607341b340ad82a605f45498fb306cd029604d852f0d46361c6d4817d04b623a2045c001062a00a404d8009004a16ac040808b0a5e1a8c157859b20da0b844948363094202b41a2408b879a1e3404286190aca07d421e81531342022c12d8839032d022e081910d05c20d9c24e885d0b4502160188561034644340c9408183de1b5c2b2804f8a4a02a2014c09b0012009400085ab062a0c2c01481ef07ce059c06b895103ba126c4178565147e029408f811922be14941038a7b06c6261c3418b7c80530c2c35f802500020c54018804f0052006c142816d040224441138223011225042de844d08ae41b409483670b461d7415381170cfe0202014c04f06161afc30c8025062a00a40b7816b10420b841d2808b010a041c83684e281170c2c1e0915f06c5021616e863f011500a6027861900520c2c35f809b0012009418a8085122220841d683af0112040c39683b1079e17e40fc87ef19ba0fe43288328810b0c2c35f85ed050e1f94042915f015e0e741af80b70b8e065a05bc10303ca2e5488640af86161afc1cd8363011611b4886408b89ea217424e4085861602141ce836106d619648428fb2810b02140fa840e810b17b42e38194809f1864014804f0bda081424e404f86161afc30c80250a9e11dc027882105ba05ac08180f106ba0eba027c23b0d7e186401480af04be0c54000903f0c3200944a0867b0b7a165422b809b062a1594274908507f22252014c6bf050200bc7b1823702d62082012c0010136013c04580250b7a16fc67f84570052035c1f58089010a00bc72a8565014e0d0a042c009062a02dc70987ef19ba1fdc04f8031010a25b450388f30ab60522042c3150d0a23cc12a8963116e259a014c0250b7e16f422b83150136002405b86190abe13f400f80891b920ad42b2401f870e17e470987f7145628e451e892f2412119404282e5003d009604d8009004a035c2da8028804b19cc18a8ff50136002418586bf004a11ac23b8029047222e426487bb127a4424057cdbf052a128a014c31505dd009601886730c32026c00486bf1362153c421881d011200945c58028811718945c68b21223e158c2ff830b0ad210f424e867301160182027c001062a013c2be408b88b61a8c2ff85df0a2a05c2027c00101360c5430c808b0062034c11c80af1b92477c44b804e81a700242af8b8b0b9627e2027d1f7012a1a8c2da91fb159a442429a804f1251022e30c80010b5607bc0458dc90b6a152c2b28acd0a6a0ad2045caed062a026c00480b70112022c2fc8e1304721fdc3f78cdd013e0114069893107b610ca069c09b15da08e40048315016e384c3fb809f0fde348c3d1812503de1e348a682f702b61bcc0ed8a0113fe0f3c30988c8813f0c74211837f05ca0ab2000c09b0b56002c3ab8e030002022c11c80af121a027a057c009006202ac21182c9099e0caa055c0890142291c4fd81490c261c3204fc4110472026c0058009062a02dc70180891c261fbc3d185f90a0a20dc04f83fd029e0ed4022914d13fe056c1178d8c813f08e404d800b00120c5405b8e030112384c3fa87b90712027c19a82c908460cac1bf84b5249d027e2828e03011217e418a80b70016027c4b6804d1401027e20888370b3a04942d586850c862e0c1b6852503e2166c8048be70c1a36fa045c09b00120c540448a3f0abe13f45158a390f2227e4050882b04264964018856f19fe2bb44b540018eae026c00580090b560c5404580010152149404f40a9947e0c54194879109fa2e0a04fc44d09e2168c2b288af020607bc0fa818b2046062415e828d06890006302852f0d4612f46c38e99041a1904000408b9c06022c29786a3021e12f46c3851903ea0512045ce030eae026c0048b41093a380c1118413011217e42318fad089e0ec404181f90fee1de4244408786362e9a024c6030b2100a601883cb0fde337479d894d12d2258c1fb891c804f107c1a28cba803f01ac018401d88f60d5c5db830b03e1004e0138029013d00361d880fe8013001438d839300121a5c006837d00061d4417c83f3034a0c34342812f15de00c43c282290432200c909400d801a18ac0048697034a0c343428393000a1c6c00982fb0e5e035c018855b003a022492b8d1d0e9e184c11e8742803b))) (q (q (ReplayFast.packedGroup 6 0x2cc1b4822702d6010c02883b1073e061413286990582195c0d880d50e2601bc240834880a300048598315000e31e46098bcd1952328c61d803708a61c2a025c0012166000c18a895515e203e42cd88730646255c1488400807f2a0c07b8360805300a40364035879a1e3489f40298052066c00183150ce2026c16281bd02fa0c64016903f21722b747158954805b002c17583448053000485b4003862a000c1be8029005a00d40e983ef06960d5c00580c118f100d60168029079e0c54001837d000200fc028856500aa012c1a680350aa60872025c1150062026c2b480090cda0e2418a800b043200340258c9317da19b429f8c8d15de303c3638bc901861fbc06e901b1da1012e21189310c2e17ec0258a4880a3000c1be81ef031600c41a5835711d610fc00580c8807f00b4014831500060df4000803f03de0d2c1ab86bf00160b54169867f22c2189c1e98561007a079a01fc02d0052064c0c880350d7e002c1ce867e806b000418a834d0aa60f32016c31500060df4000802d00a200c40f781d90aca0154649803103de00d45b18beb17c22e1c5f880b90276114c029403596ea00d45cd8b9f017200fc2534035991a00c40f78035181d01563ad852f151101465ba8bed0372324a016c31500060df4016803100a2057c0df405180622d742b2402d80520c54001837d0002066c0b3834d0576154c3c683cd16e631f463b80b9005a00fe2298cea80530c54001837d000200a401f85e30bd617b45aa84a1059a0a840e781c90336059c0288c8518fe2f1c6058453026a030c029c1e902c100fe014831500060df4000803f1902014620c82db03de493408d812b0ac9013685b90b31d6500fe35f800b1222022401f829725123acc85b403f8d7e24440b58167007a4584170903b0302159401f845d157614e4108403d922212742f785ff06e900a618a800306fa00f435f800b105e00a41d583af12220c4c1d0808905c217fc85a849d06ea3acc14b4029807a002c04d8001062a0df40018029001219b413785ed050e2d54140849d09420b8c06582cb016200348ae81ef093615948218525208e00440a181030b4e261c5c281910d061fdc3fa80830e821ee414e86ad126d00f618a800306fa00f40f7911d05b6320201ec419190100a63e687c9164e0a9482c835b0112128454383750cfe0a5a012cb971421007e25b8542800316ac18a809b000213e400f80890c06380c8fb8dc90106104c02680090c3a00f4336802500522c94498868f006217ec67c8b8b204a1fdc2e986130e820a7c0288a70809b47dc04a846b042a21e42b8806103e615aa01ec01f0112000427c85ab062a0fa430e80290062380c3018dc908260c541f4809b0012009409989450cda11ac01e8cf9124a24b40ba8dab012e261c49986371c861c3a01ec68f0062156425b87f50fde1e5c66e87e90dc206cc41e8508804b0cd418e83b919f20a0c3fa87b91a2a0b5c6d582c8803f00042d5801f0cda17e4012829b0fba00c419a81ef0d1209ea012c3150002007c2fc809b0b56108c01e800b004a2c94498852503f21fdc3f78e2119ba1fac0268dcf148a01462db8a46809b108c2ae8404807b026c21185f909f227ec01e804d07ae259c57683f8807b026c21184ab0b96106c21a8ac4804b002c2118b250d1e07e43fa87b90d52292200fc001034a039404d8009003e1cbc09980218ae200c200fc00101ca007c01087e10f6a0c3433381a50d1e026c00485ab00161da43f5876f0b7a16fc22b8ea50ad500860d2855708ca026c00487a319ba40bc0ad8571006204cc31b874f1ec61cba00fc001034a03942ab84b70d1e026c004831500060c341f987510cce002c17c876908e2199c2d587b50fc21fac357876f0a4a16f42df80da8003007c04d80090ae200c418a8001003e0094044809b001206942d5837d000600841f0890d007a0adc641818f024100f60d2855b0725009604d80090c06179c2b880030079007e0008315003e022430191f71b9202541be8003004a2b0401e81ef041215948418535159900f62358e03084a0fac3c68419079a31d2012c08900060df41f4861d00520094044846b084a00c48fb803d1eea05fc563403d88d610940188e630d9e1ba42b240298c06372422f91f7012a07bc2b28e631a42101c67f824f0a7210aa012c60307ba05d420c401f8bf2000404d85ab062a009400f81f90fde33741e189cd149220c46c88b13140207b44b6401f876a007c0058a00804b0c54001866d07be014c355401f87860ec418a8041136e1e341638b13006100062d5833f000218741348025003e1b44044890d005215ac230853517ae00f423b80ef0946410c05a886b09aa044416140298c3a0e0a00fc62b0b56000430e802504d20c540148571006219b404d831500c213f42b583e9087a0224055800b003d00a62b8809b0846014416f80610b7a036a012ccf70652008610a808919ee28fc31585f909fa082c373856a800316ac01280211cca189467b85f10002056c3158cf7147e199c044809b041615ac2928b7d0c661a1442083248003008459084a100420c54000804f00523d8c2be404f83ea15a2014c0210c4a177c2b88e651026022405880190b12230a010c0250002026c2d58315001200a43c683cd0042005c00d8081006205ec042856503e607d45668ff52212) (ReplayFast.packedGroup 6 0x1c018809b00120c54009800d04561fbc66e85a90811009604d893107660092009c09b062a002c009842312ce27ec524814f24b1009604d802500d5004e00580070062026c004866d0712000c000831500260f3c01483fd04561fd43f78d23005612dc19581fb05f6460c1bf402b879e0c541fe81ef00060ab41958329237a48ea014c013079e002c00380310136002433683150fba0074701801a803b13f41bb401b8136002404485f903de000c18a86d723262a7c02240138016001c018809b001219b470180890bf2384c0098d8d0fde1f7466e80190d0a2e5c6b5806b0ba61e0a00cc09b001228fc2bd89ff1fd2262a009c09b00120ab42d4832a800f004c00c800700060d441ac83550336000418a862716aa0b6453383d30136022400d87cb20060ebc1d8815b1d0600740d68aeb03550076004866d0002000c0038359242200743a4802e803700640098315000e052c1c2826300022d5400d924700060d541ac82d9079a1e34015401b8032004c18a800702960e14131800306aa0d640008b5505b20d440cd833f0b1a415c07e805918de32e46598c611882114c062822d0d821cf200cc013000e066c18a8019221a1d6c0a3852f0aca00043138b550a5e12f400186a3062a07d40be8189031625e41e990b3028a22bc01483ad0f190066009800300022d5400c8035006e00b40158db7003500de0098019006a00045aa80030762400c07e8087190100d60008b5500060c5415d855305b2092c81f836f063206c406283cd006a257c1738656805b00040098627001200645aa8003062a00ac00d800b06160ebc1e9815b03020224016903f114a195c0d78b93005f2afc211402d802600640ad80010336000c90884e300b60564741805907e1006e0008013003500ae801802c80330004009819b000e006485b800306ba000418a803700ae00e4015800b005e36ec00b80f88073065c1e9804c806f00040018315006e06640639057005e154c1e981c0806f00045aa802b0d7e002c1cf867f032100ae000801b862a00aa00cc0010026001c18a83190032006c015d0b30799006e32b83190026001c001835d033600bc1cf819120ae067a00cc00100060d741368b5522c20c540c68457248e0f3401784a1039610ec5654013800e000c0008315002600640fa802b0036062c1e6803505ea09845d78037033600640fa8001000e004c015831500360f3435f8003006a062c17a8261175e186c3ff81810376036201bc001000e00640cd802b062a006c1e6839d03ea000c01a920705ea09845b7823500ca1afc30d87ff1042048c4a7401b8002001c00c819b002600ac0fa81f300060c5401b831904c242e417a80170036026c84a84eb1a9a05ec3c681fd17ea0b4c0dc8b7a806f001c0cd8019000200ac0fa81f303c6000c18a817d221a06243ad86a3097a00dc4bc803905da4254206878d005100e60008007003200ac18a80390f1a00b201cc0030002001c00c819b005607d417a8235221a026c0f1817d006e186c35180e1062a1d6c0c486bf06163f1c1d484e712ea0f3c11f8028806f000c00083150afa1f2401c8426806b277c84a402d833603f41a28c9a805707d40cd860500160bac01680fd160603d4581819b013632dc47481ba803b002433685f91c261fbc3d18d550846052478c40198aca001c0cd8003062a053400c81230a5e14cc0858a8b003a032c82b886c803b001c00c851109450066003819b225a005400d814d1eae44340098003062a0aa40c986e5036e42e41e680950cae3d8c455819e80270c548ea40078026001c00e819b00060c546e58a6703e62b6c1a9802d176e38ac01a4013803a001c133819b0002032c352801300160bac07a80fd1605004e003801d03360c5400983cd0f1a099c0cd86a519362f340d38c1303e6372a009c0cb176e0b3413386a500060c543e5868c800f000485b801d0336000418a862722c22d5453380071d060f4c2a9862301123acc2ef80130ac200f40b440138336007418a800714ce3a0c00083d30112189c04d80090cda384c3fa874d0aa6188c2ff90291d66000c1b68013212a06042b2401380020c541e6878d15e230ec652801318d62f346548b511946038c1288b67027200dc05e8df4800f007418a80012166188c2ff83d31d662994533819b005610a4058801500320224313809b001219b470987f70006001c1e6830b082a0f3c19689b501120024068818b09e2027c18f80cc800f001c014402b8002188c2ef83d321663acc5aa916100060c547b183cd0f1a00f4014cca116a22fd40348ca2803b000402186270006066c014803f0196010c00087c9054a2c9c34e80f5174a0e5c044921106c20b4c352834505fa00740588065048a416421380190852111414b8243013a00ac01d81370096062c2698f951545012e00081b10e2602fc03d40438052066c0018043007e186c444836103422d141688a9c808700a4000916116aa010c1e990b30c46022475985df007a090c55b81b50885010e0008b5522c200a40cd8003062a026c1e990b30c4600240448eb30bbe010c0288561030205f4064803d212a012c6354051805201dc0cd8003062a0da484a802f07ca061481f82650d32229432b80d50e26069c1488bbe8087000431185ff07a600a48598eb30112026c03b819b00060c547418dbb00ba)) (q (ReplayFast.packedGroup 6 0x5f4134800d00060dea007c525000e00041d880050026002c00a8017020a042407980110112002429d88c308263adc58f8ccd16b2298c241800f07e600cc1ff40178176115c40c40158022001404480090036017c00480630016004c572806505ea0004003856b03de026c0188015021205f40068c03066200640ae80fb0e5d0056003809b03de002c009801100020ec40cb8333228a0c0c862833b12aa25da005c011001200041d8800b051a005c00982f105e6001c00a810500ce004400280890012006e22e88c2802b00041d88011051a002c00480150331004e00083b1002200245c69241000e004c182830315e60f52009c0090c4e001c00083b10816004c58084570ad10066149800080270024313800700020ec4205856b03e607d43ec800500120a3c008c009002618140088624802f15ac00ac1ef004d0046003800107620044390801301262d5c033808f0606001400481c3049a15ac25d88550a660a8a009c00700020ec4008872106060014004801322b6033c1bc8017002a01c403984a515ca08842ee88550ad614cc0eb40138026023400b800700020ec40088721060600243138acd049e102c11090550bba15aa009c009000a013c04c4011800a002400880750026456c5904013802600242b840138032004400985e90bc2002400083b100620d2c5b8905715b623ac04d88e903250066008801300ea001400481ef03ea05fc0188419069602645b89057037632da009c5e90bc20014004800b0ad207d441c4011800a0224004800707860f7c00783f301360f5c008801325060ffc33580191376482426e80311b5a256a00cc009000e003c04d83d707860f7c1f9800501120044009928307fe00041c589e880270024003800f00250046002808908ca002400088f70aae007c1bd8a010e0a201c5b8884f12d9001600480108003001c00280010023180c732861f04d21b42006c00f218a1f6c73d4009800e001604d80048003001c04d8005059e000404d8089002200244fd82470655002600c801109f2003404480010bf2026c004842319ca008c3f7896719ba2bb401883f90f29002600080190cc2004427c8089000e026c00280091e11006600880890002026c21c83348023003404480010bf2026c1c4800700220cd451f8a4914024a0c2328a330cd61b3415984b50fee1fd41a386ec80230034000800701360014044801113f227ec1958ce519564a0c3fb83c701422494413803113fe028c172895a80230004006800701360014008801908460ba46558967078e148c4988031008e184c4138a468033000433080890bf2001c94186c50fde1e8c3fb800d00320b248f980310a460ab413a8bbb082d00660008661011217e404d800725061b143fb800d000a0ba42468cab00620f1c291891d0af625ac13985008023003404480010bf2026c1948a390d0a18a4011803115da2592006c00701360014007800d0022004e4e289f9077a28fa008c0070136001400783d7078605e4000400d8136001c002800f07ae0f0c044800125060ffc45b82b30062056c11c81ef0ace0fb455d80110a2614342088b6b0ebe10b2000c001000e003404d8393034a00140448cab077e1e1c1f9872f08920892006c0010112026c1c98465034a001c002862b19560efc3c383f30e5e17f43b3857900622bb43a740098ae20fe2003c001000e002c26089950642151c04d86fd133d001e00083210a8e1c6c48f85fb000e002430189a503f21a143f78cdd11e6253404d8175133e1bf44ca400980020224003871b123e17ec190854703f2026c3f7899f19ba22dc3fc855b1b9e266c4ce87371345001e000891f0642151c38d83b10982010400380890012253484a8b130f89002600085470642156c1f184da800f000404891fb0002180c0ba84c08007107c1a284368003001c018800115da000a000c001000e0082000c0070062026c0f7800300020c54004866d0026003400c83cf004a007400d817912620904138911f050a059c24d81dd16aa47541cb82e321720e6c14c908914e1006e0038031013600641e78009062a004c006822b0fee1d0400180010036035c88f828502ce24bc13785ed0936414c5aa91d5240e0b8c85c839b1ca6422451d401b804a006400e83d9000e00c404d83cf00120c54009800d04561fdc3a08001048227e43788925003617ec024401d800e00c404d8019004a002418a8013001a08ac3f78d2303de000c10c806b12ce247437981790039009600c80070062026c00483150026003411587ef1a461fd43368389066a108c012821900d60f34014402580260c7413880070062026c00485fb08460cd400c83cf062a003411587ef1a461fd43cb878b0fee000c000802b0616035c012911e8057026c2118335062a0034004866d07120f34195802980562bf417d90c88033026c00483150026006418e85fb038a0c5400380310026003404d8009045600a40358019066a0c7413885fb08461fd43cb878b0fee000c000830b01ae447c1f3802582ce178c2f68329096e1a2424d9053093a2d5408691d5240e10c40e3850707360d8c6e485250b4604fa00cc007006200a4035809b00120c54009800d04561fbc66e8003242613f406b80070062026c00483150026003411587ef19ba00a40358b971b16348c000802502f21df42fd80188053) (ReplayFast.packedGroup 1 0x16004c002800900020ec40038015002e0414545800f0ad63a6c0f7891908ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27568 : (runProg 6 (evenMask 217) (s27568,get4 s27568 0) p27568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h96 h103 h110 h111 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u112 (R u103 Z2064 103) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R (R Z5518 u32 32) u96 96) u124 124),Z859,Z859⟩,⟨(R Z1604 u96 96),(R (R (R Z7392 u46 46) u110 110) u111 111),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z225,(R (R Z4448 u32 32) u96 96),Z225,Z225⟩,⟨(R u117 Z1064 117),Z5781,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R (R Z7701 u46 46) u110 110),Z1937,Z1937⟩,(R Z2998 u124 124)⟩,⟨⟨(R u78 Z472 78),(R (R Z4983 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1254 57),(R Z6578 u104 104),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2206,Z3327⟩,⟨⟨(R u78 Z681 78),Z5287,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1444 u124 124),(R (R (R Z7031 u46 46) u110 110) u111 111),(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2576,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4158,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z913,(R (R Z5592 u32 32) u96 96),Z913,Z913⟩,⟨Z1749,(R Z7480 u111 111),Z1749,Z1749⟩,(R u120 (R Z2907 u119 119) 120)⟩,⟨⟨Z310,Z4510,Z310,Z310⟩,⟨Z1102,(R Z5825 u124 124),Z1102,Z1102⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R Z7744 u46 46) u110 110),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,(R u121 Z3040 121)⟩,⟨⟨Z532,(R (R Z5089 u32 32) u96 96),Z532,Z532⟩,⟨Z1309,Z6716,Z1309,Z1309⟩,(R Z2240 u111 111),Z3415⟩,⟨⟨Z708,(R (R Z5346 u32 32) u96 96),Z708,Z708⟩,⟨Z1478,(R Z7127 u64 64),Z1478,Z1478⟩,Z2639,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4274,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,(R (R Z5623 u32 32) u96 96),Z966,Z966⟩,⟨(R u103 Z1803 103),(R (R Z7535 u46 46) u110 110),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z351 4),Z4676,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1137,Z6236,Z1137,Z1137⟩,⟨(R u121 Z2117 121),Z7801,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3158⟩,⟨⟨(R u4 Z563 4),Z5159,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1342,Z6798,Z1342,Z1342⟩,Z2310,Z3531⟩,⟨⟨Z724,(R (R Z5431 u32 32) u96 96),Z724,Z724⟩,⟨Z1533,Z7227,Z1533,Z1533⟩,(R Z2716 u124 124),Z3786⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4346,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R (R Z7601 u46 46) u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z415 65),Z4929,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1181 u119 119),Z6456,(R Z1181 u119 119),(R Z1181 u119 119)⟩,(R Z2161 u46 46),(R Z3234 u64 64)⟩,⟨⟨Z619,(R (R Z5235 u32 32) u96 96),Z619,Z619⟩,⟨Z1388,(R Z6914 u111 111),Z1388,Z1388⟩,(R u112 Z2499 112),Z3591⟩,⟨⟨(R Z757 u111 111),(R Z5478 u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1572,Z7296,Z1572,Z1572⟩,(R u117 Z2740 117),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z5530,Z882,Z882⟩,⟨(R u65 Z1692 65),(R (R Z7430 u46 46) u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z250 u14 14),(R (R Z4464 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1070,Z5788,Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R (R Z7708 u46 46) u110 110),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z485 78),(R (R Z4989 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1271 121),(R (R Z6638 u46 46) u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2215,Z3352⟩,⟨⟨(R u78 Z689 78),Z5302,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1448,(R Z7062 u104 104),Z1448,Z1448⟩,Z2598,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4198,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R (R Z5597 u32 32) u96 96),Z917,Z917⟩,⟨Z1761,Z7501,Z1761,Z1761⟩,(R u57 Z2914 57)⟩,⟨⟨Z321,(R Z4578 u124 124),Z321,Z321⟩,⟨Z1116,(R Z5866 u124 124),Z1116,Z1116⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z7764 u46 46) u110 110),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R Z3073 u64 64)⟩,⟨⟨Z541,Z5110,Z541,Z541⟩,⟨Z1313,(R (R Z6744 u46 46) u110 110),Z1313,Z1313⟩,Z2258,Z3425⟩,⟨⟨Z712,(R (R Z5351 u32 32) u96 96),Z712,Z712⟩,⟨Z1496,(R Z7142 u111 111),Z1496,Z1496⟩,(R Z2665 u119 119),Z3738⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4294,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z7553 u46 46) u104 104) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z365 68),Z4705,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1155,Z6312,Z1155,Z1155⟩,⟨(R u121 Z2125 121),(R (R (R (R Z7837 u46 46) u104 104) u110 110) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u68 Z577 68),Z5170,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1353,Z6829,Z1353,Z1353⟩,(R Z2320 u46 46),Z3550⟩,⟨⟨Z733,(R (R Z5437 u32 32) u96 96),Z733,Z733⟩,⟨(R u78 Z1545 78),(R (R Z7244 u46 46) u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2724 53),Z3801⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4382,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),Z5674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),Z7643,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z427 65),Z4954,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6496,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2177,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨(R u78 Z629 78),(R (R Z5241 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1392,(R Z6940 u104 104),Z1392,Z1392⟩,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z3596⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z5494,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1592,Z7343,Z1592,Z1592⟩,(R u117 Z2749 117),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,(R Z5563 u124 124),Z895,Z895⟩,⟨Z1706,(R Z7441 u111 111),Z1706,Z1706⟩,(R u117 Z2789 117)⟩,⟨⟨(R u78 Z263 78),(R (R Z4468 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1088,Z5795,Z1088,Z1088⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7723 u46 46) u110 110),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z3012 57)⟩,⟨⟨Z514,(R Z5026 u124 124),Z514,Z514⟩,⟨(R u121 Z1279 121),(R (R Z6673 u46 46) u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2224,Z3372⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5312,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1464,Z7083,Z1464,Z1464⟩,Z2609,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4219,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z945,(R (R Z5612 u32 32) u96 96),Z945,Z945⟩,⟨Z1765,(R (R Z7518 u46 46) u110 110),Z1765,Z1765⟩,(R u57 Z2920 57)⟩,⟨⟨Z328,(R Z4610 u124 124),Z328,Z328⟩,⟨Z1124,(R Z6078 u104 104),Z1124,Z1124⟩,⟨Z2083,(R (R Z7778 u46 46) u110 110),Z2083,Z2083⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z546,(R (R Z5119 u32 32) u96 96),Z546,Z546⟩,⟨Z1334,(R (R Z6775 u46 46) u110 110),Z1334,Z1334⟩,Z2272,Z3471⟩,⟨⟨Z716,Z5380,Z716,Z716⟩,⟨Z1500,Z7177,Z1500,Z1500⟩,Z2680,Z3756⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4318 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z7567,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4908 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1161,(R Z6340 u111 111),Z1161,Z1161⟩,⟨Z2136,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z2136,Z2136⟩,Z3206⟩,⟨⟨(R u68 Z587 68),Z5208,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1370,(R (R Z6844 u46 46) u110 110),Z1370,Z1370⟩,(R (R Z2345 u110 110) u111 111),Z3570⟩,⟨⟨Z743,(R (R Z5442 u32 32) u96 96),Z743,Z743⟩,⟨Z1564,(R (R Z7261 u46 46) u110 110),Z1564,Z1564⟩,(R u53 Z2728 53),Z3830⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4422 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1027 53),Z5701,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R (R (R Z7674 u46 46) u104 104) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2955 57)⟩,⟨⟨Z436,(R (R Z4966 u32 32) u96 96),Z436,Z436⟩,⟨(R u120 Z1221 120),(R (R Z6518 u46 46) u110 110),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R Z2184 u110 110),(R u120 Z3292 120)⟩,⟨⟨(R u78 Z634 78),(R (R Z5246 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1403,(R (R Z6978 u46 46) u110 110),Z1403,Z1403⟩,(R u57 (R u53 Z2524 53) 57),Z3621⟩,⟨⟨(R u112 Z791 112),(R Z5507 u124 124),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1596,Z7351,Z1596,Z1596⟩,Z2753,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4138 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z903,Z5586,Z903,Z903⟩,⟨Z1734,(R (R Z7464 u46 46) u110 110),Z1734,Z1734⟩,(R u120 Z2896 120)⟩,⟨⟨Z277,Z4492,Z277,Z277⟩,⟨Z1098,Z5809,Z1098,Z1098⟩,⟨(R (R Z1976 u104 104) u110 110),Z7733,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u121 Z3036 121)⟩,⟨⟨Z525,Z5049,Z525,Z525⟩,⟨Z1299,(R (R Z6694 u46 46) u110 110),Z1299,Z1299⟩,(R Z2236 u111 111),Z3380⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5340 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1472,(R (R Z7114 u46 46) u110 110),Z1472,Z1472⟩,Z2619,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4258,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z956,(R (R Z5617 u32 32) u96 96),Z956,Z956⟩,⟨(R u103 Z1792 103),(R Z7525 u104 104),(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z341 4),Z4628,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1128,Z6126,Z1128,Z1128⟩,⟨(R u57 Z2100 57),(R (R Z7792 u46 46) u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z5125 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,(R Z6792 u64 64),Z1338,Z1338⟩,(R u112 Z2281 112),Z3498⟩,⟨⟨Z720,Z5417,Z720,Z720⟩,⟨Z1518,Z7192,Z1518,Z1518⟩,(R u120 Z2698 120),Z3778⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4333,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z999 68),(R (R Z5645 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z7580,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z392 1),Z4920,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1177 u119 119),(R (R Z6386 u46 46) u110 110),(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z2151,Z3211⟩,⟨⟨Z595,Z5220,Z595,Z595⟩,⟨Z1375,(R (R (R Z6880 u46 46) u64 64) u110 110),Z1375,Z1375⟩,Z2414,Z3581⟩,⟨⟨(R Z753 u111 111),(R Z5451 u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1568,(R (R (R Z7279 u46 46) u104 104) u110 110),Z1568,Z1568⟩,(R u53 Z2735 53),Z3839⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4436 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R Z5765 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R (R Z7693 u46 46) u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z462 u14 14),(R Z4976 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1239 57),(R Z6548 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2189,Z3317⟩,⟨⟨Z641,Z5268,Z641,Z641⟩,⟨Z1422,Z6992,Z1422,Z1422⟩,(R u121 (R u117 Z2550 117) 121),Z3675⟩,⟨⟨(R u65 Z840 65),(R (R Z5512 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1600 u96 96),(R (R Z7366 u46 46) u110 110),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u53 Z2761 53),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5519 u32 32) u96 96),Z864,Z864⟩,⟨(R u1 Z1663 1),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z228,(R (R Z4450 u32 32) u96 96),Z228,Z228⟩,⟨(R u117 Z1065 117),Z5782,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1940,(R Z7702 u111 111),Z1940,Z1940⟩,Z2999⟩,⟨⟨(R u78 Z473 78),(R (R Z4985 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1265 121),(R (R Z6588 u46 46) u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2210,Z3331⟩,⟨⟨(R u78 Z683 78),(R Z5289 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z7033 u46 46) u64 64) u110 110),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2581,Z3692⟩⟩,⟨⟨⟨Z35,Z4166,Z35,Z35⟩,⟨Z914,(R (R Z5593 u32 32) u96 96),Z914,Z914⟩,⟨Z1752,(R (R (R Z7483 u46 46) u110 110) u111 111),Z1752,Z1752⟩,(R u120 (R (R Z2908 u104 104) u119 119) 120)⟩,⟨⟨Z315,Z4554,Z315,Z315⟩,⟨Z1105,(R Z5829 u124 124),Z1105,Z1105⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R Z7755 u46 46) u104 104) u110 110),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,(R u121 Z3041 121)⟩,⟨⟨Z535,Z5096,Z535,Z535⟩,⟨Z1310,(R Z6725 u104 104),Z1310,Z1310⟩,(R Z2241 u111 111),Z3417⟩,⟨⟨Z709,(R (R Z5347 u32 32) u96 96),Z709,Z709⟩,⟨Z1485,(R (R Z7133 u46 46) u110 110),Z1485,Z1485⟩,Z2649,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4278,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z967,(R (R Z5624 u32 32) u96 96),Z967,Z967⟩,⟨(R u103 Z1808 103),(R Z7536 u111 111),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z352 4),(R Z4682 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1146,Z6260,Z1146,Z1146⟩,⟨(R u121 Z2119 121),(R (R (R Z7812 u46 46) u110 110) u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z564 4),Z5164,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R (R Z6802 u46 46) u110 110),Z1346,Z1346⟩,(R Z2316 u46 46),Z3534⟩,⟨⟨Z725,(R (R Z5433 u32 32) u96 96),Z725,Z725⟩,⟨(R u78 Z1534 78),(R (R Z7234 u46 46) u110 110),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2721 53),Z3787⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4350,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),Z5666,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R (R Z7639 u46 46) u110 110),Z1871,Z1871⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z6470 u104 104),Z1182,Z1182⟩,(R Z2162 u46 46),(R Z3235 u64 64)⟩,⟨⟨(R u78 Z626 78),(R (R Z5237 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1389,Z6921,Z1389,Z1389⟩,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z3593⟩,⟨⟨Z758,Z5479,Z758,Z758⟩,⟨Z1573,Z7297,Z1573,Z1573⟩,(R u117 Z2741 117),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z5549,Z887,Z887⟩,⟨(R u65 Z1694 65),Z7435,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z254 u14 14),(R (R Z4465 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1076,Z5790,Z1076,Z1076⟩,⟨Z1957,(R Z7709 u111 111),Z1957,Z1957⟩,(R u57 Z3003 57)⟩,⟨⟨Z490,(R (R Z4990 u32 32) u96 96),Z490,Z490⟩,⟨(R u121 Z1274 121),(R (R (R Z6657 u46 46) u104 104) u110 110),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2217,Z3353⟩,⟨⟨(R u78 Z690 78),(R Z5304 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1450,(R Z7065 u111 111),Z1450,Z1450⟩,Z2602,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4202 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z935,(R (R Z5608 u32 32) u96 96),Z935,Z935⟩,⟨Z1762,Z7504,Z1762,Z1762⟩,(R u57 Z2916 57)⟩,⟨⟨(R u103 Z322 103),Z4586,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1118,(R Z5872 u124 124),Z1118,Z1118⟩,⟨(R (R (R Z2054 u39 39) u48 48) u56 56),(R (R (R Z7765 u46 46) u64 64) u110 110),(R (R (R Z2054 u39 39) u48 48) u56 56),(R (R (R Z2054 u39 39) u48 48) u56 56)⟩,(R Z3074 u64 64)⟩,⟨⟨Z543,(R (R Z5115 u32 32) u96 96),Z543,Z543⟩,⟨Z1314,Z6753,Z1314,Z1314⟩,(R Z2264 u48 48),Z3465⟩,⟨⟨Z713,Z5362,Z713,Z713⟩,⟨Z1497,(R (R (R Z7159 u46 46) u104 104) u110 110),Z1497,Z1497⟩,Z2666,Z3739⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4309,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),(R (R Z5630 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z7561 u46 46) u110 110) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z366 68),Z4707,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1156,Z6316,Z1156,Z1156⟩,⟨(R u121 Z2126 121),(R (R (R Z7838 u46 46) u104 104) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z580 68),Z5171,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,(R (R Z6835 u46 46) u110 110),Z1363,Z1363⟩,Z2321,Z3563⟩,⟨⟨Z736,(R (R Z5438 u32 32) u96 96),Z736,Z736⟩,⟨(R u78 Z1546 78),(R Z7245 u111 111),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2725 53),Z3803⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4386,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),Z5675,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z7648 u46 46) u110 110),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z428 65),Z4958,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),Z6501,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2178,(R Z3259 u119 119)⟩,⟨⟨(R u78 Z631 78),(R (R Z5242 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,(R (R Z6942 u46 46) u110 110),Z1393,Z1393⟩,(R u112 (R (R Z2506 u104 104) u110 110) 112),Z3602⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5500 u124 124),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1593,(R Z7347 u104 104),Z1593,Z1593⟩,(R u117 Z2750 117),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5564,Z897,Z897⟩,⟨Z1712,(R (R Z7449 u46 46) u110 110),Z1712,Z1712⟩,(R u53 Z2817 53)⟩,⟨⟨(R u78 Z268 78),Z4478,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1090,Z5802,Z1090,Z1090⟩,⟨(R Z1973 u104 104),(R (R (R Z7727 u46 46) u110 110) u111 111),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3013 57)⟩,⟨⟨Z515,Z5027,Z515,Z515⟩,⟨(R u121 Z1280 121),(R (R Z6674 u46 46) u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2225,Z3373⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5314 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1469,(R (R Z7091 u46 46) u110 110),Z1469,Z1469⟩,Z2610,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4230,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z948,(R (R (R Z5614 u32 32) u96 96) u124 124),Z948,Z948⟩,⟨(R Z1787 u39 39),(R Z7521 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u57 Z2921 57)⟩,⟨⟨Z334,Z4614,Z334,Z334⟩,⟨Z1125,(R (R Z6086 u46 46) u110 110),Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R (R (R Z7783 u46 46) u104 104) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z5121 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1335,Z6782,Z1335,Z1335⟩,(R u112 Z2273 112),Z3472⟩,⟨⟨Z717,Z5381,Z717,Z717⟩,⟨Z1505,Z7178,Z1505,Z1505⟩,Z2681,Z3763⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4319 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z987 4),(R (R Z5641 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R Z7574 u46 46) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z384 u104 104),Z4912,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1163,(R Z6346 u64 64),Z1163,Z1163⟩,Z2138,(R Z3207 u110 110)⟩,⟨⟨(R u68 Z589 68),(R (R Z5209 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1372,(R (R Z6852 u46 46) u110 110),Z1372,Z1372⟩,(R Z2346 u110 110),Z3574⟩,⟨⟨Z745,Z5445,Z745,Z745⟩,⟨Z1565,(R (R Z7268 u46 46) u110 110),Z1565,Z1565⟩,(R u53 Z2729 53),Z3833⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4430 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),Z5707,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2956 57)⟩,⟨⟨Z440,Z4967,Z440,Z440⟩,⟨(R u120 Z1224 120),(R (R Z6519 u46 46) u110 110),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2185 u110 110),(R u112 Z3293 112)⟩,⟨⟨(R u78 Z635 78),Z5249,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1404,Z6982,Z1404,Z1404⟩,(R u57 (R u53 Z2525 53) 57),Z3635⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5508,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1597,Z7353,Z1597,Z1597⟩,(R u53 Z2758 53),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R (R Z5588 u32 32) u96 96),Z905,Z905⟩,⟨Z1743,(R Z7467 u64 64),Z1743,Z1743⟩,(R u120 Z2900 120)⟩,⟨⟨Z281,Z4494,Z281,Z281⟩,⟨Z1099,(R Z5814 u124 124),Z1099,Z1099⟩,⟨(R u103 Z2016 103),(R (R Z7737 u46 46) u110 110),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u121 Z3037 121)⟩,⟨⟨Z526,Z5056,Z526,Z526⟩,⟨Z1300,(R (R (R Z6697 u46 46) u64 64) u110 110),Z1300,Z1300⟩,(R Z2237 u111 111),Z3382⟩,⟨⟨Z705,(R (R Z5342 u32 32) u96 96),Z705,Z705⟩,⟨Z1473,(R Z7122 u104 104),Z1473,Z1473⟩,Z2621,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4262 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z958,(R (R Z5619 u32 32) u96 96),Z958,Z958⟩,⟨(R u103 Z1796 103),(R (R Z7527 u46 46) u110 110),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z345 4),Z4630,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1129,Z6130,Z1129,Z1129⟩,⟨(R u57 Z2102 57),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z5126 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1339,Z6794,Z1339,Z1339⟩,(R Z2292 u124 124),Z3505⟩,⟨⟨Z721,(R (R Z5418 u32 32) u96 96),Z721,Z721⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z7198 u46 46) u110 110),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u120 Z2699 120),Z3780⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4334,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z7585 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z4924 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1178 u119 119),(R Z6398 u64 64),(R Z1178 u119 119),(R Z1178 u119 119)⟩,(R Z2157 u46 46),Z3231⟩,⟨⟨Z599,(R (R Z5222 u32 32) u96 96),Z599,Z599⟩,⟨Z1379,(R Z6898 u111 111),Z1379,Z1379⟩,Z2417,Z3585⟩,⟨⟨(R Z754 u111 111),Z5452,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1569,(R (R Z7282 u64 64) u104 104),Z1569,Z1569⟩,(R u53 Z2736 53),Z3840⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4438 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),Z5766,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R Z7694 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z465 u14 14),(R (R Z4979 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1242 57),Z6552,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2193,Z3321⟩,⟨⟨Z651,Z5275,Z651,Z651⟩,⟨Z1423,(R (R Z6997 u46 46) u110 110),Z1423,Z1423⟩,(R u121 (R u117 Z2551 117) 121),Z3677⟩,⟨⟨(R u65 Z843 65),(R (R Z5513 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1601 u96 96),(R Z7367 u111 111),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2762 53),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R (R Z5520 u32 32) u96 96),Z873,Z873⟩,⟨Z1680,(R (R Z7407 u46 46) u110 110),Z1680,Z1680⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z244,(R (R (R Z4458 u32 32) u96 96) u124 124),Z244,Z244⟩,⟨(R u117 Z1067 117),(R Z5786 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),Z7703,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z4986 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),(R Z6592 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2212,Z3337⟩,⟨⟨(R u78 Z684 78),Z5290,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7049 u46 46) u110 110),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2582,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4170,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z915,(R (R (R Z5595 u32 32) u96 96) u124 124),Z915,Z915⟩,⟨Z1755,(R (R (R Z7485 u46 46) u64 64) u110 110),Z1755,Z1755⟩,(R u120 (R (R Z2909 u104 104) u119 119) 120)⟩,⟨⟨(R u103 Z316 103),Z4566,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1113,Z5830,Z1113,Z1113⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R Z7759 u46 46) u110 110),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,Z3060⟩,⟨⟨Z538,(R (R Z5102 u32 32) u96 96),Z538,Z538⟩,⟨Z1311,Z6734,Z1311,Z1311⟩,Z2242,Z3418⟩,⟨⟨Z710,(R (R (R Z5349 u32 32) u96 96) u124 124),Z710,Z710⟩,⟨Z1487,(R Z7134 u111 111),Z1487,Z1487⟩,(R Z2660 u119 119),Z3735⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4282,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z970,(R (R Z5626 u32 32) u96 96),Z970,Z970⟩,⟨Z1815,(R Z7538 u64 64),Z1815,Z1815⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z353 4),Z4692,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1151,(R (R Z6278 u46 46) u110 110),Z1151,Z1151⟩,⟨(R u121 Z2121 121),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z566 4),Z5166,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,Z6818,Z1347,Z1347⟩,(R Z2318 u46 46),Z3540⟩,⟨⟨Z729,(R (R Z5434 u32 32) u96 96),Z729,Z729⟩,⟨(R u78 Z1536 78),Z7238,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2722 53),Z3789⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4370 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1012 68),Z5667,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z7640 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z421 65),Z4952,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R Z6490 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2166,Z3237⟩,⟨⟨(R u78 Z627 78),(R (R Z5238 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1390,(R (R Z6928 u46 46) u110 110),Z1390,Z1390⟩,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z3594⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5485 u124 124),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1590,(R (R Z7303 u46 46) u110 110),Z1590,Z1590⟩,(R u117 Z2747 117),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4070 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z891,Z5557,Z891,Z891⟩,⟨(R u65 Z1700 65),Z7436,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u78 Z256 78),(R (R Z4466 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1082,Z5791,Z1082,Z1082⟩,⟨Z1969,(R (R (R Z7719 u46 46) u104 104) u110 110),Z1969,Z1969⟩,(R u57 Z3010 57)⟩,⟨⟨Z493,Z4996,Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R (R Z6658 u46 46) u104 104) u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2219,Z3355⟩,⟨⟨(R u78 Z692 78),Z5305,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1453,(R (R Z7078 u46 46) u110 110),Z1453,Z1453⟩,Z2607,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4214,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z938,(R (R Z5609 u32 32) u96 96),Z938,Z938⟩,⟨Z1763,(R (R Z7508 u46 46) u110 110),Z1763,Z1763⟩,(R u57 Z2917 57)⟩,⟨⟨(R u103 Z323 103),Z4598,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1121,(R (R Z6014 u46 46) u110 110),Z1121,Z1121⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R Z7772 u46 46) u110 110),(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,(R Z3075 u64 64)⟩,⟨⟨Z544,(R (R Z5117 u32 32) u96 96),Z544,Z544⟩,⟨Z1326,(R (R Z6760 u46 46) u110 110),Z1326,Z1326⟩,(R Z2267 u48 48),Z3469⟩,⟨⟨Z714,Z5376,Z714,Z714⟩,⟨Z1498,(R (R (R Z7167 u46 46) u110 110) u111 111),Z1498,Z1498⟩,Z2668,Z3741⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4311,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z980 4),(R (R Z5631 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R (R Z7562 u46 46) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z371 68),(R Z4722 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1158,(R (R Z6333 u46 46) u110 110),Z1158,Z1158⟩,⟨(R u121 Z2128 121),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z5195 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,(R Z6836 u111 111),Z1364,Z1364⟩,(R (R Z2342 u110 110) u111 111),Z3566⟩,⟨⟨Z739,(R (R (R Z5440 u32 32) u96 96) u124 124),Z739,Z739⟩,⟨(R Z1548 u96 96),(R (R Z7253 u46 46) u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2726 53),Z3806⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4390,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1018,Z5681,Z1018,Z1018⟩,⟨(R u117 Z1903 117),(R Z7649 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z430 65),(R Z4963 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1215 120),(R Z6510 u104 104),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2182,(R (R Z3261 u111 111) u119 119)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1394,(R Z6956 u111 111),Z1394,Z1394⟩,(R u57 (R u53 Z2512 53) 57),Z3613⟩,⟨⟨(R u78 Z786 78),Z5501,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1594,(R (R Z7349 u46 46) u110 110),Z1594,Z1594⟩,(R u117 Z2751 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4126,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z5572,Z899,Z899⟩,⟨Z1724,(R Z7450 u111 111),Z1724,Z1724⟩,(R u53 Z2819 53)⟩,⟨⟨(R u78 Z269 78),Z4482,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1093,Z5805,Z1093,Z1093⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7728 u46 46) u110 110),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z3014 57)⟩,⟨⟨Z518,Z5034,Z518,Z518⟩,⟨Z1288,(R (R (R Z6690 u46 46) u110 110) u111 111),Z1288,Z1288⟩,Z2230,Z3375⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5327 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1470,(R Z7094 u64 64),Z1470,Z1470⟩,Z2611,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z952,(R (R Z5615 u32 32) u96 96),Z952,Z952⟩,⟨(R Z1788 u39 39),Z7522,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z335 4),Z4619,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1126,(R Z6098 u64 64),Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R Z7790 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5122 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1336,(R Z6787 u104 104),Z1336,Z1336⟩,(R u112 Z2275 112),Z3473⟩,⟨⟨Z718,Z5389,Z718,Z718⟩,⟨Z1507,(R (R Z7184 u46 46) u110 110),Z1507,Z1507⟩,(R Z2691 u56 56),Z3775⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4322,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z989 4),(R (R Z5642 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z7576,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2941 121)⟩,⟨⟨Z387,Z4913,Z387,Z387⟩,⟨Z1169,Z6358,Z1169,Z1169⟩,Z2140,(R Z3208 u110 110)⟩,⟨⟨(R u68 Z590 68),Z5210,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1373,(R (R (R Z6878 u46 46) u110 110) u111 111),Z1373,Z1373⟩,(R Z2347 u111 111),Z3575⟩,⟨⟨Z748,Z5446,Z748,Z748⟩,⟨Z1566,(R Z7271 u64 64),Z1566,Z1566⟩,(R u53 Z2731 53),Z3835⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4432 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),Z5759,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7688,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u121 Z2977 121)⟩,⟨⟨Z456,Z4971,Z456,Z456⟩,⟨(R Z1229 u96 96),(R Z6521 u111 111),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2187 u110 110),(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨Z637,Z5253,Z637,Z637⟩,⟨(R Z1415 u32 32),(R (R Z6988 u46 46) u110 110),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3645⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5509 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1598,(R (R Z7358 u46 46) u110 110),Z1598,Z1598⟩,(R u53 Z2759 53),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R Z5589 u32 32) u96 96),Z908,Z908⟩,⟨Z1744,(R (R (R Z7475 u46 46) u104 104) u110 110),Z1744,Z1744⟩,(R u120 Z2903 120)⟩,⟨⟨(R Z303 u39 39),(R Z4502 u124 124),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1100,Z5816,Z1100,Z1100⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R Z7738 u111 111),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,(R u121 Z3038 121)⟩,⟨⟨Z529,(R (R Z5060 u32 32) u96 96),Z529,Z529⟩,⟨Z1302,(R (R (R Z6698 u46 46) u64 64) u110 110),Z1302,Z1302⟩,(R Z2238 u111 111),Z3412⟩,⟨⟨Z706,(R (R Z5343 u32 32) u96 96),Z706,Z706⟩,⟨Z1475,(R (R Z7124 u46 46) u110 110),Z1475,Z1475⟩,Z2634,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4264 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z961,(R (R Z5620 u32 32) u96 96),Z961,Z961⟩,⟨(R u103 Z1797 103),(R Z7528 u111 111),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z346 4),(R Z4638 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1134,(R (R Z6154 u46 46) u110 110),Z1134,Z1134⟩,⟨(R u121 Z2112 121),(R Z7796 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z560 4),Z5132,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1340,Z6795,Z1340,Z1340⟩,Z2295,Z3506⟩,⟨⟨Z722,Z5419,Z722,Z722⟩,⟨Z1531,(R Z7199 u111 111),Z1531,Z1531⟩,(R u120 Z2704 120),Z3782⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4335,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z7586,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z398 1),Z4925,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1179 u119 119),Z6422,(R Z1179 u119 119),(R Z1179 u119 119)⟩,(R Z2158 u46 46),(R Z3232 u64 64)⟩,⟨⟨Z615,Z5229,Z615,Z615⟩,⟨Z1384,Z6906,Z1384,Z1384⟩,Z2420,Z3586⟩,⟨⟨(R Z755 u111 111),Z5471,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1570,(R (R (R Z7287 u46 46) u110 110) u111 111),Z1570,Z1570⟩,(R u117 Z2738 117),Z3841⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4440 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),(R Z5776 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z7695,Z1924,Z1924⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z466 u14 14),(R (R Z4981 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z6553 u46 46) u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2194,Z3323⟩,⟨⟨(R u78 Z679 78),(R Z5282 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6998 u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2560,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R Z5515 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1602 u96 96),(R (R Z7373 u46 46) u110 110),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u53 Z2763 53),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,Z5526,Z879,Z879⟩,⟨(R u65 Z1689 65),Z7423,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2784 117)⟩,⟨⟨(R Z249 u14 14),(R (R Z4462 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1069 117),(R Z5787 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),(R Z7704 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),(R (R Z6614 u46 46) u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2213,Z3341⟩,⟨⟨(R u78 Z686 78),(R Z5300 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1447,Z7057,Z1447,Z1447⟩,Z2585,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4190,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z916,(R (R Z5596 u32 32) u96 96),Z916,Z916⟩,⟨Z1760,Z7490,Z1760,Z1760⟩,(R u120 (R (R Z2910 u104 104) u119 119) 120)⟩,⟨⟨(R u103 Z317 103),Z4570,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1114,Z5837,Z1114,Z1114⟩,⟨(R (R (R Z2051 u39 39) u48 48) u56 56),(R (R (R Z7763 u46 46) u110 110) u111 111),(R (R (R Z2051 u39 39) u48 48) u56 56),(R (R (R Z2051 u39 39) u48 48) u56 56)⟩,Z3072⟩,⟨⟨Z540,Z5106,Z540,Z540⟩,⟨Z1312,Z6738,Z1312,Z1312⟩,Z2245,Z3422⟩,⟨⟨Z711,(R (R Z5350 u32 32) u96 96),Z711,Z711⟩,⟨Z1495,(R (R Z7141 u46 46) u110 110),Z1495,Z1495⟩,(R Z2661 u119 119),Z3737⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4290,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R (R Z5627 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R (R Z7542 u46 46) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z361 68),Z4702,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1153,(R Z6284 u111 111),Z1153,Z1153⟩,⟨(R u121 Z2123 121),(R (R (R Z7827 u46 46) u110 110) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z5169 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1352,(R (R Z6825 u46 46) u110 110),Z1352,Z1352⟩,(R Z2319 u46 46),Z3548⟩,⟨⟨Z732,(R (R Z5435 u32 32) u96 96),Z732,Z732⟩,⟨(R u78 Z1543 78),Z7239,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2723 53),Z3799⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4372 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1013 68),(R Z5669 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z7641,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4953 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6494,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2171,Z3244⟩,⟨⟨(R u78 Z628 78),(R (R Z5239 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1391,Z6935,Z1391,Z1391⟩,(R u112 (R (R Z2503 u110 110) u111 111) 112),Z3595⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z5486,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1591,(R Z7317 u111 111),Z1591,Z1591⟩,(R u117 Z2748 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4072 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z892,Z5560,Z892,Z892⟩,⟨(R u65 Z1703 65),(R (R Z7440 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u78 Z262 78),(R (R Z4467 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1087,Z5794,Z1087,Z1087⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7720 u104 104) u111 111),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u57 Z3011 57)⟩,⟨⟨Z512,Z5019,Z512,Z512⟩,⟨(R u121 Z1277 121),(R Z6666 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2223,Z3357⟩,⟨⟨(R u78 Z699 78),(R Z5310 u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1459,(R Z7079 u111 111),Z1459,Z1459⟩,Z2608,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4217,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,(R (R Z5611 u32 32) u96 96),Z940,Z940⟩,⟨Z1764,Z7514,Z1764,Z1764⟩,(R u57 Z2918 57)⟩,⟨⟨(R u103 Z327 103),Z4602,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1123,(R Z6026 u64 64),Z1123,Z1123⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7773 u111 111),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3076⟩,⟨⟨Z545,(R (R Z5118 u32 32) u96 96),Z545,Z545⟩,⟨Z1327,(R Z6763 u64 64),Z1327,Z1327⟩,(R u112 Z2269 112),Z3470⟩,⟨⟨Z715,(R Z5379 u124 124),Z715,Z715⟩,⟨Z1499,(R (R (R Z7169 u46 46) u64 64) u110 110),Z1499,Z1499⟩,Z2675,Z3750⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4314,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z984 4),(R (R Z5638 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z372 68),Z4731,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1160,(R (R Z6334 u46 46) u110 110),Z1160,Z1160⟩,⟨Z2131,(R (R (R Z7849 u46 46) u110 110) u111 111),Z2131,Z2131⟩,(R Z3205 u110 110)⟩,⟨⟨(R u68 Z586 68),Z5199,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1368,Z6839,Z1368,Z1368⟩,(R (R Z2344 u110 110) u111 111),Z3568⟩,⟨⟨Z742,(R (R Z5441 u32 32) u96 96),Z742,Z742⟩,⟨Z1553,(R Z7254 u111 111),Z1553,Z1553⟩,(R u53 Z2727 53),Z3823⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4398,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1023,Z5682,Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R (R Z7656 u46 46) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1218 120),(R (R Z6517 u46 46) u110 110),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R Z2183 u110 110),(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R u78 Z633 78),(R (R Z5245 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1398,(R (R Z6967 u46 46) u110 110),Z1398,Z1398⟩,(R u57 (R u53 Z2518 53) 57),Z3620⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5506 u124 124),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1595,(R Z7350 u111 111),Z1595,Z1595⟩,(R (R u117 Z2752 117) u119 119),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,(R Z5584 u124 124),Z901,Z901⟩,⟨Z1729,(R (R Z7457 u46 46) u110 110),Z1729,Z1729⟩,(R u53 Z2821 53)⟩,⟨⟨(R u78 Z274 78),Z4490,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1097,Z5806,Z1097,Z1097⟩,⟨(R Z1975 u110 110),(R (R (R Z7729 u46 46) u64 64) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3015 57)⟩,⟨⟨Z523,Z5042,Z523,Z523⟩,⟨Z1290,(R (R (R Z6692 u46 46) u110 110) u111 111),Z1290,Z1290⟩,Z2235,Z3376⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5331,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1471,Z7096,Z1471,Z1471⟩,Z2613,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4254,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z954,(R (R Z5616 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1790 u39 39),Z7523,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z339 4),Z4626,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1127,Z6114,Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R (R (R Z7791 u46 46) u110 110) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1337,(R (R Z6789 u46 46) u110 110),Z1337,Z1337⟩,(R u112 Z2279 112),Z3495⟩,⟨⟨Z719,Z5407,Z719,Z719⟩,⟨Z1509,Z7191,Z1509,Z1509⟩,(R u120 Z2693 120),Z3776⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4330,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z7579,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z389 1),Z4915,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1172,Z6362,Z1172,Z1172⟩,Z2145,(R Z3209 u110 110)⟩,⟨⟨(R u68 Z592 68),Z5216,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1374,(R (R Z6879 u46 46) u110 110),Z1374,Z1374⟩,Z2413,Z3577⟩,⟨⟨Z752,Z5448,Z752,Z752⟩,⟨Z1567,(R (R Z7274 u46 46) u110 110),Z1567,Z1567⟩,(R u53 Z2732 53),Z3837⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4434 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),Z5760,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7691 u104 104),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z461 u14 14),Z4973,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,(R Z6529 u64 64),Z1235,Z1235⟩,(R Z2188 u110 110),(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨Z639,Z5256,Z639,Z639⟩,⟨(R Z1419 u32 32),(R Z6989 u111 111),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3671⟩,⟨⟨(R u1 Z814 1),(R (R Z5511 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,(R Z7359 u111 111),Z1599,Z1599⟩,(R u53 Z2760 53),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4154,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,(R (R Z5590 u32 32) u96 96),Z911,Z911⟩,⟨Z1746,(R (R Z7478 u64 64) u104 104),Z1746,Z1746⟩,(R u120 (R (R Z2906 u104 104) u119 119) 120)⟩,⟨⟨(R Z306 u39 39),Z4506,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1101,Z5823,Z1101,Z1101⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),Z7739,(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,(R u121 Z3039 121)⟩,⟨⟨Z531,(R (R Z5075 u32 32) u96 96),Z531,Z531⟩,⟨Z1305,(R (R (R Z6700 u46 46) u64 64) u110 110),Z1305,Z1305⟩,Z2239,Z3413⟩,⟨⟨Z707,(R (R Z5344 u32 32) u96 96),Z707,Z707⟩,⟨Z1476,Z7126,Z1476,Z1476⟩,Z2635,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4266,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z964,(R (R (R Z5622 u32 32) u96 96) u124 124),Z964,Z964⟩,⟨(R u103 Z1802 103),(R Z7530 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z347 4),Z4674,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1135,(R (R Z6218 u46 46) u110 110),Z1135,Z1135⟩,⟨(R u121 Z2115 121),(R Z7797 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z561 4),Z5157,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1341,Z6796,Z1341,Z1341⟩,Z2308,Z3527⟩,⟨⟨Z723,(R Z5428 u124 124),Z723,Z723⟩,⟨(R u78 Z1532 78),(R (R Z7211 u46 46) u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u120 Z2705 120),Z3784⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4338,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R Z7594 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2946⟩,⟨⟨(R u1 Z404 1),Z4927,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1180 u119 119),(R Z6426 u104 104),(R Z1180 u119 119),(R Z1180 u119 119)⟩,(R Z2159 u46 46),(R Z3233 u64 64)⟩,⟨⟨Z618,Z5233,Z618,Z618⟩,⟨Z1386,(R (R Z6913 u46 46) u110 110),Z1386,Z1386⟩,(R (R Z2426 u39 39) u48 48),Z3589⟩,⟨⟨(R Z756 u111 111),Z5473,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1571,(R (R (R Z7289 u46 46) u64 64) u110 110),Z1571,Z1571⟩,(R u117 Z2739 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4446 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),Z5777,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R Z7699 u104 104),Z1931,Z1931⟩,(R u121 Z2982 121)⟩,⟨⟨(R u78 Z467 78),(R (R Z4982 u32 32) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1253 57),(R (R Z6554 u46 46) u110 110),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2195,Z3325⟩,⟨⟨(R u78 Z680 78),Z5283,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z7005 u46 46) u110 110),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2573,Z3690⟩,⟨⟨(R u65 Z849 65),(R (R Z5516 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1603 u96 96),(R (R (R Z7384 u46 46) u104 104) u110 110),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u120 (R u117 Z2780 117) 120),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27568 ok27568)
