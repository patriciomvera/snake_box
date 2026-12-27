import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s22795 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126456320278586) (lf 155659) (lf 155659)) (node (lf 62125695688721) (lf 6789122476433113088020) (lf 62125695688721) (lf 62125695688721)) (lf 1728707) (lf 8121131109)) (node (node (lf 5435957261) (lf 9298194936729743179822) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 6789194542823244169252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15101305037) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 8486466156383682871372) (lf 1269787) (lf 1269787)) (node (lf 12027664488512367419458) (lf 114361826410556) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 9076870067985174806694) (lf 3277113)) (node (node (lf 1035923583082487970) (lf 15235317828) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 114912724033677) (lf 16175177957) (lf 3506539))) (node (node (node (lf 598057) (lf 131955220676686) (lf 598057) (lf 598057)) (node (lf 12148170899) (lf 8560145015501272629268) (lf 12148170899) (lf 12148170899)) (lf 103367511432038939215151174) (lf 2023543)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (node (lf 16980091067) (lf 11006623780) (lf 16980091067) (lf 16980091067)) (lf 53332690018337) (lf 3227913)) (node (node (lf 12819062935) (lf 9298240000213807661152) (lf 12819062935) (lf 12819062935)) (node (lf 4899528773) (lf 13288325190) (lf 4899528773) (lf 4899528773)) (lf 136905372803303) (lf 3342663)) (node (node (lf 11879653543) (lf 7674485122781442850828) (lf 11879653543) (lf 11879653543)) (lf 52232238784583) (lf 16175194343) (lf 3449251))) (node (node (node (lf 11476770955) (lf 131956697071716) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 107762206408726) (lf 103916265447573) (lf 103916265447573)) (lf 8120901719) (lf 13872496543863466164280)) (node (node (lf 98966248267922) (lf 131955757547606) (lf 98966248267922) (lf 98966248267922)) (node (lf 12819308705) (lf 8560118009296671146032) (lf 12819308705) (lf 12819308705)) (lf 123709823844512) (lf 3162391)) (node (node (lf 15100813465) (lf 1022435872199081998) (lf 15100813465) (lf 15100813465)) (lf 15638012101) (lf 9150666052579047833768) (lf 3424599)) (node (node (lf 11745452171) (lf 8560145011103226118156) (lf 11745452171) (lf 11745452171)) (lf 1712209) (lf 132507192074417) (lf 3506559))) (node (node (node (lf 1215997189231337482) (lf 117659421818926) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 1405189058262794264) (lf 7010591498306157215776) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1117015867454570648) (lf 1040507)) (node (node (lf 2214797333) (lf 8265060181606887161914) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 7010609525898806263864) (lf 13624729795) (lf 13624729795)) (lf 128108474179749) (lf 3227943)) (node (node (lf 6778429477) (lf 124805307940896) (lf 6778429477) (lf 6778429477)) (lf 44535388921869) (lf 1958059) (lf 3391845)) (node (node (lf 97318524510375) (lf 91268994875406) (lf 97318524510375) (lf 97318524510375)) (lf 132505178595473) (lf 811059) (lf 1523770)))) (node (node (node (node (lf 548899) (lf 139650460008506) (lf 548899) (lf 548899)) (node (lf 11879702697) (lf 90169885884436) (lf 11879702697) (lf 11879702697)) (lf 6241853509) (lf 1024117)) (node (node (lf 9731956877) (lf 113261777895476) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 96768029491236) (lf 103916399648923) (lf 103916399648923)) (lf 138553499295948) (lf 115457101795695841518534718)) (node (node (lf 1269907) (lf 9298185946023162839116) (lf 1269907) (lf 1269907)) (node (lf 118211393167559) (lf 127555966140476) (lf 118211393167559) (lf 118211393167559)) (lf 66528037642343) (lf 3440955)) (node (node (lf 1384489) (lf 990906273875329104) (lf 1384489) (lf 1384489)) (lf 121509793800333) (lf 15906676941) (lf 3441009))) (node (node (node (lf 1646737) (lf 125358687682646) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 114359142055956) (lf 1482805) (lf 1482805)) (lf 135804250415303) (lf 8523800679)) (node (node (lf 12013707411) (lf 125358016593996) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 8560081975002093977638) (lf 1564735) (lf 1564735)) (lf 53332555735073) (lf 3178765)) (node (node (lf 104464343318678) (lf 9298276032309361573990) (lf 104464343318678) (lf 104464343318678)) (node (lf 5436416069) (lf 120960238452816) (lf 5436416069) (lf 5436416069)) (lf 136904835915945) (lf 3490125)) (node (node (lf 12416524453) (lf 6493947545257412608012) (lf 12416524453) (lf 12416524453)) (lf 52232104501263) (lf 17114718439) (lf 3375485))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 10067099670) (lf 134702591025301) (lf 134702591025301)) (lf 6510288921) (lf 136905775325369)) (node (node (lf 1252047977019793426) (lf 126458870415456) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12685025441) (lf 8560145030894435418160) (lf 12685025441) (lf 12685025441)) (lf 827491) (lf 3293463)) (node (node (lf 15100813465) (lf 1022405086409916438) (lf 15100813465) (lf 15100813465)) (lf 1663051) (lf 1007725) (lf 3277145)) (node (node (lf 3288686605) (lf 114358605185036) (lf 3288686605) (lf 3288686605)) (lf 62127843434513) (lf 1085498367919587536) (lf 1474612))) (node (node (node (lf 11745239183) (lf 131953073193006) (lf 11745239183) (lf 11745239183)) (node (lf 16711622837) (lf 7305793446681575456800) (lf 16711622837) (lf 16711622837)) (lf 14832787611) (lf 14020088513050675347516)) (node (node (lf 5972959257) (lf 9371864826031473524794) (lf 5972959257) (lf 5972959257)) (node (lf 5167980613) (lf 8560145035292481929272) (lf 5167980613) (lf 5167980613)) (lf 9003056068993060733092) (lf 3375405)) (node (node (lf 125355601207458) (lf 1022413883442593828) (lf 125355601207458) (lf 125355601207458)) (lf 51132727140365) (lf 1071986468854513834) (lf 3539301)) (node (node (lf 131403519221903) (lf 96766553096206) (lf 131403519221903) (lf 131403519221903)) (lf 132506252353737) (lf 2007267) (lf 1835104)))) (node (node (node (node (lf 1597579) (lf 125358016593996) (lf 1597579) (lf 1597579)) (node (lf 132503030849681) (lf 8117360107336654782484) (lf 132503030849681) (lf 132503030849681)) (lf 6241689621) (lf 958517)) (node (node (lf 10805715085) (lf 139650057355316) (lf 10805715085) (lf 10805715085)) (node (lf 846779546229620890) (lf 103365099356196) (lf 846779546229620890) (lf 846779546229620890)) (lf 69825364418639) (lf 17114710206)) (node (node (lf 12550627467) (lf 8412724217184495861838) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044291) (lf 8560181070686570725444) (lf 127008023044291) (lf 127008023044291)) (lf 66527500738633) (lf 3547567)) (node (node (lf 7046766631) (lf 1044959922616074328) (lf 7046766631) (lf 7046766631)) (lf 8117504253868195217548) (lf 8523751535) (lf 3359091))) (node (node (node (lf 109962438312080) (lf 139652339056726) (lf 109962438312080) (lf 109962438312080)) (node (lf 31339638464533) (lf 6789122477532624715798) (lf 31339638464533) (lf 31339638464533)) (lf 135804116066455) (lf 16712130791)) (node (node (lf 14161207443) (lf 139651667968076) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 103365233573926) (lf 1564847) (lf 1564847)) (lf 12986944728738600452128) (lf 3162383)) (node (node (lf 1318945) (lf 1022408384273760268) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 14496284760) (lf 7047094345) (lf 7047094345)) (lf 136904835899593) (lf 3457359)) (node (node (lf 15637881001) (lf 87970325725196) (lf 15637881001) (lf 15637881001)) (lf 131405666967751) (lf 17114718383) (lf 3473789))) (node (node (node (lf 5167489035) (lf 136355548954736) (lf 5167489035) (lf 5167489035)) (node (lf 9002857885867424759956) (lf 103364428267546) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136904298930391) (lf 136904835801273)) (node (node (lf 14429659287) (lf 136354743648356) (lf 14429659287) (lf 14429659287)) (node (lf 104466222547104) (lf 107763951239216) (lf 104466222547104) (lf 104466222547104)) (lf 1859779) (lf 3244315)) (node (node (lf 11208532131) (lf 124804636852246) (lf 11208532131) (lf 11208532131)) (lf 1679563) (lf 614443) (lf 3318163)) (node (node (lf 4093943821) (lf 81373390077966) (lf 4093943821) (lf 4093943821)) (lf 101553901283135817486237712) (lf 1085498367650955440) (lf 117659824472116))) (node (node (node (lf 927837190414786698) (lf 9298077843139431333934) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622809) (lf 108862389141536) (lf 16711622809) (lf 16711622809)) (lf 14765605018) (lf 139104664395965)) (node (node (lf 12416393367) (lf 8412724206189379584058) (lf 12416393367) (lf 12416393367)) (node (lf 125907840311491) (lf 12348801080) (lf 125907840311491) (lf 125907840311491)) (lf 108203214782563847118798918) (lf 3309873)) (node (node (lf 1368103) (lf 1022435873809694758) (lf 1368103) (lf 1368103)) (lf 100344827939109294114947084) (lf 7584194637) (lf 3178857)) (node (node (lf 7010555477762724118670) (lf 108861181181966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8855378520966094717072) (lf 2023635) (lf 2031736)))) (node (node (node (node (lf 106663500726410) (lf 138552156323916) (lf 106663500726410) (lf 106663500726410)) (node (lf 1466419) (lf 101165002326036) (lf 1466419) (lf 1466419)) (lf 52232775721031) (lf 16980549861)) (node (node (lf 14027071633) (lf 8855446060660679245876) (lf 14027071633) (lf 14027071633)) (node (lf 68723570860085) (lf 104464611000356) (lf 68723570860085) (lf 68723570860085)) (lf 53332690051161) (lf 3514795)) (node (node (lf 10805764239) (lf 9372081009808703979598) (lf 10805764239) (lf 10805764239)) (node (lf 1035945575462789314) (lf 120959433146436) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 108807751456828358694338600) (lf 3293509)) (node (node (lf 3825606697) (lf 1859678) (lf 3825606697) (lf 3825606697)) (lf 8707854109071898083468) (lf 7449927759) (lf 3252619))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740197) (lf 96767089967126) (lf 101716973740197) (lf 101716973740197)) (lf 1108004270018969750) (lf 16577781975)) (node (node (lf 1220629) (lf 138552290541646) (lf 1220629) (lf 1220629)) (node (lf 12819341497) (lf 114360350015526) (lf 12819341497) (lf 12819341497)) (lf 123709890896033) (lf 3326223)) (node (node (lf 158336117121040) (lf 15234859020) (lf 158336117121040) (lf 158336117121040)) (lf 14564270279) (lf 9150666052579048063176) (lf 3260753)) (node (node (lf 3959808043) (lf 8117360102938608271372) (lf 3959808043) (lf 3959808043)) (lf 8781587041621250719886) (lf 62129454063665) (lf 3383707))) (node (node (node (lf 112159850864778) (lf 139654620758136) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515577) (lf 90170691190816) (lf 1515577) (lf 1515577)) (lf 136904298930377) (lf 9187586568371679461560)) (node (node (lf 1677910037) (lf 138554572243056) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 118759067680816) (lf 4765294659) (lf 4765294659)) (lf 107598678076773038304280644) (lf 3244321)) (node (node (lf 12013854883) (lf 1022425977802244128) (lf 12013854883) (lf 12013854883)) (lf 13893197963) (lf 1941707) (lf 3473761)) (node (node (lf 26941189316623) (lf 87970459942926) (lf 26941189316623) (lf 26941189316623)) (lf 132505178595533) (lf 958515) (lf 131953475846196))) (node (node (node (lf 3288473615) (lf 9371873826633658515502) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399003) (lf 10738188320) (lf 34638710399003) (lf 34638710399003)) (lf 6510321741) (lf 139104597278908)) (node (node (lf 14563877013) (lf 8412643151291691417676) (lf 14563877013) (lf 14563877013)) (node (lf 125358017413317) (lf 8560145037491505184828) (lf 125358017413317) (lf 125358017413317)) (lf 9076870068535266394310) (lf 3522869)) (node (node (lf 96218610196643) (lf 15235153968) (lf 96218610196643) (lf 96218610196643)) (lf 121509793849541) (lf 893029) (lf 3359083)) (node (node (lf 8781505959783715618958) (lf 5903633724897170210836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 712787) (lf 1728691) (lf 113262180548666))))) (node (node (node (node (node (lf 286731) (lf 131953878499386) (lf 286731) (lf 286731)) (node (lf 7583703081) (lf 7010483405318030360596) (lf 7583703081) (lf 7583703081)) (lf 1728659) (lf 991349)) (node (node (lf 3288604689) (lf 9298239972726016966702) (lf 3288604689) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 7010555471708161441828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16980386013) (lf 14093884496544902529086)) (node (node (lf 1270046982567772170) (lf 8412724216084984234060) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12027736546106405347394) (lf 118759872987196) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1908841) (lf 3309881)) (node (node (lf 126455112851618) (lf 1022435875957178438) (lf 126455112851618) (lf 126455112851618)) (lf 130306960662733) (lf 16980517101) (lf 3285391))) (node (node (node (lf 1188989886728962064) (lf 136353267253326) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12550824099) (lf 104463537258516) (lf 12550824099) (lf 12550824099)) (lf 103367511405016791359471638) (lf 8523817079)) (node (node (lf 1812127763) (lf 113263388508236) (lf 1812127763) (lf 1812127763)) (node (lf 139100906021045) (lf 127554355527716) (lf 139100906021045) (lf 139100906021045)) (lf 53332689952801) (lf 3260681)) (node (node (lf 12819062927) (lf 9372026976508780085344) (lf 12819062927) (lf 12819062927)) (node (lf 5436416071) (lf 127556637229126) (lf 5436416071) (lf 5436416071)) (lf 132506789404873) (lf 3375437)) (node (node (lf 12416524455) (lf 78074720927756) (lf 12416524455) (lf 12416524455)) (lf 61028331806791) (lf 17114734831) (lf 3473785))) (node (node (node (lf 13624254603) (lf 136354743648356) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 108861718052886) (lf 134702859493557) (lf 134702859493557)) (lf 66526963769431) (lf 13872496543863466033208)) (node (node (lf 12080816274) (lf 136353804124246) (lf 12080816274) (lf 12080816274)) (node (lf 12819243169) (lf 101166881374256) (lf 12819243169) (lf 12819243169)) (lf 123709823778976) (lf 3211543)) (node (node (lf 1319057) (lf 15234875406) (lf 1319057) (lf 1319057)) (lf 14564335817) (lf 9150666052578913616040) (lf 3473751)) (node (node (lf 12550758563) (lf 104463000387596) (lf 12550758563) (lf 12550758563)) (lf 53331750412365) (lf 132507191877809) (lf 98967723868206))) (node (node (node (lf 1216014781417381898) (lf 123156980039726) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 11511308765289616048152) (lf 101165807632416) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1117012018962432152) (lf 1007675)) (node (node (lf 3825410069) (lf 8412634134196832010298) (lf 3825410069) (lf 3825410069)) (node (lf 14161600707) (lf 103366441533496) (lf 14161600707) (lf 14161600707)) (lf 9003074085041039229124) (lf 3260711)) (node (node (lf 99517145063587) (lf 1044959918857977888) (lf 99517145063587) (lf 99517145063587)) (lf 42336231399437) (lf 1859787) (lf 3424613)) (node (node (lf 97318524510351) (lf 6936768483318561112078) (lf 97318524510351) (lf 97318524510351)) (lf 132505178579145) (lf 679987) (lf 1671244)))) (node (node (node (node (lf 1161964990027153418) (lf 113263388508236) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 132503030849705) (lf 7010510426915794632724) (lf 132503030849705) (lf 132503030849705)) (lf 6241853461) (lf 8389566517)) (node (node (lf 10805715087) (lf 117659824472116) (lf 10805715087) (lf 10805715087)) (node (lf 855787295844221098) (lf 7010591500505180471332) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332690001999) (lf 17114775790)) (node (node (lf 1269899) (lf 9298194953222417596492) (lf 1269899) (lf 1269899)) (node (lf 127008023060679) (lf 107764890763326) (lf 127008023060679) (lf 127008023060679)) (lf 62129454243881) (lf 3473723)) (node (node (lf 2751782949) (lf 15235416144) (lf 2751782949) (lf 2751782949)) (lf 130305886822541) (lf 16980484301) (lf 3457393))) (node (node (node (lf 1384601) (lf 126458199326806) (lf 1384601) (lf 1384601)) (node (lf 31339638579221) (lf 120956211920916) (lf 31339638579221) (lf 31339638579221)) (lf 119311441649815) (lf 8523800663)) (node (node (lf 14161191059) (lf 126457528238156) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705583) (lf 96768163708966) (lf 69823216705583) (lf 69823216705583)) (lf 53332287299617) (lf 3195149)) (node (node (lf 104464343318670) (lf 9372081028500401651824) (lf 104464343318670) (lf 104464343318670)) (node (lf 5973286981) (lf 13959413840) (lf 5973286981) (lf 5973286981)) (lf 136905372803301) (lf 3359055)) (node (node (lf 15637749925) (lf 84671790792716) (lf 15637749925) (lf 15637749925)) (lf 100949364644900102929465414) (lf 16040911055) (lf 3391869))) (node (node (node (lf 13624369291) (lf 136354877866086) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460757) (lf 127553416003606) (lf 134702859460757) (lf 134702859460757)) (lf 8120901657) (lf 136905641238745)) (node (node (lf 1252047977019793426) (lf 131956428636256) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12416589985) (lf 104465416306736) (lf 12416589985) (lf 12416589985)) (lf 843875) (lf 3326231)) (node (node (lf 15100813457) (lf 1022425977131155478) (lf 15100813457) (lf 15100813457)) (lf 5302231115) (lf 892971) (lf 3342681)) (node (node (lf 4094042149) (lf 120955675049996) (lf 4094042149) (lf 4094042149)) (lf 62127843418185) (lf 1085498367919587504) (lf 102266661453876))) (node (node (node (lf 13892722831) (lf 138550143057966) (lf 13892722831) (lf 13892722831)) (node (lf 136901614280873) (lf 8560172043696106668064) (lf 136901614280873) (lf 136901614280873)) (lf 14832722075) (lf 14020088513050675216444)) (node (node (lf 5973155865) (lf 8265069188806141919290) (lf 5973155865) (lf 5973155865)) (node (lf 6778593349) (lf 104465953177656) (lf 6778593349) (lf 6778593349)) (lf 9003074083391570215076) (lf 3440941)) (node (node (lf 1026919682362613922) (lf 1022425978070679588) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 59928820162573) (lf 1941613) (lf 3359079)) (node (node (lf 105015105904783) (lf 103363622961166) (lf 105015105904783) (lf 105015105904783)) (lf 132506252353681) (lf 2007251) (lf 1867876)))) (node (node (node (node (lf 1335443) (lf 126457528238156) (lf 1335443) (lf 1335443)) (node (lf 16174686377) (lf 96766955749396) (lf 16174686377) (lf 16174686377)) (lf 12544308438262711205956) (lf 16980582645)) (node (node (lf 11879456909) (lf 8265060178308352278580) (lf 11879456909) (lf 11879456909)) (node (lf 855786745484361882) (lf 7231979450987862016036) (lf 855786745484361882) (lf 855786745484361882)) (lf 1576312652513853518) (lf 140204243271870)) (node (node (lf 10805797015) (lf 9298185947122674466894) (lf 10805797015) (lf 10805797015)) (node (lf 127008023109831) (lf 108864805060676) (lf 127008023109831) (lf 127008023109831)) (lf 66527500738601) (lf 3178821)) (node (node (lf 3288670245) (lf 14496325720) (lf 3288670245) (lf 3288670245)) (lf 8707800064226900869260) (lf 7584211023) (lf 3424627))) (node (node (node (lf 1138699) (lf 125359358771296) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 87970996813846) (lf 33538661720085) (lf 33538661720085)) (lf 1108004270019068102) (lf 16712130775)) (node (node (lf 12013756563) (lf 123159127523406) (lf 12013756563) (lf 12013756563)) (node (lf 17114325167) (lf 7231979452087373643814) (lf 17114325167) (lf 17114325167)) (lf 12986944727638820388896) (lf 3211535)) (node (node (lf 158331889188880) (lf 1022425976460066828) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047159881) (lf 14764720220) (lf 7047159881) (lf 7047159881)) (lf 136904835899561) (lf 3178833)) (node (node (lf 1400875) (lf 7010501415318493364236) (lf 1400875) (lf 1400875)) (lf 114912858267791) (lf 16040714415) (lf 3506557))) (node (node (node (lf 1207006482650996746) (lf 138554572243056) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 9002839869819446395028) (lf 114359544709146) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123709622509721) (lf 1121531563521933528)) (node (node (lf 14429642899) (lf 136354877866086) (lf 14429642899) (lf 14429642899)) (node (lf 104465954111648) (lf 8560181059691454447664) (lf 104465954111648) (lf 104465954111648)) (lf 1859747) (lf 3277083)) (node (node (lf 11476967587) (lf 1044959918186889238) (lf 11476967587) (lf 11476967587)) (lf 13758980235) (lf 109412288176133264657432618) (lf 3342687)) (node (node (lf 11068532865974057386020) (lf 82472901722126) (lf 11068532865974057386020) (lf 11068532865974057386020)) (lf 101553901350691461298454544) (lf 1085497268139327664) (lf 123157382692916))) (node (node (node (lf 1187857) (lf 8265069182209072152622) (lf 1187857) (lf 1187857)) (node (lf 1116994424494424216) (lf 114359947362336) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 120960373571738) (lf 139104127525053)) (node (node (lf 14563877015) (lf 8855446063959214129210) (lf 14563877015) (lf 14563877015)) (node (lf 112163609419970) (lf 127555697705016) (lf 112163609419970) (lf 112163609419970)) (lf 108203214782563847118798886) (lf 3375413)) (node (node (lf 56628003282983) (lf 1022424879364341808) (lf 56628003282983) (lf 56628003282983)) (lf 100344827939109294114897932) (lf 925805) (lf 3211625)) (node (node (lf 8781505959783715651750) (lf 114358739402766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8855446076609906966672) (lf 2023603) (lf 2064508)))) (node (node (node (node (lf 204817) (lf 139651667968076) (lf 204817) (lf 204817)) (node (lf 3959857203) (lf 7010609506107596963860) (lf 3959857203) (lf 3959857203)) (lf 52232775720983) (lf 16980549813)) (node (node (lf 14027202705) (lf 112162668904506) (lf 14027202705) (lf 14027202705)) (node (lf 8389107771) (lf 7674728330355460833316) (lf 8389107771) (lf 8389107771)) (lf 53332690051153) (lf 3383707)) (node (node (lf 12819112087) (lf 8486529212276024311894) (lf 12819112087) (lf 12819112087)) (node (lf 1035945575865450695) (lf 13154107460) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 108807751488355205353373736) (lf 3162439)) (node (node (lf 7046832169) (lf 15571116136) (lf 7046832169) (lf 7046832169)) (lf 1695823) (lf 8523735119) (lf 3375481))) (node (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740181) (lf 101165136543766) (lf 101716973740181) (lf 101716973740181)) (lf 1108003719927611542) (lf 2039929)) (node (node (lf 1243022086067363858) (lf 123159664394326) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12819341489) (lf 120957419880486) (lf 12819341489) (lf 12819341489)) (lf 123709622460577) (lf 3195157)) (node (node (lf 1297089471455625232) (lf 1022405085873045518) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 15638012103) (lf 9150666052579048063144) (lf 3342673)) (node (node (lf 3959775267) (lf 96766418878476) (lf 3959775267) (lf 3959775267)) (lf 1071971074416656526) (lf 13577312605488510992464) (lf 3408255))) (node (node (node (lf 13691363466) (lf 139654889193596) (lf 13691363466) (lf 13691363466)) (node (lf 66524279119913) (lf 7010510433512864399392) (lf 66524279119913) (lf 66524279119913)) (lf 136904298930329) (lf 1121531562716496056)) (node (node (lf 2214797335) (lf 139654083887216) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 120958090969136) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280612) (lf 3277089)) (node (node (lf 12013887651) (lf 1022431475360464928) (lf 12013887651) (lf 12013887651)) (lf 1663171) (lf 1941675) (lf 3490145)) (node (node (lf 34637904994319) (lf 7010501416418004992014) (lf 34637904994319) (lf 34637904994319)) (lf 123709085573321) (lf 974947) (lf 136351522422836))) (node (node (node (lf 5435957263) (lf 8855446057362144362542) (lf 5435957263) (lf 5435957263)) (node (lf 34638576115755) (lf 127554087092256) (lf 34638576115755) (lf 34638576115755)) (lf 8389402717) (lf 139104060407996)) (node (node (lf 12416458905) (lf 9150512914241415659596) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 104466221613116) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3178809)) (node (node (lf 127005338443943) (lf 15235219512) (lf 127005338443943) (lf 127005338443943)) (lf 112713566560397) (lf 8389501005) (lf 3391851)) (node (node (lf 8781505959233624260750) (lf 6789077440436839301140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761491) (lf 1108019663920054450) (lf 117660227125306))))) (node (node (node (node (node (lf 548875) (lf 136351925076026) (lf 548875) (lf 548875)) (node (lf 7583703057) (lf 87970862596116) (lf 7583703057) (lf 7583703057)) (lf 5973368901) (lf 8121131061)) (node (node (lf 5436088337) (lf 102266661453876) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 7674638258362913259556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16980353229) (lf 14093884496544902398014)) (node (node (lf 155032951603210) (lf 8486511192379956658252) (lf 155032951603210) (lf 155032951603210)) (node (lf 12027736550504451858498) (lf 120958896275516) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 62129454243941) (lf 3359035)) (node (node (lf 126455515512999) (lf 124807858077766) (lf 126455515512999) (lf 126455515512999)) (lf 121510062301325) (lf 16175177933) (lf 3375473))) (node (node (node (lf 1253521) (lf 138552290541646) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 107762072190996) (lf 12550824083) (lf 12550824083)) (lf 119311441748167) (lf 8121147495)) (node (node (lf 10134659219) (lf 117661435084876) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 6789194543922755797030) (lf 16980091061) (lf 16980091061)) (lf 53332555800657) (lf 3293449)) (node (node (lf 12819030159) (lf 9298194966416557129828) (lf 12819030159) (lf 12819030159)) (node (lf 5973286983) (lf 118761215164496) (lf 5973286983) (lf 5973286983)) (lf 132506789404841) (lf 3391821)) (node (node (lf 15637749927) (lf 81373255860236) (lf 15637749927) (lf 15637749927)) (lf 44535523106831) (lf 16175194319) (lf 3187075))) (node (node (node (lf 10403045515) (lf 138553766936676) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 114359276273686) (lf 101716973625493) (lf 101716973625493)) (lf 6510288969) (lf 136905775456473)) (node (node (lf 12080840853) (lf 138552827412566) (lf 12080840853) (lf 12080840853)) (node (lf 12685090993) (lf 103365904662576) (lf 12685090993) (lf 12685090993)) (lf 123709555343520) (lf 3227927)) (node (node (lf 15100813457) (lf 1022413882368851988) (lf 15100813457) (lf 15100813457)) (lf 15638077641) (lf 909421) (lf 3178841)) (node (node (lf 12550758539) (lf 107761535320076) (lf 12550758539) (lf 12550758539)) (lf 62127843434573) (lf 132507057660081) (lf 1425454))) (node (node (node (lf 9961593105863934074890) (lf 125356003328046) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416622761) (lf 7010609512704666730528) (lf 12416622761) (lf 12416622761)) (lf 9150593986187843141784) (lf 2072701)) (node (node (lf 5972893717) (lf 8855355991966666555450) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 7231979461982978293816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9003074085041039229092) (lf 3309863)) (node (node (lf 125906229436579) (lf 15235022880) (lf 125906229436579) (lf 125906229436579)) (lf 51132727140421) (lf 1859755) (lf 3457381)) (node (node (lf 97318524477583) (lf 7674638246268285353998) (lf 97318524477583) (lf 97318524477583)) (lf 132506252353741) (lf 111830139851395718072385586) (lf 1687630)))) (node (node (node (node (lf 1204363) (lf 117661435084876) (lf 1204363) (lf 1204363)) (node (lf 11879702673) (lf 91269397528596) (lf 11879702673) (lf 11879702673)) (lf 5973254165) (lf 958565)) (node (node (lf 11879456911) (lf 123157382692916) (lf 11879456911) (lf 11879456911)) (node (lf 855787295844221082) (lf 8560118002699601379364) (lf 855787295844221082) (lf 855787295844221082)) (lf 69825498701911) (lf 140204243271870)) (node (node (lf 1532059) (lf 9298239989218691383372) (lf 1532059) (lf 1532059)) (node (lf 118211393151171) (lf 114361960628286) (lf 118211393151171) (lf 118211393151171)) (lf 66527500754985) (lf 3522875)) (node (node (lf 3288670247) (lf 1022438076188426328) (lf 3288670247) (lf 3288670247)) (lf 130306960629901) (lf 1957999) (lf 3482023))) (node (node (node (lf 1646745) (lf 136353804124246) (lf 1646745) (lf 1646745)) (node (lf 33538930286629) (lf 9932881940) (lf 33538930286629) (lf 33538930286629)) (lf 135804250415255) (lf 7986798679)) (node (node (lf 10403111059) (lf 131955086458956) (lf 10403111059) (lf 10403111059)) (node (lf 12819325103) (lf 8560118003799113007142) (lf 12819325103) (lf 12819325103)) (lf 12986944728738600517712) (lf 3244301)) (node (node (lf 104464343285902) (lf 1022395190134030348) (lf 104464343285902) (lf 104464343285902)) (node (lf 7047028805) (lf 127557308317776) (lf 7047028805) (lf 7047028805)) (lf 132506789388489) (lf 3408207)) (node (node (lf 12416589993) (lf 6493974566855176880140) (lf 12416589993) (lf 12416589993)) (lf 100949364581849158054887438) (lf 16040911023) (lf 3416479))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 90170288537626) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 103972048137830297584074776) (lf 136905641238713)) (node (node (lf 152837887819799) (lf 139653010145376) (lf 152837887819799) (lf 152837887819799)) (node (lf 104466222612656) (lf 7305793455477668479024) (lf 104466222612656) (lf 104466222612656)) (lf 1876195) (lf 3162395)) (node (node (lf 1335331) (lf 1022435872735952918) (lf 1335331) (lf 1335331)) (lf 13893214411) (lf 909387) (lf 3244383)) (node (node (lf 3288637453) (lf 9396011020) (lf 3288637453) (lf 3288637453)) (lf 62128917192781) (lf 8892402629997261095088) (lf 112162266251316))) (node (node (node (lf 113811198697611) (lf 7600977388355065577518) (lf 113811198697611) (lf 113811198697611)) (node (lf 136901614280857) (lf 107762877497376) (lf 136901614280857) (lf 136901614280857)) (lf 14765670602) (lf 14020088513050138345532)) (node (node (lf 10268893333) (lf 8855364999165921312826) (lf 10268893333) (lf 10268893333)) (node (lf 6778626117) (lf 114361557975096) (lf 6778626117) (lf 6778626117)) (lf 1892455) (lf 3457325)) (node (node (lf 125356406513826) (lf 15235055652) (lf 125356406513826) (lf 125356406513826)) (lf 51132458639373) (lf 7584194661) (lf 3424615)) (node (node (lf 131403384938639) (lf 104463134605326) (lf 131403384938639) (lf 131403384938639)) (lf 8855446076609906966728) (lf 2007219) (lf 1884262)))) (node (node (node (node (lf 1597587) (lf 131955086458956) (lf 1597587) (lf 1597587)) (node (lf 16174686353) (lf 7010591491709087449108) (lf 16174686353) (lf 16174686353)) (lf 12544308438262711205908) (lf 16712114405)) (node (node (lf 14026940557) (lf 8412634130898297126964) (lf 14026940557) (lf 14026940557)) (node (lf 1548349) (lf 7674701308757696561188) (lf 1548349) (lf 1548349)) (lf 12913288357932668993614) (lf 3195139)) (node (node (lf 10805797007) (lf 9298194954321929224270) (lf 10805797007) (lf 10805797007)) (node (lf 963883583378350274) (lf 114362363281476) (lf 963883583378350274) (lf 963883583378350274)) (lf 66528037642281) (lf 3195205)) (node (node (lf 3825541157) (lf 15235481688) (lf 3825541157) (lf 3825541157)) (lf 8707854109071898132620) (lf 7584210991) (lf 3473779))) (node (node (node (lf 1006739467) (lf 126458870415456) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 91269531746326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 972895731106496662) (lf 17114783975)) (node (node (lf 14161240211) (lf 126457662455886) (lf 14161240211) (lf 14161240211)) (node (lf 2089151) (lf 8560145025396877279270) (lf 2089151) (lf 2089151)) (lf 123709890961617) (lf 3244303)) (node (node (lf 1297089471455625232) (lf 1022431474018287628) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490512069) (lf 127558113624156) (lf 13490512069) (lf 13490512069)) (lf 136905372803273) (lf 3211601)) (node (node (lf 385067) (lf 90169349013516) (lf 385067) (lf 385067)) (lf 1071971074416656582) (lf 9372026984762097385646) (lf 3539325))) (node (node (node (lf 112709673787531) (lf 139654083887216) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857884217955877012) (lf 127553684439066) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136903762043081) (lf 1121531563521933496)) (node (node (lf 117657945956498) (lf 138553901154406) (lf 117657945956498) (lf 117657945956498)) (node (lf 103366442483872) (lf 108863462883376) (lf 103366442483872) (lf 103366442483872)) (lf 1876069) (lf 3178785)) (node (node (lf 12013838499) (lf 1022408385615937568) (lf 12013838499) (lf 12013838499)) (lf 13893198019) (lf 1958125) (lf 3375457)) (node (node (lf 1433647) (lf 6493974567954688507918) (lf 1433647) (lf 1433647)) (lf 101553901350691461164236816) (lf 974965) (lf 125356405981236))) (node (node (node (lf 1140973581) (lf 8855364992568851546158) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 118757993938976) (lf 1531963) (lf 1531963)) (lf 14094516378) (lf 139104597410012)) (node (node (lf 10805780629) (lf 9298185936127558189114) (lf 10805780629) (lf 10805780629)) (node (lf 1026932878649893058) (lf 7674701321951836094524) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 131407277777095) (lf 3424565)) (node (node (lf 1324083581899038754) (lf 1022431476434206768) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 114912724082885) (lf 8389501029) (lf 3228009)) (node (node (lf 8781442908838841073806) (lf 9530228750) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 8855446076609906933904) (lf 1859795) (lf 2080894)))) (node (node (node (node (lf 335889) (lf 117661569302606) (lf 335889) (lf 335889)) (node (lf 12550840499) (lf 103364025614356) (lf 12550840499) (lf 12550840499)) (lf 48934106488855) (lf 16443547829)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 8389107765) (lf 114360215797796) (lf 8389107765) (lf 8389107765)) (lf 53332690051105) (lf 3178761)) (node (node (lf 12819112079) (lf 8486529217773582450784) (lf 12819112079) (lf 12819112079)) (node (lf 1035945575865442498) (lf 127556503011396) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132506789404901) (lf 3227975)) (node (node (lf 7046897705) (lf 5903597691702104670220) (lf 7046897705) (lf 7046897705)) (lf 44535523139655) (lf 8523735087) (lf 3408249))) (node (node (node (lf 9597722763) (lf 139653010145376) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 103364159832086) (lf 103915996995749) (lf 103915996995749)) (lf 1777753) (lf 66527500640313)) (node (node (lf 98966248267922) (lf 125358687682646) (lf 98966248267922) (lf 98966248267922)) (node (lf 12819341473) (lf 11140841510) (lf 12819341473) (lf 12819341473)) (lf 123709823844560) (lf 3227925)) (node (node (lf 1297089471455625232) (lf 1022413881966198798) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 14027399365) (lf 8855486620552901755048) (lf 3424597)) (node (node (lf 11745452195) (lf 103363488743436) (lf 11745452195) (lf 11745452195)) (lf 1071971074416623758) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 13691388045) (lf 112161863598126) (lf 13691388045) (lf 13691388045)) (node (lf 1405154423310975000) (lf 7674638256163890004000) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1117015867454570696) (lf 1121530463204868280)) (node (node (lf 3825410071) (lf 7600977394952135344186) (lf 3825410071) (lf 3825410071)) (node (lf 13624713411) (lf 11811930160) (lf 13624713411) (lf 13624713411)) (lf 107598678076771388835266596) (lf 3326241)) (node (node (lf 8338730055520019054755) (lf 1022435873407041568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663115) (lf 1958115) (lf 3514795)) (node (node (lf 34637770711055) (lf 90169483231246) (lf 34637770711055) (lf 34637770711055)) (lf 132506252353743) (lf 974931) (lf 138550545711156))) (node (node (node (lf 2214731789) (lf 9298185929530488422446) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 7010510435711887654948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 68725987057741) (lf 1139544861982818492)) (node (node (lf 14563942553) (lf 9298086866831360507980) (lf 14563942553) (lf 14563942553)) (node (lf 56630151028807) (lf 107764756545596) (lf 56630151028807) (lf 56630151028807)) (lf 8781695141208057757862) (lf 3211577)) (node (node (lf 127005338427555) (lf 12617277500) (lf 127005338427555) (lf 127005338427555)) (lf 121509793849485) (lf 1024109) (lf 3441003)) (node (node (lf 1450033) (lf 82473304375316) (lf 1450033) (lf 1450033)) (lf 14430134467) (lf 2007157) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (node (lf 11216124826914795094032) (lf 7010501419716539875348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 5973368853) (lf 8389566565)) (node (node (lf 5436219409) (lf 112162266251316) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559963) (lf 8560081973902582349860) (lf 105016045559963) (lf 105016045559963)) (lf 139103322218701) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 8855446073854818779212) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854519879) (lf 12617236540) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 66527500755045) (lf 3391803)) (node (node (lf 126455515504802) (lf 1044959921408114758) (lf 126455515504802) (lf 126455515504802)) (lf 130306155323533) (lf 16980484325) (lf 3408241))) (node (node (node (lf 1384593) (lf 139651802185806) (lf 1384593) (lf 1384593)) (node (lf 837768498751226002) (lf 108861583835156) (lf 837768498751226002) (lf 837768498751226002)) (lf 119311441748119) (lf 8121147479)) (node (node (lf 10403094675) (lf 123158993305676) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198964) (lf 6936768496512700645414) (lf 138551150198964) (lf 138551150198964)) (lf 53332555800609) (lf 3326217)) (node (node (lf 87971266216078) (lf 9298276031209849946212) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047028807) (lf 990906273539784784) (lf 7047028807) (lf 7047028807)) (lf 136904835915977) (lf 3457357)) (node (node (lf 11879653541) (lf 82472767504396) (lf 11879653541) (lf 11879653541)) (lf 52232238784527) (lf 16175194287) (lf 3219847))) (node (node (node (lf 13624270987) (lf 139653278580836) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 120956346138646) (lf 134702591025317) (lf 134702591025317)) (lf 8120967257) (lf 136905775456441)) (node (node (lf 152833727062034) (lf 125359358771296) (lf 152833727062034) (lf 152833727062034)) (node (lf 12685090977) (lf 7231979457584931782704) (lf 12685090977) (lf 12685090977)) (lf 1013430876934635680) (lf 3277079)) (node (node (lf 1843361) (lf 15234924564) (lf 1843361) (lf 1843361)) (lf 15638143177) (lf 893027) (lf 3227993)) (node (node (lf 837765199679471754) (lf 108861046964236) (lf 837765199679471754) (lf 837765199679471754)) (lf 62128917192783) (lf 132506789224625) (lf 126455514972206))) (node (node (node (lf 1216014783430647818) (lf 126455514972206) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 12416622745) (lf 103364830920736) (lf 12416622745) (lf 12416622745)) (lf 1117015867454455960) (lf 14020088513050675347548)) (node (node (lf 3825475609) (lf 9298077849736501100602) (lf 3825475609) (lf 3825475609)) (node (lf 1613893) (lf 7674701319752812838968) (lf 1613893) (lf 1613893)) (lf 8707908163813707907236) (lf 3326247)) (node (node (lf 98967322140834) (lf 1022408385884373028) (lf 98967322140834) (lf 98967322140834)) (lf 44535388872717) (lf 1663147) (lf 3506533)) (node (node (lf 131403519221927) (lf 8117360104038119899150) (lf 131403519221927) (lf 131403519221927)) (lf 132505178579089) (lf 2023669) (lf 1753174)))) (node (node (node (node (lf 1335435) (lf 123158993305676) (lf 1335435) (lf 1335435)) (node (lf 16174686383) (lf 7674638249566820237332) (lf 16174686383) (lf 16174686383)) (lf 7852466197) (lf 7852564533)) (node (node (lf 14026940559) (lf 126455917625396) (lf 14026940559) (lf 14026940559)) (node (lf 855787295844155546) (lf 7010609514903689986084) (lf 855787295844155546) (lf 855787295844155546)) (lf 69825498701903) (lf 17114775742)) (node (node (lf 12550627475) (lf 9372026965513663807564) (lf 12550627475) (lf 12550627475)) (node (lf 127007486173379) (lf 12751454270) (lf 127007486173379) (lf 127007486173379)) (lf 66528037642341) (lf 3350935)) (node (node (lf 3825541159) (lf 124809066037336) (lf 3825541159) (lf 3825541159)) (lf 8707854109071898132676) (lf 7584211047) (lf 3506545))) (node (node (node (lf 1646761) (lf 138552827412566) (lf 1646761) (lf 1646761)) (node (lf 33538930286613) (lf 127553281785876) (lf 33538930286613) (lf 33538930286613)) (lf 118211661586583) (lf 17114800375)) (node (node (lf 12013723795) (lf 138552156323916) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 101166210285606) (lf 1564859) (lf 1564859)) (lf 12986944728738600517664) (lf 3326221)) (node (node (lf 104463940632718) (lf 1022407284762116108) (lf 104463940632718) (lf 104463940632718)) (node (lf 5973352521) (lf 120960775323736) (lf 5973352521) (lf 5973352521)) (lf 132506789388457) (lf 3440975)) (node (node (lf 15637815465) (lf 7674566187574735667212) (lf 15637815465) (lf 15637815465)) (lf 100949364644900102929465358) (lf 17114718415) (lf 3441021))) (node (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 96767358402586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622509769) (lf 136905641107641)) (node (node (lf 152837887811602) (lf 126459138850916) (lf 152837887811602) (lf 152837887811602)) (node (lf 104466222612640) (lf 8560172052492199690288) (lf 104466222612640) (lf 104466222612640)) (lf 1892579) (lf 3195163)) (node (node (lf 2617548835) (lf 1022438071759241238) (lf 2617548835) (lf 2617548835)) (lf 13758980291) (lf 811051) (lf 3277151)) (node (node (lf 4094042125) (lf 127552744914956) (lf 4094042125) (lf 4094042125)) (lf 101553310987325458780586000) (lf 1085498367919390896) (lf 113261777895476))) (node (node (node (lf 13892968591) (lf 8265060175009817395246) (lf 13892968591) (lf 13892968591)) (node (lf 16711622825) (lf 8560181050895361425440) (lf 16711622825) (lf 16711622825)) (lf 14765670554) (lf 114852565098911132447113276)) (node (node (lf 10805780631) (lf 9298086856935755857978) (lf 10805780631) (lf 10805780631)) (node (lf 11953940561512800755778) (lf 120958627840056) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 57731273252903) (lf 3457327)) (node (node (lf 125356406538405) (lf 1022424878693253158) (lf 125356406538405) (lf 125356406538405)) (lf 100344827939109294114947140) (lf 8389533805) (lf 3457383)) (node (node (lf 131404458745999) (lf 107761669537806) (lf 131404458745999) (lf 131404458745999)) (lf 8265082710607389065360) (lf 2023651) (lf 1966192)))) (node (node (node (node (lf 1597603) (lf 136353133035596) (lf 1597603) (lf 1597603)) (node (lf 1080961229026295952) (lf 7674674278363839266836) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1761367) (lf 16712114357)) (node (node (lf 11879587985) (lf 8412724202890844700724) (lf 11879587985) (lf 11879587985)) (node (lf 4094124085) (lf 8560145024297365651492) (lf 4094124085) (lf 4094124085)) (lf 1843297) (lf 3416479)) (node (node (lf 12819112091) (lf 9298239990318203011150) (lf 12819112091) (lf 12819112091)) (node (lf 1035941177416278210) (lf 990899676470018116) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 108807456308923179341512744) (lf 3227973)) (node (node (lf 7046766629) (lf 15235514460) (lf 7046766629) (lf 7046766629)) (lf 8707854107422429315212) (lf 8523735143) (lf 3539315))) (node (node (node (lf 1812045835) (lf 131956428636256) (lf 1812045835) (lf 1812045835)) (node (lf 103916265447603) (lf 8117360108436166410262) (lf 103916265447603) (lf 103916265447603)) (lf 1108004270019068054) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 131955220676686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 104464745218086) (lf 17114325179) (lf 17114325179)) (lf 123709890961569) (lf 3260687)) (node (node (lf 158336117121048) (lf 1044959917515800588) (lf 158336117121048) (lf 158336117121048)) (node (lf 14027399367) (lf 15570108510) (lf 14027399367) (lf 14027399367)) (lf 136905372803241) (lf 3244369)) (node (node (lf 483371) (lf 7674638245168773726220) (lf 483371) (lf 483371)) (lf 936862535504150670) (lf 1974385) (lf 3359103))) (node (node (node (lf 9664831626) (lf 138555109113976) (lf 9664831626) (lf 9664831626)) (node (lf 9002857885867424645268) (lf 7010501426313609642016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 136903762043033) (lf 1121531563521802424)) (node (node (lf 1253401) (lf 139653412798566) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 114361021104176) (lf 1597507) (lf 1597507)) (lf 57731139018789) (lf 3211553)) (node (node (lf 11476983971) (lf 1022413883174158368) (lf 11476983971) (lf 11476983971)) (lf 1695947) (lf 1941731) (lf 3408225)) (node (node (lf 34637904994343) (lf 7674566188674247294990) (lf 34637904994343) (lf 34637904994343)) (lf 123709085573325) (lf 958547) (lf 126455917625396))) (node (node (node (lf 2214731791) (lf 9298086850338686091310) (lf 2214731791) (lf 2214731791)) (node (lf 34638710399019) (lf 120957017227296) (lf 34638710399019) (lf 34638710399019)) (lf 1810525) (lf 139104597409980)) (node (node (lf 12416393365) (lf 9298239979323086733370) (lf 12416393365) (lf 12416393365)) (node (lf 125357748953282) (lf 7969849227131725791292) (lf 125357748953282) (lf 125357748953282)) (lf 128108608413863) (lf 3473717)) (node (node (lf 10847144907794660253730) (lf 1022435874480783408) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 114912724082829) (lf 7315693645) (lf 3309929)) (node (node (lf 8781505959783715651726) (lf 127552879132686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8855446076609772716176) (lf 1859763) (lf 112162668904506)))) (node (node (node (node (lf 598033) (lf 126457662455886) (lf 598033) (lf 598033)) (node (lf 12148170915) (lf 7231979442191768993812) (lf 12148170915) (lf 12148170915)) (lf 52232641372183) (lf 1135043461982748852)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (node (lf 12685107381) (lf 118758262374436) (lf 12685107381) (lf 12685107381)) (lf 53332690018385) (lf 3211529)) (node (node (lf 10403111055) (lf 8855464099248444571744) (lf 10403111055) (lf 10403111055)) (node (lf 1646665) (lf 114362497499206) (lf 1646665) (lf 1646665)) (lf 136904835916005) (lf 3260743)) (node (node (lf 11342766245) (lf 6493893502061884063756) (lf 11342766245) (lf 11342766245)) (lf 52232238784587) (lf 7449731119) (lf 3424633))) (node (node (node (lf 10403029131) (lf 126459138850916) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447589) (lf 104463671476246) (lf 103916265447589) (lf 103916265447589)) (lf 6510288983) (lf 13872496543863466164312)) (node (node (lf 10201768082) (lf 126458199326806) (lf 10201768082) (lf 10201768082)) (node (lf 12819308721) (lf 7674674293757002055728) (lf 12819308721) (lf 12819308721)) (lf 1013430876934635680) (lf 3277077)) (node (node (lf 1319065) (lf 1022431474152505358) (lf 1319065) (lf 1319065)) (lf 14564270277) (lf 9150634525732254580904) (lf 3490133)) (node (node (lf 12550791339) (lf 7231979437793722482700) (lf 12550791339) (lf 12550791339)) (lf 1071970524325265550) (lf 13577312605488510795824) (lf 3473791))) (node (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (node (lf 11511308765289616048152) (lf 96767761055776) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1008925627905540248) (lf 1024123)) (node (node (lf 5972893719) (lf 7896125300132025040954) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 127555160834096) (lf 14161584323) (lf 14161584323)) (lf 130307766132901) (lf 3162407)) (node (node (lf 1351717) (lf 1022438072430329888) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 1958091) (lf 3375461)) (node (node (lf 91277957943850287122169894) (lf 6936723447322287325198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 123709085573265) (lf 974899) (lf 139650057355316))) (node (node (node (lf 3288473613) (lf 8855473078959908634670) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 91270471270436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389369933) (lf 2089087)) (node (node (lf 14564139161) (lf 8412679180088710447180) (lf 14564139161) (lf 14564139161)) (node (lf 56630687948871) (lf 108864268189756) (lf 56630687948871) (lf 56630687948871)) (lf 9076843046387410583718) (lf 3227961)) (node (node (lf 95668787273890) (lf 1022425980218163268) (lf 95668787273890) (lf 95668787273890)) (lf 121510062301381) (lf 893005) (lf 3457387)) (node (node (lf 7583703087) (lf 84672327663636) (lf 7583703087) (lf 7583703087)) (lf 14430134419) (lf 8389599349) (lf 125356808634426))))))
set_option maxRecDepth 524288 in
private def p22795 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa16331828484ff198c13f42838cc60a0a333c65f0ccd19be32f866e8cdb197c33646898cc21a2226dc4c909b5137626484dc98c713446314c49899e3122630c3d918c1317e2c28c5e98ef024c02b4bd7899a2f5a5e3c59b178d29ae0cf8a6a94df06945374c75807e015a0aec4d302b90b9626882e48a03133c28044e5899a1392274c4cd09d113fe26784fe89fb133c27e44fb899e13ea27cc4cf09f12d3632f8b4c89cf133427344eb899a13aa3b6c5810ed91cb6396855298e7073c0e589b498e30d5c2b44047808e15a21ffc3fd07fe0062637ca67160212ac5814c6d8bd217bc3294c6b8c2a14ac3294c698af205840e94c678992132c4924c6586960f0c1d74ab793da076455b44e38c2a2d6427148818c6610dc2f5865685c7034422b82e28cbb16742cb888085c718cc21a8437066e0b8c18b465b8cb6179c32e4c6386720cfc1724c3788b230da630c5a5069a0eea62fc5a507b2173a62ec5a507c2173a34dc65f0d35316e08a847498af06e41558c5697ff12cc3d5cbff0f5531660a382d298af1674398c65f0e611ede3dc87b717b51bce264875f0de6136c11a850304b2195262ac6070aea19a632f866898a3133c6284c4b8c5e312a376c78d0dd9314e5488a1d04622b8a335c65f0cd52d260dc8b4898a314843188c48989f16941ee85ce980b14845d4c5a10b951cc63348ba918091c163c687308d371a6c3824c4d844e17ea3b2c7650f1a1bda375c7630f421baa572c5610b9d287e50f823115c92dee5bd85e49897168c3464c498b4213ea623c63308a2194a622c5a7041e172a3b6c4cd18891cbe3b687a10e5d311630a852b09c5310e3c687649883165c27846a18f321a840114c3f8e7604d438786dc983330640114c3d8ec61e843d74c3b885604b261ccc231842195a3a2c7450d831e943604c3788b600c2610c0fb184130d609a8c27984e1b1235dc7a70d7504f636c813c9867027c0644ba582661aae5d286aa9863116c617c3eb006130b630787938f421e4c2f247478f321d1a615c6d50d631e943584c29826a1d1c613c7990db11d0e31684210e8613c2612c7a70d55308e07e8c21812e00c260fc0990061307615482d298371aac3d386c298331a843cc8736982f0b142e54c15811e00c2609c0ff0061304610a82130061303e0db829b050130361fd82e30629302e2f8846c978318d42d4868c8e831e843a047798aa616ec5e087789813026c018470d8e221c323b7c78d0edd301e23b846c86e713243af872309ba07441b94c058f6e1c14341c6610d06177c13e4c0396de1ea2600c4750be21a4a392c72517ff1eb43ab472b8f721caa5fec6290b2e1a025fdc5630bea11ca5fcc2ff09e12dae5b5828a97ef160c33b4bf5868200c25f9c6d50d9b1e943664bf18db61a8e35180228ef71b6437fc7990dfd1cb63bd87ad0e591c0e3a8870297df16443404bed8b4e173a3bfc77f0aa52fae2d1868a97d3120c5f485590cf52fa6241867917cf17ac2364be58c6e1a2a5e6c5f9044608945e684748d2f1a5c3d54be3878a16fa34dc69b0f5219a25ecc06f07751a1e33086868eb7168c34846998d321d6a230c57d17b21a0222ec45d005a11825f0c10d168110e60bc81fa886b10e42f8843497bf0d641aa801897bb19843338bb517b7198431485970d052f665da866c97af06940cf84e497ab133c269818097a71a6c3bc855297a3083c1684bcf86ba2f361ad801886a70d4c1a7801897972ecc3de4bc989a2134c00c4bc78c5612443404bc58f621c9e3c6872697871eac3d6878697831ee43c24bbf8b222ef63308682977716242b44bb9899a18642c384e4976f07fc2df4bb597521eda5d9c7a10ed9077e0da81ff03bd1d0e3b7878d0e852ec60868292975f0fec23646818cc21a025d6c3c10b752eae1fd843a97531ee43d446ef8f1a1bba351c7830d45095e0cf815102d5093612685ed04ad2e9e35d8ba58f4e1b5a5d1c3fb08dd2e8603e8132815302ac05485fa973f08741454b938c2e0312537c4f706762e4a535c15102d10b86170834d062929a65348a6f064229aa534c327065a29a25cec335066e0e3a5cdc1a3006102f605380bc9733066412e4b97814e03dc05e4b9586a215a25c9c183002e0c625c8c33b00612e3e53d85b914e52e3616082cb15952e2e0cf815103052e26002802306021a7438dc7a50e352e1e3178b858b620acc3464b838b0e186433b4b8184de09c40184b7f868a00c25bec5470a96179413e8b7b8f261e843844b79814a030a5bbc02508bd1e0639485530d321e025bac5b3077d2dce084810b00312dc61fd8b4308ea0d6c18b4b6f8f721c121f9cb5709590fb61f6802907e52db6147828d0ab62dae2f6867696d30a4c5b3c5670386071429dc53b08e912c61e184b096cb1984155859d03721a1c5a58280968f13243078579168d2d8e21f84ac96c313342714b5f8d8a1e6435a4b5d86a211ca5adc26904a12d6619f865296af2ce43aa4b558c2619e2178c2f100312d4e1fd8b5186ae11b25a7c35708e92d36305857d053a19a25a5c7bb0e0f1eb43834b49843609f25a3c16109b92d161e184ac8e671ac43d2873296870d5c5a0c3fb08e92cfe330859d036a1a0c59ec5530f761eb43bd4b3b856a1a4259cc7b90f6d14ee200840300310c76170831c8757122c1a582ff075514e629c802f0a75) (ReplayFast.packedGroup 6 0x4342b382929b57143c31f4da9821a0a32655cb1b19562cc26d3c7bd0ec618fa6d2c3511681368e0868b4e8f3b1e7431f4da18c82367e3b187889b3b18e427c4d9b8282114c26245a38b462f926ccc4830cf11a9e3be86a6994305146504d9789b20dbc6cac7290ecd2d6617c834116b1364e0d5816e9b230d0417c4d8f8b2215c41e685ba9b1b06dc13e4d8b8b1633ca6c4c50303fa16f26c3c2a9177936162f9824e9aff35fc3df47618ec21e1a68bcd170f79360e28784db0f3a19026c0c50f09b11e763b0879c9aff1ddc2de4d7d8c160a643344d7b87f617ea6bcc47b1aef18243334d758a6e00c26b9c3f50a420c6a6b8c0af016235be32586450bf535b60ee81749ad703c432786491ad3035405880af0bf5359e01e808900ad35961808d638e421ae26b0c1bd02fa16b40f943998aaa157c1c94391873215641c8437d871a0df42b44c3f810a30fc1e74d5f81ea02fa0bbc4ef02ed1b9e2778177060e1c84373450188ba119c01585010a81357604086949ab712141534d5981f6022c5fa4d57848a03021dec7210d950ede1db83bc9aab2b541d489e89aa7026c1fb4d51870a0fda6a7c09507e93536063800702e9352e07e84649a9316e459b4d47805e009c1fa4d458a0a0bba6a1cd0f017e119c30b80a89a832b742518ad69a7f0c9c3504d3d8c3619f269dc377070e15a269cc1b1068e19442a14d3781ca027c065c41d019534d61d980709a6702cc2fd4d31896a117a697c19f02fd34b621580d49a57105c22f4d29814e02fa693c65104e5349601f80589a1300d40318053184a1aca368c0bb1a120322032c03500c91aa6051810501921b143684683820a1b3435445e18cc617843be870b0f7e1a0a2f0c5db0bc2348e5de8d21969609f268fc1a702d53476304847b0cd5346e06d8d1501461ad436280c89a330fec21b4d178ec6190268ac03900c525c64c1897109de26423a8c69f0ea2146a689c57d0c1219a25e5c62917b62f2c3bf4797866a1e5a688c7630f79343e07c80c49a1b024402e4d0b8176342635d86c29a0f022402e4d058b3a1a22681c1970d4534062ff866a923f15dc26e48999132058448f46858c461a1267fc8ed0786239267ec5ab0c720c4c27c4cfb82c2183c26d45df8bbe1a2267cc2990f0533de304866a99eb186c33b4cf38c360a9433b4cf182c208d226ec2ed09b90a2614485fa99df2f7c2b44ced8cce2ed43424ce188a23382668c68f0d2217cc6684ceb8c7217ea661c5ab198533a62c4861d16c132c630a8cb099cf18bc3474ce5807a006243fc59d10fd338e3188cde99c318cc66f45018c72140266fc61704d2195a66ec63909f51e7e2cf879e838b07141474cdb8a0613ea66cc6a50f512fc65f8813299af00ac2334b5b8c2e2d6a66ac0910725334e0d1818499a315841454ccf843a0942666c3f90825332e0db828284571cf43b18793082a08ac3214c1998320f42664c5750c0e199a663c04100ad31061a88c40998b12042614cb18c6232c2661c313076933062a284ae997f17ec31ac2df05e516a631a85a90d1532761568c9c8eaf09a432a47558e221cda2a2c7570eaa1a5c59c86670a8a1a0265ec50305f613e2658c51f17af13e427f85550b5a2f5c658817e997710f431f4cb9976a19a265bc5ad09f132d60aa816699671cfc3d94cb182a21392657c45d1649323e16d8314890f121c6474cad88b2149c3294cab881a28b2654c5870c3219d2653c78b0c7e1d743cd44e38a62138a64ac587192932963098c0f068e195a651c6970f3932861ef84c4993f07dc0fc81bd030532760df828a8de3058437942078d3e1bc41034c9b8a0e1ee62bb87b89933032c64bc6c10d29325630c8b60969318cc01584570cb62d2432b4c938c32161c648c4830ce9323e2c58674991b156433a4c8b8c5e1a2a2d8c20d041200c2159c2b30b621a42644c4d9190f104c39f8766990b15ec3334c838b16121433a4b858c6e2e121d5c3c3075532061508b8298ff0d5c241846c98fb162c33b4c7b8b5e2f9263cc44316612d8e23d8b62988312042364c3182620b4a610c1a702dd303e309865497f306bc29e4b7d8c06111c31f4b498c2a14f23dcc2ed09b11eb62ba866e8f4f069c0b347a5835e15023d0c62f0f291e7e0da877c876f157c1db479995e218f4598479785b60c623cac5af0d151e46220863e8de7183c37943738af20dca230c65f08c11d0e26587428f1b0fa461845498a922df2271c4cd09c51e2e3168bf8875716641d547838cc62d223bfc4cb18811dd60d68c208ed7198c60741df8b2a077a21cc1bd08710a06331828089b3132426c44f1899613c2342c6610d0913ce26584f28ec31eb43b046a58f721a923aec7b90ed51b8e3c186e28d6f1e0c35b47398f061ce238fc7830e3d1c763cc87748e2f1e6438b46e18f321b82362c7990d891af63cc86bc8e231e6438e46f98e221be239fc75d0e7d1ca63ae87288efb1e343bf47778f1a1e2a3b1c7a10f3d1bd63d086f48e7b1e8439e47538f421d8a387c70f0ea51d2e387874a8e771c3c39d47218e1e1c823a8c7510eed1bc63a886f08dcb1d44372400b8f4e002a38ac7a70e291b3e3d386ce8dbf1e9436f45e58f2e1792353c7950bc91a963c885e48aa71df42a940238d4e008a34fc6a500451a7634f80228d2b1a74011400b8d2a002a13ec66304f9)) (q (ReplayFast.packedGroup 6 0x1b9e19386e6994f18b46534d6b899e35aa76ec0eb1db93b561978ed4999b18246664e7b814639ea75cc6231d713a6e03d8e9a9c7b00e471e4ef181b604d25a4c02d169138de0718e3697f70e145fd4e3f80f638fa721c07b1c8538ee1968e3a8197037c0654d0980ea34226acc1b11ab105de0c88176995b18c4656416b835205aa693c1b11a4d3a3e0d28e8e9c9f12ec7274d818ada36026abc0f71aad1e2e2cc878a80cb01d40324eef834e05a2619c0d918651dfe314877e9ddb03d46944dd7866a375a709c0891c253bae19f8df6991f0cd46474ee98b6601bc0fd4b3d89962cf45ed4ec984423b22773c70d0f6a19aa5f5c62f17d53b961a38466982706b46094ee3868a171c770c1af0a853ab61798ead05ed3b7e04a805c8ee71c543b94edd8c7a098276dc0df0d413b6630a84e483db07040f680469daf16cc1dc4ed5893e0e9c1e74ed39d2202fa768c09318e91cce39983ce8d571aac5d04d73804a115c6b94ecf812a0e146924ecd811e01c25bfc1af16fd012602580490ad13b2e04c83f69d2f025474b4ec9843e0062697c1511a5d3b1e16d8e289d8b023c1f74c1f81de307a5efc21f04422f7a666c47f19993b0e1a5836e9d8317ac2f886569d7f0cdc18b41f98d621b040318001018d07c60fc856103e119f62c3867c97f70e1c01f8bfb00813af6290865a9d673acc0a387e89d7718b42208ca69d7317fc65c4eb788fe203a75ac5f10bd6194a759c47708f611e440c8351181611ec23b847910320d447598147027e1a3c42d847908f620641a884771d6a34a423683fb105e10fc2468b31145a117c208833f16353ad623b847908f620641a884709d67045c2384eb186520b641d08e628e6b394c1d087348e931a8c3a4844c8f2f0edc3cb8e8505c216ac1dd4e4784be39c40634d33862a391c18c40b5816a34ca757c03500ea014a756c58909c93aae16c8e7c9d530e8473e4ea78936124a752c32d0d453a8e0a781749d430ca43514e9f868600c2702ce0500a53a7619c80309c7f00e471f4e9b86d23422054c6490c9e02a274cc72100453a5e1c080589c2b025470a4e95896e03f42334e93806a007c61282e900a53a4600680569a4f03fc6934e8f89ee060a746c34105ed3a2e048838900b13a2607f8651068e118a743c09100b12e9e05d8ba702653a1616d833505e53a0e1c083ee9d030cfc22f4e7f81020d9c0294e59806e014a39ac7370e6a1c446128e591cfb0c8c1804e7b81b630d40644e79836200c273bc0dd033a39d60638e7384c239c638186c89cdf01d41b383a71a1139b601a807500c539ae2958e698b02172a3bdc1330ef60982733c3390629399605680d49cc7107c1804e6183562e4272fc0a51a5939765af8d149cb716bc3484e59800a014a72bc0a71c5d39560aa822697272e4c05f4247815202fa11cc247047217ea729c32307420f3a728c0250052119a727c34301320fba726c00100a5392e0608b93972602a2724c6330c620c620b5c23902d509260d8853e8477030411d82490bf5391e2d584fa9c8b09045cb40418082010c2b44e43874e018a720c19f154d38fe1d280629c7b07640304e3b85b213bc1814e39812200c20f1c1e303d215a271bc0a1046202ea71ac18f04b938ce34f870304b938c606f83331a0538be07c80be96ef00a45bb4e2d836206a42724b7f81362dfa715c32b0d4538a619e837f05e5389e01c806092a710744a94e25808a2f2268dc0771a35388e03b893e9c4308bc07180ba9c3f036404f80c69a3f13342698d1e9c3b03e42334e1b810e01e449f40ed81da029405f4e1985b2377a70bc08f007a38561c28058926b01f404289349c2700f40384e118672119a707c6c7019137ce4cd84cd099e37ca706c0f50189377e20c8dde9bfb029c0614df39be637f4705c5090a1e20fa704c0750d45381e35880609c0b1aac09a4e03801a0162700c0db019126562f785f5086d25ee4cd89950c7a25ea6ffc3470a7d37f626684cf1bf72124283884080d701ac1dd4c898aee0bb46444df9930210344ca4df7899a134417b4df5867a0bd26f9c4cd099e37c642188510a0a212a6f7c5050ffd37b619e809507020fda41ac8350a0a20da6a8c0951aa137ae04a83ee9bd314d42e44de78672194a4c7c10b02122f224c2c60f09ae08d24a8c985131e10744a84de5899a133c016802b0a79378e04d83f48cfb186433e4de18b22188c5de4ddf865e127c1d083010eaa0f3a6eec5550ab607da696c0f31a59376e079842b1bb30ce42314dd785b60bda218c357077510be21784310bf5375609d86d70d7602ea6e9c1a30305374605280ed01a92a9e0a8816689ff07745534223834206bc27f41c38446070c1454dcf89d606ac5b04dcd97c20352436c3cd078e21b20e2c111038936063008d8099ab026404d82d08b8b026466a45c38b8a170c2b44dcb855e2da60868bcd16d137261a8848108e12da60868b68979b17e45e64dc78ba20b2c32d4dc5970200c429b865a9b8706a40b74dc18b4214842e44dbf8d6e1b4a67ac2a319e932e665c86808ba730442e8c5d30aaa17423c5c4cb0f1536f63098bf69b77199c651863e9b7318dc3474db7802605fa6dac6131905367e6cf85ba994f164c2658509194d36ce3d887770b752f3623a835d179936c61fd84329b5f0c4c31c8432827b1a8409e4dad97c2) (q (ReplayFast.packedGroup 6 0x1c9c7614ff385da3fb27f8cdd709f1330e1fd835716a636bc25a8cc29fdf01bc5ba4d3d854a34f23c0c34b0f013fb61e18ec299d7187410f8cea9fd700941f84d9f8b1e14246cf4fe98b260f1c2dd472d86961cb27f3c2e70a06325231bc6371fcb0ad43474d9f9b3e2df2368c09f0da12d9e2b88b669f9318e47e442f585b60bd27f1c3c70b7d3f862c885ba9fbf01f45f84be38b362f8a258c48f096133be2d28cee9e9315ec7a44fdd899215dc7edc6630b3a06e43be4fd98c3619e26d5c6011b5523e61e383cd11f13f5e0418bf09fab03446174fd3852e1f627e8c20f1f9f0ac462c4fb587ca3ed27e6c5090f15313e2c18c4e9f97010402b4b45891e2d127e4c31308753f1e2448b509f8b123c1e384ac9f87160c6224c8d88de11c42f58c8c9f83166c24886889f7f0f742614fbd856204a27ddc5590abe172a7dcc6390b5a13ea7dbc027004a09ca7d4c02b1f513a2674484c49f6b16147c44fb387ca17426cdcd9b098a113c6084ef3841e3bca7d8c47f1029108e17d84229c0f17ac62043ad9c0e0eb27d2c3fb0c723d7c7d284329f5f3dd45f24fad891211b27afc4cf19d536762d68d9c97cf2f9c33a4cd98c063d7a28ec5a10a391e7630182ed0f3910162b7865f0c06199c66c87b10f5e310c3b184049dff143c77f44218b4210827d5c56f0ccd3ea6012821699b3132466c8cc89f4f0c341724bd796c23a145eb4fa5843e3bec1888b729f4729bc0f84ceb87f633aa7d0c351090a2f9c63e4e999d3239f2585c2ed16153e7e1a8848517ce320a7cec0f31dc904e60138069193d04de09b801b02713e661fd84751f322e8a6c4c1bd1b113e6e0688ee49f330d442444f97988a33d60f881a5193d14762c0851c973f0d141f7459f8372167a202c6030a1e10123cec50f0f3a3602151c2a3173e156c67a4f958cc606dc5f14dad86a212145d74be386962f8a64dc60319352f360868bcd1b593e4e28484f09f23188c5f74c6187b231827c7c4cf0a72266a375c6eb18d13a1e01f8e869f1b09641694f8b866e0fda7c4c20f17d9348e10d8623055616740dc8d228e031ce43804f8780de16cc5ec856703ed1a9e33084cb0b2e1a9a33dc5830cf53e165b7875e8a3b14742e5459f8b3e0d2c5e9476b85361dac67b4f8380de04b27c0cc27019910563d7873d08293be62008ef908d93cb62658f2c997b143c48e479186a22eba210c62708820fe43a08763084232f43c84d138536344a773c2991dcd3dfe10d8cd91af93df62b6877c9ef7068410b4f7988fe32127bbcbaf0abe2f927bac55f16813dce76f8f0f0b9d3dc60868ba29edf18dc2fd4c038b0619d23b5cc030ed53db611e85fa9ed73adc41d4f6989122d4a7b3c06f03e113762bb8f1309b93d962208b2e9ec728ac597840d16313d862ce8bbc9ebf143c6c084090c7d3d760968129008a01c2773cee70f053d6e5818afd081a28727acc33f08cd2f262f5843a821f04440878bc885270adc0868292980316141ec8c009eaf0cf417c4d0b813e03646854f279dca0d1c7934c87867e0be23c0c7811d85177623c84470c063cac2878c87188617743d1863e990f180c1768c871e553d561a58f2e89b318fc20484d89ea7158c2fd474986661d22792c4811e493bee10f8efa9ea33b242fd4d1988a218cc68c4d8982fa36227a7c4d705dd3d3619886a09e230f5c7884f4b8c6213e27a4c34b0ef93d1e1d084f0880b18fc2028d808dc705d437186c69253163c4944f458d9e040a7a1c58f0a1218942794f41985604d2702c03700fa381279fc58916c13cf605080ba9a17342c0634dd5814203846ea4f3b8a12189432046dd8e1e1b723aec75d0b793c7e2658f1e9e730d5c2384c4d802a005c6264f37878a3b0a79ac35717b13cce2bc84d89e6318942784f2f899616643be4f2d8b322f4a3c8c6030f213c263018f089e47164c7914c718b6631c2795c2ed1b013ca639b8e528f23189c3c84f278056150a792cdc908022dca791c3c50b753c862c9850f0ada0bb41e28d810ec31d842dd4f1f8c5a1e4a78ec33f05e53c6e1a082f29e3315c42b6890898030d341ca4b958b0a2e525f1c57f0ef90bc6178884c81ef03dc6944b678b262f8a494c5090b7906fe0df828e85232d9c5e6829082cb18740b2438b8a1e24a2149c2930ac2159c600437b86f60e2c2b44f178eee16fa6c1c56d1b053c5602080589e271a943af4f11869a2f62787c09300b93c0e2aa855f071d139631884fa82cb16245b0816509c93aee7818ebb05e50b7616e82f29e1b008c39d83ce9e17185428f8cb109ca13a419a82db0b120bca784c6270882190a783c31100311e162af84748ebb1d743c24f059d0a2d8419d8dcf9b9e15045b04ebb9e0600bc1a0816709c90bc63018eba82cb05941784f0389d6373c0b34c618b0a16941a68c61076a359c6eb839297b316cc5ec405b807e016a780ca9903a2270a6c2c5e71b093bfe621877709b6072c2de4d898b5a07cc6c484fa9dfb15d430384da9df717e41108bcf08e9100e237847108063be61ae8018880310041ad846c9def16941dd4d179a2e37826bfc5910ada37842878d7e8d1b18bc3464ef587f631026d0cda10b7930be1f48c2e9de7051c15882d09b1b086c14b8d8c8a030d1c2804d758a6a35d259ec661167935ce1a18d728e6b020439a4e4781ba391a11dc0f70475) (ReplayFast.packedGroup 6 0x112e28982430bd62d4423b839b0496413c31190430c3608a42fe85eb0a8a110424687e91882112c46c879d115d112e22082eb089622b22a2c8c105d62312121c5eb0c36090c6308fc6848716942f5861b169e0d5c821861d0c2e17f4620814717a23bdc1ee8123076a13141218dd7087a15146ec80ff059e0a542e6886b115e0aac58545cd8aea315c430844b10b915161ee81471b35144e2f688790fc10bae66487af0ec61ec43bb8c430c46143c5be82ea8a0f33f46d78cc31f350f4682790430a0e188c2fe85eb0bce0f42288c39f0ef9136645b8bd110bd112e1768f7919663332175c5750c46164428784d91b0216f42dd8dab1dfa19041758193010e112c1e7870104b913667958413987a3de21e8cbcb17b60bec3de84330ec632ea125d04f0496410c2ba841306be188c11485fd0b9a3e44340859b09b21fa43cc8d7908f633043d78545095a1d8c04286430c7e039c288851304ba1c041e845cda086092c3dd86970aea17ac2098d7918821fa2210c35116e62d02125c24b0842104c30d8c6111711086125904f0c46410c30d85e70b3613643f487990d021ef43e087630d322df428185070b9a235421088c48b9b104c1a8861b175e11dc25683c111aa16142f485e70b4231245ca90210b99136670384128487051c1218c588827413c311841309b2167434087bb0d2e15367bc87e289b3413c20985fd208613642a6872517a218742f3885d10ce0bb42d08b1b1b223fc2209c54d0e4a2f4430d886b209e188c82184c90c3617f42f5859d162e11041fc88a1055622bc344857705da1efc3de8fdb0e7a0d2460384129143186c2f688a0962f413c821861b0bda2c5c450c87911412c5e2ce862309920aac45788c50d1215dc3df8c431fb6326c3dc834b11aa140c67e88b8916b10f42604725a09e188c3f490430e4a3fcc3d48b390d02166c2c68cc10bfa1e643d787630c86039c23d8545095a021426c854d162e186c2f58fc711692c5e82790430fd21d8c5be85130a22140c2db861d0c36179c27c8dd7162e3062392c7e90c361c94486c47910311c962f5861b1f8e413c3f48799208608a42fe88b90c46166c34087bd0f821d8c34c8b7d0c86144428990408a9b413c821861b0bd615345d687e90f3233b4486857705da11e47e389171fda1c945a24ceda09e15343f487990c46410c11485fd1fe611ec3d785450ec62df48238642975b153482790431a221e6622387e88a9b051c24b904f0c46410c2fe824b0aea29e45d6854d087a1e642618b2b08ee021466487af0f521d8c59c86430d02039c2cd813b0db61ce431f851107a51e6625a8fb116651536821904f028e092c2ba8bad0bd6188c30e86170bfa17a42f384c509820f0423b8cc919da1ec43d787a905521c9c3b18b390d021534771879904722a8426b836f10293b8e3208b3704b23b8c1694bad9f2216442878d110f7e10f43bb8bad0989092e82790430c3617f477f824b11b23e442878d110f7e28b4621840d1e653bfe46c8eff160d1e7e2bc879e89b315d4311850717fa1efc3de87bb18861d8c34b84d91991416e77a87e29dff3e442b685911dfe1efa688c6231f2234446d54ff38aea35e26cacd951fe54166240838ea0af0aac3434c618c3a31825e8c14717a12c5e2448b16a0a70bb42bb847920a5415623c83f9087e104a2efc6610b360d2c3be870b0f7e177c13e505387861e023aaceab0eaa394a828c5910bd6179c3b787770efe16ec17d83c10876047c1db424384860b42827c6170fe12f162b6847f05da2f147bc4b1785da2c5a5b1c5910d0d1eae1e38d790f562d8a5e2cbc51e6d413623f8816a09711fc3dc8c3d0cdd412621f8ad89e8f3d1c2dd4ba781c22e9a81cc5e71fc92f46158903917a1411e0ce844708f612b41989040a08b0d4423a4f9b9f363f22821c61d0fd50c36186843aa07740ec5ed5041895e12b407380851c6540fe14f828ca07b12045ae503b8f761a5c68950398486083c62c4da98c4a15bc2848dba90f30abc14f8da88b2b164c2ca8878a06f31043f149278a12141449350358a561742819c613192133663118cd8a0633e441e683f2998311ec30484470c463302817c339063139e61a28e789fdf0d5c7f7502d891a18ac5f7502b856a339a814c6230d0131c60de8c70a04f2ed47bc502581fa00c419c8b7586860eda21cc06f16860d5c81185b31e6a2dd40968439066e0f7c0688030a04701bc1ab8b73061a2dd2810c1a102ae07840bf4d4d87f631fa370c6c50dc2353280fc03500c1407623485faa037184c33a50198c9e109c2fd501795b2284c2068ad0a02b29b453a840d1409404e07a80bc9ffb16147fe50119772390427d4f8f899a3e3a7a7c32d1e9d3bde1ee8ef69dab01ec76a4edd833a3b7271ec0791c793f063158fc0923f183448f4f798c123de23dcc60d0f713c662b78f1899f715e467d500f8b0633ca0b5c15502d508ae302822a9ff709947fd500d856204e2805c5850b9540261768f89188a0f042818ec31b2a1ee2803cf5d011a04b2802c5771fe5302e2418c0b0cea2f9c2f3855f0d15302e2aa855918161a2a7ffc2b51ffd400e06a800d015a01c4095475b856a1d6a5e8c2b117a140061a183ee9fff1a3c34885e70aaa19da7fec3e50b9d3fee0d5824c9afb151c6be4feb805a3faa7fcc1a705a93fde1528be89feb)))) (q (q (ReplayFast.packedGroup 6 0x17a463a8b410bb2117c1a3865508b917664c082e712e5060e3808183072e2404039855d0aca155c016802b01fa330416185d903f6172410b47018cb224041cb80b7119d1966480839700e61c0474880f50bee133426985e90cb203044678eef0592093a380c901072e1c0432c88d18596233e70d893d00f625d2380c39700e63a4232cc4d309a233921cbc939072e196403f8075127a17bc2fa85f70bd21c044bf86928e0301fc4c082e7128919664988397132a1c0446784cf12a219640c182cb129225744aa8959083a20aa32cc931072e060c2f789510bd219644ca8701188225ec26684cf11a2234c461896712a50e5e49c80811316246c49c807f00ea24f46c8890101fa0d0c1cb85ef0bea10ec22f491b92020e5c49c8075123636444a1491b859625441a185ef0bea17a432a843b1a9524064678964872f24e403f80750102233c4c082e70ac6155c267891b126624bc25d8701096a252449d895712b2257c4b0895117aa107c1b68955072e2402499c98b0bde17d425d893b125b364421d491b8bde17d421b893900fe01d44678981125a24c449989351236252425c8409129d24d64c084cf12ba25044bb84b912a22f544a5898d12e20db4480493393020b9c2b18557072e12e44b2491b80fe01d44678981099a133c499893b12ae25644a88bd5083a255448082ed123524ce4c084b90812265a498c939125f01d404088cf12b624fc2b185f518b524b649c8081119e1c040a3895a919f01f44b58da900ee24b45ea8931126a254449b8d91126613bc4c084cd099e310449784d7119d261e13c87e092d725ac4c34dab8036007c6d5496b80ee25ac4a14d91876637ca4b5cdf71d9e36424b3c98105ce25ac27789669bef00f42b185f51c2a11ca6f9c4cf09a23afa4a8c34512a136ae6d580c89b670b6418046e38dc6031a6d5c6c70e3e0c026d4c08312f125a60c4819b032e25a26cac3230d4531b619386a28bb317bc2f485d892d31334269816912d1312634e8c251cb126460d88bf4930f02140418987198225d24c3c0851c45254e4c88953130d2fe6624899a816f134c268803d016d26064c08eeb17f102de00c85f50bee046408a80b697f326046ca8bf91b5226025fcc55d0aae2fe2368c0d90da12fe62e48c6d1be5260e20f86a892a3133426785c717f125364cd8c491315176632b855d099a155c26785390bb2173a4a5c951129a106420d894a929b260c20f894c9b530cf46fb4d95899a13447464d918ac617d42364d81805a02fa690cdbf020925be19c896e99db0e1476f4cd9893a3bc2380c4cf09a21c02666c79908992f560d081e517a93326071819504620972661c0850269330601e8c769977063c0ba4cb383f6060c0fb4c9b8b7a2f0c2e64c3d8bde133426785e9187a19520c1c4cf09a606840c1497f89a6134402280a70031258e35886d5026525564ac895509de258a41ec85b08f620f24b5c97f09ae25aa2bac60d0ae925164a28976992f08546ba4c6587d62e02630c8090536216a62cccfb1f0a36322ecc1af0bb115d62ba904a92e737e44a3496f899e1344215831892cf259c26b896e928b2514206897292db25b44bc81cd1271315e26684cf0052009c29e4c498b7225e2620c4cd09a63bba61ec657068e2fe260cc0ad1c4930567288bd186860fd25e5c55b0ac2172a5d6c07d172b03840994b678686305252cca591362073452f4b5194ee2ca42518b32967f29dc59784ab16512cf656b8a9d039a272258dc32d192d2c5e25484a716491cbe3cc864287570eac397878a961715ec2ff85091b66321246ac9f307522c7a462c5ff1b5123065958b21074a27d245cc63308cd22be6da84669143166c814487986720d0c1da440388022dcc201486b8a423d2a433c3391a5a10ac00a831490c30a845f4451190062da415788028527043414985f30bf214423cfc3a71a111e1606f86a88e7b087481f473188f24012125c3fb06ae092a396c29b0bab06dc155859d0ba91c962cb81b70afe2cf2380c33706311a6e121856306ba3d42349cf5308e918760ff8b668c3713247be46178d360a0a2fec70d0f6a19b22ecc4cf099a14fa2eac7310baa176469045d5977a175439845cd8ade19a22cfc1b104e515360d581688a8b087443c45138992414a121d039048514463c2869289b313242bb872d18c9112e264879e887315dc3dc84791b29104e331859e880b054c0e343d186a24162121c2430fe90c4e20987b885d70a7c15782ce84f72b4426b8a88849716ac1898fc9023e0efa121c5130486092c225904f0486092c31186612086132411485fd0bd631041e88575087215343d887af0f52310c3bb8763167213642c8850f19b2101417585bb1bc209ec28844d98b9a410c2f58c41099213642a288ac8b9b17ac6209043099216dc5e884d910ba15162cd8f9487a317ac620904f0c46410c264861b117222bc2bb8f2107a1141e19b84c488971fa424787e4887319842ce82ab03722ef43f290371e921efa1e8c34b11b22f4443582ab167d090e82786232086185c30d85eb0bce2d3c28982430896141c21c88d911aa0f442b6850f20a210dc3d1843d1b5510e62f585130486413c5a884770736410c11485fd05d61fba1e8c5eb169e044c09086170a0e413c31190430c36236446a856d0a1e0f4482882ab0f4621ac6d584390f31) (q (ReplayFast.packedGroup 6 0x295c5038a831526276c196819b01c207641034551a01e160c6de85a50aa2349c60b45518b0636f424285a51ee60be426a8c87201e343c09c85510b96084c16482bb02de178c3928865152e2a2c54989b3065a06740738fde8e4b298452b82311405178e80787c88aa310f417c8e23027224f423b8dbd052a140c39283c114b615dc30687b905da24043af8d970bc6154254ac50305f2388c09c8c588aa32dbc2a8827c94b7121417c8e230272403c52d4a7d890a403c443472585f2403c2c18dbd090a16947b98d0f1c4604e460285cf0576312c26a8d930a06296c5118725152a2b9c11887c88e4b13546c98a9915d6270c11883610fbe1c943eb4a5b98b21f32242c4851279288600a8017044d287e0938fbd00e1282e017802b08bd0be63f5852b05f225523dbc7b90f6e1d7a432c86509ae287a432ca2104622ba23d3c5d10b96169480042f98b06184c17c8b61127a120c807816f005e009c015826f1b8a117c3198c0e8ea329f452d8ab51566282c0cb84d7065a03843a842f98c26320c49e8483201e160c6de87a71772321c17c865b067a0b142e847a790ca0b143d3865b002e3c72432c5d10b960cf42d282f307de005c0138166827330141548dc71c460aac7128139127a11dc2c1861319061f8c2bc87c50b4e083c67a8c6900de1f9209cc5350a56219457085a7041e04e2712c583188a1f12711cdbd1c430a843f04dc78552312c3fa413982722e041694ae1827e050c6ba4a1b951e2b841188a1a8297087c0b44149829605246e38d7508b212ec2e94dc7829605246e28d7507d2371a653c3eb07d22e0432d85c705a5056e0ad85688e870fec7b745d7994e14242eb8742850306e415582808e5f0d6c34d428d82d209947fc4107844a041c14646418c061cba300c6010ea61d8c26d864102be09641274d839b060b3266dc63118861bbc67d8cdb1c42068c0d286549c4305c40bf81df0552070a70dcf170f7d383e2c589bd1dbe2c02703c479206137e62418fd89bef06ac0d8825292832504816487f8b2e164443f42df86820b7c17b4df3806e040a6e0c38105e536ce03f86a2827704ec6138cf08e8b037c226874500d924ee247893a8dc7028c08246e1899a18542fd4003891e1a1a000c18d0dc21ad4030800100061b8a6d4c0f91d0134161558d049b3f18c428f86150ca9365619b83b31d8936461068b811b07184c607865717520b3a602cdbd0b0618c42908c05058a303a6b9c0eb1c6535b67a286b287c3160c2e7406b87c201aa5afcb5f1cd9355e1a283f69a97050c09f80309a8702541f84141828205140184ca1828e328426283db170134d622886331b612d6e12182bd05823bb45ad824d0be6087c32a852b0a9934ae19088ce9a2f26f40e68a908f5b181c3d6450788a218cc68c8db10242046c2838b7098130d0c6044cf181ba031a675c6332031254e197895299b301f466c40a99dd602a2375c1b70dd5243623d890c8177036405d4ce5814238821acc3211b6501361ac804c86330ce418c470183ca1c020c5c18b1d450ff61fe8fa68b2b16442ca4ccf80ea407a660c243199d093e121824e84ab090c12a42518486094230fc2430c3d32262f485eb0bce08ea634c60d2011316e3128d9e8d4f18a43534be38cc22f8a620c60b1dcd30b63008d829853188c68b4bfb88b635ca373c1910dcd2f762b88f3697ab134c6754ba9868e06bc6114b7d9c86128c7a040bb813e02ea5b6c0851b292d161b3896a9623036404f841f130a383a4a9c49f12a5072e0e58b830ffe1f2c0b08a9902de06a44cbc1a70599072e57d8b83038605b454c8f0103962b2c7688b6c877315542ac83b890d703e470e886b0c66117a435c0f91a85094e12182528a4730a466642e18b0a21ac62884cf180a3704291902105c2170a4cac5251751263620f8e7a930b1adc38f8063000a0c024bfc0750d2902a607c833f08ce117c32786490ca202a411d8d5707fa3ab24bdc35f05ae0bca4bbc07d010a27224bac449087e3a624b9c67318dd25c66e48d0692d701f472c496786520cc4588424781f2091a087c10f1af525860c7895f84c2074e73880cc836b15cc0da81ff03a525760478d3492b717e47d3801880db037c064404d838201b402648eb879a0f1447549598062304c0d7865492af026c5bf8c130ca925562c0852b1db1254e072841b199a1d14619406783ba35b40018066863310ac69680150631148e2c285a107c6148c2e449519a1a3c3c16842b78b5214f2149c2b7052516be2d78b3a8de736340b08b6f0de5253e56289bb03a22a224a5c60f19e125262c190328dd315e4374494585321752435c5a110d5250e5f78941976a3eaa49fcdcd054d1d5e1218756927b160c80d424b84962d0a49dcb4516ae228249cc985168d24de24788a0926b123c2cd8cb8926716042754931899230b2497c56f0cd91eae2b7848b0f55246e312850916f91ba62648bd30dd231a2480c60d19111bae67d82970dd523462b78bdc919f0b6401187211a560c02380c08d1ef51966047865889ef069419d84f70a790bd619a82f48cb30cdc1d983f08bb301ec75042479a1e090c12343d1984e04ca1cbc50519f5060e8228488816f0e5c05b8edf00e6015c2ae8bfa816f24041cb8659030602dc468418392020e5c686898105ce155c1e88659072e060c03985ef0ac6) (ReplayFast.packedGroup 6 0x19dc33c865b059625ca05ec1c504ea061430986770aaa0aa43468b8318fa04e40d780bd1aa614f43188d911872360c69c855118de081a05ec503038a09d40c281fd02aa0aa43098c7d12a22e0c09c802d063e0eec1a3834506760d040ea81fb0c66191c16780bd15c62a4458089bd15fa2bfc581819501020d9c16c80eb0d42077c6ef86b512ea10fc66783a309b102f60e286130cee15640e880bd022a3b5c1068a29162a1034592420d82723f4c10683cd044b0f14459420d82723f4c13a818503fa077c14b83c70f9d07ee154818506820d141a38503038a184c33b85570cf2360c16582e503f617e480e81d184f20554154861318fa25440e8820c83f7140c1a38345068206141548d8305960b9430986770aae00b4725813907760cec29381c502aa31f44a885550ab617ec112901502b20a440fd42e5838a09d40c281fd0552184c63e895118de2c044de8afd06ce077a148c6130cee15540c281fd038a09d42ac81391fa611d408f83b5086e32ac14881df116613ec1e28b1e844b09d411380b3041a089413c81d183a226aa112c341068e3d6a106ca9104f229320e2c1850552184c33b855b0ab2178c10681c3051617cc2fc82251b220ee419d834105ca07121dcc1c30ca6318c0e2c1c5003108360c282a90bc60834104861302aa31f44a88b8302721c941388b810772355c604833d0ca618c44008597154637bc4014597970618844e28597139d18865c181d115fa2c242cbc4d70ffd0ee60aa82a90c2631f44a887a1030a178c10686130cee1c94138820918fa04e437a85971d3a01bc1dc45978272184c33b855505521a340c281fd0e4a178c1068b810f4e15ac5c186531012188431888010b2e1ffc3dc82fb100614143ae84f08f73184c33b85550ab20ed23d3c6130cee15642aa833b07691c960c282a90bc6083410486130cee055463e89510ab204e41678d830e4a196c6ab87a11e6a1bd23d0c9c9153a074458047258be218ec3228d0f18460d0c19c8fef0af21bd45228a29165a2bb404f8e768bc704e43098c7d170619dc2aa82a90d1a05540c285cb1b96081c442889f02c22a7440183cd0fed0eee01483ba8b9733546a983bb805e085a0c2c1550c2619dc2aa82a90ab6156463e867902720b34168826f04e20eec66a84b91aae178c1f68343066e0cf42bb86531d6a0b940c285f302ba2dcc23a43bb8b960aa416881550c2631f44a886770aaa156409c8725028e04541dd810d0dea2cf2392c5cb02aa184c63e867702721c923a8c41b0e891c96154895105520b440a3855b051e0b342aa8559167a1bd40a18b81076a21e419d8eb508e91bd63778cff11e51bbe47588e1078e2372344ca4f14a616e452a45cb8aa2172c56245e399aa0fda2e5c2a90c2631f44a881550aa2345a2bcc11308e90eee1dd83bf19aa3e2a2bbc06f1bb9154614b87c882ab0aa45c1815502de09bc4cb415597060aa413482cd059e069c0b4801302aa357c12844d98cc6229445e81b709b113ee46488b305fe22ea156ca6d136239bc4ec4291894612845924207919a2274155886283bf2e0c3098c7d112623843758902830b06145cd86310a4e379c27c41cd840e1eec0e687071b19073610387bf039a086444d8c430272184c1508c9d0cee2e0c456885d0aaa22a466d8397115507360ef8229052207344004291840e0a443df8c43072e1fdc1508b8311510a4609c881483bf04e414881df1b962392148c6310c26161c28f8bd683bf077c6e588e283bf18c410387bf0dde310c59c82290c26058426a8cfb052a140c33b8c0f0aaa09bc27d816f02e2077c44d885d055a2a62103c291040e1e8440d42f982aa13aa148c20702720a4410d82971b1a2dbc17c89070ae615445ed89048aa308a430986310b561bc4242890289ab15e437844858c62135217ccd8d16de0a5c10d82290272184c40a8573205a2efc5ed86210de2204c12585ab09aa23fa148c207045204e414881cd11ca40b446f8bdb04962002148c8e1054204341484207901e228c114813907da081c17c8139090a40ac4874485890a22c226ac51f202112161e38593170e21742b98d8d0e161ddc5db42078272081c2428dcb11ca23a41e382b51619121609c82f9891e2d8c456420791ba073615081cb855e072a09ccdbd201e0a5409c8e2305f212140e684d5040e221a26ac949039a0be409c8dbd201e301430984d50aee0ae432d86570a06188431786330b962234447888b0b2e12342a886888aef13540e682f90272403c6028c4b0aee196c2e587d70a061eda2e5d00f0fbd15de62584d505f215dc4a484c91c4604e46de8295201e160c60282c5111e22342f185cb0b4a22440db88890bbf123c2ef45e38a06312c26a82f90272403c3db88908aa31efc62187b889ab073417c8e23027236f414a8207843631646c685030e161c2432d8c430dea096449c41cd839a0be48078503180a1544711820714fa1f3c3eb834b0af206dc3318f2d0ebe1ee2103ca95039b160c49e8485040e0be426a900f042605bc6028dbd057604e40e68c871a1e2a6443287c8840f30146de8583201e24f409c82f9090a073460786330ba212d45bb87a6839b13546438d0f0c7616dc1378d27058e0ae4162816f188a17446698edf096a1e9c039808f0ea2081c2f184d7158e07344df45e3938207345644207952e))) (q (ReplayFast.packedGroup 6 0x4e2243c443091a40b468887c10fd61a6433e8477027304e425687e507822f7c5ec43db994e0fa41f5878d1702084c169436f8ae21ddc393836f1fce16ea1dcc0fb013239e21dac2431ed90eae2be872c872f0b6438887171a8a0c0a15bc3231cc5054e0a9816684fb028c19787990e8908960ce80e31a7d07361c08ede8397025419e8e82836b138453541af813e38020c2c0fd08bd057e32f8f7e82733f145ab8936817b184c09c80bd052a0a8415281cb030a08945c3862f181e329428183b9072e0aa415b84cd0b0e367c6418c0b0f2a06bc2fd8635191613ac2c6815f036e07343f283ab043609f438586ed076a21240da87c6876b132c7ca43ab8fae1f441d587d2856f184c09c81cb044a18bc0c28657181e329415b802b1816117a1cbcce7044b072c3f3822509ae02f415083db090e1f8410d861107f20e5c31884dc872f089431583f909c602f415083db09ae1f8430882950c2615cc1da87ea844b138c05e82a1039606141ed84d7090e1f8430886131062211c2b983f9072e213c3188657181e3294112845f0a060aa407e86eb03fa0b4a1cbc4c90436198c3168f13072d138e3fa81cb0fce06146cf84d7017a0a841ed84870fc2086c30883f909bb198c26e8f1f0fd913763de902d0fd1121e05e82a10fc2120c24344d98a062402243c7f5195206dc1ed857309ae086c3318613090e072c05e82950b221364414880d0992058448f875f16de2f4c141834b02023ce440e43b58436198c1da44d98c560fe465484d70436198c30984870c221fac3f184c902c2137226bc0bd054a1f2226ac43f205a12341f9448588b6104e2d88fce87b704e43f74235890632320c2c1390fde0ee42b980bd030a19cc16382b904e2072c15282950826198c30987f50fce1f241fc862b0c22086c11a863107b61fac1dac4c9076908d63e4821b0c221fd43f3862b07f206dc33182590c261fb42658f1f0bca1c2437c827d0506252c11a82ab02021fac0af87c502562ee427580691321104e05e82b919cd0f6e309851f090a32c45b085ab191d0ee671080bc830b02f412c82a505420a5430986751952162c3f187e10fd61f24176821b03090ed635286f0874718a431588be839b02f415281cd0f990dce046803086c713846c94341828e0d0217cc08b011a0b4a148c12f0252022c01841cb817a0a943e482f9092e36d431980bd052a04e430981cb05222d641b18373076a0f341dc83ed074605841768a9a877318cc10d81b7168604041418b6f09aa1faa1dac63305220dcc1b181cb043606dc17c8db5017a0a5409c86131022058426a8b6f050604045a1849707da202c1e38a9c87470a443f54373817a0a940b78d9304de303a1b1c0bd052a0be46da81390396184c148821b036e18cc40a884102c2135448f8b6f0ece0a0c39481010e622d0c41041cb85f236d431980bd054a0a8414a81390c261fdc401836303961ffa1b1c6330c260584176891f13021d9c3b487531af61ca437c878904321cc44a587f904b231ec60788090a06363a17cc0bd05420be43fe8633017a184c1b142f98c6602f430982f906c7114432b82c70683120c26042f9817a0a943e98db50c6602f415282a1052a04e430983fb0682161c17c4341901e086c0db86330c2620cc5ac816109aa0bb45b78185050609640808c0f1686364c1f681c515350be627181af0dc1072e266858709c6072a172c1a500610a4631980bd054a0a8430984cd0b0e138c64181cb9af606be5108ebb05e60be205ec6130cf2120c05e86770ad604e414881cb035e0b943fe8c59044a18c441a42e5852206bc0b080bd0c2619e42418c7d039a0b9409c80bd0522072c0d786130cf2120c63e81cd0682058430786770aaa0bb448f88090ece2f9439f90550ff50d060b083411006247c3af876716721ca48168bdb0e621fec400824b0ff10d060b082e59b1a1c2c621891e835f184c0d78c7d0f9a072c14884c90c2619e424181af017a19dc2b58477170631f417287cb0fa618341768663036e0f341a0837316720d8c3ef8b870c5e1f0c3ca84130f9d0d8e1e68591205a1e045ed87d10f9e092c3eb434195fa3d5c58042e5835e04e43ec42918522072e05e81af04ea072a148cb83027221043098679090606bc05e8b8318fa19dc148859105ca1f540e68b830ffe15ac5c18297036e17845808e0f06c63d5c57e42e58c2619e424181af170631f41728895079a225a172c6130cf2120c05e8b8318fa07341e6883285232e0c7ff8846851b05bc6c9826f0cb5089610d82970de50836091811505a107ee1ef83db0061077e43d83c510e507461e683c31041071641b8225101d06be13486130cee155c5c18679027205540e28251035e338c32d854d035614f40098d80838b17cc10f854d181d06be0aa8e2f048e03e4009863302d20a3401784b708bd05561348d85049a091c66f40bd8c2619dc2ab8155017a09a46c2824d048e195a0c2c94b0eca2d1a05ec6130cf2120c0e28551017a06140aa82a90c2631f44a88139152226f45848197035e354c1f685cb06860cdc19e831f0736075432d8b0315fe2bf41658a6700fa03a469f80230d6a1c840328e3b13d6079455841af817a2c24154861318fa25444de8155152206145c181391602074457e8c870ca606bc31888991192141446341d186ce135c45441af8c26) (q (ReplayFast.packedGroup 6 0x1b0436a8b94924f1b1c35b81ff199d232658e88c915a11b8e01c86e28ef706643bd48bf864e1412449c8bf112524962548cc28ff71fec61f491f95ae0e8456a476184622a822aacb2b1a922b72000ca49145a27d456e8abd01b200021a7cca9067e0d3c64344db8ec2136a0f9c5550ab607ca487c3871f95041e083873d0181241e0a5816e920b380c6af4539868e373c29c48fb868623ea46ac26905a91e961a387a480ab0154460cec9054d138e27188d51181240e3e089f3163e29145958ad700f21412480c07b010e27a247fc07f01022b5a3dcc07f0f71009681582b308ba009415a8e5b028e3d74079900291f7023c1f842b787420ada3aec0bd054d1be637c875c903b0cfc31a8c871e3a185440e42ad94e60ab453c48f9896a0fb2475c5b707da203a474c0e101b627f2472c32d064e2c4a471c0e101ce286246fc15b0bf5077e37781b903bd233653d81d914e5203e4668365121a203a46eced105a523360e28b28919316e458a434f8722162c6548395069e0bda0abc15702fd231e2dc89f6917722ec56f46f981061be245fc0db01ce28ea45eca4b147216e452248bb955613bc56a485d941e21742938abe911b2b5c55c8aed148a22344f948b394fe28345578a350462149a000c0790001223603c888c9163028c01c8897026522b64dd89cf0b722722455c1c511531f3459648a5942628bc2dc8a288483090c1208654913f06645f8489d96522b6c2dc8b3491372b6c509841115a109ee13d8ade91330d0c1fb489797e6041244ac0bd0911224e4e487df13e522460468958911f2e3c52f423d847a32d2446c0dd0001052e128814b049915962b28cb291173b2412848898802399a443c33f05b9202e017880a910b087c129402580520094231480b8056118a3fdc32306622b4a3ebc7d70ff62a040cb8ac08ffb03fc139438b87161d942b78bff0cd91f4e3e9883b05321ff23e6c5b711091da63b487cc838b16dc0e281d1078e202a442ce0b1be121e619c831a90e7399409641878026061a437c0e117e121b607080e7142d21960798e6490c71ab4757485d941e2afc1188a848717249c1c589248ef7039c3bd48359a3e069c65a85fa8f1b1e3441a47cd8f9a27e406e8a008faf1fec3eb478d81061e3241ac78d010e01fc4d7481d89a2313240ac41f014636aa409c085026a1b6436d86a116da259a3b4c0e10ed1204606d8f8102651fee0cd8193033218b454647f982ce005c0a88d328fbf00d40ff85fc80cb07fc03247d98fb22b3c1908ad28fb30cb41938acc8faf1f5c316c189154e18b23ebc195033a2a1a032c97f0d6201923eac4ef111d1f460d080308f9f39b468a89a883b316dc0ec87658eca20e23e6c0e301c2036451847c7949e26ec5a28ad08f87028c72347c18f822cb41938b1e8f830cc41918b228f7301d404089e48f4f27a468489ba8f43069c0d6824c8f2b27a471f8ad48f1b1e3403e8085136d1e364d6808114b91d763ae89d500ea26b23c0c7810f1a020403d899c8f1b26bc03a89d68f0301f404280771341058e0b182528ed3039c06d89fa8ecf022401847658a1232f20ecc1d90a1e23e23afc1a7035a094a3aec07d00ee267a3a9c4a915ad1cfe2b785ff1935011e0e0804703e9077e2db886d03be21ba396c33500611c9659684a916691be603c807f133903c60788e648deb3b2400c815104a91bce4b18062800f001c65d46f18c2a2d82376cc45041e3772375c35f1cb11a9634a868d8d82117c20b8c3288cb0ce421580f308c919de0438c988c5f0e9471f8d6306b10f0e04086950d421ac43568e6d0786014a316c62d0c5e066c0c68aac8c5f18b45528191158118b60c7819d03322aa2310caaf031a2b0a306c22f04662a2a2fec133185601822f2c0f31d39178e0ce8f4c8bb73a741a38cb68b97107406583bd060d165e0f28531834205fa293c0d91c3e39c412e41d990a20f341e388fa80030764000450587522c421b6c32307422c421b2c36d0a0a272c1b289c48a0b0d9c1b48b1886db2c544e4836d165113ee4f483a515a9138e46083a7074227c2270c19503322a2226ec94f18e6345a26bc0bd0fe1087610e87e08273087409c87e086a72b8416941398be604e4154868e83670cf41fb41658be617b432a85310a6600c209cc7f505561f140b287ef02721fa47e882371de504e60b287ef02721fcc3fa82ab0f8a11ec1a987e30af606cc3f2848f0b3615ec14d81b708c219b42ed8be30f6106ce10782a9043e08842fc85f704322d3c2bb8cef020206cc14d85fd05050d4e3fa82ab0f8a04e43f981650fde11ec2d3821f044217e42fb821906a616142b481b3053615f433687a916722dbc141810116822d3c3f38487978e1f920b2c1390fea121c3f9821f044217e40b284891df105963f4847b0fd20aac3e284d70a06087c11085f31df6042c0b286090fd6250428287e70fda3c1c65b44d7843e15bc15587c51df618246bc89410f621f9c3bb90231fd21f92256c62b0fcd121e3fa82ab0f8a17cc2f684870fe209a432b848588b21212243c1390fe6087c11085f9043217fc7928efb1df21f8c0808477190a1ea45b7829b199504e615281391bf21fa209cc7f5201e1fbc05e87f1054a0aac3e2821f044217e424387e7095a04e423b8ef8895b087c24787e520463bea09cc4970fea1e647c887c10d32) (ReplayFast.packedGroup 6 0x28bc041893883270e5c0b581c51ca201640c98427085a03cc07684650aaa3d64233802f091232542dc81190af240942af84f9115516e6452888f0f1a03842dc87e88327071445e8417115a12240c98e95058e00bc18f833f054a18b464a816f1a1e229406c8c330d8e1b046d98d5d10b9064e45e841703251d560d787358d821b545d645b989462b5c3e08b2c80b3349402c439782d60e5c0e285b91b5a39442138c75030516e61cb816b0aaa119407684170b72044c6d245b986be1cd44474397872e05ac2dc46899ace31d409745b99ca231d46d2439782d6071445688bd06be105c1cb8e9506720cfc6d28e57022a22943dc84e31866240c38b86c70b721adc73689e8872f22b445e8417111e1e3434480db1cae22944d68bac8327223c3c686891cae24e4452416b838a16dc22a863302d6064c76582c7057a19541218b691ab5064e0e28895038a05ac0c98427017a044c0c142b9858e19520c9c8bd038a05ac11f86330482229422b8455082e155406c819315ae2b7c4f483a712020cc461986c70d6e1a8c73681891c7222b20c9c0d9057201e44938c33115a1b1c4db819316590ae646389f2847f04546d2416b88ae18cc22a81c5047e10ac0b58895048216dc4478d5106be0dfc15c8a69136229ec53c8a7114da27641d4839710c50ae64478b67031216dc3eb839b1362281452f8a7114da01fc69580e314c606a452c416b8b6e11540e287551aa208fc21586330482105c0b5889907da01cc047839b0572019638b806513762b5456887a713d11c5e4e78b23163a1e9c4fb406591ca066c032871701c2269451289d10f4f0d6401a8d6300c51c5e3508b890d2a1ad438d806306b227ba032ca27138e27c407080648573109c3198c870c2a1b8432a823705720a2440e416b8b6e11540e287551aa218cc120837f06be08fc215845702d6284c4dd8ad515a21f64070807d0f4e1f5c5b3839b0312233a0b5c63304820dfc215816b145e2c8c58e80e106421bc61018fd682d70e0c1bf86f10c6609041af816b084e18cc4a7864f19d60a2411b8d5a82d710ac3fd80e111c627fc4d28a25144e33ac4b582d902d61ab450487171e9d1fee0cd842b11ca3f5a3aac23f08560714319824108ae115420b87551129016602c804316811f063e0893c8eab1f0445280e10aaa0d7c39a838911921d5456b891f15be2b5404284a3072e3ca23aac35f0aaa020c3fd8b2d1646128c1d087548ff71f040cd85b9163e233c6b384e28e6b1f0445280e1115a1e3439a893d15ae247c25187fa8e6b2cb459184a30e6908fe0e28633048211542db8417047e223c5198d51112a0dfc352c9b1140a29ec52f8a6d01b230cc0cd807f163508fe11f81c50b6e22541c1837f0de211546a886330482115c20b89b3135e036c50989bb15be2b44619807d065a1b1c4a48d030d4a08a4544819104ae2aaa4d7c4550c66090422b84170106036c1af85b71aa226e44d789ce9373020c06d85b71aa20d7c1bf89b9135e26924dcc19b0106036c61986a50d820cb436a8ba1138926ce12088e9134e28e403e85b71496066c4d986db174126ce35b8c6d148626cc1f68d95073639b44e949b386fe3a94520423f8c66090445288bd01b6105c61986c70d8226cc56b8adf010a0cc434a8d03032206745448aab158608fc72049b3917a105c0e286330482229461986c10daa1b1c06d8083136626dc596889503270e241c686f1163a3a840cc819315e62a8c11f8dc2936f066c2dc8c6d0d462c7c19688c907123a124d9c0db174222b24d7c133135b1b5436b86c1184a393406449a981b604ca120c2411a1d1a2644784170d1222f44d0c0db01460f44064499f814638024cecc3b076d09fe10c821d027209fa4cbc077026926460428b7c92eb408c5a1497380fa39ea035c5a500d5259e06d80cc920b024448245658aba15924b1c33d1b810ff62f8824686ab0d541fe49578686255a4b0c0f91725254603e8c4891d7163c585489d84863e92392c0311d9237da0e2c1c50e4a39145d14725838a0b1c0e280ff11d63b94233831f0686229444780e10fd222743a98725010624f60cd8bf091d723ac0e28651111e22745d787910aaa156424e901b1ed523ae2db8b530f220fb215cc2b90255049609282d2855b0ab4093466d817a119a0e2c1c5174510563368609082920f630a85330ca91d8606c86a48ddf18d4742843a8d370d0c2f0c09907e913de64a8bb9067e335c65a41c5838a04541c8c12305a50d962f38bc883bf0f1c0ef400180020b942aa434f945a1d8457841df874e081c4f641c58c6e395c2db8417052a0fec5a98baf1ee21e4420085590692221c1f681c51a4a3a1c0148e510c7618cc80d82d305520484158876908760c5c6cf81df113a13dc4a841df9e32165441e85b707da0d3c27b888d0dde077c2f041c596a61e445d788870ab20fec1b288eb0cea07142f3811301fa384421d4365975e15642008f7107f618cc80d869b054d0d3e44e88a508222322156c0d108562dd423341c5929e1be42db8c15069e0e4472b841706ca24f415681c5112525465778a4712c22aea4a7c12105a51e9e56e8d550f4d24f649e8add147226ec5098a5f035e309c66c494994721b4450947d7811e2f42316c62d0fad2506216812c927b26e451b89e714223abc60d8c32924f249c61949399866))))) (q (q (q (ReplayFast.packedGroup 6 0x8242c28c5f0fea115c14a8d7507ce173c2af858d00060aa409c82d31ade0b7c2e240038fd234743d48b3900061f9210bc4571ae9082605e87f2816f18542c080b71c5a20f20f4c2af06a505960b281d9855e2f320b2c165017a000414a843d0eba07640f481311d6614444658d1d0f661a6425784b3091e0f0445b83ab1e6a21a20f4c2690a220b4c2be85d5056221a20ecc001017a23620e2c47b106d0596000885482b706dc353410f8b36144a05bc9550c2a1db411e8cbe80e323dc15588828003000403885b7058a0b2415d8c3d016e133426785b712ca3e3c4c587650946266205bc5b7187a0d0c2f785f508ce03cc112892d0ac901c608780b700e200042db80bd044a2d4c33985b306ae078c218410f80e20004164810f02b61fa2087c0b7054a343c05e85b70002089415d82c9058a01c4339810f0e02078c6b381c503b2221c2358fb9192a04a446688a90fd210ac4bb8164838b02dc05e810f000219cc2db822503c607a43808671054a01c41bc87e904123ee464a81c51151082600085b7068e1e9477085010c7213ac212883483b300042db80b7017a089410483471dca1e9477080f30c720a1a087c21707f6000416480711e1e1e0405b86710b6e02f41128209054a343c72882bb05420b1420b812d025630ec4a0810901e617ec01882271dca3d6427b831f0bb60564271810f03b21c5a10bc0b70ce2320a05bc0b71ed202dc1a6800105760b2416280710b6e26745ec82f917c2085c112c3bb1f52119a10bc4550c66115c4ac816d84860a9a05bc00100e202dc787816c83bf03b4694812882db12244078887175d043e55c810f03222cb205bc00100e20b2405b84171b4a3b4408f87e902da07161e387e482db29cc5228977102105964718133094628b436c8af11642089459b415b96a2056c539849d1655056e24d84a914f1043e539886d12ee2fc205bc071016e115419f800105760b247cc8ed107f60d4463183930b12187c4a0810b021a23046bd40b780020aec164812d00020aec162807103fa10b4079842b0b62119c3c884771f3204046dc8595052a043415382430caa140c2b984e30b7a1e1c3838697125e21dc48c828111dd02d6319845712ad01c6038800106860aec16480b5005616dc6f1809b025a01bc10b40b58686119c2db8001068601c415d8de3059218cc5d583b3187501c600085b70686354c07988af000203cc1a18071015a16dc6f18d53069a026c23380f3085a2564121893e80e316dc00083431686378a000c001016a16dc038894d068607146a884cd09a60a940b6896c816b071400085ef00e225341a180b517f2260426684cf0bd211dc14a843d1f32043c4cd8969065a02dc1c582b912c902de05b88e917e1043e2db894d130215742b1896f18320efc34d8979133625944a3832d01c21bc205ac2411c3901c62db80011dd617a42ab84cf0a7237941a38c57006217bc2fb80bd00e2395c6fb810f054d01c62db80011dd617a42ab84cf055a14e2032c231151101562ac8b40807f2adc0eb81db13c100060e2803f00ca03f477283550c66192c4b08651068e02f4244823f0c6602f41fd8289016a35ec2448351057a1a3c2db84170226050c085843b05ca059401880551bae07c40c4815b0002223445981df18ea0e6421882a704520e0c03881d710bd0e0e5618a390a4e284a0adc38302b6351a1c6cda509110d56032803f01fa0ab47724071944627b451f8927138500fe0e2803f00ca0d1c2db8ee51e4e00ac07985410c7201c424482878dde0d52038c1c5007e01941a380710b6e3b94015854101fe0b4c793828701e618e45d5810902163c1c5ea8d5a86ab0fec3388673072e13aa02ccda500b101c6032803f1dca03fc16982b11ca20d540938b4116860d74038435580ca00fc7ce43118072264201fc03f00ca19444a7862c860b023c44c416b85b20c84182405b86462fc202ac3b51ca900fe316816b00b607140b5862d00ca192c22b83470b6e1e340968287007e0e341c48633017a18dc1588bab1af615e42758355006214f4188805486ab009c29485b51f9500fe316878d025a0a1c0e2816b1d9e0e2401f80650c9618cc1aa83b7084a17ec764875c83271b74249416b838a18b4032864b0c660d1c2db816b032612241f683fb0212042c2358d7b0ce610ec377815a8327019431683911cae105c27c819282b70ec40ad895a89f30d7c03286510c5a395c20b876905a6048c37c84f902651e36032862d072319441c8416b838a18b4032889506be194472b841702d6297c50289b114660b4c493812313b105ae3c68769082e05ac51c8ad713762b744d686a482d71e343b4841705a6048c27c816b11261a9625181348c5b07142dccda5112915e60d5823c8aab01f44d044f98daa1b5c3608c2509f23abc4d689d289f3269461989a6872f35ec1da8cb4855b02f47cc419394be28144d88a33124e27620b5c6f915ba27343ef89f480cb05ac0e28193068638742db8d51082e394460a8e9508ce0fdc079837f072e0ab409682870aaa13e46d685b70686354474a86f9182a39441fb837f06aa0e0c1a6839b1c3a105c30f806507f6108421483b111bd155664a8ce9054d0e5e0b581930b6e30540e283431ca20fdc1bf846701e633f474a8e1d082e0ecc1b28f3f072d13e63528a32872f1f3456f8a4b14f6) (q (ReplayFast.packedGroup 6 0x8ee1ec823a8b870f642e1442f87b210ba31ec3d91ae118d61ec8d3a8ad30f642b445fb87b217ea2e4c56f1fc10fc67db83f084cf09941338c2e83f7099413381fa875f0d2c5ee83c50e461cac1d745618afa35da2adc6230fe10d6e2ad85610b91030e008801706b614ea016c0c3018a005401682f28c5b07f460e46218c4a163c7c9461f96822d0c21b835d0052287a307c7e50fc62f143f5460d925e1ea459c84ad177d182e0158d288bfb37845ed88d28bef2f0c79145f58c123eaa2aec5910b3620822abc55d0aad15060a38540863b123463c42fd863a0bf21bcc3790ba1090630782408bb7111c70343db82920f6a09dc0db0275144601685da84bf037412f43758c4614420bec5ad02f90b761ba82dc8a4703a42914107855e041a2f7c0770bf917a6041877a8bb700bc2ed45cb864a172a12fc18f04bd0f662f483d88bbf026c1a18c128b9b200414d884c8007114400145c584d21f4a2dac0911da51656697888502fd163600980be87cf090c1f34589880a22140e3453f86fe12220e9c1d317310e4e1c98620894b2c1458184a5160113ae1c28dea82df168429f415382a62eec0b744e389d6138a2c0cdcb054d150e0c88c6c850f06c414385428af32de46fe8d0f018a00b421b44d3892a134c3a7456d8a7a2b5a2a0c2130a8115960a1813f1722352c19b85d0816f02dc2334563807e2b2c55581dd13d1157622888808aaf000c44045419faa366a29ecad513d22b443178a4e8a73156c572452d9b4a2d045a18383838a2e7c7dd40658706019450945298d8a01b2293c63d12bd144e31e8e7680e301c46388974886f0fec21a84370c722dc2288c62511ad13ae0eb84ea8a0303744af43978ac60e5a186c01907fe0c3227fc5e70bd610da27cc3a71a2913de198867687eb023c1d983f489eb115c22a803089e31834503822d142913ae0ed89de89cb13d42da444d865e11321fac33707e9138e27f89e289b703bc6b444d581fe117a269c6b71cd9134622e844309162cc2267c6230bfe250a230c59d08c101960328ac2899b15b426d44b3861e3c120dec62b037912be2c985091e8d0e561f28585072912a62d681f6837b188c461417d837a05f2253cb730a75126e2ff863e8793409c5e3439d976a340218dc269054d0bf65ce831a825b120423a810b1d9a04b47f58e648377132c32f856f0bfe142431285cd0e7e1ec43d7876f0eee1d8c7a184f10b763cec31f818d05fa0f241ce80eb0d3e1df437281b9037605d2225c2a7059d10e602b8431854e25f2212c5ab09c90a06155828086fb01ec3998d1486f72c0c51e841b160d05b6037857702d9057e2d3820f1cd502562b785ff0b22173465c87b10f5e1dbc3b185090efe106431f40578c16057a021c05d00ae02541be837b0b0a010c1c7442185623e0a104c2ab04121e0a1f3c5f31ad10f662fa85ef07b10a067b08b4b050104ae439812a87c71cf413943d98bee263c34943bf876a3eec23a43bb8ab2157c2e44251848609442f98654876b17ac2f88654873337745f643978ab2157c1a88f148727063c0cc8aaa872314bc2968030871b0cf431a42dd867a0b721c5c0370072268a1bcc3d90b4a39a46fa43558136171c6ab43538c9a191c2fd434d8dc636fc68a42f988320c9422641e983d21fa216fcc2b1a290ae621f882c845f08bc5d34095812a243c76f42ad9c82054c7744289900e0a5c3ee4287805a09ca13fc35106ae0fb20fac0770de505f60be81f484db171c16a41578346055a135c29b053a1f2a120c4c90cc6086c7898b46847f0f3423c84d4844b11e4223893a8417082c59f41e983d208920b2c26d02c908f66ba8652844f0f9c1f18030844b29dc59784a1166508460cd86a284172c5c53a84a514e507a60f48a79094e2cc20f4c499093a29d20b1c26502c507162ac855f0b9d058e10f816282db169c7cb410d8b4a0efa05bc34706861742001c0bd000501c62b1898f1681000e00184d109a6158c21081e8800702f4038800308ae11540008c11124202dc47981c512420aec67385b1124621ec7cc82ab02021daa038c0bd00e202de7b8810d071901c60388003057636e205ac20b042200c2038c0710006115c22a8c1080e302f400184570c661154000829505920aec2d880b51bc6401c215807111b634743d48b39016e2ff4424822306e604ac271810111da2d9443a4071925601c411240b585760b240b680b4844b245c2478b0e816b115c3198455112202d44ce41e987f63eb20b2c26b006102de46d88cb091e22da001c63702ca000c05b8fbb17c102de0b280030ca207a2001c00308aa18cc0b2875d016e321c12182690caa148428180bd09121fd414a8225047a3adc1138b530cc2229c304857b0aea19bc488891d0f6206dc7aa423d8c66090c13486550452091c05e863b1a3a243444d8a2b15de1ea40cc80e304c62dbc37e86bb0c66091c515822901763cf4523827f084e35ba112c0bd107618cc12182690caa148428180bd0912089411e85a70c66090c13486550a42403410b423d8cc2197411e887110fa06dc2898b5310ed08f65a981b90556198411e890b121223f4314848f1a0a2ebc3df8349089508f6633823d122615fc2ef423d8cc2144c3db8914844f23842ba88f0844b239c47a8b53087223ba104cb4b1a09000e0b286330eba090c13486550a56) (ReplayFast.packedGroup 6 0x106c197811513d224042828c3315aa1b1c742873906be3b521eec5290e6d0ece1738eed202e12dc44d4395874e2b720f5c4bb09722b6456d81eb08122b420f7c3811d0d07ae25d8ad909722b6c2058a131dda12e416e84708253297c26084c3008a293c0518a5f15b62b7409489bb19b200dc44b41299b920e52093c129024e384c0f581ef0c690e5624b8a5f149e0d0c56e83b307ba15844c683948ac3297c03b85079a0e27a21d9cd430736141c4c6834d15aa0ecc4f445078146036c03b89e90cb22b5420f8983000a36aa0b2c8ff006e0da43418052826700dc3c24131808a293a078c68d0da9011656d80450177127456e40458a0e04cc09880450fd2130c3e480e10ac20d0c28380ff008a15e40788a3901761aec36b813500e60bdc0b2880a8af3090c20b86d114720484213842d159604e42fd45618a0e2b6c56c840b026703dc50940458a0e2b6c1148b97142601142058ad8808b011403e807707ca26ea022c045082e141c1148b971426038409881330daa1b6c3608c331472048421582d115aa000c2b08189036231b456f45618ffa141a022c50701e2011451c45418daa1b0470f42f7810a01dc56b8b6713d101162838229172e284c70f8a1301c22b6c36086d5124a226c56b8add05ee33644f489bb008a3a5a283cadb18622b7456180e7024627a417b86d500ee048451c86c115ba07e4066839b0752105c20d8ad511122b6225fc32d15bd12b60768a3888d7359c4dd43e59ace27a21cac46b15a90e3e0d88b9085ef12744cb40b58b4e30bc05a85ce85c7171c263416388a2058c32d82e30ba20fa463242e3829211440b1865b035a09c40968c2f0959058e29a85370a4211440a08163098a0b8c6174093812614d429b83e502823312049c1491f660f9424084c708b20eec1ca8585071e024c61b81a71db20bdc0088c76895b196c16584c688d7303423743c3806a01f41e1813c8897076c2f7440d88a200921f8c12d09810f7e150867a87b7090c32943d987f61cbc5a042ad855a39040d38f66868304b425f4241852e348a0dec8610fc20dcc05e83410fde403c3f387f507f206f43e48c930fd6086c33182751262090438482ed1b1a1f8c7da8266868302f41b981bd068210f42418ca91f3e1f8c3f8879d0fd50dce2d487ed0eb61fbc31b83730b5e1f921b9c4d70fce3f343b787a31816246c3f4435d8992143c3bc400781ba38d40ee86fb0d821b7c0038cf0807f00fc56542898afa19a20dec1bd1062189c42c40958c4a025210bc2430c6609a466f82170ca909ae135828883bf01ec1d28984811b113c2298c1080d717fc6dd40699b9601ac0968477011a16a43f7845108b6077c154812b00d20c6e3fa82678fc20aac3e2406988b212140348b8083bf199418d8c61095a2efc3dd86970be90236035812d08b61164228866508ee099c81587ef06ba0aa4095808d06e62e04225813903be1d7a1aec6650636173430488d118c10c6e30687f484cf01ac096845108ee40ac332826706360aa43fa860d0fdd0c6e168831b05a5099e14a88d504d507ee0cb8a9080d701ac290812d096a116422d85d280d704b422d8459182212d42e9865105aa11dc2288beb206a140c1698295055235d40e2806b0fea1f941ec87e682b7086c0ad416387ba1312096c48302c61d6c262816305660ad47f286371676396c2f8855f0259058e3f983db098a07ec1f287f507ba0fac1f48dcb07be1f942cd84770fe217fc0b18579078215f4153826b0cce2c0c50e87b1081a3fd43f1416387d60fa41ee83df0ab6372c23b826706ba3f44235810b02c615f400b8667038e1ea42e18b391b0e0b4a1efcb811b8a3af4171435d8c3e030c5a080ed0a8203441ae87251f75058e44e83dd07d22dcc18b843501da058c7ea43db898a07ec1ed83de879320b440b83c910450f7e1ee87f50fca1fc43f3849108822cc21edc1fb098a0fa41f584771702196c290852b0a060f941ee83db04da0aa414a87f50fca0f64414857510190f667e087bf0f761dbc34b878b0f5a20fa0fdc4810ce2131423b83df03f615f46bb87a916721ec43bb876f0a0e1fd42ad855d177a0aa42be83c10fde0f642df863903fa36c4169833707e1141e1fd83c11b5e1fbc3f187f111d61fb20fdc57d1aee1ea459c87b10eee1dbc12181fb0fea15742ad8bbd02723d7c1ecc55b0aba1a043f787e50fe212bc3f641fb8afa35dc3d48b390f621ddc1fd83c11b5e0f641e081fb0fde16442fe43df8ce2131423b83c107be141c2be87ef0ac21ec43bb8fe10a06311c30a860e8a0f15f440d8855104e17d45e285930f62211c3bb86150b76140c62343df99c234d419b8d1907f60f7c1ab8daf169e2e040568b491b9a141c22545fd8b7e18b42fe42378c66090c32b82370c9519c63fa857d098a11dc3398d770f621ea43bb8b390fde0f042c885bf03fa372c0de8bbf05520b4c168867103f60a9a339c57d07821fbc2b087b10f521ddc59c8fe10a06196c65086718b2212b434087e509221f9a1ecc81b10aa2164475884e82a70f640a943e787b20f9a26dc3d909b5010e1ec804286a70f641a9465d87b231c2023c3d9008d194e1ec874282ab0f640aa43fd87b20ff2326c3d910d5091e1ec82468c970f646bd464787b233ba024c3d9009107b61ec81ec80830f6402041e387b2078a11cc3d90471))) (q (ReplayFast.packedGroup 6 0x394480811515ba2054527414f95aa041e1d08adc81cb0ca40c486950e3600ac01780c31d563c344679048815306240158027005e2b0c5cd81a903622aac5448adf029e041c52f81dd0396039456b825b15aa08ec1af80a907122b4413d82d905de1c6438986e50e3605dc71d81d50736384c27d40a991762b5c04280c315b61d4c09e80db01d2038451c8ad9142602940548c8904f63c0c27484fd123908ee56b81b1039606240138d25149e08ec04286950d6238fc283425b958606c40ee81cb020e297c0728ad7010a06245f880db01d2038451c8ad91cbe284a072cac3036207740e5810714be06a4013802f00562e6c0c480c3039a2b4413d80e51bd6353c275835f070e16dc8058adb132a169c70989e900ee096c75f82fd05ae0bbc204871515b21a7421580db1471096e56f8ad511760b6428b877305dd039656181b103ba07340d4802f004e030c0838a5f01ca0fdc1c384e71aa22b6c13d8add093a20ca072c39b035206c413d8ad10396009c017802b17362aac56f8189018616dc62f8d2501ca341c52789e91a2a1ad4388871d0d4238ec28d80db01d22b5431d8a3908ca2b620e5cadf01860cc4196832715ae2b4456a81cb1bda0b6c1bc41dd95ba2b0c0838a5f137601f40d88adf0312077456c825b065a0c9c5688ad505b6030c0d881a9005600bc233864f1d59096e0c48ac3020e297c4dd807d17e2297c11dc0db01c228e4116c0ed142507760748333094204f20c5c41b15b9041e0d48a8900560b1c5c68265158a1f241198a13172e293c0838986818f1b0c3678104818319345094007805600bc04c82e51556051451c80c10146027c5278a13022a045c80989e9159608a400340c1828a28e4015802f01320b9455581ab1512053c06e8189018e1b2436186e50e06062c664825d03aa284c114822d202603045628a4f001a0af401b8acb0016077416c89e912ba2b520a2c0c301de08ec12d8ad70132044c1b58031028a0e3456d8407941616e4233438d81de08ec12d8ad70132030c089836b028a19b4759414594260dac56c81450186405c1bf83ef071a2d3a1b5c343067a405a1b0c1ab15bd0b7e0828a4e84b708ec509825b058e2b0c0718113149e03bc0a1811915ba27a448083a71a2a1ad437f85e315be0b7c0d58cc915110b7e0188bf517220d1c29e8ad508322b6212dc11b0476284c0898a4f158a02845658279023227a44808add00720e9c6b68d14847702946af4131885a109c11d4129808a297a061c0c304b6297c094813082b701dc16f89968253030c0808ba3025228e4061815b15b203cc06a80130805096e06181291472096c0898ba2869b04045d1425b82b62b6456e84bb15ae04a451c8113149e096c50980a1023227a44808039074e0c46690806284b704a46e88a3882b7051c0ad4165868a0b920adc0c3116905162058ada8207067463640e580fa01dc28389ba8187040c0728ad9096e297c0948a3901da284c07084b515ae021456e8497026a1b5436d871b0e72030c227842b15aa0e847558ea91ca625ec5684103882e030e0728ad9096e12d456b8129147203b4509810313d2047c24b8a5f010a038409a86d7184a12d456b84b714be030c4b884811e3a1f1a081ca5f15ba04a451c80f302063994527410381c20c42072c129147210f409684b915ba040c20b841915aa37440948a390226293c56b832f15ba125c50980e5028a26ec0488d6713d20e9c1a64145825228e40898a4f15ba2b5c07788ff028a04644f483a71a2a39bc35a8ad10d4206243964103825228e421e812d022610f409684b904b6059452789bb025228e424b8ad715ba0cbc50980e5081e10f480b8407020604644f44103814200dc1d3879f1cda134c1af836106d61ad43598e850e221af43678ad51e7a040c0ad830684b7293c21e812d09722b5c1978add092e359c4f48901074e00e41be80630d6a1ae435e87470e761c3c1e984950ae216440b28a1301ca1a842268f3d0c06188c28a825b1b410d361be835f00b90596256812982ca04a41a68ad7076712d4096434d869a05940968128869b0ecc4f4834d02ca297c72b80f915ba293c1d38d1b082e107c56a8e2f048e0ce46ec80151c910ece6b389bb069a059452f80850782036c24b81350dae30941d98e7f00a62b441af8e8515aa2b74262898d09f3395c52743b382ca04a401b8a4f1cae04b21a6c16514be021406d8497142607ae2a0813482cb125c0f58ad70766293c0518165096e2b7456c841b01be0cbc03687450d861b1c36086cf0d6e0d34509901709f226ec7458389007a3a143ca44f981462b5c01b8d5d02061b4414b825b158a0b1c561434d82ca12dc56c8add08360ecc52780a300da1b1c35b849703d62b5c07a834d137623fc286808b09f227a2286c32f01be106c03686c11aba062436387390e8a15841b38ad10e5a2fd456a8adf074214342e545618312394c1ea8ad50a2a2e4456f434d81ea16d20b2cadb0766293c05181eb15ae2b740b289bb0ac2359c52789e912020d322b0cad7074e0f92294ce8515a1124e7768a12876704547768a1315ba07ac56b89e912020db456a83b315a23bb4509852915b6102c56c833f03d60b6c24984170f2e399a249ceed14262b744f481eb15ae0e9c24b8c330d961c3c24945299dda284c1d98ad103d62b5c25b8add15b2) (q (ReplayFast.packedGroup 6 0x3d6456a8ad107520c844c286db172900d656e80c30fd2007c527804f000e297c0228e571426128c56b8ecf137600d41cd83a90916123c56a88310b5221e201ac03501c207d202dcac5000e297c03b822f1585013e56e800714be2b64250804e803f001c52f801f1472036c03b88b0803f03b40038a5f142601dc5ca8a13014200e444b400795ba051451c8005000e2b6407e801f149e028c02d89e901162d9c74e803115ae2b5419f841f15a23ac439086cb019d016e0038ad9028a28e4061805b082e107c56a83390309016e02f801f000e2b6402d8343067e0ce42b6405b800a352a00fc493022a27a400f8ad71202001c56c8145147200141b68ad50672352a00fc00715b203f400280991d3d001e0a28a390836030c0038a4f014601b436186cf00422b5c00f82c10fd22b2c09782c709322b1456d82791be6385c4dd401f9586030c0a28a39000e293c0108ad70132106c09f80a300da1b1c38f8005003e0b3408e89e900620cf419b8ad115aa0ea41ac40218836127c13e401f828a28e4003813f149e028c00280c3057a1fa4148849f0a262b5c1a28ade800f051451c811513d2001c00e8021003e03d407d8a1315860e4c282819d09c22b5456f81511d1d001e0a28a390836001c56180fb003f3bb40a28a39000a030c509895315ae02641b58030800f051451c80c30f321402002c189015209640028ad901d6007c003814514722b7420d80650a4e0d82003c0071f1a02a2003c01f142602a40028ad901d6001c52781170242048c52f8a3915ba27a420d84a100ee00ae61a81ae803f001c3058a4e800b00ac01780c308ce001c52780a91cae284c0028a39013e062431d8066800b001c5278005015a34b2003c0c30fd2016c52f81451472028c05480dd003e001c08080050176105c06486c30d762b740608ad90852031c15e8ac519ca091c50940c79ace04ba05dc01f000e02ec56c8add0183126424f8adb070a2b5a05dc0c31415019e51c80dd1ce9016e00f800700b60e1456d80bb009d016e6a0804f81861fa200fc00706be02a44dd801f14be039c355896a803f26ec01b80a9028a28e405180c719e1001e00280a90312009c01780c300b627a40038a5f01ce01dc02783ef00ba0e6c4dd8e6d15ba056c35a86b3093a1a8400f8ada809f297c0738189004e2b5c033805d14be0f0c4dd400780b627a408080071a1a26ea003c0a9028a28e406e8027018600140c4802f00ea013c56b83ef07363a147368ad10d6a001c25f86a0809f01d402780a9028a28e406e80050312019c34a86b1072a1f3a033c3290a51016e00280a9031200ac0618d071b2a26ec56b88ff00b6297c0a28a3901ba028c67886c90d8e1c0c75086a304c22b44197863b1eb22b6202dc0050186365456b80a9031200ac01381071a0e039c0618d95137623fc56b8e05026a0d9c36c813d0bc62b441e58adf05ea0e4441b401f9d8e3a4c5684005804e001400f805d1375007e0338a4f01522b5402d8a5f028a28e405180c10d8e1c7c06e8005004e00bc06180cd003e23fc1f7839b15ba107c180835905ae0bcc56840cd8312009c01780c318da1a8c56f832506420c8c56c8ad115ae321c29783f68183051451c80dd0192107c56e405b95aa02a40c480e7019a26ec03e80c100b62b5a060c02f004e00ac0c480a915aa00140338a4f019a26ec03e80c307ee2b740728adf03560e4454480c1064a0c8456c8c8715a1030603e80e7018604f435184a10d7e2b6471b80c081cb02a40738189064e2fc2066c0e500ce009c0618ced00b22b5c3f484ab0199039656d80a901ce019c0028ad5031200bc0618f391bd62b5c3a98323010a04f2033c067000a2b540158027018634944dd80e514be07741928321064e2b645688adf1eb214cc64340e593762b7403e8a39083e204451c4067828a02a412c81211862297a002cad5015209640728005028a019c4a78a4e80cf051452f80a901ce2b6c1af82590312019c05d814514be381409a89bb0db61ce40928ad1039a2b5c7298adc824b0c8409e4067828a297c03b812513d100160728adb06be2b540548a3901ba019c52f8129149e028c56e849d083e260c702898d000a26ec0428dab15ae0e6c09340cd94162b62033c0a91472037456a8189029e27a40bb8a4f022e2b2c56e841f0752033436486c70dca1adc38f8e6d00ce0d644dd8aab15a206940f781cb03be2b5a0bbc0e515b60404759858b0cea17ac5ae414f815228e406e80e515b62b5408a8add149e107c05180cd0d861b2c367870f029e2b5c0bb89bb06ee11c20bbca4f006e0b7a0a7c14f1d4d039656a80a9031203944dd817714be051451c80dd03f22b5c47f83230d4607743638a4f014633c20fcc0a902ee297c0a28a3901ba03944dd8ad504b20624015802f01860dfc568832105b2077452780a303f22b7420f8dab0736178411d8ad9202e1e6406282290f8508ee015802f1416119c1b285370c6619520fcc3210312030c35186c70196032456c8417141507760548145147203740c4811513d22b7403a897f075207e20bbc0e513760d7c56a80a9031200ac073807d02ee2b5c1bf8ad1064225445278d2910de284a0bbc07d15aa0c8c0a78f0d020f128c56e40e586be2b54054838507122b5c568817714be039c042810701c905de56a82d90152051451c80dd029e) (ReplayFast.packedGroup 6 0x3d8a06dc40d1916339c2af84c101b611b2087c7e50176043c098812711d63ddc2d480251eca20aa093cf77105e00947b2410f88fe3ddc2d482f1105d02ee1b9803b824e02f43f28593026215c409b885917d21fa409784790282210c398810f05da1c8c3938729075e2ce43ac878f00761a1c7e284b10176112422541418fd211e41a5859306de1efc2ad8bee826f049c5f4813682772ebc0de4137824e1f941a5859302621fa409b867d08ee0dbc3df89370fe904de3f487e50bba0894423412789ae02f4098835f0b6e049c1f6813700021e6459241278906049a09bc7e9088e32ba093c295017a1f941a5859302620a841528137195204ec0a087cb024e1ffa0a0c34b0ae206dc331859306ba1faa09dc8050fb6210c33181b70436186c37486f703fa07fc4a587c504b23f3a09bc7e906be16dc1f6813108f22ca2067c2ab03fe033a098c3c50fc904be41c848f104504a60518750824f18142878161099904960a3806b0981048e31d845d0639019e03387e8821f1984087411d8c2a18c46568d9f188e3c2c658826f0ff1016e31482ab1ec21efc3bb876f0ade25142ff85090c423d0c494805b185205cc10080b5864a35ca056c1490ba2131c10a8213186d01ae0a38637004a04b2026c53907722f2a025cdcb009616a422887f5009a1fbc2ad806b087a120c65487f10fd61e7482d406ba0b61fcc02585a90fea3de43d48b390f5e1d8c22887f1009a012c125855d0c12114c227843d0c46190c5de82590826099a026c04b00d61494026406b80d61f14229844f1822012c2d08ffd0a3a168c61785d107c2140c05a80ad0fe502d640d87f707562062056c0ad06261ffa056c29b0aea0eac423406b88a6113c608804b0b423ff42d18451087a02b405a8c2f0b061fd43f1855b0fe611fc03587f0815b1684292817b19b901ae2d385d11f120f84281856b00d61fca025c123023a114c22785a3087a013428180ad009614bc0a08c2f098611dc3f983750afa01aa025c11d015a0fec0268453089e30442288dff0492009c0258477096a12dc0e282d305aa11d415481011cae0a9c6fb87f30ed60872025c3fb009a114c2278c11174610042368e570096071439284bb054e09b2056c3fb009a114c2278c1108a2313c8078483046a300c654840108da179c2f68dff1b260c5c2b3804b034a10ec0ae80ad0031047608e812388a21fc208ec7ef0fda3bd42848625023a1f84301843d0c7e1e8c3bb8123024a15c479187f306e63534413412590320dcc40d41238c4a163c2848603087a18fc3d1876f09e605c43cd8b390eee114c227805b1f220aa415587c50b623d9c3f187e50afe12ba08ec7ed087a231423f905a820f167482b40f7852e0822078cca30c810396300878881b70b0476040cf9c363782066c3f30d0100f606e803c818f0f1c59640c38afa17543e240c186a6167a05dc5931fc5016e3118da71bc100460088015002e071c02d40a999821622046c5ff051102261218ec90bf5019e3cc82b880cb11c4237855f0be21a2a02fc389120901360468453089e174c7dd84b5175d0106020804c8007000c11b405b8b06191a022c0a50262035201ec18f193100d619780eb0d3d00ae1228e40803f00dc35440079aca3452002c0c3000e297c00f89e9006a28e40028ad9007a26ec03e805b15ae00ac527804515ba128420d805f1b2a0dfc568832b0a45017e0028ad9006a28e456e841b000e297c250803d137601f40618ad5064a148a015c01f13d2016c56b800714be00f44dd807d005630940028ad9006a28e406d80c3014625ac1af8d9515aa0f44065405b800a2b64197800714be12ac01e89bb00fa00d451c80c315ba106c291402b806a28e40038a5f0d8600ac02d8c33133e284c07b8a4e80b700d451c800503162b62015c6c30dae1bf40028ad9000e297c01a8a3901b62b0c015801d12ce098422181368057001c52f8035135228e2002c02b000e297c0028d40809f00dc082403d803e0f92002c00714be00d451c801f13d200145b380f91426387c36086d5175a11aa015c0351472007c4f4800500562b5c5b380f91426387c00f89e9000e297c36086d5009e01f44dd803d039a385444d404f806a28e40038ef114bd00ae0038a5f006a28e406d8085009e284c01580351472013c509809f000e297c042813b158603fc56e80db0186107c56a8135067203c2027cadd09f203e40038a5f006a28e406d80c3009e26ec4b98e05082e0d9c6d48ad0809f00d451c801f13d2001c52f800501121d9c74e833f15aa2b4420f8eb1077a267a01ac22d000e297c05c8035010a01f456b89bb039a405c0038a5f000a03cc17b4035806a001c5ca8a5e806b001c52f80e10172007c4f48add023e293c06186d90e8e00d456c90170942102c3cc8adb05f22b54742835f071238144dd4035803e27a40038a5f15ba001406180f316ce2b5c25187e8803f001c00f8a4f006a013c51c812105a1013e56e8035000e297c00f8a4f009e011472b8a1301c201dc00280c3013e016c07f805f08ce03c43288649026a2b7c2518ad7117e2b547638ad1065a1d840cb819115122aac0a8816708d208e202fc31f0672141456a4035806a105c0038a5f003e293c0278e57142601dc56e805f127228e202fc04f006a000c20b801f149e001c52f8e57142601dc06180f30856)))) (q (q (ReplayFast.packedGroup 6 0x204c0ad819b032227ac5628597156100ce0418b03000e299c02c80331bb60ce40798023000e299c6e8886501aa219c18c8a1d14a2005400680af016218f408e84251baa1b846b5808904ae314a019c00714ce01640418b0301e6008c0308aff00662c04191886501aa01dc5288015026a30fc0ad86d50db60d7c09e89eb0e361ce478e818907a62bf416c8367060626f42858767068e2c22019c00714ce01640418b03096a01dc0418b030046001c53381350daa1b346e888650065016604280591601020e003843d008b0fc43f44023960e001c53380231606128404e402388562bfc0798083082e001c5338b0700ee0274251849d16022c141a184670136008c190817115f9008e079800714ce008c584865116fe2b8c44f800480470d0c079800714ce008c57180450bbe2874002819b10dd026e03e816b1379008e0ce8061000e299c011889f0e422b14183809b0fa213bc558409d8fd2020e0038a67013a28740708083098a10ac57f8b01092e105c1918061000e299c58380db187e1b541af871b1d5639f457e82d71e3902760418007098a10b41234083800e0fc40038a6700b2125c20b808300ef03cc0038a6701ce038457180451439016603e807700b226f44f583d71a0d020e030800714ce2c1c0c9813480c3001c5338b07073603b450e80e100c2125c04e808300b2028421584b515fe0ea409a89eb0daa047c36680328143001c1f88060813b0184003839b160e027408f89eb074e0ea45808aff066e0c541f884b5080102760308497000e299c0768a1d01c20e6c0418059026a1b5436683b30067287452880a1160a104457e8105006600dc74b89bc8107001c030839b160e2c0426283a1031d01863f48061000e299c58384a309422c04581834300c703cc22f40618736001c5338b0701a21fa4251849d09422c045828b030686109c0ca846713d6047c3eb8dbd03050166041807d00ee2b144de89eb1a0e384c1bb838703c5001e0a38007160601645808063160d016602c800701320184071811901a6357c04e40e382262e8c02c406182ee12e41a680598226001c5818b0702323744030805900c62c0405cc099013b3d6c16e833d06fe06cc1f78e850219018e24f87e880b32c0c03084b900b1018650e840b1609016624b8a51160627ac580832f074e0df41af87e51eb63a141db4007828e027406980590686307c0898a51013a10b4215841701de2c1c08c811b13d62bec0ca80071abe2872003c9eb007202641a18aff0172018c00281db00f2018400386b5064e1af458483b903562b8c71b8a9080c72bfc0d68ba90f421f44095822316122ac462987d4800f27ac01c818900c6001c35a80090d42038c57181b1035a068c58484e30dce2ac202cc11314a202742158aff082e2c1c5808323074204644f5807b1c7e18bc00381df0d662bf416b874f184a3a9c5828059137a1bac78e409d81de03540898a5102f626f401b809d160e04644f5807503150656583839b0752063e4338afe83171fa43f3848b062105ee058809d001a044c5288b07023227ac01c81050da61adc2378e150fd21f9c580848b00f63452052cae3031e06640ce8195029e2ac45628b091522029457e4177822629420b9c1731609053e5718195029e2a420b9c12d0fd105c61bf8c87170612220b5c07702cf359c4f5415d94ce2b8c07386a10db203cc4d48a3c829f2b8c0c7819d156206d4584414583462ac40178775000a0b0457d81d70f8a07c46b384dc80ff287462986d0807b062409581a90356067c0028ae316122ac4196803d09ee01fc5808385137905061d28137822a27aa098c221049d029e26f854c814b029409882cb15c502965d48b03012e069c07a80a5014e39845bf8a3d14a236dc57f8b0103ca107431789ea82630964006801511163902097c7ed20761fd2095c1a7184504961a184bb03090476318863908c501661c48058821f032c1de810e80b3024425b8e87091202f402c845c822322e422f410f883a05aa06dc0850d4902ee1a18d3080d7068461140078752001a032c637004a0492025c0bb0fe61f94098806500d6012c8138bc70fcd012e81381110fd2012c3d88f78809737841548bcd04ce15c42c987770b7e07f46f082a9179a012c0a3812d021e3584201406b80ca197c03587e50696164c098857106be41341e48f79178a036c3d885030e4e1c143bb8ec306e216fc174807f0336187402881c90f8a3cbc42585191b3a1dc417d83ac8223123c23e84ce821f1f842c9829b03761fb200cc1110031019603287f480d7019405d87e5026201ac42d847f0cbe0d2c2c9857106be3de45e287b1108e1c9c3bb83710b7e07fc0e487c51e5e0ac44278631021e3624244840280d7047405d87e50b2604c42b885b700d611fc7bc8bc70f621ddc2df87e7024e0d2c39383710cc20d7c1f68489131207243be406b823a02ec3f2813106be16dc0358bc7105e049c1f684890fd2123c5934127828e012c1f8406b88ee243475987e90982130c228845b11f620bc035812a823b1eec34b80bb1ef21fca087cd9f0a3e09a408e406b85523f02032c0bb00ca0d7c035848881b715c42fb8f7880cb02ec098835f0b6e01941f687e9121a2ca2032c10f0176019406d885680cb1f94098835f08fe3de43d8872717ba0b9c2db8b2900ca3ddc7f580251a52) (q (ReplayFast.packedGroup 6 0x2b8c629812b000a021c0cc86a31d420cc457e83631611006e00a8b0114ce1fa42518b06802b006c1a18015003a299c07e8099080e00c200ec015013629440198a3d003633b44de80370016287406c8555082e2ddc22e8ba500a60d7c2448dbd1131006e582801b14ce1fa424e8b06803703f41a184670c760d0c04c80fd00622e040c48033147a002c50e80d915c639cc70f40158036008457e853f003a00543c88b531c9d008600d800b143a008c24480208047005420b801d0686026407e8031006628f40058a1d013e03643c8803d028a01fa010c4111609007600a841700162874533801d004226f47678381160a104457e4021806628f400587551439007600a8417006628f40058a1d013e036406486c10daa299c1a1801d175a26f200ececf16a637aa00dc015082e00cc51e800b143a027c06c801b0c262d546de8c7d1d9e23e418289bd073627ac5af80c880373e841a1846701fa299c72888990cf63b3c4de807d006628f40058a1d0a8226a200ac125002a3b3c4de8b0700362bfc7638afd1d9e26f4533807d0686002c50e8033147a02ec22e8a0b09aa18ec571801d16122fec2f48d0b06ae0ec4002822918a6054c1aa401d95c60cb40ce815c8037299c0198a3d0016287404f841f0e6a380200acb07160a0494533849d0fd1002e00a8045006628f40518015003a2c0400d800b024a00cc51e80231605002e0058b03002a0074580801b0249002e361800b13d61b3c0108d67137900860198a3d0146013a005c033147a028c00a801d160200e4010807500f226f4562800b15fa0e04686400b803a2c0400a80f516fe2c2436487030d8600cc51e800b156200b457f83370eea3b74571402d89de043a005c015003a2c0404c80f5006628f43e881a1066e2bfc16c810f001613b40a6818103ce078431a8ede804300e40198a3d01be1b1c35b86c30146005400e8b01013203d471381d500422b145bf8b091c622a440d38031067a0cdc57e8aff05b2043c2a1800b09da2ac40a68180804300cc51e80df0d6e005400e8b01013203d471e8ab102ca2c24199819b1c56382457e81cd1379007600d806114a200740398015012e001404589eb00422c0c197802d073600a41d28aff062a005c013805f1c4e38f40ea817f1561017e00a801d012226f400d806114a201cc04b8005011627ac0108b03065e00b41cd83a515fe323c57e838b0d66309473f402d806628f40518d150d6a1b1476d80cb0336063457f8b0914de2ac2015cb03006628f40518b0706f60e9c72e806c8043005400e8091137a022c4f58029160e0e9c74d806316090076030801b002a00740108d5f096e02ac22e80bd03050086030801d07fa11ba00ecb03065e00cc51e801d01be00844de8d5d0d82018452880a30045008600e801500422c0c0198a3d01be018452880a300be2bf46b389eb0bb21b1c011c37b00d900760108b03002a03d40c4801d004626f402f8afd005a0d7c0158b0917222bfc70c8b06805706740158ae2805b241400a40238312005407a802306be0d9c57e802d029e2fd412281fb1611008e00e8b03065e00cc51e806114a2028c011807707aa0dec1ee407780aa2c0a011cb030046015624f8b0680470074581832f006628f40308a510146005407a8b0706f604a403685150d8e357c5848739014a0e3c7298afe80430084581832f137a02045828369078212940308a511cb21abc39d83cf073600cc51e86ad0d8a028c00d80cb15fe323c2048afc80430f042528061002a1fa44828d5f015640f200dc0151dda006c57e802116060cac0198a3d01be105c00a8a5101462c1c03686c70d961ce43a58023199a102458284b916020154482835f1daa059a02ac01500422c0c20b8033147a2944051806d0d961d2c06f801b15fa0cac0118ccd08122c1425c8b011c1a357c36089bd1aba029412282cb09b9008e20b8021160600cc51e8a5101462c1c03686c7086a006c57e832b01be005407a84970932127c5828b01066e352c6768189137a36cc7048ac513d630441fa402180362bf420b8015006628f4776802106720d0c2278aff16022c1c75883a10e221d347538b051abe343c055818300aa33ca010c247002a018c582801b15fa105c07a8033147a10a40888b0715fe12ec16c8b01056e0e84388874d1d4d006e20b8015006628f4010833f1dda29440518063160a008c24b84bb16022c1c03b842915fe0e84753874d0e9e1c4436287391d52032416b801b1e3a0d7c7294077848e0082011c01500420cfc07a802280c703d425b8022804300540198a3d16062c1c21a82db00c601dc7148eed1602008452840778066005458284ff0cf23aca031c033086a0b6c00a8063137a017c4b184bc80c700cc5818417002a28f4776813314a101867768014808b3bb4528402b832e0644548802b156100565338b07002a125c25184a116022c0c1a1864c8047044412340158fd201140198a3d14ce016400a84171cae39ec528401594ce01640228b0701f200cc51e8a67017e395c123801514a2008c4c68afe80470ce408e902e800f001c5338b0709422c0c2518b010686008c24b80628067008c0038a67160e00cc251849d09422c045828b0301e602ea019c02300c2001c5338083160603cc0198b771416117c2f2833f06860d1c5808b0910ca035403b8a510026) (ReplayFast.packedGroup 6 0x159c0e0853a801f002c08c811b00c6001c3e2813f022600fc01681a31a5e055c0bf828f002e003c0098159007202f405f86f504e500e601080bf04a9001e08d802d028e1fa408c8113001604fc15981bf03e237740d18069004209a40038039009a3182034c0bd19e609ca031c0630016046408d82c70f922de4030caeb144608c454c8e4103e20182033c18701a9018e08d8119028e002c0a18063072e0d5c1a883830fd20d5c13f8b0f13da270c58683a703a23422031c113048611d45a085f109b5018601f87c480bf25d42bb865c803b00743f7405d8c461fbc3f3804f0b22123422180cc809b017400582c70582005403087c900be160c0268b6b052e1f8202fc63b00ba03ec0058061058e2e0c12c82870fde1f245c180150c46031402f87ea80c30b1c5c182c1000a33cc8078d8b1a1a1fbc26e81ff14d607cc3e2405f8a1e30b41198a2e80bb051c31182590fe615f42ff8eb301e2199a02cc1f10ac61f12023c1c1008e07b40fb40558f9a37ec428405380320b4a014c0530c660f64001802880a702f43f981270fd211ec09380bd1f3204046e587e10f92086c14c8cf70f522dbc665404f8fde0f343f140498032052423b84c109860fac024404b8292058c138826f009630bc744404b84e230bc056404988b635d47dd804508b211b45c083b4808b02f425b8069096a11dc21e809302c620bc40c83f9003240d42e884d9108900e6402829b10ad00ce11287e8805318dc319810b02120fec044872f19be1d5c13480171c5e11547fd802d049a352c09082b111aa10ec18680a90066029c272856880473b7c787805d1ee61744014802702dd008615380208037006c134802d00320b545ad8ae1077d006e14f8beb017a1fd43f083ab0fe500665f58dcb003202f415380228033006c019800b042a084c00c8039017a122417082eb041e1fd43f98267025e1f82021c00b0ac901060248040807b00a4288402d859a002c167402b855e0f8a011c01900160b3c1578022803700ac10a8213007a002c00c8039006600b407c8da90036343a016c02b0016006416782af042600640158023029614ac128402b80560a5410a82130016006401c8033041e02f43f4802d18a21f1448687f50fe61f9c1d1848d08c100b602182bb0426006410780bd0a6240842ca815917620a9a015c02b057600f40058019041e300401680f3200d00ae15d800b042a006446e8f0f005617041da8b5c805b16141098c11005a0cfc7818de8808700f4109801901f2325c01683b50776395c239403d8016006432d85c70416085410987e9007330dc09682e30cb5006610a8b810a6a00e41ad83bb04e20afc162803d03860a2c14785ed0be617e4059823d18c6006201ec269058a008a01cc271042602f40058c2f1812089c24481e88067084c10a863309ea00cc5c085351d6a00e419b8432807318cc10a821309ea00cc138823d0bda083c5c08535057e0b146358217051a058c20b80bd00160d6c145803904d631ba01cc63b040e171457a8a6515ee2a3c57c80e9010a065c3a44033842a084c27a865b1aea03444404023817a0082005c2c30592008c668800b06e600da011c2c90016008c01b82c900161fcc14e85450f91008e0a382c905862e0c05e87eb0046070c1518eef0f922f340b0806708ba2a7a011c7f500461f8401c8266804702f43f882c917061fac16582c303fa35fc3f7900f0066308401187c880731fd405e855b0fe20b245c187eb001607f410787ef0ae616446bf850f0aa216f409c80e4806f007c3f04033a01e383200dc76d003500b65bf8c090cb500ae6638042804713c450d402184d6005200fc29b0fe5007602587e28037052c05f80131dde04c200ac01b0016026c533400b803600744f58075137a01ec58080151606002c50e840b19da2c1200ecd67002a00cc51e800b143a03644de837b022a007c528401b802a2c0c00d801d00aa2c0200ec01d0036125c00a8b0300162c1c250849914ce02e4582401d802a2c0c00d8b07093e2c0404784a114ce00cc1bd8a3d0016287404f80d900da1b1c01086a31eb60cf400e4021802a1114581401d8312053c07d8030803700545818033147a002c50e801d15fe006c3628d368037002c50e8033147a036436c8737003604d4533401b802a2c0c0058a1d08162c1400d8b0109721fa200dc01b0042294200dc0151606007457f83250016006c7ad8033147a287404f80d9160e00ac1d0812913d60f4c03685cb0d8e14243518b091ab2053a010c3c1002a2c0c00e8aff064a05041e783d3009604541db401d802a2c0c0058a1d0036102c5828f5b006628f4742835f071226f400e802114a2008c3568eaf026d008e0198a3d001628743628c328043027c72c8c1b00d90076005801516062874205817280370054019837a802b005400d8a6700b2125c0198a3d0016287406c81ea8037051c00ac015006628f40058a1d00360ce41a38aff003a30cc20f8b06803b2c245808033147a002c50e80d90d8e1b0436a801d18da040c0cd8ae3158a0b2c5ca8a66803b020403d81671379006e00a8b01006628f40058a1d013e036400d80fd030a119c20b863b01921b24363870300422b8c00e825f156201ac002819904c500860198a3d0016287406c87750ca2001458480870662084200ec229006628f40058a1d01b2))) (q (ReplayFast.packedGroup 6 0x1f8400f87e1000e1fa400587f5091a1fc4011802d176a0a22003c7e900161f84011801f0bfe15f414487a90fea030c1078b390bfe189c246893517fa1a143f287ed055215dc003401180161fd2006c149003200341f483eb17020b54008801b1fa21f12006c0190ba2000c0a486450681002e81582b50eb616bc20b80650fd2002c42884d11041002e00580650fd216bc00687ab10450036005856f00ca1fa45e085af0bfe189c221802f0cd21ebc3b1863f0a121eac40f400b8b5e005415a80651782005c3ad902b00260bfc2cc87e90916009422185d68007008c5f5800d0fd21f8400187c50636006c3e4847b1881000e01587e702be00141348cdf0006085c22b802700160552015c02b17d61fd2015cbeb001a1fa43f0848d005a1eec383869700561fac0af852b0f8a0c6c3ab8cf90f9100b65e381070fca00b43e2402b80563152006c16301261f9c3f181490032003402582d5052a014c154803117d60124011857b0fd6181c33787a90fea2ce47e08fbf0fc900c600c86150eda14ac6359035067e319432a402f85361f82004c2750b221fb4284802f001200ac39f40098a12016c004402f8ade16442ff805b0f8a142426586610f121ebc3de89290b9219a46f08f9103fa0f0415482770aa63e1c1cf87e48013080c102802f0b9217fc31185910ae62ecc3b18f431e62126c79d832501d600d46b986950dca0a7438d81751d7202540048ea8805f17fc31185910f121e1c5d987630d2e3cc424d8f3b169a02d2016c019056201bc0b685210dd90086304848f08f6250a002c0050041007e002801e8057001401b4025800a215a011c0050fe5005e002884c802b00144124013800a214a008c005054d003e3e4821b05320fe430887f10c4e004400a800f002500562a5854f00ad004e32f86170506151c5bd40118436197c3de87bb0f261a5c6be400f800a1fc43e486110532086c00787e90c4e0044080801307f210e2009c65f07f2151c2bd87930f5e19ac23b8f390fea2f1c6e488a280231fc422086270f920fe4308841704360a6432f80110a8e15243c982a90f5e1a44347866b0abe17c4603401180ae00944c9400f8fe200143e4847b053234743d783f90cbe10fc313843104550036022812c801705a42c68906800f16ac1ab865d1fde010418784a6800b3e7c3f18005000e002c006848307be1f8433d82950b06090c3e486190bda17ac5f38349001e1f147e181471fa2130407f80c0801f0aac3c1870b1fba1faa006c00700221f84007801309ae0014005858304861f2430c835f017a008c0b08241001a1f12008c007002617ac6d1400f800e18643f5400b8fde001c30c85eb09ae001433f803b001631fc3f44007800e32040038c930fd2001c2c3835f000a135c05e857f00260d5c00880150fce123400780170f8a16cc32e80411fde12cc2534017800a1f9c24684d70c4603dc3e48d3d08ee017200ac24b00e221fc3e287ef009e316c067880080230d5c2c385a50ad200545a180710216004420289331e362ee200ac7e9000a135c09187e68027135c0098004801f176c4014007800e001426b800f00271fa411287e4801f003c002867f000e00ec26b84830cea300c2ac88211082200c0db8baf09922f8c3f387bf09222282007c00705422fdc6cc84d7000a19fc01d8033104100361cd820f056201bc1568c5d001a26d44ee80d7027e01440fa8a58800f001426b8007201e3fdc3f4800b0fdd001e00384d70f9200143f4800b1b961fbc2c1800f0f8a3fbc158806f00e23f0c1078fa2801f09043f0400b879a15c411f85dd18b620a4125883e800f32442ac8483027500161b987f4800300040a3800b02860014016811707f614b45a78da50039001600782c1000200540058007027e050c02c8b9b000a073c02c8689134631cc4e181db02a21f1401c8dd2801f0b040148001002a002c0028637000e04fc0a1820d001e00bc0158689039e270c4d58279100a0134404400f828604fc01881a90582001c005868909b9000609f800b028e001c1638557001e1fa40008435002600bc184830b06760cdc19a80430fca32543f78055018d004e09f800b028e001c15e82c70aae003c152800105421f24706801300c2045421b40139b721fd43f4831b0fe21e6400b8b308003000405b87ee801f002c16380070aae051c3f482bd1b72003c0098dcb0fe60a543fa83fb0ab6123c3f28b4f16a6040423b805f0f8a0a047b0839d1009004e3f48db91b960c6c0098017891e017c3f240139b721fd2007c00b058e001c002841714922bc400782290b01003e06e81d2801b07c403186ec800f046408d800b00b2046c08c8113001604fc00382c7001e005c6e880d507ce004c00682531a5e2e2c03584a8802f00f408d81190016067c6978017171500f60768007001e044c1638efb04a5005e01c8d4a801f04fc08d800700ce0b1c00781190226051c00581430f922de4034801717160d3c01f80d3007a00c40bc8046807f035405887e7007e1fa200bc00b0232046c089800f027e019c00b806880d7159c29d40699b960c6a033c2b3178236e4033406382ca0e62003c0070236018c5e08cd30059018e003800f02362da418d4047979e2d0201fc48d09162d3c413403d805e00e47ba8c9e807337742d6817d0c720c2c023803d07fe10ca00bc17d0952) (q (ReplayFast.packedGroup 3 0xe003863300061fba008c75b0fdd003e14d80c28003090c000842112ea3fbc10f842e801b372c003400b9d721fc2003c7e70046002c003800504d200443f083ab0f8a051c24283f08017003400580110c561f843f787f10046007c3f1800f003a15cc04680c307f2110423f82290f5e10547f787411a16108a006c0230022001c3f083ab1a261f143d48f111672121a005c00d0016008a006c00d000d002e00380110fc20eac3e28d130f5e1d8c3f88f0904b23f42003c0230026001c00587e10fea0a6c14487a916721fa481687ee8027182401140078026001c3f88005002a1fac3038022802b006c0af87c48027) (ReplayFast.packedGroup 2 0x23001a07640048007000a000c3f08127003e1fa4007857d00021f942cd848f0015002600380110fe9001e0068023000e049c3f481d90fc21fd4014855b0fe20084004824b0fc9001e2b78b85052636e47bb8faf0f8a00143f082a908ee0f6c08081b904320a1438687b51aed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22795 : (runProg 6 (evenMask 217) (s22795,get4 s22795 0) p22795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z3989 u14 14) u27 27) u78 78) u91 91)
  have u66 := (R (R (R (R Z3990 u14 14) u27 27) u78 78) u91 91)
  have u3 := (R (R (R (R Z3991 u14 14) u27 27) u78 78) u91 91)
  have u67 := (R (R (R (R Z3992 u14 14) u27 27) u78 78) u91 91)
  have u79 := (R (R (R (R (R Z4736 u14 14) u15 15) u27 27) u78 78) u91 91)
  have u22 := (R (R (R (R (R Z4753 u14 14) u27 27) u78 78) u86 86) u91 91)
  have u42 := (R (R (R (R (R Z4803 u14 14) u27 27) u78 78) u91 91) u106 106)
  have good : Claims4 f s22795 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4821 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1192,Z7071,Z1192,Z1192⟩,(R u121 (R u109 Z2126 109) 121),(R u57 Z2948 57)⟩,⟨⟨(R u4 Z347 4),Z5305,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1471,Z7501,Z1471,Z1471⟩,(R u109 Z2376 109),(R Z3232 u64 64)⟩,⟨⟨Z599,Z5675,Z599,Z599⟩,⟨(R Z1787 u3 3),(R (R Z7758 u64 64) u128 128),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2665,Z3585⟩,⟨⟨(R Z966 u67 67),(R (R Z6626 u64 64) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1963,(R u117 Z2780 117),Z3808⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4855 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1271 121),Z7143,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2210,Z2999⟩,⟨⟨(R u1 Z392 1),(R (R Z5429 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1530 96),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2461,Z3353⟩,⟨⟨(R u79 Z743 79),Z5848,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1822 4),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2697,Z3651⟩,⟨⟨(R u68 Z1002 68),Z6725,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1982,(R u117 Z2833 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4890 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,(R (R Z7271 u64 64) u128 128),Z1326,Z1326⟩,(R u42 Z2245 42),(R Z3074 u64 64)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z5477 u27 27) u91 91),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u96 Z1638 96),Z7641,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R Z2503 u111 111) u128 128),Z3422⟩,⟨⟨(R u79 Z791 79),Z6082,(R u79 Z791 79),(R u79 Z791 79)⟩,(R u68 Z1860 68),Z2717,Z3719⟩,⟨⟨(R u117 Z1065 117),Z6854,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2030,Z2892,Z3885⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z5213 u27 27) u91 91),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R (R Z1419 u27 27) u32 32),Z7435,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R Z2291 u106 106),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z557 4),Z5525,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),Z7688,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2602,Z3501⟩,⟨⟨(R u22 Z882 22),(R Z6338 u111 111),(R u22 Z882 22),(R u22 Z882 22)⟩,Z1928,(R u117 Z2745 117),Z3776⟩,⟨⟨Z1156,(R (R Z6970 u64 64) u128 128),Z1156,Z1156⟩,Z2066,(R u57 Z2927 57),(R (R (R (R Z4799 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4825 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z1213 96),(R (R Z7094 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u42 Z2147 42),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5316 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1479,(R (R Z7511 u64 64) u128 128),Z1479,Z1479⟩,(R (R Z2400 u78 78) u106 106),Z3237⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z5696,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1796,(R (R Z7768 u64 64) u128 128),Z1796,Z1796⟩,Z2671,Z3593⟩,⟨⟨Z970,Z6657,Z970,Z970⟩,Z1968,(R u117 Z2785 117),Z3828⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4870 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,(R (R Z7162 u64 64) u128 128),Z1288,Z1288⟩,Z2223,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5448 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z7576,Z1553,Z1553⟩,Z2469,Z3372⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5866,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1831 4),(R (R Z7839 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2701,Z3677⟩,⟨⟨(R u68 Z1010 68),Z6767,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1995,(R u117 Z2843 117),Z3873⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4894 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1330,(R (R (R Z7291 u64 64) u111 111) u128 128),Z1330,Z1330⟩,(R u42 Z2255 42),Z3088⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5489 u27 27) u91 91),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u96 Z1646 96),Z7658,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3428⟩,⟨⟨(R u96 Z803 96),Z6174,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1871,(R u53 Z2723 53),Z3729⟩,⟨⟨(R u22 Z1079 22),(R (R Z6873 u64 64) u128 128),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2040,(R Z2906 u128 128),(R (R (R (R Z4784 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u79 Z315 79),(R (R Z5218 u27 27) u91 91),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1433 96),Z7461,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u109 Z2328 109),(R Z3180 u64 64)⟩,⟨⟨(R u4 Z564 4),Z5531,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u42 Z1723 42),Z7703,(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2610,Z3527⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6354,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,Z1939,(R (R u117 Z2752 117) u125 125),Z3783⟩,⟨⟨Z1165,(R (R Z6981 u64 64) u128 128),Z1165,Z1165⟩,Z2073,(R u121 Z2932 121),(R (R (R (R Z4806 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4843 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1218,Z7114,Z1218,Z1218⟩,(R u42 Z2154 42),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5326 u27 27) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1498 u125 125),(R (R Z7530 u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2418,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u109 Z645 109),Z5732,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1805,Z7801,Z1805,Z1805⟩,Z2680,Z3620⟩,⟨⟨(R u4 Z980 4),Z6682,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1972,(R u53 Z2808 53),Z3833⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z4875 u14 14) u78 78),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1302,Z7191,Z1302,Z1302⟩,Z2235,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5453 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z7596 u64 64) u128 128),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,(R Z2478 u64 64),Z3382⟩,⟨⟨Z758,Z5978,Z758,Z758⟩,⟨(R u4 Z1837 4),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2706,Z3684⟩,⟨⟨(R u68 Z1016 68),(R (R Z6792 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2009,(R u117 Z2847 117),Z3877⟩⟩,⟨⟨⟨(R u22 Z238 22),(R (R Z4898 u14 14) u78 78),(R u22 Z238 22),(R u22 Z238 22)⟩,⟨Z1337,(R (R Z7361 u64 64) u128 128),Z1337,Z1337⟩,Z2274,Z3098⟩,⟨⟨(R u79 Z526 79),(R (R Z5496 u27 27) u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z7666 u64 64) u128 128),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u121 (R u117 Z2550 117) 121),Z3445⟩,⟨⟨(R u65 Z840 65),(R Z6222 u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 (R u109 Z1905 109) 117),(R u53 Z2735 53),Z3756⟩,⟨⟨(R u22 Z1093 22),(R (R Z6900 u64 64) u128 128),(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2053,(R Z2910 u128 128),(R (R Z4790 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z5256,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u96 Z1439 96),(R (R Z7473 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3203⟩,⟨⟨(R u68 Z580 68),Z5566,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1744,(R (R (R Z7731 u64 64) u111 111) u128 128),Z1744,Z1744⟩,Z2634,Z3550⟩,⟨⟨Z917,Z6430,Z917,Z917⟩,Z1948,(R u53 Z2756 53),Z3793⟩,⟨⟨Z1176,(R (R Z7021 u64 64) u128 128),Z1176,Z1176⟩,Z2079,(R u121 Z2937 121),(R (R (R (R Z4810 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4847 u14 14) u78 78),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1235,(R (R Z7127 u64 64) u128 128),Z1235,Z1235⟩,Z2194,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z378 68),Z5399,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1507,(R (R Z7538 u64 64) u128 128),Z1507,Z1507⟩,Z2455,Z3337⟩,⟨⟨(R u79 Z736 79),Z5752,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1815 u67 67),(R (R Z7814 u64 64) u128 128),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2690,Z3639⟩,⟨⟨(R u4 Z987 4),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1976,(R u53 Z2818 53),Z3854⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4886 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1316,(R (R Z7237 u64 64) u128 128),Z1316,Z1316⟩,(R Z2240 u111 111),(R u121 Z3039 121)⟩,⟨⟨Z440,(R (R Z5462 u27 27) u91 91),Z440,Z440⟩,⟨(R u96 Z1633 96),(R (R Z7622 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2495,Z3390⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z6026 u64 64) u128 128),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,(R u68 Z1853 68),Z2713,Z3692⟩,⟨⟨(R u53 Z1038 53),Z6825,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2026,Z2878,Z3881⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z4902 u14 14) u78 78),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1394,(R (R Z7410 u64 64) u128 128),Z1394,Z1394⟩,Z2285,Z3102⟩,⟨⟨(R u4 Z548 4),(R (R Z5504 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),(R (R Z7681 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2581,Z3471⟩,⟨⟨(R u65 Z851 65),Z6322,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1913 117),(R u117 Z2740 117),Z3761⟩,⟨⟨Z1135,(R (R Z6945 u64 64) u128 128),Z1135,Z1135⟩,Z2059,(R u57 Z2918 57),(R (R Z4795 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5267,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1450,(R (R (R Z7487 u64 64) u111 111) u128 128),Z1450,Z1450⟩,(R u42 Z2359 42),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u68 Z587 68),Z5657,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1764 u66 66) u106 106),Z7739,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2660,Z3570⟩,⟨⟨Z944,(R (R Z6490 u64 64) u128 128),Z944,Z944⟩,Z1955,(R u53 (R u22 Z2760 22) 53),Z3801⟩,⟨⟨Z1180,Z7038,Z1180,Z1180⟩,(R u57 (R u42 Z2086 42) 57),(R u121 Z2944 121),(R (R Z4815 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4822 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u22 Z1195 22),Z7073,(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u121 (R u109 Z2128 109) 121),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u4 Z351 4),Z5308,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1472,Z7503,Z1472,Z1472⟩,(R u109 Z2377 109),(R Z3233 u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5687,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1788 u3 3),(R (R Z7762 u64 64) u128 128),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2666,Z3586⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6634,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z1964,(R u117 Z2781 117),Z3823⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z4856 u14 14) u78 78),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u121 Z1279 121),(R (R Z7144 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2213,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5443 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1533,(R (R Z7566 u64 64) u128 128),Z1533,Z1533⟩,Z2463,Z3355⟩,⟨⟨(R u79 Z745 79),Z5849,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1825 4),(R (R Z7832 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2698,Z3671⟩,⟨⟨(R u68 Z1004 68),(R (R Z6730 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1983,(R u117 Z2834 117),Z3862⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4891 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1327,(R (R Z7277 u64 64) u128 128),Z1327,Z1327⟩,Z2248,(R Z3075 u64 64)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z5478 u27 27) u91 91),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1640 96),(R (R Z7642 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R (R Z2504 u111 111) u128 128),Z3424⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z6098 u64 64) u128 128),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u68 Z1862 68),Z2718,Z3721⟩,⟨⟨(R u117 Z1067 117),(R (R Z6855 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2032,Z2895,(R (R Z4768 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z5215 u27 27) u91 91),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R Z1420 u32 32),(R (R Z7443 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2292 u106 106),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z560 4),Z5526,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R (R Z7696 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2607,Z3503⟩,⟨⟨Z892,Z6342,Z892,Z892⟩,Z1931,(R u117 Z2747 117),Z3778⟩,⟨⟨Z1158,Z6972,Z1158,Z1158⟩,Z2068,(R u57 Z2928 57),(R (R (R (R Z4801 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4838 u14 14) u78 78),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1215,Z7098,Z1215,Z1215⟩,(R u42 Z2149 42),(R u57 Z2953 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5318 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1495 u125 125),Z7513,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2406,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z5700,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1799,(R (R Z7775 u64 64) u128 128),Z1799,Z1799⟩,Z2673,Z3594⟩,⟨⟨(R u4 Z973 4),(R (R Z6670 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1969,(R u117 Z2787 117),Z3829⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4871 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1291,(R (R Z7169 u64 64) u128 128),Z1291,Z1291⟩,Z2224,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5449 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1568,(R (R Z7577 u64 64) u128 128),Z1568,Z1568⟩,Z2472,Z3373⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5871,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1833 4),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2703,Z3680⟩,⟨⟨(R u68 Z1012 68),(R (R Z6778 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1998,(R u117 Z2844 117),Z3874⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4895 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1333,(R (R Z7292 u64 64) u128 128),Z1333,Z1333⟩,(R u42 Z2258 42),Z3092⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z5490 u27 27) u91 91),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u96 Z1649 96),(R (R Z7659 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3430⟩,⟨⟨(R u96 Z804 96),Z6206,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u53 Z1874 53),(R u53 Z2725 53),Z3732⟩,⟨⟨(R u22 Z1087 22),(R (R Z6880 u64 64) u128 128),(R u22 Z1087 22),(R u22 Z1087 22)⟩,Z2042,(R Z2907 u128 128),(R (R Z4785 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u79 Z316 79),(R (R Z5220 u27 27) u91 91),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1435,Z7466,Z1435,Z1435⟩,(R u109 Z2330 109),(R Z3181 u64 64)⟩,⟨⟨(R u4 Z566 4),Z5535,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u42 Z1726 42),(R (R Z7704 u64 64) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2611,Z3530⟩,⟨⟨(R Z914 u66 66),Z6374,(R Z914 u66 66),(R Z914 u66 66)⟩,Z1940,Z2753,Z3784⟩,⟨⟨Z1169,(R (R Z7000 u64 64) u128 128),Z1169,Z1169⟩,Z2076,(R u121 Z2933 121),(R (R (R (R Z4807 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4844 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1226 96),(R (R Z7117 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u42 Z2157 42),(R u121 Z2973 121)⟩,⟨⟨(R u68 Z372 68),Z5356,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1499 u125 125),Z7531,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2423 u15 15) u45 45),(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u79 Z732 79),Z5741,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1808,(R (R Z7802 u64 64) u128 128),Z1808,Z1808⟩,Z2681,Z3632⟩,⟨⟨(R u4 Z982 4),(R (R Z6685 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1973,(R u53 Z2809 53),Z3837⟩⟩,⟨⟨⟨Z175,(R (R Z4883 u14 14) u78 78),Z175,Z175⟩,⟨Z1305,(R (R Z7201 u64 64) u128 128),Z1305,Z1305⟩,(R Z2236 u111 111),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5457 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1588 96),Z7597,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R Z2480 u64 64),Z3384⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z6002,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2707,Z3689⟩,⟨⟨Z1023,Z6797,Z1023,Z1023⟩,Z2010,(R u117 Z2848 117),Z3878⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z4899 u14 14) u78 78),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1338,(R (R Z7387 u64 64) u128 128),Z1338,Z1338⟩,Z2275,(R Z3099 u128 128)⟩,⟨⟨(R u79 Z532 79),(R (R Z5500 u27 27) u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7671,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u121 (R u117 Z2551 117) 121),Z3446⟩,⟨⟨(R u65 Z843 65),Z6226,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1907 117),(R u53 Z2736 53),Z3757⟩,⟨⟨(R u22 Z1098 22),(R (R Z6916 u64 64) u128 128),(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z2055,(R Z2911 u128 128),(R (R Z4792 u14 14) u78 78)⟩⟩,⟨⟨⟨Z334,Z5261,Z334,Z334⟩,⟨(R Z1444 u91 91),(R (R Z7478 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R (R u109 Z2346 109) u125 125),Z3204⟩,⟨⟨(R u68 Z581 68),Z5568,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z7732 u64 64) u128 128),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2635,Z3563⟩,⟨⟨Z924,Z6462,Z924,Z924⟩,Z1950,(R u53 (R u22 Z2757 22) 53),Z3794⟩,⟨⟨Z1177,(R (R Z7026 u64 64) u128 128),Z1177,Z1177⟩,Z2080,(R u121 Z2938 121),(R (R (R (R Z4811 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z4848 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1242 57),Z7128,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2196,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z5419 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u22 Z1509 22),Z7540,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2456,Z3341⟩,⟨⟨(R u79 Z737 79),Z5802,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1816 u67 67),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2692,Z3642⟩,⟨⟨(R u4 Z989 4),(R (R Z6710 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1977,(R u53 Z2820 53),Z3858⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z4887 u14 14) u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1317,(R (R Z7247 u64 64) u128 128),Z1317,Z1317⟩,(R Z2241 u111 111),Z3052⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z5474 u27 27) u91 91),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u96 Z1634 96),(R (R Z7629 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2498,Z3413⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6042,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u68 Z1854 68),Z2714,Z3696⟩,⟨⟨(R u53 Z1041 53),(R (R Z6828 u64 64) u128 128),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R Z2027 u111 111),(R Z2880 u64 64),Z3882⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R (R Z4903 u14 14) u78 78),(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,⟨Z1409,Z7414,Z1409,Z1409⟩,Z2287,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R Z5505 u27 27) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),(R (R Z7684 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2582,Z3472⟩,⟨⟨(R u65 Z854 65),Z6326,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u117 (R u109 Z1914 109) 117),(R u117 Z2741 117),Z3762⟩,⟨⟨Z1137,Z6950,Z1137,Z1137⟩,Z2061,(R u57 Z2920 57),(R (R Z4796 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5294,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1458,(R (R Z7488 u64 64) u128 128),Z1458,Z1458⟩,(R u42 Z2360 42),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u68 Z589 68),Z5660,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1765,(R (R Z7740 u64 64) u128 128),Z1765,Z1765⟩,Z2661,Z3581⟩,⟨⟨Z950,(R (R Z6530 u64 64) u128 128),Z950,Z950⟩,Z1957,(R u53 Z2761 53),Z3803⟩,⟨⟨Z1181,Z7042,Z1181,Z1181⟩,(R u121 (R u109 Z2121 109) 121),(R (R u121 Z2945 121) u125 125),(R (R Z4817 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4823 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u22 Z1198 22),(R (R Z7081 u64 64) u128 128),(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u42 Z2138 42),(R u57 Z2950 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z5313 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1473,Z7506,Z1473,Z1473⟩,(R u109 Z2382 109),(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z5688,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R Z1789 u3 3),(R (R Z7765 u64 64) u128 128),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2667,Z3589⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z6642 u111 111),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z1965,(R u117 Z2782 117),Z3826⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4857 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R (R Z7151 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2217,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5445 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1539 96),Z7567,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2465,Z3357⟩,⟨⟨(R u79 Z748 79),Z5855,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1827 4),(R (R Z7836 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2699,Z3672⟩,⟨⟨(R u68 Z1006 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1984,(R u117 Z2835 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4892 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1328,(R (R Z7282 u64 64) u128 128),Z1328,Z1328⟩,(R u42 Z2253 42),Z3086⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z5479 u27 27) u91 91),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1643 96),(R (R Z7651 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2505 u111 111) u128 128),Z3425⟩,⟨⟨(R u79 Z793 79),Z6122,(R u79 Z793 79),(R u79 Z793 79)⟩,(R u68 Z1863 68),(R u53 Z2721 53),Z3725⟩,⟨⟨(R u117 Z1069 117),(R (R Z6862 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2033,Z2901,(R (R (R (R Z4769 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5216 u27 27) u91 91),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u96 Z1431 96),Z7444,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2293,Z3158⟩,⟨⟨(R u4 Z561 4),Z5528,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1706,Z7697,Z1706,Z1706⟩,Z2608,Z3505⟩,⟨⟨Z899,(R (R Z6346 u64 64) u128 128),Z899,Z899⟩,Z1935,(R u117 Z2748 117),Z3780⟩,⟨⟨Z1161,Z6976,Z1161,Z1161⟩,Z2070,(R u57 Z2929 57),(R (R (R (R Z4802 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4840 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1216 96),(R (R Z7106 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u42 Z2151 42),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5320 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1496 u125 125),Z7520,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2407,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z5703,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨Z1802,(R (R Z7786 u64 64) u128 128),Z1802,Z1802⟩,Z2675,Z3596⟩,⟨⟨(R u4 Z976 4),Z6674,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1970,Z2806,Z3830⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4873 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1299,(R (R (R Z7171 u64 64) u111 111) u128 128),Z1299,Z1299⟩,Z2225,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5450 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1581 96),Z7586,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2475 u64 64),Z3375⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5954,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1834 4),(R (R Z7842 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2704,Z3682⟩,⟨⟨(R u68 Z1013 68),Z6781,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2000,(R u117 Z2845 117),Z3875⟩⟩,⟨⟨⟨Z225,(R (R Z4896 u14 14) u78 78),Z225,Z225⟩,⟨Z1335,(R (R Z7319 u64 64) u128 128),Z1335,Z1335⟩,Z2267,Z3093⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),(R (R Z5493 u27 27) u91 91),(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7660,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u121 (R u117 Z2538 117) 121),Z3441⟩,⟨⟨Z811,Z6214,Z811,Z811⟩,(R u117 Z1900 117),(R u53 Z2728 53),Z3753⟩,⟨⟨(R u22 Z1088 22),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2044,Z2908,(R (R Z4787 u14 14) u78 78)⟩⟩,⟨⟨⟨Z323,Z5247,Z323,Z323⟩,⟨Z1436,(R (R Z7467 u64 64) u128 128),Z1436,Z1436⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z3182 u64 64)⟩,⟨⟨(R u68 Z574 68),Z5538,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u42 Z1729 42),(R (R Z7722 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2613,Z3531⟩,⟨⟨(R (R Z915 u66 66) u86 86),(R (R Z6398 u64 64) u128 128),(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,Z1942,(R u53 Z2754 53),Z3787⟩,⟨⟨Z1174,(R (R Z7008 u64 64) u128 128),Z1174,Z1174⟩,Z2077,(R u121 Z2934 121),(R (R (R (R Z4808 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4845 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1228 96),Z7119,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u42 Z2159 42),(R u121 Z2974 121)⟩,⟨⟨(R u68 Z373 68),Z5357,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1500,Z7533,Z1500,Z1500⟩,(R Z2426 u15 15),Z3319⟩,⟨⟨(R u79 Z733 79),Z5745,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1813 u67 67),(R (R Z7807 u64 64) u128 128),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2684,Z3633⟩,⟨⟨(R u4 Z984 4),(R (R Z6686 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1974,(R u53 Z2810 53),Z3839⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4884 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1310,(R (R Z7226 u64 64) u128 128),Z1310,Z1310⟩,(R Z2237 u111 111),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5459 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z7603,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,Z2491,Z3385⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z6006,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1848 68),(R (R Z7851 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2709,Z3690⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R (R Z6805 u64 64) u128 128),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,(R Z2024 u111 111),Z2857,Z3879⟩⟩,⟨⟨⟨Z258,(R (R Z4900 u14 14) u78 78),Z258,Z258⟩,⟨Z1339,(R (R Z7397 u64 64) u128 128),Z1339,Z1339⟩,Z2276,(R Z3100 u128 128)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z5501 u27 27) u91 91),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7672 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2560,Z3469⟩,⟨⟨(R u65 Z845 65),Z6298,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1909 117),(R u117 Z2737 117),Z3758⟩,⟨⟨Z1129,Z6934,Z1129,Z1129⟩,Z2056,(R u57 Z2914 57),(R (R Z4793 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5264,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1447,(R (R Z7482 u64 64) u128 128),Z1447,Z1447⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u68 Z583 68),Z5575,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1761 u66 66),Z7735,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2645,Z3566⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6470,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,Z1951,(R u53 Z2758 53),Z3795⟩,⟨⟨Z1178,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1178,Z1178⟩,Z2081,(R u121 Z2942 121),(R (R (R (R Z4812 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z4850 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1268 121),(R (R Z7136 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2198,(R u121 Z2981 121)⟩,⟨⟨Z387,(R (R Z5424 u27 27) u91 91),Z387,Z387⟩,⟨(R u22 Z1518 22),(R (R Z7556 u64 64) u128 128),(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2458,Z3351⟩,⟨⟨(R u79 Z739 79),Z5838,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1817 u67 67),(R (R Z7817 u64 64) u128 128),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2693,Z3645⟩,⟨⟨(R u4 Z990 4),Z6716,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1978,(R u53 Z2821 53),Z3859⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4888 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,(R (R Z7256 u64 64) u128 128),Z1319,Z1319⟩,Z2242,Z3072⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z5475 u27 27) u91 91),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u96 Z1635 96),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R (R Z2501 u111 111) u128 128),Z3415⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6054,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u68 Z1857 68),Z2715,Z3710⟩,⟨⟨(R u117 Z1062 117),(R (R Z6847 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2028 u111 111),(R Z2881 u64 64),Z3883⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R (R Z5210 u27 27) u91 91),(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,⟨(R (R Z1415 u27 27) u32 32),Z7428,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R Z2289 u106 106),(R Z3104 u128 128)⟩,⟨⟨(R u4 Z554 4),Z5521,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2585,Z3475⟩,⟨⟨Z859,Z6330,Z859,Z859⟩,(R u117 (R u109 Z1917 109) 117),(R u117 Z2742 117),Z3763⟩,⟨⟨Z1146,(R (R Z6958 u64 64) u128 128),Z1146,Z1146⟩,Z2064,(R u57 Z2921 57),(R (R Z4797 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5301,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1469,Z7492,Z1469,Z1469⟩,Z2362,(R Z3209 u125 125)⟩,⟨⟨(R u68 Z590 68),Z5661,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1771,(R (R Z7747 u64 64) u128 128),Z1771,Z1771⟩,Z2662,Z3582⟩,⟨⟨Z956,(R (R Z6565 u64 64) u128 128),Z956,Z956⟩,Z1959,(R u53 (R u22 Z2762 22) 53),Z3805⟩,⟨⟨Z1182,(R (R Z7052 u64 64) u128 128),Z1182,Z1182⟩,(R u121 Z2123 121),Z2946,(R (R Z4819 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4824 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1207 u32 32),Z7086,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u42 Z2140 42),(R u57 Z2951 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5315 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1476,Z7510,Z1476,Z1476⟩,Z2388,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z637 79),Z5689,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1790 u3 3),(R (R (R Z7767 u64 64) u111 111) u128 128),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2668,Z3591⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6646,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z1966,(R u117 Z2784 117),Z3827⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4858 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1282 u91 91),(R (R Z7157 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2219,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5447 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1551 u78 78) u86 86),Z7568,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2467,Z3359⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5860,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1828 4),(R Z7837 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2700,Z3675⟩,⟨⟨(R u68 Z1008 68),(R (R Z6763 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1986,(R u117 Z2836 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4893 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1329,(R (R Z7289 u64 64) u128 128),Z1329,Z1329⟩,(R u42 Z2254 42),Z3087⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z5488 u27 27) u91 91),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u96 Z1644 96),Z7652,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2506 u128 128),Z3427⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z6166 u64 64) u128 128),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,(R u68 Z1864 68),(R u53 Z2722 53),Z3727⟩,⟨⟨(R Z1070 u86 86),(R (R Z6868 u64 64) u128 128),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2038,Z2904,(R (R Z4779 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z307 u3 3) u15 15),(R (R Z5217 u27 27) u91 91),(R (R Z307 u3 3) u15 15),(R (R Z307 u3 3) u15 15)⟩,⟨(R u96 Z1432 96),(R (R Z7452 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2294 u106 106),(R Z3179 u64 64)⟩,⟨⟨(R u4 Z563 4),Z5530,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1712,Z7699,Z1712,Z1712⟩,Z2609,Z3506⟩,⟨⟨(R (R Z911 u66 66) u86 86),Z6350,(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,Z1937,(R u117 Z2751 117),Z3782⟩,⟨⟨Z1162,Z6978,Z1162,Z1162⟩,Z2072,(R u121 Z2930 121),(R (R (R (R Z4804 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4842 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1217 96),Z7112,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u42 Z2152 42),(R u57 Z2955 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z5322 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1497 u125 125),Z7522,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2409,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u109 Z644 109),Z5704,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1803,(R (R (R Z7795 u64 64) u111 111) u128 128),Z1803,Z1803⟩,Z2677,Z3613⟩,⟨⟨(R u4 Z978 4),(R Z6678 u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1971,(R u53 Z2807 53),Z3831⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4874 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1300,(R (R Z7172 u64 64) u128 128),Z1300,Z1300⟩,Z2230,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5452 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z7587 u64 64) u128 128),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,(R Z2477 u64 64),Z3380⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5974,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u4 Z1836 4),(R (R Z7845 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2705,Z3683⟩,⟨⟨(R u68 Z1015 68),Z6787,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2001,(R u117 Z2846 117),Z3876⟩⟩,⟨⟨⟨Z228,(R (R Z4897 u14 14) u78 78),Z228,Z228⟩,⟨Z1336,(R (R Z7342 u64 64) u128 128),Z1336,Z1336⟩,Z2273,Z3094⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),(R (R Z5494 u27 27) u91 91),(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,⟨(R (R u96 Z1655 96) u128 128),Z7665,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u121 (R u117 Z2544 117) 121),Z3443⟩,⟨⟨(R u1 Z814 1),Z6218,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1903 117),(R u53 Z2732 53),Z3754⟩,⟨⟨(R u22 Z1090 22),(R (R Z6883 u64 64) u128 128),(R u22 Z1090 22),(R u22 Z1090 22)⟩,Z2052,(R Z2909 u128 128),(R (R Z4788 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u79 Z327 79),Z5251,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 Z1438 96),Z7472,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3183⟩,⟨⟨(R u68 Z577 68),Z5540,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1735 u2 2),(R (R Z7729 u64 64) u128 128),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2623,Z3540⟩,⟨⟨(R (R Z916 u66 66) u86 86),Z6418,(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,Z1945,(R u53 Z2755 53),Z3789⟩,⟨⟨Z1175,(R (R Z7015 u64 64) u128 128),Z1175,Z1175⟩,Z2078,(R u121 Z2936 121),(R (R (R (R Z4809 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4846 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1231 u86 86),Z7122,(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2189,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z377 68),Z5397,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u22 Z1505 22),Z7537,(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2454,Z3331⟩,⟨⟨(R u79 Z734 79),Z5748,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1814 u67 67),(R Z7812 u111 111),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2689,Z3635⟩,⟨⟨(R u4 Z986 4),(R (R Z6698 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1975,(R u53 Z2817 53),Z3841⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4885 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1315,Z7234,Z1315,Z1315⟩,(R Z2238 u111 111),(R u121 Z3037 121)⟩,⟨⟨Z436,(R (R Z5460 u27 27) u91 91),Z436,Z436⟩,⟨(R u79 Z1595 79),(R (R Z7604 u64 64) u128 128),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2493,Z3386⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z6022,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1851 68),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2710,Z3691⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z6823,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,(R Z2025 u111 111),Z2859,Z3880⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R (R Z4901 u14 14) u78 78),(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,⟨Z1340,Z7402,Z1340,Z1340⟩,Z2278,(R Z3101 u128 128)⟩,⟨⟨Z546,(R (R Z5502 u27 27) u91 91),Z546,Z546⟩,⟨Z1659,(R (R Z7677 u64 64) u128 128),Z1659,Z1659⟩,Z2576,Z3470⟩,⟨⟨(R u65 Z849 65),Z6302,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 (R u109 Z1911 109) 117),(R u117 Z2738 117),Z3759⟩,⟨⟨Z1134,Z6940,Z1134,Z1134⟩,Z2058,(R u57 Z2917 57),(R (R Z4794 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5266,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1449,(R (R Z7485 u64 64) u128 128),Z1449,Z1449⟩,Z2348,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u68 Z586 68),Z5582,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7736,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2649,Z3568⟩,⟨⟨(R Z940 u3 3),Z6474,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1954,(R u53 Z2759 53),Z3799⟩,⟨⟨Z1179,(R (R Z7036 u64 64) u128 128),Z1179,Z1179⟩,Z2082,(R u121 Z2943 121),(R (R Z4814 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z4854 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1270 121),Z7137,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2207,(R Z2998 u106 106)⟩,⟨⟨(R u1 Z389 1),(R (R Z5425 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1527 96),(R (R Z7560 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2459,Z3352⟩,⟨⟨(R u79 Z742 79),Z5839,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R (R Z7822 u64 64) u128 128),Z1818,Z1818⟩,Z2694,Z3647⟩,⟨⟨(R u68 Z999 68),Z6719,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1979,(R u53 Z2822 53),Z3860⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4889 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1325,(R (R Z7264 u64 64) u128 128),Z1325,Z1325⟩,(R u42 Z2243 42),(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z5476 u27 27) u91 91),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1637 96),Z7637,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2502 u111 111),Z3417⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6078,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u68 Z1859 68),Z2716,Z3713⟩,⟨⟨(R u117 Z1064 117),Z6848,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2029 u111 111),(R Z2883 u64 64),Z3884⟩⟩,⟨⟨⟨Z281,(R (R Z5211 u27 27) u91 91),Z281,Z281⟩,⟨(R Z1418 u27 27),(R (R Z7433 u64 64) u128 128),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R Z2290 u106 106),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),Z5523,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1694 65),(R (R Z7687 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2599,Z3498⟩,⟨⟨Z864,Z6334,Z864,Z864⟩,Z1924,(R u117 Z2744 117),Z3775⟩,⟨⟨Z1151,Z6961,Z1151,Z1151⟩,Z2065,(R u57 Z2922 57),(R (R Z4798 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5303,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1470,(R (R Z7500 u64 64) u128 128),Z1470,Z1470⟩,(R u42 Z2365 42),Z3211⟩,⟨⟨(R u68 Z592 68),Z5674,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1782,(R (R Z7753 u64 64) u128 128),Z1782,Z1782⟩,Z2663,Z3583⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6602,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z1961,(R u53 (R u22 Z2763 22) 53),Z3806⟩,⟨⟨(R u22 Z1186 22),(R (R Z7067 u64 64) u128 128),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R u121 Z2125 121),(R u57 Z2947 57),(R (R Z4820 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22795 ok22795)
