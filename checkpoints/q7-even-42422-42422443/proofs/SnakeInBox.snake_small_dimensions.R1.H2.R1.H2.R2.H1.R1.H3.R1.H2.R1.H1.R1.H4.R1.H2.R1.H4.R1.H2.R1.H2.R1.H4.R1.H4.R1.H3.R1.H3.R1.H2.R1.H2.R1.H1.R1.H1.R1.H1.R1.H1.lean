import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s43176 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304359002353) (lf 1153049060707205182) (lf 90117)) (node (lf 105014031999119) (lf 13825064967) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135011022429913260) (lf 9298239977124063477814) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1567320846287716428) (lf 846773493613166640) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 1646761) (lf 3309863) (lf 1646761) (lf 1646761)) (node (lf 15637749927) (lf 98966650388532) (lf 15637749927) (lf 15637749927)) (node (lf 127008023060679) (lf 117654455763028) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 1044959921273897028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879587985) (lf 3473749) (lf 11879587985) (lf 11879587985)) (node (lf 97318323159184) (lf 981879282807242796) (lf 97318323159184) (lf 97318323159184)) (node (lf 121509793800333) (lf 127558583541864) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 1153043560330412052) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 3391869) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 8043699249423435006004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 1022424877619511318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7674701315354766327856) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192414) (lf 9298140900131284402234) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610245099679) (lf 1022420481854636088) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 11476885643) (lf 3473717) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 13825720398) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 131948912345172) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 140751984681048) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 3277149) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 12214255662) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945487) (lf 1022435872064864268) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507057856721) (lf 7969786161343779700768) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111115) (lf 1294469) (lf 14698111115) (lf 14698111115)) (node (lf 101717040857256) (lf 119858847760436) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311441649815) (lf 1022424877887946778) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 8191201146618365050936) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 774711505958748292) (lf 16107044871) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441185969646010400) (lf 119860458373196) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 811075) (lf 140752723574840) (lf 811075) (lf 811075))) (node (node (lf 112711552868493) (lf 3309885) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 15436333158) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996995) (lf 1080981566367072342) (lf 5167996995) (lf 5167996995)) (node (lf 1859787) (lf 1153024868095590412) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 3424615) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 1080977167783411758) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178595533) (lf 1022425976594284558) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 1153040262600785952) (lf 974899) (lf 974899))) (node (node (lf 14832607387) (lf 376839) (lf 14832607387) (lf 14832607387)) (node (lf 94905178115550791936065562) (lf 7896044233139708969014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900403601495359512) (lf 1022425977802244128) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 7969849227131725791292) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598041) (lf 3195163) (lf 598041) (lf 598041)) (node (lf 1035927981128999046) (lf 8053882887) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926090784102505085681668) (lf 1135020364117213262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 140752723607612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731791) (lf 3260743) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 8043591158634331406380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921925) (lf 15436021862) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517101) (lf 1153024868229808142) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972893719) (lf 3359091) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 126450683117614) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586579) (lf 1022421578950361108) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 8117414160427787976742) (lf 1859763) (lf 1859763))) (node (node (lf 990895282853150860) (lf 100064484425782) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 68723570860077) (lf 117659958689846) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584816600607743361050) (lf 1022438072698765348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 69826975096895) (lf 1153040264479834172) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 286727) (lf 17249059056) (lf 1153042465382170712) (lf 286727)) (node (lf 7010483411371519295630) (lf 119852807913477) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 9298077849736501100602) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1022424879364341808) (lf 16980353229) (lf 16980353229))) (node (node (lf 1812045835) (lf 3457325) (lf 1812045835) (lf 1812045835)) (node (lf 12416589993) (lf 1080962877219536948) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 119853479051348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404841) (lf 1022438074980466758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3473751) (lf 1204243) (lf 1204243)) (node (lf 131953274978448) (lf 119858310889516) (lf 131953274978448) (lf 131953274978448)) (node (lf 8707854109071898132620) (lf 1022401787203895308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 1153040261929697302) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738707979) (lf 3506557) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655861) (lf 927840485996347444) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 1022438071759241238) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 7969876242132420296752) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1035945570965700694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796011678) (lf 12483231802) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202699579599) (lf 1022424879901212728) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 42334217674763) (lf 3424567) (lf 42334217674763) (lf 42334217674763)) (node (lf 1417261) (lf 119857371365460) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 126451891093588) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1044959922884509788) (lf 811051) (lf 811051))) (node (node (lf 46732801122323) (lf 3277151) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 1135007169977434158) (lf 12550824099) (lf 12550824099)) (node (lf 8781587041621250719886) (lf 140752723214348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419117745) (lf 7231970441589584003104) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120409073901723) (lf 810742499852582956) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716906541208) (lf 12080414772) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571270) (lf 1022438072027676698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 1153025970560024632) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 983047) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 13691191372) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1022421581634715708) (lf 1859747) (lf 1859747))) (node (node (lf 43433863553039) (lf 3440961) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488486564) (lf 17046945918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 14630715482) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 1153002877996924942) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118209782161559) (lf 3391851) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025301) (lf 138546787287086) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579089) (lf 1022439170734014478) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 6789194542823244169252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894349) (lf 98965106884660) (lf 12684894349) (lf 12684894349)) (node (lf 105015911211163) (lf 918834385179476022) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564376728) (lf 1022439171941974048) (lf 14564376728) (lf 14564376728)) (node (lf 14020088513050138345532) (lf 7969876248729490063420) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1253511) (lf 3211553) (lf 1253511) (lf 1253511)) (node (lf 3288670247) (lf 139647037456504) (lf 3288670247) (lf 3288670247)) (node (lf 112713432342723) (lf 13825245262) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 1022431477373730878) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3440973) (lf 3288473613) (lf 3288473613)) (node (lf 3288719405) (lf 100067101294636) (lf 3288719405) (lf 3288719405)) (node (lf 51132727140421) (lf 138554572243056) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 1153030365788028942) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 3506547) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 8043600170231632674868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569923) (lf 1022435872601735188) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 7305739412282139934768) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 12483338298) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 12214632502) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733373595) (lf 1022413883576811558) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902398014) (lf 1153049060572987452) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 1153049062854688862) (lf 548875)) (node (lf 8191210140077751713934) (lf 1089620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148527) (lf 927843785873408058) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 1022435874480783408) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5033385995) (lf 3457327) (lf 5033385995) (lf 5033385995)) (node (lf 3154485291) (lf 1080963976731164726) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489704943750) (lf 1135026961187029076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541313192) (lf 1022435876628267088) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5570207763) (lf 3277145) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 11543707692) (lf 3959857203) (lf 3959857203)) (node (lf 44535523139599) (lf 1022413881831981068) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454063665) (lf 1153022670011826202) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270064576834265098) (lf 3408255) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825639465) (lf 981883680853753908) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 1022405086678351898) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 8560280138883256778800) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 106501) (lf 3178765) (lf 106501) (lf 106501)) (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 1135009369001066554) (lf 4228325425) (lf 4228325425)) (node (lf 1144036915530088654) (lf 1022435875017654328) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 131951999451220) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 126458199326806) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 140752723886174) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 3375461) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 13690830894) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434573) (lf 1022405085873045518) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107209818288) (lf 1153025968949411872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797005) (lf 11543085063) (lf 10805797005) (lf 10805797005)) (node (lf 34638710399003) (lf 138550545711156) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 1022407286104293408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 8117540271112959230008) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1630343) (lf 3326229) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 16912449543) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161584323) (lf 1080976068271964236) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 1022431477239513148) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 113810124955787) (lf 3547567) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 1080990365010231398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 119854821310554) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 1153012773601722382) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782210711) (lf 3539307) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 14630469678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080978823360086160) (lf 1022399588717477908) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007251) (lf 8560118002699601379364) (lf 2007251) (lf 2007251))) (node (node (lf 14832279693) (lf 12080701492) (lf 14832279693) (lf 14832279693)) (node (lf 9224218816401005428890) (lf 918834387595395126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 1022413883442593828) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 1153029269363392572) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1253509) (lf 3178789) (lf 1253509) (lf 1253509)) (node (lf 3825541157) (lf 98966650126382) (lf 3825541157) (lf 3825541157)) (node (lf 112163609419908) (lf 139651802185806) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129454243913) (lf 140750239850558) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436219409) (lf 3178833) (lf 5436219409) (lf 5436219409)) (node (lf 7583703087) (lf 9297996777246626889772) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 139654889193596) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523751535) (lf 7969786154746709934100) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780631) (lf 3408249) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 8855256909476329340980) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 140752723279892) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 8560118009296671146032) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326799) (lf 13690830853) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021045) (lf 138550679928886) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956933029609626) (lf 1022425978204897318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358953151) (lf 7969930293024530235454) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1138821) (lf 1138821)) (node (lf 10805829777) (lf 9060515924) (lf 10805829777) (lf 10805829777)) (node (lf 105015911309471) (lf 1135009369000935482) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576329145188302934) (lf 140749300326448) (lf 1576329145188302934) (lf 1576329145188302934))) (node (node (lf 13624254603) (lf 3162419) (lf 13624254603) (lf 13624254603)) (node (lf 3959775267) (lf 13691502668) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 983124) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 140752723771472) (lf 893027) (lf 893027))) (node (node (lf 10134659219) (lf 3440987) (lf 10134659219) (lf 10134659219)) (node (lf 92484965266054652776169490) (lf 98961684070446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232104501263) (lf 1022421578413490188) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074449) (lf 1153025968546758682) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698143899) (lf 3539327) (lf 14698143899) (lf 14698143899)) (node (lf 94300641405253634983526424) (lf 1135006070466052148) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110882003) (lf 828747000475746330) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 7231970454783723536440) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1155205) (lf 3293453) (lf 1155205) (lf 1155205)) (node (lf 99517145063587) (lf 1106020) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094107681) (lf 13690896460) (lf 4094107681) (lf 4094107681)) (node (lf 1144036915261587614) (lf 990893081346408504) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 13758472331) (lf 3473723) (lf 13758472331) (lf 13758472331)) (node (lf 90673421238059478307651596) (lf 119857371447386) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077641) (lf 139652339056726) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 7010591487311040937996) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 3506533) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 981897974504865838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901283135817486237712) (lf 1022418280012775438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 8560181050895361425440) (lf 958563) (lf 958563))) (node (node (lf 12684845205) (lf 102263507337262) (lf 12684845205) (lf 12684845205)) (node (lf 32439015923739) (lf 98964100382772) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 1022418281220735008) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072827) (lf 1153042463234687032) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3277079) (lf 204817) (lf 204817)) (node (lf 127005875298467) (lf 17046683655) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 1035940072535146572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022438074309378108) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927828394321764486) (lf 3293509) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 61026184060967) (lf 6862999537914772619308) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698504387) (lf 983140) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 7010591488410552565774) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 16107044910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 1022408384810631188) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 8560081975002093977638) (lf 2023603) (lf 2023603))) (node (node (lf 990879889287708812) (lf 12214255621) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094124077) (lf 100062269702198) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1022424878559035428) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513900345000124) (lf 8560226102284798001212) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1384593) (lf 3309861) (lf 1384593) (lf 1384593)) (node (lf 7046897705) (lf 10604019758) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 1035941172046774350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 1022431477776384068) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940559) (lf 3342673) (lf 14026940559) (lf 14026940559)) (node (lf 7583703057) (lf 113261241024556) (lf 7583703057) (lf 7583703057)) (node (lf 121509793849541) (lf 131949449314404) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 1153024868632461332) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 3539321) (lf 12416393365) (lf 12416393365)) (node (lf 100617327796375) (lf 837768492375031860) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133264076821) (lf 1022408384944848918) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 7674692308155511570480) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218076311) (lf 1035940073541779532) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685058221) (lf 100063612010550) (lf 12685058221) (lf 12685058221)) (node (lf 51133398294605) (lf 1022439172344627238) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445881521099734106334) (lf 1153040264614051902) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 141304291885296) (lf 1153040265016705092) (lf 155653)) (node (lf 122606218043535) (lf 13825531982) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 918836584202731578) (lf 1564735) (lf 1564735)) (node (lf 139103053766861) (lf 1022420481317765168) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 7379454317793767374980) (lf 3375405) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 12080889908) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 1035945568885194836) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 140752723673156) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027071633) (lf 3490133) (lf 14027071633) (lf 14027071633)) (node (lf 131953275011240) (lf 11543412780) (lf 131953275011240) (lf 131953275011240)) (node (lf 8707854109071898132676) (lf 1022395190134030348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 6936804516513626652694) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 112162266251316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726246480931749908) (lf 1022425977131155478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 7969849220534656024624) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 14362001415) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044470) (lf 12483067962) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612367) (lf 846777893270290488) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 13624369291) (lf 3522869) (lf 13624369291) (lf 13624369291)) (node (lf 12550758563) (lf 1035941174596911182) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 8053882964) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 140752723837016) (lf 909387) (lf 909387))) (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1035927976698888238) (lf 12550856883) (lf 12550856883)) (node (lf 122609439695047) (lf 1022438071088152588) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419314385) (lf 7010591498306157215776) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698373275) (lf 1294343) (lf 14698373275) (lf 14698373275)) (node (lf 101717040857240) (lf 981883681524891700) (lf 101717040857240) (lf 101717040857240)) (node (lf 118211661586583) (lf 1022425977399590938) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295513) (lf 1153024871048380472) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 122887) (lf 3260687) (lf 122887) (lf 122887)) (node (lf 810740302977712260) (lf 16107233392) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1441185969645944864) (lf 13691027532) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811043) (lf 140749837393976) (lf 811043) (lf 811043))) (node (node (lf 13758734477) (lf 3350935) (lf 13758734477) (lf 13758734477)) (node (lf 103915728511117) (lf 16107421808) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107537483) (lf 14630551642) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 7969849200743446724620) (lf 1859755) (lf 1859755))) (node (node (lf 10256777044238889312262) (lf 3457383) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702859493557) (lf 119852807913518) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178595529) (lf 1022431474152505358) (lf 132505178595529) (lf 132505178595529)) (node (lf 811091) (lf 1153042461624074272) (lf 811091) (lf 811091))) (node (node (lf 10805747853) (lf 1105966) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 102266795671606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900403601361141784) (lf 1022431475360464928) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14020088513050675347548) (lf 8117423179721670639676) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 598057) (lf 3244315) (lf 598057) (lf 598057)) (node (lf 1035927981061849222) (lf 139647037456484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 117661569302606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 140750105829436) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473615) (lf 3293511) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 98967589650476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921869) (lf 138553901154406) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 7969849201842958352398) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797333) (lf 3391859) (lf 2214797333) (lf 2214797333)) (node (lf 34638307680295) (lf 126451891093550) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698602707) (lf 1022424877485293588) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 1153042462026727462) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615247) (lf 1035927978779656246) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094074925) (lf 8486466144289054965814) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825607806998102042) (lf 1022439172210409508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 69826438225983) (lf 8560280145480326545468) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 548871) (lf 17249042672) (lf 1153043564893814872) (lf 548871)) (node (lf 8191075032088930599054) (lf 119855693643860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309039) (lf 8043708259921224646714) (lf 4228309039) (lf 4228309039)) (node (lf 138553297944780) (lf 1022425978875985968) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1812062219) (lf 3522861) (lf 1812062219) (lf 1812062219)) (node (lf 15637815465) (lf 918834390145531958) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 1035947767908483156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957033582792) (lf 1022439174492110918) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1543675923) (lf 3178841) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 11543543852) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8707854107422429315212) (lf 1022405085738827788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1153042460952985622) (lf 16040911055) (lf 16040911055))) (node (node (lf 1270046982567772170) (lf 3539325) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279136309) (lf 8486430114392524308532) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775721031) (lf 1022439171270885398) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 7969930285327948841008) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3260681) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 14630469637) (lf 1351717) (lf 1351717)) (node (lf 4228358201) (lf 138550948364346) (lf 4228358201) (lf 4228358201)) (node (lf 122609976598687) (lf 1022425979412856888) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 42334217707533) (lf 3473719) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898341) (lf 1294420) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399367) (lf 131949449314388) (lf 14027399367) (lf 14027399367)) (node (lf 1007659) (lf 140752253116508) (lf 1007659) (lf 1007659))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 102260219002926) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297806) (lf 1022398488803180558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 8117414157129253093408) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120409073868939) (lf 810742499986800684) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 126455917625396) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 1022439171539320858) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 8117450199120411656248) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1171591) (lf 3227925) (lf 1171591) (lf 1171591)) (node (lf 30239724199971) (lf 1106040) (lf 30239724199971) (lf 30239724199971)) (node (lf 4765294659) (lf 138552156323916) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 855787291548303420) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961448974183116652550) (lf 3473729) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 126454441230436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 138553095848026) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1153003977508569102) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 3441003) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859460773) (lf 981902372551442478) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080978823360118984) (lf 1044959917650018318) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023669) (lf 6936768495413189017636) (lf 2023669) (lf 2023669))) (node (node (lf 14832377997) (lf 12080021509) (lf 14832377997) (lf 14832377997)) (node (lf 9224227824150620029098) (lf 8043699250522946633782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311374549144) (lf 1044959918857977888) (lf 119311374549144) (lf 119311374549144)) (node (lf 114852565098911132447113276) (lf 8117450201319434911804) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384583) (lf 3244321) (lf 1384583) (lf 1384583)) (node (lf 3825541159) (lf 94568603566124) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 131955220676686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 1022435875420307518) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3457357) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 819749698234925100) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388872717) (lf 139654083887216) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1153040261392826382) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959257) (lf 3539315) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407757334) (lf 100067638165556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569875) (lf 1022438071625023508) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 7969822198936891752496) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282391) (lf 12482723847) (lf 105014166282391) (lf 105014166282391)) (node (lf 11658900734477227950124) (lf 126456051843126) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 122610245066907) (lf 1022418281623388198) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544365527102) (lf 1153029269497610302) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 688135) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 981886979388637242) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1022438073504071728) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9597722763) (lf 3506479) (lf 9597722763) (lf 9597722763)) (node (lf 3959791659) (lf 102265185271866) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 819284) (lf 1646665) (lf 1646665)) (node (lf 1080992019110232232) (lf 1022438075651555408) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1812127763) (lf 3342681) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 138550008840236) (lf 3959873587) (lf 3959873587)) (node (lf 52232238784583) (lf 828739303894351884) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992464) (lf 7231970438291049119770) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579283) (lf 3441023) (lf 10671579283) (lf 10671579283)) (node (lf 8120639541) (lf 12080283700) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 1022407285701640218) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 1153042462697816112) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 172037) (lf 3195149) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 819205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325409) (lf 1144016568390189114) (lf 4228325409) (lf 4228325409)) (node (lf 1004422578034032798) (lf 972878682836893752) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9887797121270128132100) (lf 3359035) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538124849165) (lf 10604183636) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 131955757547606) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 140753059471464) (lf 1941731) (lf 1941731))) (node (node (lf 10182981059645284720644) (lf 3391845) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286613) (lf 112158239719470) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418129) (lf 1022407284896333838) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464106941382832) (lf 7305793446681575456800) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684894363) (lf 11543830572) (lf 12684894363) (lf 12684894363)) (node (lf 33539064487963) (lf 139650057355316) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798001593970114710) (lf 1022408385615937568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 1153040264211398712) (lf 1040507) (lf 1040507)))) (node (node (node (lf 139271) (lf 3162391) (lf 139271) (lf 139271)) (node (lf 88859811120682653817520134) (lf 16912539772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 112158239916108) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 972880880249536572) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 711647915559436422) (lf 3195205) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189349415) (lf 819749693805674540) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893198019) (lf 1144034160576233562) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 6789194530728616263694) (lf 7584194605) (lf 7584194605))) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 1035947767908483118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080978823225868432) (lf 1022401787740766228) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007219) (lf 1153040262869221412) (lf 2007219) (lf 2007219))) (node (node (lf 14832607381) (lf 98962757812231) (lf 14832607381) (lf 14832607381)) (node (lf 9224227823600260169882) (lf 113261912113206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52233044189211) (lf 1022418281489170468) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304224522429) (lf 8117459208518689669180) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1384581) (lf 3195173) (lf 1384581) (lf 1384581)) (node (lf 7046766629) (lf 112160789856302) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 113257751543886) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 140752723623998) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731956877) (lf 3211601) (lf 9731956877) (lf 9731956877)) (node (lf 3288703017) (lf 918828887621337132) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114947140) (lf 1080990361923141732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 6936804515414115024916) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393367) (lf 3424633) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 819754096281436212) (lf 135802505339063) (lf 135802505339063)) (node (lf 51132995624981) (lf 1022401787874983958) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 1153022671488221232) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365609119) (lf 13691297868) (lf 122608365609119) (lf 122608365609119)) (node (lf 12685107373) (lf 139650191573046) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1022431475763118118) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358887647) (lf 8560226103384309628990) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 126452897726548) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866551) (lf 117660227125306) (lf 140200551866551) (lf 140200551866551)) (node (lf 1576329145188270158) (lf 140752723509296) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 10403045515) (lf 3375413) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 112160790052940) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 16912449620) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 1022438076188426328) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 3473755) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 12080021550) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 1022424876948422668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 1153040262198132762) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627475) (lf 126452897726469) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974313) (lf 8043744285419708792884) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881991) (lf 1022418280818081818) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 7674692312553558081592) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094042145) (lf 112156897607756) (lf 4094042145) (lf 4094042145)) (node (lf 1859683) (lf 1022439173552586808) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835723) (lf 3506491) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 1080983767940464730) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 1035945568885309526) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 7969822179145682452492) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 13825065006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226540220432) (lf 1022420479036063758) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 958547) (lf 7969930276531855818784) (lf 958547) (lf 958547))) (node (node (lf 14832328853) (lf 9060384814) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124558541550665770) (lf 8855473082258443518004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865689) (lf 1022420480244023328) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089211) (lf 1153043562746331192) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3293463) (lf 335889) (lf 335889)) (node (lf 819747502366670982) (lf 17046757502) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 1080976068808933452) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1022439173821022268) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927828394254614662) (lf 3342661) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34637904994319) (lf 7527082324569524437036) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 16912449636) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 7969822180245194080270) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910037) (lf 3457393) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 983086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 1022413882368851988) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 6936804525309719674918) (lf 2056419) (lf 2056419))) (node (node (lf 990895282853200020) (lf 12214902838) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8389107771) (lf 1035927976699134006) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 1022425978070679588) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513899808129212) (lf 1153035866433257532) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1646737) (lf 3162407) (lf 1646737) (lf 1646737)) (node (lf 11342766245) (lf 131951999451182) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 9298194954321929224270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1022435875822960708) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 3375445) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 927836087949836332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510062301381) (lf 1144046255204139120) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 1153025968144105492) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 3187075) (lf 14563877013) (lf 14563877013)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 1022413882503069718) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 7969840213335401267248) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031887) (lf 981897977524863054) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 8855473083357955145782) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718605909) (lf 1044959919260631078) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445881521099734106302) (lf 8191345265104976052286) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 90119) (lf 141304291885296) (lf 1153042464039993412) (lf 90119)) (node (lf 122608365592727) (lf 1035941173053407310) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341815) (lf 8043699252721969889338) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 855780692867924016) (lf 14832853197) (lf 14832853197))) (node (node (lf 1138699) (lf 3391789) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 98966650519604) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 117655797940308) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205353373736) (lf 1022431477910601798) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14027202705) (lf 3408215) (lf 14027202705) (lf 14027202705)) (node (lf 1080961228892078224) (lf 1135001672419541036) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8117504253868195217548) (lf 1022398488668962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 7969822184643240591382) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 918833286741590068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400518164) (lf 1022431474689376278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 8117423173124600873008) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 3178761) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298398) (lf 126456320278586) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122610245034143) (lf 855785090914435128) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 113260301844558) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 138546787418196) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 140751984877656) (lf 909355) (lf 909355))) (node (node (lf 7748434236364146507923) (lf 3162463) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1080963973643681838) (lf 12282388643) (lf 12282388643)) (node (lf 122609439662223) (lf 1022439170599796748) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419314353) (lf 7969822190140798730272) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120407194820755) (lf 1294471) (lf 120407194820755) (lf 120407194820755)) (node (lf 833265998702641304) (lf 8486484157588052852788) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122609976533143) (lf 1022431474957811738) (lf 122609976533143) (lf 122609976533143)) (node (lf 66527500640313) (lf 7969849224932702535736) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 188423) (lf 3326223) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 983045) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441185969377509408) (lf 126457528238156) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892579) (lf 140754334187576) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3375425) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1294456) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 126458467762266) (lf 5167996939) (lf 5167996939)) (node (lf 2056395) (lf 1153025967607234572) (lf 2056395) (lf 2056395))) (node (node (lf 100615582834835) (lf 3309929) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 688174) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 1022435872199081998) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 1153043561135718432) (lf 811059) (lf 811059))) (node (node (lf 12684894357) (lf 8053440519) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559979) (lf 837769592960401462) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564376776) (lf 1022435873407041568) (lf 14564376776) (lf 14564376776)) (node (lf 14020088513050675347516) (lf 1153025970828460092) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 79791760605869320014184452) (lf 3277083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 139646433427461) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 119860592590926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 1022424880303865918) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957263) (lf 3342663) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 9297969755648862617644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688581) (lf 139653412798566) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177901) (lf 1153025967741452302) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410069) (lf 3424627) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 139646433427502) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 1022425976996937748) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 6936804530807277813808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 1035927978913873974) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389107765) (lf 963870383869182006) (lf 8389107765) (lf 8389107765)) (node (lf 122610379350227) (lf 1044959919126413348) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884496544902529118) (lf 1153042463503122492) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 1153049062452035672) (lf 155659)) (node (lf 8191210140627843104918) (lf 119855827861588) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341879) (lf 113262180548666) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 936845486160740400) (lf 1826911) (lf 1826911))) (node (node (lf 5033287691) (lf 3359023) (lf 5033287691) (lf 5033287691)) (node (lf 15637881001) (lf 12215107638) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 1080983764853276756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582760) (lf 1044959921408114758) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1812111379) (lf 3211609) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 126455380754476) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1022407284762116108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 6936804518712649908250) (lf 17114718415) (lf 17114718415))) (node (node (lf 1270064574753816586) (lf 3359103) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825655833) (lf 927840487338524724) (lf 3825655833) (lf 3825655833)) (node (lf 52232775720983) (lf 1044959918186889238) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 8117540266714912718896) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597603) (lf 3293449) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 14630821978) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228358193) (lf 139650460008506) (lf 4228358193) (lf 4228358193)) (node (lf 140202699579551) (lf 1022431476971077688) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9887652990688889487364) (lf 3522871) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 10604019796) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 119861129461846) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 140752723869788) (lf 614443) (lf 614443))) (node (node (lf 10182836929063844724740) (lf 3342687) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 981886979388424238) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1022399588314824718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014896) (lf 8560136014899087638560) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8043618172539877081226) (lf 94567060373548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638710399027) (lf 131953475846196) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798002144061571222) (lf 1044959918455324698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643491687329514818043960) (lf 1153029269094957112) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 16912449541) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 139651667968076) (lf 13356277955) (lf 13356277955)) (node (lf 64328208785445) (lf 1022424880169648188) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9961593089371192508422) (lf 3506497) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709976289488486540) (lf 131951999451236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 139652607492186) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 1153009475066789902) (lf 7584194661) (lf 7584194661))) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859460757) (lf 14362001454) (lf 134702859460757) (lf 134702859460757)) (node (lf 941365585509941392) (lf 140752723230734) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056437) (lf 8560081973902582349860) (lf 2056437) (lf 2056437))) (node (node (lf 14832607393) (lf 12080685108) (lf 14832607393) (lf 14832607393)) (node (lf 9224227824150620029082) (lf 112162400469046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311374549144) (lf 140752723378208) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224719069) (lf 8191237177614407335996) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1646727) (lf 3277089) (lf 1646727) (lf 1646727)) (node (lf 7046766631) (lf 94568603877420) (lf 7046766631) (lf 7046766631)) (node (lf 109964384813188) (lf 13825409102) (lf 109964384813188) (lf 109964384813188)) (node (lf 57731273498665) (lf 1022439173955239998) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604689) (lf 3490125) (lf 3288604689) (lf 3288604689)) (node (lf 3288719401) (lf 837764094328520748) (lf 3288719401) (lf 3288719401)) (node (lf 51132727140365) (lf 16912449656) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 1153042460416114702) (lf 1957999) (lf 1957999))) (node (node (lf 5973155865) (lf 3252619) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 819754094939258932) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 981902380672499858) (lf 1022439171136667668) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 8117396151526836600880) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326807) (lf 12483354682) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665325) (lf 131953610063926) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029675210) (lf 1022420480646676518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457101795695841518534718) (lf 7969885257028256448574) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 3260675) (lf 548883) (lf 548883)) (node (lf 158331889188880) (lf 1106004) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705583) (lf 12482936890) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 1022439173015715888) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10403029131) (lf 3522863) (lf 10403029131) (lf 10403029131)) (node (lf 3959808043) (lf 12483543098) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 15435874388) (lf 4899528773) (lf 4899528773)) (node (lf 131957033337000) (lf 1022439175163199568) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 3422740499) (lf 3359067) (lf 3422740499) (lf 3422740499)) (node (lf 3959840803) (lf 139649520484396) (lf 3959840803) (lf 3959840803)) (node (lf 44535523106831) (lf 1022418279878557708) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 7969840201240773361690) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671579275) (lf 3473791) (lf 10671579275) (lf 10671579275)) (node (lf 8120639529) (lf 98962758074420) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151174) (lf 1022408385213284378) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1153043562209460272) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 303109) (lf 3244301) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 1089636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 113263388508236) (lf 4228259873) (lf 4228259873)) (node (lf 1144036915530088606) (lf 990893079735795768) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 9887797121270329483268) (lf 3391803) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90671650296583557193433100) (lf 14362591318) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012101) (lf 14362280022) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1152999579327774732) (lf 1941707) (lf 1941707))) (node (node (lf 12147925139) (lf 3424613) (lf 12147925139) (lf 12147925139)) (node (lf 31339638464533) (lf 113255335444526) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226540220488) (lf 1022408384407977998) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9445818463007429755056) (lf 8560172043696106668064) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832378011) (lf 1080958476085460999) (lf 14832378011) (lf 14832378011)) (node (lf 33539064422427) (lf 1035926877187637300) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 1022413883174158368) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 8191345261806441168952) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204807) (lf 3211543) (lf 204807) (lf 204807)) (node (lf 88859811120685952419553286) (lf 17046683653) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600707) (lf 1135019264605716556) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1022435875286089788) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600770206283894702214) (lf 3227973) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994343) (lf 94563637510188) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698537163) (lf 15435874404) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 1153018271159943182) (lf 8389501029) (lf 8389501029))) (node (node (lf 7895918115861830975622) (lf 3375473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 819246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1022405086275698708) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1153049058962374692) (lf 2023651) (lf 2023651))) (node (node (lf 14832607373) (lf 1035926877187244039) (lf 14832607373) (lf 14832607373)) (node (lf 1548349) (lf 981884780365381686) (lf 1548349) (lf 1548349)) (node (lf 51133398278171) (lf 1022420480512458788) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 1153030368875036732) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1646725) (lf 3227941) (lf 1646725) (lf 1646725)) (node (lf 3825606697) (lf 10603888686) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 1135020364117344334) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 140754334236734) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715087) (lf 3244369) (lf 10805715087) (lf 10805715087)) (node (lf 3288702993) (lf 112161729380396) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 126451891093604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 7969822183543728963604) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 3449251) (lf 14563877015) (lf 14563877015)) (node (lf 101717107859607) (lf 9297978767246163886132) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 1022405086409916438) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 7010609521500759752752) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421577519247) (lf 13690830855) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 1035927976699265078) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956382669815962) (lf 1022435873809694758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358887615) (lf 1153035866567475262) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 8053751815) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 119859250413626) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245099727) (lf 140754334122032) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11476787339) (lf 3391797) (lf 11476787339) (lf 11476787339)) (node (lf 11611234467) (lf 1080976071359070284) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 17046683732) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022439175700070488) (lf 893003) (lf 893003))) (node (node (lf 10403111059) (lf 3490139) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 100061195714606) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945543) (lf 1022425976460066828) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419363505) (lf 1153042461221421082) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14698111123) (lf 8926461959) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974297) (lf 117659824472116) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653084887) (lf 1022420479841370138) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 7969840217733447778360) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 16107044869) (lf 99517413531813) (lf 99517413531813)) (node (lf 3825606689) (lf 1135019264605585484) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491))) (node (node (lf 11611021453) (lf 3522875) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 119857371611226) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 117655798054998) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1153022669072302092) (lf 1958091) (lf 1958091))) (node (node (lf 10256632912558071889926) (lf 3359079) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 113256409186350) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226540187664) (lf 1022421578547707918) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958515) (lf 8560226086891635212320) (lf 958515) (lf 958515))) (node (node (lf 12684845197) (lf 376837) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 1035926878395613236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691760790363645214744) (lf 1022421579755667488) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056411) (lf 7231979464182001549372) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3326231) (lf 598033) (lf 598033)) (node (lf 1035920284480454790) (lf 126452763508836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55530505150531) (lf 13825114190) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 1044959920737026108) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 7600869300864496861228) (lf 34637770711055) (lf 34637770711055)) (node (lf 8043708269824413548682) (lf 17046683748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389500973) (lf 1153022669206519822) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797335) (lf 3482023) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 16912449582) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1022418280415428628) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 7010591501604692099110) (lf 2056403) (lf 2056403))) (node (node (lf 990895282853200012) (lf 12214255623) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 33539064504365) (lf 100063611879478) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 1022431475628900388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9335178535360133824700) (lf 8117540273311982485564) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384601) (lf 3211559) (lf 1384601) (lf 1384601)) (node (lf 11879653543) (lf 10604183598) (lf 11879653543) (lf 11879653543)) (node (lf 118210990497987) (lf 981902372551442516) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500738601) (lf 1022438074846249028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 3391829) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 8486430109994477797420) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724033677) (lf 1144052852273938552) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 1153040261795479572) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 3219847) (lf 12416458905) (lf 12416458905)) (node (lf 135801968320663) (lf 9297996781644673400884) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 1022418280549646358) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 8560136023695180660784) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 13825064965) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091061) (lf 1035927977907241014) (lf 16980091061) (lf 16980091061)) (node (lf 68725718605901) (lf 140752723427366) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099733975230) (lf 1153042463637340222) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 155655) (lf 17249059068) (lf 1153043563551637572) (lf 155655)) (node (lf 122608365592719) (lf 1135020364855738446) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 112162668904506) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 1022421580829409328) (lf 16980353243) (lf 16980353243))) (node (node (lf 1006739467) (lf 3440941) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 1035926880945750068) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 14630469716) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 1022435875957178438) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131953275011216) (lf 117659287601196) (lf 131953275011216) (lf 131953275011216)) (node (lf 8707800064226900869260) (lf 1022399588180606988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194319) (lf 1153024868766679062) (lf 16175194319) (lf 16175194319))) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 113261777895476) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1022435872735952918) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1153025970023153712) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 3211529) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 117656804687958) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044446) (lf 131953878499386) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612319) (lf 1022421581366280248) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 3408183) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 1135020366399242318) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7047159881) (lf 1080990361923141716) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 1022439175968505948) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 3211615) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 100063611633710) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 1044959917515800588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789224625) (lf 1153022670414479392) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120407194820747) (lf 126454441500774) (lf 120407194820747) (lf 120407194820747)) (node (lf 101717040758936) (lf 8855419039062914973748) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804116066455) (lf 1022435873004388378) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 8117423177522647384120) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 1089656) (lf 1368103) (lf 1368103)) (node (lf 1441184869865881632) (lf 131955086458956) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859779) (lf 855787289937690684) (lf 1859779) (lf 1859779))) (node (node (lf 1171471) (lf 3408193) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 16912728188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214723) (lf 131956025983066) (lf 5302214723) (lf 5302214723)) (node (lf 1663147) (lf 1153040261258608652) (lf 1663147) (lf 1663147))) (node (node (lf 118208171548823) (lf 3359083) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025317) (lf 8053751854) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 1022438071222370318) (lf 132505178579145) (lf 132505178579145)) (node (lf 679987) (lf 1153049058693939232) (lf 679987) (lf 679987))) (node (node (lf 14832378005) (lf 98961684070407) (lf 14832378005) (lf 14832378005)) (node (lf 105016045559963) (lf 837769594302578742) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311374549144) (lf 1022438072430329888) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675216444) (lf 7674728343549600366652) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1187975) (lf 3178785) (lf 1187975) (lf 1187975)) (node (lf 2751782949) (lf 139646433427463) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943860034904068) (lf 981897976518230094) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 936853182742134846) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3375437) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 819749695819005996) (lf 1450033) (lf 1450033)) (node (lf 51132458688525) (lf 16107110512) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484301) (lf 1153029266276384782) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893717) (lf 3473779) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 819754093865517108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1022431474555158548) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 7010591507102250238000) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 12482723845) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389107757) (lf 119858981978166) (lf 8389107757) (lf 8389107757)) (node (lf 122610379350171) (lf 140752723410980) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 1153043563014766652) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 1153049062720471132) (lf 286731)) (node (lf 8191210140627843072142) (lf 688133) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 927843784531230778) (lf 8523341871) (lf 8523341871)) (node (lf 52232909938767) (lf 1022431476434206768) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 2885902347) (lf 3408175) (lf 2885902347) (lf 2885902347)) (node (lf 1400875) (lf 100066162147382) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 119854821228628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080992019110232232) (lf 140752723689542) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3422724115) (lf 3227993) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 131952938975276) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 1022408384273760268) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7969822186842263846938) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834265106) (lf 3383707) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8120639543) (lf 9298086853637220974644) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 140752723296278) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1153040263674527792) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228358177) (lf 1035930175722520634) (lf 4228358177) (lf 4228358177)) (node (lf 140202699514015) (lf 972878681226281016) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 9887797105876965343236) (lf 3178809) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 126454441230420) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 14362116182) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1044959923018727518) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981044251920580612) (lf 3514795) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538661834789) (lf 12482723886) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 1022401787338113038) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 1153024869437767712) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797013) (lf 11543085061) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399019) (lf 12080578612) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076770979996205891734) (lf 140752723329050) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496542763149099064) (lf 1153035866164822072) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1368199) (lf 3293461) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 16912523388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 1035940071327170636) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 1022425979681292348) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9961593105863934074886) (lf 3522881) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8707709974640019669132) (lf 10604183652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698520779) (lf 1035947767908565082) (lf 14698520779) (lf 14698520779)) (node (lf 8389533805) (lf 1153011674090078222) (lf 8389533805) (lf 8389533805))) (node (node (lf 118209782145171) (lf 3506539) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322458773) (lf 117655797940270) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080978823360118928) (lf 140754333843470) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007267) (lf 6936804524210208047140) (lf 2007267) (lf 2007267))) (node (node (lf 12684796045) (lf 12080021511) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150619963546) (lf 8486421108292781178934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564262040) (lf 1022408385884373028) (lf 14564262040) (lf 14564262040)) (node (lf 141304224719037) (lf 8560172059089269456956) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1187973) (lf 3326241) (lf 1187973) (lf 1187973)) (node (lf 3288670245) (lf 11544018988) (lf 3288670245) (lf 3288670245)) (node (lf 112163408068740) (lf 138552290541646) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642343) (lf 1044959920871243838) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436088337) (lf 3457359) (lf 5436088337) (lf 5436088337)) (node (lf 3288719377) (lf 102266124582956) (lf 3288719377) (lf 3288719377)) (node (lf 51132458639373) (lf 17046683768) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 1153049057485979662) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268893333) (lf 3375481) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 8486322028001467220020) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133264076883) (lf 1044959918052671508) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131061) (lf 8191183127821809025072) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282383) (lf 927853682484691020) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685107381) (lf 12214796342) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 1022424878693253158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358953183) (lf 1153030369009254462) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 6711574535) (lf 10805829785) (lf 10805829785)) (node (lf 69823216672815) (lf 102262635135034) (lf 69823216672815) (lf 69823216672815)) (node (lf 1576312102422495310) (lf 1044959919931719728) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 11476770955) (lf 3309873) (lf 11476770955) (lf 11476770955)) (node (lf 3154468875) (lf 102265185566778) (lf 3154468875) (lf 3154468875)) (node (lf 5436416071) (lf 16107044948) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 1044959922079203408) (lf 909421) (lf 909421))) (node (node (lf 5570256915) (lf 3391835) (lf 5570256915) (lf 5570256915)) (node (lf 3959840787) (lf 1144008871808794668) (lf 3959840787) (lf 3959840787)) (node (lf 52232238784527) (lf 1022420478901846028) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510795824) (lf 1153024869035114522) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550660251) (lf 3506559) (lf 12550660251) (lf 12550660251)) (node (lf 8120639513) (lf 98964100251700) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 1022413882771505178) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7010609525898806263864) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 565253) (lf 3260685) (lf 565253) (lf 565253)) (node (lf 88255274414891845003001860) (lf 819207) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107697) (lf 963882476215369804) (lf 4094107697) (lf 4094107697)) (node (lf 1144036915530023070) (lf 1022438074040942648) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11610988683) (lf 3440955) (lf 11610988683) (lf 11610988683)) (node (lf 90673421238059478307651620) (lf 14631026778) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 138552827412566) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 7969786150348663422988) (lf 1941675) (lf 1941675))) (node (node (lf 12147957909) (lf 3457381) (lf 12147957909) (lf 12147957909)) (node (lf 33538661720085) (lf 963883575726948398) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396576851988690042896) (lf 1022413881966198798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974965) (lf 1153029267484344352) (lf 974965) (lf 974965))) (node (node (lf 10403094669) (lf 100064618266670) (lf 10403094669) (lf 10403094669)) (node (lf 34638576115739) (lf 1080962874132430900) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882133) (lf 828750299010629664) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 8560280143281303289912) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598023) (lf 3227927) (lf 598023) (lf 598023)) (node (lf 127005875314855) (lf 17046741118) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161633475) (lf 8855473095452583051340) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 990895278759051324) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927820697673220230) (lf 3260741) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 26941189316623) (lf 11543101484) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 16107044964) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 6936804512115580141582) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026202252887867526) (lf 3408241) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 15435874350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 1022407285298987028) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 6789194543922755797030) (lf 2023635) (lf 2023635))) (node (node (lf 846764701211852940) (lf 98964099989511) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094124085) (lf 12214501430) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 1022421580024102948) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345131196) (lf 7969930291925018607676) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1253521) (lf 3260709) (lf 1253521) (lf 1253521)) (node (lf 7046832169) (lf 1294382) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 8855473096552094679118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 1022425980218163268) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456911) (lf 3260753) (lf 11879456911) (lf 11879456911)) (node (lf 7583703085) (lf 9371864818334892130348) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939107644646129676) (lf 1135033558256894052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 1153022669609173012) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 3473785) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841239) (lf 7600896326860307644468) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133264076869) (lf 1022407285433204758) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564565) (lf 7231970450385677025328) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014032031895) (lf 13691314252) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091067) (lf 1080963973644058678) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1022438072832983078) (lf 1810525) (lf 1810525)) (node (lf 141304358756543) (lf 8117540274411494113342) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 9060679764) (lf 3422855203) (lf 3422855203)) (node (lf 140200551833759) (lf 981886981401952314) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612375) (lf 846777891659677752) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13624270987) (lf 3424565) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 112160790216780) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 126450683117652) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1044959922616074328) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3539291) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 981884780365135918) (lf 12148170915) (lf 12148170915)) (node (lf 114912858267791) (lf 1022431474018287628) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 7231916398394055458848) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627467) (lf 1294341) (lf 12550627467) (lf 12550627467)) (node (lf 833265998702641304) (lf 963869284357554228) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881943) (lf 1022421579353014298) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 8117414170323392626744) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 16107217008) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969646010416) (lf 117661435084876) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 843875) (lf 140749837197368) (lf 843875) (lf 843875))) (node (node (lf 13758505101) (lf 3244349) (lf 13758505101) (lf 13758505101)) (node (lf 103915728511141) (lf 1294436) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 1035945570093285462) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 7231970430594467725324) (lf 1958059) (lf 1958059))) (node (node (lf 10256777027746147745798) (lf 3408231) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 1035941170838618158) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 1022424877082640398) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974947) (lf 8560262115688654241824) (lf 974947) (lf 974947))) (node (node (lf 14832328845) (lf 1089582) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124558541550600218) (lf 1080962874669400116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 1022424878290599968) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 7674701321951836094524) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335897) (lf 3162395) (lf 335897) (lf 335897)) (node (lf 8486322021408760414342) (lf 126452897726564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 1035941170838667342) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 140750105632828) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140973581) (lf 3211591) (lf 1140973581) (lf 1140973581)) (node (lf 91276186993368266130636814) (lf 810742496564248620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 131956831289446) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7231970431693979353102) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 3506545) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930791) (lf 17046683694) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586627) (lf 1022420479438716948) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 8560118003799113007142) (lf 1859795) (lf 1859795))) (node (node (lf 990895282450497676) (lf 12214919222) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 68723570860085) (lf 1135007169977679926) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 1022435873675477028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 8560262131081817030716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646745) (lf 3227943) (lf 1646745) (lf 1646745)) (node (lf 12416524455) (lf 918833290633904180) (lf 12416524455) (lf 12416524455)) (node (lf 118211393167559) (lf 14362001492) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 1022439174357893188) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 3424597) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 963864884029325356) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510062301325) (lf 124807724097604) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 1153042460818767892) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 3375485) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 918833285667848244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 1022420479572934678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16913440948) (lf 1153024870511509552) (lf 16913440948) (lf 16913440948))) (node (node (lf 122608365592731) (lf 13825515598) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091053) (lf 9298194941127789690934) (lf 16980091053) (lf 16980091053)) (node (lf 68725718556749) (lf 1022418282294476848) (lf 68725718556749) (lf 68725718556749)) (node (lf 9408965512754617893054) (lf 1153043563148984382) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p43176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0a8b0c17f22bf0404041515d8206020a8adca351472020a8acc065046a455e4398826905720ac097895310994236032908d122145562a48082a2a720a44b688f4a2a30bfc041514f85120c0243ac96d10e9453607c8082a2970754165501fa03e10fa8a4c1810105451e14983e1077d451681187730d3a1f0a8a1c7bd0e1a13543ff87570bd944a63de85f10bde1af4894514185420a74017513f8206086c03f8550a27b065c818c3f3206144ee19583290a9d44e645e88d1123d44de3dd87970e121fea89ac7b7082643aa899c1010435440e1f38fe4a167440c3fd490792ea241a4a3c6af0e2642cc4a35131820a020a897c8d1117944b6455894392ba250a84ec7b7082642724c6c2e905c522ce4c688b30fcf1ecc3f38741077544ae828897ea2531d5c3ff51278f6e101484e5125820a154c040830aa14718fc85151238f161bdc3f2512181ee035288fc6c10ebe17ca88ec4750cad446e05c80a4a2330a241d4511787ce0ba422151158cce1caa889c7bf20320f4480d832906564332888c6e11011443e10a818b10ce217e4bd885ea21b21b4885d08d00c940663df86c705460a9480c51098aba165a883c65d0d214416371872aa2071d641e551018de21f924a6c94d0d5d43fe38287f8a1fb1e643fc50cb8f7e1d8c194832b219617d24c0c7bf0bde1d8c1e9481b9036260287dc5310e2d43e619190a8a15f1ed426186db215d43de0cb85c8a1e71bac87950f5853e0fcc879c0c3059924564c78914a09b106c1d041ab8f7e06ac26d904d21e11fae3d987eaa1e31efc15281ab07a1411e3df9046a1df26044c188c6a1db1c1c83c50eb8f1e1fa27a2c4391e8942863df8323214143a630485088b931efc1918419079917162e2807f0b91439e3df841d0ffd439684a888c860f0a2c1804303860e01e418150e38f7e06a485f50e18f4205441c24823922a208c4aa87168b63220c15c45ab8b621d5c2d550df8dfe1ecc3c784170fcd134e26b84d3005d43763d987c321b7225486cc7b30f161bdc3f3465b8c7e196a86bc773172d435640087faa1a7208c4a386ae92931abc17089491306223a868c6af12fe263c4a350cf8dca3cd412e491d8c8a192412e481f903e247248bc983122d433626d90cb89b200ba2a7c4d1099a00ba22bc54f122d048e0518457024600ba864c3f50dd20b22863c6eb07e6427a862c2f70e29430e3348658928325044c950c18c8e192401750bf8ac618842fa50bd8f1a18543f250bb930e23ae4ae88eaa17314bc29550b78e2a26044c18956901f203c41e80cca16b40744aa50b3931e2552858c5590bf2176a857c9911036245c4c6882312fe17f43e1873b0bb542b637890ab8f661f9a854c7a102a20e0244ad095131920864108894903b1ecc40e494192ea2502853c29505c1429614882eb05c10e8e1d186aea14711d432d481d8522103c40e48918d5e246c4ae894c903b1fb44ca881d11220ba417050a188320f2a84fc0c3059d427618983baa13712cc2e750998ac61e8431081510b651f963d987e4a12f245484ac98f12fd424e4ae8890a123046409c425b809e096a847c065116242364a9882a864f0c9c3b281210701422e226848aa11300f413d822104850d6e01b81670af604ca1a8c3510ea60d6a843c04f04fa096a842c373074d420e424908192fa21a20c8c5630bdd063e0c8800d031d3cfe18e83ca9e7b0c6c1c0459d8b3216743b24f3b9e7a3cfc2528f3a9e7b129c2518f3ca0ff00ec0bc8082a0e319742579070a0fb0884120507b86a20a1c3484f39a0f21b243de81ac9e6b09f413d82c89e673ccc79c84951e693cce24d84a11e65148e2919015091e123428e844d0a05405625484ab0a05148e2919014a0f31efc14f86c8a0ef0044000857b08c141c60279070a0eb013c13f8082a0e7133c364507184be00b4246506f80a212bc041506d85860c2a835c1af03660d62834c1c303920d62349c725074e01fc349506789721c8c349487392fa21ca830c27b20c14196007800104661b6411b506382fa086a830c04f0442097a82fc04f04fa098282ec011000a00040328477104a23764bd88dca0b712e40415059a0aa1f2c82bc97f104622cc4b083bb0d521d2282ac6990d3e1d241dd905392ca25d445b502d8ac61ef481685f509b2122a828c98f1165413e3d983130f1e0f0c81e87e68a9f206c4c8454b8a9601ec2a7504d8ec617d280bd0170be9412e241802ea0930c741ac5047879a0f3c3a986b70fb941163de84cf0be5410e3dc86e7099e1f743a885f2919f208446750418f7a158c30e84d50bd940fe3de85630c3a13542fa50398eea1b741f487c4916b1ecc81c882312fe40d445a881b13221fa43f587370d2e1f1281ac3bd0e7a40d281ec9912077260c45a50398f6622cc4c683bd0e821fa281bc311077540d61df869f0f8940ce3d98915122e208c40d897f13221f0c34b87e4a0630a7c1e7502f8f661fa44c8881b122e130c36f902b0e86176a816c4d50ac617d2815c7b30dfe0a443f390298d5e26441d1c98312910e861d1807d0741409e3b486db0f8940963b783930f55408e3da85590bf6176a810c2e90dfe103c21f87e7203f231480ec98f13191f2636e83e70f91406e2f9876307a140662f990178ad215ac017501588a61242809c79b0ffd1a3603b807d06151a2e34580810d19) (q (ReplayFast.packedGroup 6 0x1eec8ca496b851246224b4c7b3236d259e3db91468f931ec43e449618dea42924aec6eb213d256e3dd90d492a71ecc87549518f6a42c249ec49f20ed24ce07e906c877f1edc1df464f8c7a193a096c033025908d601a8234846f00d411b4233806a08ca231c03708c5118601b846088cb00dc23240b1806202c2059c031016502b601880ac815f00c405740b5806202d20a0c045028104fe022813e828701140a1413d808a04f2098c0330261032e02180ca819b010c06640cf8086033a128c04704a1094e0238252849f011c1274133806604ca233c03708cd09560238254825f00cc0974479809211e223dc04908f511de02484768fd31ecc3f446598c7e1962442c983110923f64c188fc925f260c4994899931e226247bc98f127922964c788a4902b254c40a48d792a6235a43bc95310ed20de4a988369087254c42148e192a623da46ac95311c1204e4b6881291a325b446a487f92da21fa42bc96d10ad212e4b6884a915b234445648a391a2228a445c8d11115240e497890291db24bc476494d92ba25324a2c95d12b524d64ba8972913f25d444f48ff92ea23fa496c9751269230e461892c9247230c49148db9186236a489c8c3122523e646188f891cb230c472492b92562512460c92b1181225e4958896910324ac4404879925621e2408c97d1021234e4be88d290c325f4430431992f60c62406c97b101924964bd892490f725ec43d474992d61d224a7c9690e91252e4b38748913325843a446af92a21aba417c94f0d5d20b64a586ae8633226418c4065905e0192413c82d00c9209641380649033209403240179032005a40ac815002d205e40b80169027204c00b48119022005a8f6c45f0dae1ddc27b80a7059e08ac32950c38dde18fc86143bb8f6e0eea1e1c7b707850ef63db83bc87831edc1e047c38f621f0a3e5c7b10f95409e3d890268fdb1ecc3f645df8f6a177a2f1c7b50bc5176e3da85da8bbb1ed42ee45e18f6a1782328c63d0ca1194e31e8652a3b701448ed5081809a42028ccc7bb233144860259120a32f19148cb51cd8a8247328d6c6e3235943d637590f4a0631efc818513d8f7e44f287fc7bb21fd450e3119142a1fb1eec87e51eb84f6096a848c03b2121422e028908aa1930a7c86450bd8dfa42f285fc7bd217d06463de81909e7f1efc79f507d84f641f2838c28120e1419e146906684bb013c12e425f809e097a131c04f04c51236028848c89230144248448b80a2122a244c0510911123e028848e8ffb1eec3fe47fb8f761fea3fcc7bb0ff11ffe3dd87fea0271eec8094261809e0982120c03d048117c63de85f08bdf1ef42f743d38f7e0f4a2fac7bd0be917b63de85ec8be71ef42f950438c06410a3ecc7b90fb108a6324822888b3191c22c40d78096035a06dc04b01b51996322866482ab01340aa4157809a055a06cc04b01b1034e02580d281ab012c06a40c58072031209cc03b0271054e02681528cc7191433146618c8a198211fc03d047d090e01e8242848b00f4122446b807e11aa237c03f08dd11b601f846c88e300fc23843cb8f7e0f2a1e6c7bf07990f3e3df83ce87a31efc1e850398f6240e23eec7b90fb91f6e3dc87da8faf1ee43eb47d58f721f52610c7b11841008601e8020a23f1ef488f491d809e2472406c80d002d47a6069809d013f027c36451e780ca04b44248826a3cb123432384550ec9478e3b2812523b9478636182a505461d948efc5650ace00ba8eec6c30d8202948604fd39e5e3e8c21e8f7e9ec33f4c32a8f60a3b7114c2454c218f6a1edc61051d98db208c415b51d78646106487051d580a216aa8bac02709ae45d28e9cc6f0c26332a8e8c4d701a202928e7c181073d473638384cb0a55008603580210485472e026804f070946b638385410e6122f6209909d117a23448d651c9a03a24c28e3c63f0df61e4c1268658a12b1ec484a51c58ee21b543e2c7b10f8922264ae8888a387132481151c1881a436a8dfc24d1eb946f614a91268f8f1ec43e35037852a40da8ddc24705ce0b828dcc41b233146de2ae86110bb942563e288b3a12a22ca477c95d11dd26e62078409137146d630887e4a367262c8d8c8cf087d436e3d890db0f89469611891a4a35f0c4419c51ad933243628d5d12d234546a619c8937926e257445051a785260f6489351a58ef218f436c82e905220f8c32882b7126a25d444351a3861e0e241b351a1a12622e24b2c9750aaa2592829d0530e9122364c7888ca33f099c6fd5183a30601928cec065230602d28cdc06f00e60c028ccc7050ff5465e3818662a32b18b487f5193a0a223128c8c95d126d203e021880ea31f010c20380ce8caf1bdc32b482992da20a4032486f91f20854461886ea31b14f48a9d15300c9455e03291570465462e49a89751309242e485885392f6214a8c4c17d22bd258e4c189630e91461e2bd882b905601928c2c21522d345a442b484992fa21228c1d165104d460664385ff188145fe2fe85fb187145f6085813ea2f745ec638860f197145ee308861318c545e66328615195945de6658c4b0bf2326a840c17502a520ce8408832a2eb1234296517386220c4c5ba48a992ea22a28b8c77922df25d44b2c9650e9122764c1889c921f25b4487516d90ce20f64bd883ca2d70854487916992da21aa8b3c8f322cb25f4419516382a2) (ReplayFast.packedGroup 6 0x4da60bf85cc997f19a465f5367a0a24d9646284408ce300d4338866922b1203e045880ea16f1b3c85b5363893620a29b0c1050aa24d7e0408308a6bb1b3c3ba935b87ca1f129acc6b50d8e0b229abc6e926ab1df43ee535384e200d4022815f22154d460b3810b0b1e05029a7ca7715860bac537530f81e64c3a9a6c10b025d088e111824280c7018402e8063046621e44278839269704b400680aca693161c2e3534790f220e29a2c10d025d4d0e04e80d6a68314742d28488a67f215499ec849025d4cee2e98862a673042c99bc12f108e214c4b9533590f2213a999c361043a094a998c08726614b3609692cd027d4cc60669331107d218e089818d027e215c4315331a2ca02ba997c089015a063442f8830a65b024c07980d48fcf407482887e6a657231c462903b203a1f9a994c7610eaa0e0a993c7b7264a253445c89950fcd4c9639f8745264742ac990d03d0775412e26a86250be925068ef89410b520534825531f853e482c1f9831d06520b34167931d8506090a85bd0b70f854b2e26992caa6370d541ac9319850a090298bc30f07120ce298ac1f326270404831518d82ba4bd4089884110ae04fa5bec4a301de4632572cb7d07b22b92988c3e307ae2bc2987c09301894c3664a85fb19894c2e2bf930991fa25c2983c9350f514c1680e90ab0dfe2d32981caef07ce30aa980c61119854bfe3b587830f5225dc4b79191203a193c97ec6972155334e3da87b319a54bee44c896ea5f31e5482cc31320b14b1e963843ea5ef1ea43a083ba86e70dcc1b79196a5eb022c066453b90ae04f229ac53500ba14ea979c6ff052a4252978c4a31d2d4bbe0bc8358a5db3a1c6fa86551d3d1a16413892b0d094bae1b892e982e60e9a461c8c310b925068ef85ac8caf1e2c86c89410cad4b9e3b185aca5cb0a5417152e380fe0e9a858c4a921614b8610e8232a5bf03340458d72a5bb0b0412052db9ade0cdc6f252d981ee0c0256cc3e707b60f9456c52d7807e00e4283426186de098296ac29f255e4b4e3a983d0a5a31c2c12c8664a59f04b4966c84910a94b2e38586c8a5931df41f8831d0fae1adc1e852c7910a231a962c27322154b0e191841b254e4aa2960c32308360f3295fc6d725250ef618883d707794af603b8308a577130c27b52b9975a335c1188b0ea56f1e0c3f452b5830a0f42959c63d219d4ac68f083caa55f1ba41fa87d6816303ac29f916701614ab608e8154a5570a7c1f983caa5531e6c20d87faa54f1afc1e9503587b640d2952c78311294a8e385879d090e1982950c2310ef2194294fc30f22dd4a762ac878324614a6e1ef8974a5331bfc3f5526b8efa1f5a80dd26b20361f5a94bc78522dd4a5607380b48bbb15642ee529388be194a948c3ef1e7d49f61f7927ca51f0c748f08f3ea51b0fcc14f86eb20f21d841e8528b871e1eaa44ac7c3112a1fa2944d1e107a148ee385923aa50f024c017528582de054a941c24d05c14a063c9824d238e44b68968366a4ff18fc3c9916ea4fb0c741e650cf8e02433a93dc70121a549e63338662a4ef24d43d55275913225fa939c829108149c6040807d0b9d49be18983bca4db228c3a4426184fe098280dc6b10d6e406a935c74b0ea61fec35f83caa4d305fc2e7807b0435499e174843ea4cb05f41d3526380ee154a930c31d06a9482e1f9920aa173031c85c525f9092209292ec0770b9d496e34e87c2a4b3133c91a525793261fa292ac1a32495494e37483ff0fb949461ec8293077d493e49a88b6a49b155c2bf524b899e18142f95249863a1d92923d1530a7140ce3c18769206549164c8881b0f85490e36a87710f85490630487dca47f0a7c79f523d8ab248c291dc4870a4d48e6228846aa46f1e5c38487f8a46b1bac0618508a4671b741f387c4a06740cc2ed869d0d461f0c44a87e4a4631dcc2fd90552066176c4c886a30fc948be8c8864ea45b199c2398660a457068c1e85229912a1f12913c903131148962268488a4471f1489583bca4431dac2ae85b72289487e3848797095a12ec330425b8502096a780c57b1e01487648b85daa437118446d8064a433264448b9174a05b40b43d388f791ee25ba90bc38706a5253e40f894ea28b117c8a252158136034a909c81b12e148460c085ce8a3714bc28d520f851a1a3a906c76b0cd61ea2905c29f07a148261f783d0a40f209c440824ea40b026c06d50eb8dae43aa8a2c5f9228a2542859c991122e2542808d0b32021480e84b87caa0ab245c40d9054a4030fdc21051ff821605044298818a3fb026c06a51fb8d6a1f528fcc57f23ef240c49c51f58db61f0a8f9c6e70c061f528f8d0970f8d465636d85fd232a425c3e151ef81f203628f4c70d21f946e630486e70fb546de2cd85cca33b40ec4ba51958aba17f48c4c4c30bb545f6145868ea2eb15648a3c4c90bb545162bf88ff123144762b185eca1d7117c32750d58e1a1fe2867c291129942ce7dd87a5201542c6226848ca14b16dc3d349518986254284fc031233941663d89058a0ef012c8f4506d803a45d282ac7b12289413e02790cea02f1ef480b50378d36415281ac7b1206940863d99020a05b1e4488e501b8f7642ca40ec6ff1039148e02885228d270a24349498f80a240b24c1c7bf203525f6209904e92f71eec8dc49758f6e40da4b9c04522f9195e31f865692db))) (q (ReplayFast.packedGroup 6 0x464e6df857b1b8945e6290932ca2bf0bfc39851078c8e11b2846c6450c8e166c246507185ae0bea830c7930816471c12691aa9ddf13ec258846a9dd30bf4146872c9dcf0d846ba465f8076197a6a7c7550ec219143248d4e9dbb37946b783351c793b5671e843d1c2d3b466e9864b1c513b3e07f93789d9703fc2a64ec98eaa1d84322864900fa06046a7c25d0705069e30a8aa0834b069c0d290c094c30a141214a238ef2192c19c4a1d8fbe45ec8bc4a179b7236c419a8d54938f3734720843d1c3527167458e9d0b1e362a4cec27d04b9197e08d80952181169e40090fe8b4706840ce802e89031c343179012874b10148d3919308850df6378878321550de63088c1a844f12bc1be4029808a00a4765411fa11a16f202bc8d5122100a60238ed100923ba4014805706ea3b7408f81211dd60de425784a91dde089c7734379808e3b440248ee9064e3b9c1be8eef044f1e941bc8a1d1d9e15ec1a78ec8823f0124774811f02423baa08fd0911d92011c768805706ea3b740248ee9044e15ec77384a9023d089e0238ed1138e0cd48448ece823f01241938ee880af0124774822700ae0c9c773405789023b240248ee9023e168477580471da215ec02b89c721123b3c19a83a51db9015e2bd8587000e015402b832d026215b642889130b79120611380491dd2047c2d08eeb0052011c7689091069e0d247678edd064e3b9c1bc8eef06fb0a0488343798f4a192c5304327889a11b2113c0491dd2047c0238ed1090212bc25490611dde3b9c767864b146d055e46b8910823f011c76880491dd241c4777811f1dd6089c03f80810952055c77381191d9215ec50e87a5074e3b72113c11f1dd6012477480471da241c4777822702ae05cc76e87a51491089e014802b02323b24113846d1dce15ec50e8a170f4a192c76e83471d9d089e0238ed1074a3b743d28a1d0af611b4773411f80923ba40ba811e805301247748029024305d42d0811f895a172a014c5a71d9a05c477580471da20124774804d1a9e353419380290cba197c777812102ae054c24081eb1dca0de49328edd08621e9476a899d22bd00a60238ed100923ba46a78d4d044e00ac014811f04be168c040848c844f05c40238ed100923ba46a78d4d02ae054c2d181eb044e3b9412f837984fa09fc76a84311db90c9e2d38ecd02e23bac0238ed100923ba40268d4f1a9a0dec1be837906ea3b9419387650b463b7422a856d02aa10c40f68ed50ffa09f408089c523ca124425584d50a561c1c18449c5808e3b440248ee90cba3bbc3d28a67081e27122d3c0491dd2353c6a692e91446168e2d185a70ec94ba60238ed128260de4113941525d23b72a0ac43d210e3b52a09c27d04fe3b5421e8edca82321a4424812ca81f09fc12f4a239dd6288c50985b7149142460b79090847f088411f425b8cca096c330540d8dd60b3a9d6c76b2759502e07e81050a0d03ee07d850888d31b8c2a384690a0d50260d18605222550160d490cb2809501e80b83d0a80b06a480b83d2a1971d8c86550178d8e0a8c1529016a4ef10344a9838f24ee264aa01c41b20255006146817d075148c62ac861324614ffe3c790aaa7fb132c2a0923aa7f7133c2f653f98cd6485a9fbc3f124d51cd691487e48e671cd43588732a7eb1d8c2f285eb20320f4a9f9c7c3212e451a9f8c70d0c5e439a338c2730ce14fbe30f87fea05b1bcc31f866f2059432e2fa84db21954fb62b185a8a7d7121c3ce85a8a36b1e348da53e98bd6444a803d0e303521b1c1e94f01a00e3c0480553e7932624d43d353e5a25e266485553e390021f5a9d7c6d9072608c49d753e18cd21bbc86253dfa1561a941dd4571913e24d48b7833b0ae21eaa9eec7a927b724d44ac53d985ee0ada8d7c393235d4f5e19183caa18b1b4c86243b98d520ee44b153d589e614bc39553d38e0a43f2273c4e705714f463d2857ea79f434c44153cd929a252a9e5c3930622258c4b887a8a4db4c5c187926ca47348e4235844d0b514f268c8891aa78f13dc4768938a78b12d423853c3861e22629e0c6f108124c9a9dfc5ad115204ec1b453bd871e10148d393bba32610fa9dcc7bb0f364ede18d8764a76b0bdc21f53b385260eea90bc9951326464449a86510f5208ac90b53a3a7462652497c92f12ad4c1e9838992a76319d49d7c65127561ea29d6c6750c9d4eae4978970a45f48bc4bb53a98206086a9d3c321026a0d529d2c2d1059a08ec150802ea747251438a53a182763cf29cfc77507be1f129cec19724154e6e0d1856324954a3e3df928ea7332c0c58485fb16254e5e16e824ea72b0cd411941218242047c3b2484591ca21129c9c1e901a54e469c588188a1b1ac435e85068a0b143435a850490df03bc4378536a71f0ca415183d0a6d71254225812f26d61182128c65504a14e364358214874b05cc13f837507494e2e429813ca71300c40758818a70f1adc3638508927b24f405753858972154c39087190d914e0e25d8690a703239442e537f824e0cd42bd83571729225e38487fe85f7209c44b82fa8ce3011c01a821d0ce2094443d8871103219dc11a537d88c2236c41d52e381024b8a9bdc1050aa54de627f8552a6ef020403e85c6a57b01f495e5375827a004c127537385520c0a9b8c10506114dbe1448308a6db09b484f52598c0a49629b5c8db10a1) (q (ReplayFast.packedGroup 6 0x19b43878729094210e468a8d9b284238b404480b098af10e471e466d8c8a275c66b8cd50cde3362130c32d0c8a461c109864708de1d843a782a903ae515c1aa818518ae31646688cf31a3612842178d1904c219b406e830899e7191c237945719e6358c9b6842f1ac14db625080e70c8a4bac1308d511ab201140ae826d19f320a49c64cf381ce0614173864708de19140b18cf9106a4594425812d000e042c217915913ae12842788cf31049456673292eb1b0133e60b180e7030a0b9c323846f015a00140068087025a213467c94551a7d33e632289d7094213c48858cf38ce61a046794cd19a4e3a046b780e719a202d427593711d2d33460b18cd098b319148c3864905521c3c39489d504ba31646938e811ade3a5c07384eb02c602d4668c835109604b4085842f1b1a4bac7374c59a8ae517c077866d18b237bca308d6298b303bc33684eb18b119b66828d0f02c619b262cc0ef18b2341405a8c5b907623e429f4c598c8a058c00a8d0f0cdb011c136910b109a04b4217810b1a324bac6834015816a20d442588d1025a001c00a909f08c619f43368c5898af19148c3864708de19241548e5d1abe393468b84a102c6039c62b87291ca20974275936d1bd9315e323846f1c9a0b9c32289d709e2509c66a4823830215d625b85ce89e3275c322943319ea33446298cf90aea1bbc26185e109d613c441149d78c8a275ca19845f18b62ee63348c5893af19d43358c5708be329a413c6450dd21d3c1ff87d718ee461c3ee86090c8e11bc36194730ec206fc05b81d105820d6441389d713a62ee479d84391cba3934827864b1ba9413e3228bb6977319147108e3d1ba63b4419b8bb7976a2ee43378bb693af357c3a7876106b2274c21c8d5c93a71d7c3b08289075201a40b981252181209e3a7876107fe31dc16086e90fba07441ac81bf0c8a1f5c8c386090d86192415482fd0e52413c413815902d2058c1d48d5c904f191c23789d5233e515c4138d571ade358c6ac91591acd209e323846f13aa467ca3e874f0ec20d64a418827008e274c19b8dce93ab5194740849d1d2d274e322804713ae274c4ea866b1bf5467ea34919f1bc9520e323846f01de3a5c6ee8e79066e192c5d44827a8ae209c8858879109a520c19b812d002608caa41c74f0ec20d646c993450872374c1d481811bb215ec6ef5481866e4b82a3ed4571cba37546af8e4d1bda3944a34946502c645663258047043a03bc8ac51878e4a1a2a63bc6e90e9e0ffc3ee86090c8e11bc36194730ebe1d8432282cd059206fc05e80b703a251fc63b92e9050e0cb41aa869100da01fc24984bb21820e9c08481250296034ca279479230e380c6af8ded01da09a48f3547982d6058c6b45187a902520a63bd47928fa512463b91871c7a35bc142948098ef1ae40ac816b02ba058c6b48d510b9e171409084b70b3e1cbc63b5187a30e520e21d8d5aa30f515ca40808100d601f414290c10b9e37fc7148deb0212461c71854818ebe1d84324874f04860cb41aa9481024a43040349483021a042c6b95483825a211c429843b074e35ec1ae813ca90310ec21792eb1c0d51fe36194730ebe1d8432286490e9e013c79a825f211243041aa8375024951f6a2b86450c9239747018e211b3a357c726827701da0a145308163021a1284196812d109a442c02380451bda35fca3dc37504bd51e6a2b87610c921d3c1c3816906aa090c0109089010201f413290c10b9e042421c8e5d1c06357c7268ded1caa461e07684a1008e461aa3bc0f328eb024c0695473807a00e4167547181ce51be04480aca8db192498e4cc182f6173a65fc0f101c6350a5dfc645198232fc65e4b338e4a0bf43948b32977b2efc5de546b866e2e52a18c36116cd3cee79d8d5f0662355a79dc333066a3752599c6490c8a09743608db91b8a36fc6e58dc31e7636cc0b6803704f21e94023943125ba090c6858507065a03ac275910b18b22ccc458824d073150c66dd8db90ec21d3c6d88353066250c2977c3a125de0e9aa34c27304da373aa33c037006a3762a32c4a5094239e28abc21d22ad5176a2e8824a8c7039c0778d1ea6db011c9b6545fa8ae359c73c8d1f1be6058c25080e728bd51860b1945f808e09b44148825106a4d2e424934aa8bb2124099545b8a0211baa2ccc831909515e01980371ac5515607b830898ef1ae4360852718ee35b28f3c03323cd514e426812ca8a30d14530544f808e010c69a544d8126035aa25d3db0e2941c63889070a893512470b82691bf5512613b826d1bd14236256908ca88f0604a22c4ad0b9d510e42c813e98ef19146b78d671ab635643888d650a26195463b54418e4e483aa1fcd650b1e3542a1ec07900ee0ea2a1dc07f01020ea2a1cc7111c2550de026811d218150d62e98d88a86719146558ca3994619a4654490b827e242c2de4bbf8cd22efaa18c64b177150be0738089015a20ce4198214a85b0e3c5b5542b8c8a0a34348807f075129863248a60a853509c66a867519bd509e335866f19ad5096828889aa84713ac69454219c5a38a42758d14a83f147c245541d8c9636faa0dc15d027d506602480451b05320e3228c830cd63202a0bc7550ebe191432385af0b5a147424554158afa2e52a09ceb31d461e9472053798fee20225c2c39317094ba63248287048546ae741857b1d45) (ReplayFast.packedGroup 6 0x4d8e0249362a913006c00f8082803b006400e8082a69745949a5548780ee01ec2e75485896e040c2a6548392c624fc32d547f8092112c90d4349851a1a4219ec139067a0d243b253458e16198a04cc1632689025e04b80990d9151f625b81750b3e171aa34c5170199519625a846c81970b74065423f84f608faa30c515019920ae019882a88f3112c32a8478a8bf07ec90a515f8dca457aa1bc4b70aa550ce38687fea84f0f5c2038974a6af1da43e247e788120a4c3f351e98c5247a280fc78f081a0e2480f90aaa3030fec9ab517f88a211ba8bbd17f230245da8bfd17f22ed4e3631285eca55b04342be936a83f307e495653478b1e04fa059c0b3268e4b8215dc10d066a04b215ac2b50d3e0aea9b8c4af0cba476a9b6c1750b3e055299cc88104a54c5603d807908da00b412152db806a058402284a72589463e0ae8113230a04f22b6c56d025d420608e9080a31b099c10e8236a2c7056c99c494f929e17828acc5510a9a1b8c2855083842a420c097505b820a416a012c25d004a035a79dc037093e442a79ac08b019535863be824299e72ccc2198e4899a3356432a8d6498ef163c6c64c59886a10bc7014c579e6a09725dfcbbf1c0610f47104bbf887210ec6ff4b33887210bc7134a1f8136430250dd2db1cb927e6070918c847b1b0c11e49d797e6101461649d3881210345e148c19e76374c71083371ab9213e0708d4289e340743f4423d859e51b416641218e22370a058cd5502ce371200ac6e90e9e0ffc3eb87dd0eaa1d7c36186450c8e0aa4304846f0162005411e8dbf024206ec0e88d91059e0b34685918728da02241308dcb068a02b46e18db901be1ca49bd854b1a6212dc25585211b8a37046e485a90f4a162c5df412181620ffc11e8dbb002a1ba43a787dd0c0e18243eb8d5509e204841968337066636c45308db889e3191c2378dbf0bee1b0c32282a9030a06fc1668d0b05ce461c6e582611b861ca49bd89d709e212dc8c98ca1107319bc64f426189d603ac05a4121816208f46aa86e90e9e0ffc3ee86090c8e11bc6df87d70d8619146c881d7021a02dc0908dcb0d161c8c8c38dc3059236d424e947f050e03c46d98691008e09a425d8dc502ce479a090c23d07fe075c05b80b10dd21d3c3ee86090c8e11bc36194730f821d7c3b0826102420494860835b80da01a42e741218b8a1ae436087610c8a19243a7804d02ea04842cf90c10b9e37046e4814f010212dc1d3825f1b86149c1aa8db30a2619545c542619b2235546df8dbb0ebe1d843a782a91b8a464c1ad884f11820fac1d88dbd04c2430409288391b620d643258b9490730b046da84371b720a1497542618c8a287c50c866b143508f605886e90e9e0ffc3ee86090d8651cc3eb87550ebe1d8432286490f7206d40e581c7059e0b3414182e7230e51b4080832d06aa418c1c3817d24ca0d7412e83090cda2004394882708064bac98a91e300da173c323846f047a098442a8859109220e44fc8d1b1cf234fc73f808901d6145c42180cc90733a046b7835b1d3d0986323846f107227e46b782611b1920e66b18d8104c304340ad813c847b191c2378dad13f2368200ac0b10dd21d3c1ff87dd0c121b0ca3987d70c8a0aa43e08835107220c442588c1107a08f44e982cf059a0a0c8c3946d002a06d40e38dad1666098200ac32d13a6191c23787610c8a1d3c6dd8dbf1a1636446e583eb037612846aa835518ae008c0ca809b1a62037c62c8133002a464c27581810b9e12dc6e14c5982b2056c0b38d751b8a4bac0aa94471b7a167c6e0918f0a32372262bcc57025a056ca1b8d7498af042408590c1009a35d24e9c1bf0396364211ec835109602c4374874f07fe1f743e08c57039602dc0e88dbb1aaa043411e8db906660594096423d830a1b0ca39823d14c2274c164423d9aaa04346dd8839118220d442587610e9e0aa41968359047a0fac09683b102b636f49758d7498af315c0c280b10dd21d3c1ff87dd0c121b0ca3987d70c8a0b3c1668d0b04c20a0c8c381c71666349a62bc185106220f405886e90e9e0ffc3ee86090d8651cc3eb86450c92029c04482cf059a0a0ca36918704c20d140eb817d24ca040410d825d06122ccc33687291a96209c74b80df019a4c5428b8eae966704040be821b24ca0d741c382e7106a215c323846f0eaa1d7c3b086450c921d3c3dc825d06122004336882708064bac8f189f922b2358c534c15b14c7042c09e49f98c8a27e44cc88cf088927e65318a6913f2117c50d4a698cd643645344a6394be436453148278eaa1d841c291cb02964772336c7550ec207bc0f4838484c31ba436183ff059a0b3ca3686450e9e1f5c1418761241602c43ee86090c8e11bca3987550c920d549d381c7026e36e46dd842b1b7a097413091dd01ee0c244008b330846109c8b185c484c31b0c16682cf050601b403385cf16660c22058c6e90e9e0ffc3ee86090c8e11bc30386c30bee1f5c3228649055231dc8c38827059e0a0ca36826103760d140588e5d1b3a393468b8e21006e1284073947102d209e441a8829008e09746f640b18dd20ffc3618827059e31dca36874f0fae1f742fb86090c0e0a0c13083450c8e11bc05884391c5102c615483ff18ee1914374874f0fae461c3618827059e0a0ca3687dd0bee1824303826103760d1462b864708de)))) (q (q (ReplayFast.packedGroup 6 0x1e243d454838c7e520a965c645259525063158940a5131efc94452b18f7e4ac28d9c7b323653ba63678ee882af127c0ab45bf82ce16faa3fc49528fd02ce13380b2867b05e419e52778f0649da9d7c779275d2df60b58b7ca3c31efc8f051e580a247929f2c78f27c90b461eb82d0a9bb037ca7d524d8ee64932a63c6cf29b91f9e1ec87e6a30b044c8c2425584da0952355c783298d0de61bc8c1c87731aac1dc53e9851a4e0a2f2c5e527d14c963509324a28b1ddc8a252458e1249129ffc6f127fd547e370951ea2bb01348ae54cf87fe533a15dc165057551860729460a8d30394a344479894211e29a3c161268d52061339480aa3b0574a17402581ee0092679c38719e54cc606f933084a309b4128539584e24e5282ac5fb20a948363c2920caa2b1e5ca8a551381fa544aa86c5212a1954162579504a9cf0ff4a73551b82fe522aa47c16f291d473e14691cea71b13549c652e184ce4b82234c4cd08d14eb636693ac847b1acc11e4ec982ea3b229a0c4ab26814b561fa92d4a5a31e7c96852dd85064b724b9c15b12e525b63cc896c92b71c144ad4933851224ca4bdc79b12f500a60218028864f12a4193551981e65132240c41f090153d62599106912f1e5c44b5225895248928f5c22123d5422e254908aa0fb00f483e53e588264f9484e52458f2e096a8d9c63f205243628d7c3d705e20b4289dc3e505e246cc9ae4ffb88364f5a774d24527fd1cee2a7913b03360f420f3c1e7192e1b34649469b871e1ea22ebc76f235d079ea8c81e7182a1b2c64986d71872030c98f81971555079ea8c81e707fe549a2b6c1670ad90b4620393bb284d079e7fd8b9307ae175ca8c86cb142a1cec34d8c9d2a3e326c36d8c3901863ba43fb8c990726079ca958f9683cf50f4a1d81e702f241fc88c828505a1079e0f081df03ce418a774d5190d961cec7fd8b930d363274a8f8c9b0db630e4061870507ae32641c98fa31dd20ea40bc94f48e7717dc39d8c9b0db630e43028c871ff62e4c18885d70c1a2aac3ba83d70d3a1f1ca8d897f193a245431685db0aba31fa7fdcffb2a31175ea8c85d717263feea928c9b2a52460239dc6092a39175ea9785d7190e18143038c390db6326a2ebd52f0bee54ac2eb83bd225e262c45d881f06220f5c34e85e10e76157463f8ffb27a620043e38c9aaa5f5464365869b193a549ca8fc3ff10021f6a34dc31107ae546a2ebd5290d362e4c1eb83110bae3feea8d8c9c9f6b0ffc3ed45d7aa521a6c5c98311030a547c6438aab2a5e175a34dd5192302549a2ebcaab2a561a7c1eb85d7116e0eea2ebc32d0d361a6464c83930ede45bc2ea85d71ff63ed420f83a0aa5f1c143c087ff1932107c3c48bd6aa5b44bc4c587c6aa57101c5a25529aa3a1824a93cc9b2a4b1b5464955238432085c0415521826a0d62a8fd26b2a3b30e436b8c92a4d7133c30285f087f70fec935551b88121a5c3c18c98aa332c0c36c8c928d2f1a5c34f9322aa2f1e7c33255158c5a225a8a4c2892291544e14182c10615544625c872705161a52a87c963114e0d9aa76c3d729d9123e255851d091d015e2c5950f00ae16f2a87c58b0a2611daa86c20323dd542e022816110515426040807b06014d0e136864b043a08d204fc0f701ae4d0c04f55078c5616aaa82c65d091547f607c852103fb07f48fe550385124af41d3550182da20a2230c6e50e5d002e01b88d11052002c23054ff81ee4852a7ec6bf0d8e14b2a7dc4ef266153e616b8f34a9ef1ac435f82c8a97303fca5c505b8516416a051c0a301421b22a7ac17d03c153ce4398868860b041418254f18a4203e42a654ef8e0e132c37186c8a9db0c44a139425067553ae36d84c30bfa13ca8aec17122b9055e0ab8460a9d31e648cc52498f7e49229dec3d92779539e3049354a9cb482c83c94e3833e066c86043c98c8a1efc1e4842925961e7c12c8662a9c303dc83b524d8bfe4932a6fc4bf09e553761788714a9b7191c322875f0eaa16a4a6cc4ab0915535e41e8853019a003409e54d58dea0b8aa69c41924f95346550862d18c5533e95586e90ea61f72a66c6b70fb9532e2f885f30ac618e2a64c5630c3e17b2816c7910b6e40b2a63c7690e6953162f981e70bd9530e1188f4aa23b188488e54c18c4e1ff2531c10b14c54d360ad934ca97f05cc1b88152a97b442c48885c0a9774594a4d4c818c9632025cfc7a5066a2e7aa5cc4fd01894d1603e8079043512262449345091952de04394b684ab0b7412a54b781be02ba00fc21d049d006e00f801b02f612dc04154b5895a020aa59c0ef19f151860459460a95b00c4077815d295920ce41980aea2f3080c8bc54b1865a0e82a57c4df015d52b60228cf884ab195412a54ab8b3e17128dbc4ad02fe46daa44c4b729111c863908694a95305fc2e742c7858e1adc16854a78976173a434c869042952260bf81032911529626f8ecaa67b0504486d38108f516fe2df933d1219055e0ab85bca823504410a54a38a0645daa50c4af0919172e25d85ca889b1134254846aa93f07c410d549d81d613ac057549b811202ba841c163210552663cc8629286546160ae9185027d4cfe0bf80f50435298e0ad933f14c5525e06f84eb0a2e4cc2a4ac181074d420e0859082a9270a7c85054918896164c23b548f823208040aa548d8f361ff2a45c4b70b99) (q (ReplayFast.packedGroup 6 0x194ab0bc76d113e24d42b8833b0f5615e471a5615a5f65662b09d07d06a158462b18764a57717e495d54f3a30a1102852c76d214908dea798236abeb245c81d85e10d5a0efaaccc76d2b314eae3b695f491471db4451833b0af215f49d587ae91471db445088a3232225e49d685770f5d583e22f93acac1b0f5c2eb560b830a17c2445c6751115582620395ecac0f1b9ca734f2d887a3cb2852c787214924ee077918491171b4c328893b125a222c4ac82b70d4a1c52b02c88905714f1e22f93c7275946a636982310cea4ec432887412351580e3b6845f275a47de8fb8582ac0314c4389492f8de619d4366845f0a624eb44978712abff1b342ac876d0986117c92493ad030a24e4476890309ee57e62c180a7024e077a9ddc3d927764eca48fc91f116e1784353916ea5b7247cad34f6586063d924b0c6f5212625144b095f9218904ae1c983d72bce1014220843f01da1e24188876d284e53b445b812b113e22a449a82150bae0da434d87ab25b621b2338c8b70ce2449aafec6cd0cea512ca9855fba126251417087152bf3091c93c55f7852a0bc49dd83baabeb18fc3c29576abe71e241c7876d0c7a1b5c22f89631132543c9e688c712e2239c1248701088a1eac5be84f2abe318f436b950f05b24f32af7c879102d555e18f9556965310142038b28abdb156437a82950f6e1b44ad388910e7e1d1448f55eb851e2532af4c40507ae579c21f82f9235e0c443b695e88ce310141eb95e7087e0be4af58789235e0c443db876d0d520ee43a4926d114e25c44518670abd746bc1eb83110eda1014af3926f087e22dc17c95e9913e22a449a85d70ce30cec0958670923f1edc48c891f22de44bc35483c2abcf1e241eb831107261edc46488c70ae240ec35491268ae31db42b846718f121a6c33891a2ab4f17e4ad355e582ce52f2448c5f909862242af1c6f52ba1048e3608122aaaf0a74aab55e18d6a1b1c16755df85ee4ef2aeec76d08be43349d5d3ab2759569631e87b706265692aedc0bf0172034aaecc6d31c023dec1d195730f4a231c21f55d789961422aeac2c7036e0d42ae9c6f505e2574622f95a2a0e71b8c83955cf824e074c19d95871135253e3da8d99129d573627b82af087d4a7e3c4929eab971e748cb55ad8c7e56b2ae4ce1f24d9571e38091750a2e0b8aae2c07d00ee0c02ae1c0fd0189224644895a6ab8306dc167433d8dbe2532091c345067a08a409155bf848e468aadec0c303c148fe18787890ab217e4261894ea0c319bc83043ed87da48fa87dc6f321f556ee1c795b9849a1962adbc07900ee0e9aadac5ef0be21d8c36383d0ab67422c28655b185221b4c37a958aab5f1d5c2fa55ad849a543aad5c127042607829e4c77708be4f24ad3c5592b4d56a68c888eb23d94ec636693b0ab4f130c2f04ef39de63e742bd8f98ab4b1e2497d90ccaa2722944b7531592ba0a0ca898309262a041428255a38d9a19d4ad093aca49317e492455a1925e1c529e4d3c90ca5113e227846eab3f0a241d352498eee1b3433a855908be130cacf864ea10b0c74237917f08e200b4924807f010209048428352ab3f4f242f054cda99a0f42acec6f50e29566e21483ccab331e1c2db87aaab2f0144242802ea9870f8ca615595864642a48eb959384fe0972ac8c30f2aed563e95e9118ab1b1af42fa558b8cde55ca9f0c6cd0cd24f8449792a0ab1314bc2824f6b848e4382790cf6b086210cc79055879c7238d444c4f6b9ed610d479255858ab21782ac1c5311ef126064c086c70be156069eb86bf202523de2db8fb08cb31e14377866f0cb223dc3d4557f8da60ae2abec5311f1555ee86293db0d3555e64b895778f6a15644b14b758d361ea41c98b74a05b1db48165575832e4ffe191841907a532163c1878d1909487620693fea36b46d42ae8611243a2642ab9d0c521a62552455c36705c2424c45551bb8e061cbc8dd9196aae3103c7e2556f85e24e8aa03c1a9280d036e90280db013a0f42ab6c11902a91dc63b8956d27b64332ab6c675298d55ae3c7901d20a242ac3529126aad31b543b88650a19b19d434d43218ec60c8486685f4a5fb1e0c3b488c7118a206c80e92fd0f89559e14a86510c9e1ea43d38395072e127c119887110e621ec41282ef0886038497282df0df6094aa63c6f5298d5596ab085a30bde17c42b584db005d558e12c8228aac315a426c85ecaabf133caaec0c30dd6142a34dc7890d35556e01e8073007601c41d38350aab300bc0289244aaaf08ec11455558f3e0544243923b0b664b442b384d2aaa710a42119551832e553e18e920aaa9b4e8c3c184372a9719d4aa4d30706f9551e370895b0e961f5aaa2d43b2a870a3434a53a38de21b341be8675274550961eb8231276650942eb55418de20f8c17b901ea3b30f8c174829123b154fe95486bf1ff554f61c4840b1f2d54ee1ed8295238a44ac8935539849a44b48e3c66b238d54de118829327b154d61ed87c512fe4144204878f224e1a94a945533853e4f5aa98c7790cea53ea876c6e509aa43b2a06c42708520a7c0d1832307a14c76375940d263a0b32a97c7b30dfe0a5420a894d1172246c1e187470bc14f3e1758291279e0ae29eed3dd0e2954ae5c884c316fd54a691490aaaa4f4e7c895929aa7670c441ee93b2aa4b2054432818c907319d441c54fb8716) (ReplayFast.packedGroup 6 0x2a5454ec41f2a292a6e36890fb0e2a303433392a295231b444ac8b2f05e243ec606848115292a2e6038a89984e308cae98b2e950f1e249454a7f94fe309a542c559228929fe5e195dd184529ee23a948294f317148548a73a8764842538cc070bf23072124c80b07fe0a7c7fd824920621fdc3f887f5083a2a3414f920b06560c34818841d08060ffc9c7954f1ff629e484392bd027244cc0eb8a73071e1db405e83090516198c5388a8b14ed29e6374829f002a1eec36483ff1ff651cc86482cd017a02dc83b8021071e1e241d0876d09a600bc229924514e229e453d8abb15a21ed42ac95ac94f329dc1c782f120c23da47698f6f0a322a8a124c80b07fe0a7c0cb8ffb151a202c1ff8a7f0f9a06ec14f8ffb0dd206fc16782cd05064af41d39261032e53fc11581b50eda1e241c78249153a4ec454d424990160ffc14f8ffb0dd20b3495e82cf05060e9c184807b0b9e03748f58a790fea29dc1c7840b1e463ae476c8f5d1f4a00c402182492cc129c65448a712b722a1a53cd1eb071e1e24115876d04461a5495584030fe2198c5428a8b14f64ec453c4a8b861e2a2c566906115952a2e1c787892bba54e45684a8595124ec45424a7f90160ffc14f8ffb002a1ba43dd91810fba533c3a987f5083a0f44364844f14fe2ae45458a9107422da41c98fab08be2a3a5b4cb6d2bfe2da255cc6c9089e06141d0876d071e29cc7d58e351c72117c55c923f150929feb448bcd14e72a7453f8a9b14e657f617886f52bf95a262fc968799862f9cb42d5dd198d561e1879586ad072bdc4199116ad032614b3fc8ff0afd59f691983932c0b2614813c9352b312bde36e923305d20a44b0289868f4f48cc8138af68c9f1e9c2bb864eacf7445c340843e80ab1b74149877307b617ec3e3898b119e25fc828898711121564203962305d2445c79d82b900aa20caae3c4052b8d4f46875845f27a14a5e31f9296acf3101c14a96492c450b7e333898b119e261447f89872126597c39787a505ce160422182df01c25042b3bc6e50ee61f1c4c288ff130e23ac8c890eb08be47b4b3a857f0d7e1d043d2965eaceb23fc3b987b10c7a43ac22f916f0f4615fab2fc98b119e261449a843f2cbe1ea2b39c559252643ac22f92bb0afe0abc3d2843eace30f6c2029058acdf2614919566d8816499a160c4cb0e0e1b8c2db9599214a15fc2c083870cce116c09384610a0e0b0c16083508177132c38386e30a4e473419380bb0a0d03063d091e0817702ec06080d29097212c47a566b832e10a2b34c17322313cee1488f3aacc316e4b305667832e49f2886c0ed0f1256643d487ab230a129c13b85bb06d60854023910caccb1e2434d9663888210fc3d584a701da09dcb30c5bb19f1597e33382e70e5d425e84b9242a0af0f6c3d8840506261e5481b90570f895976828965aa18f1b043b2432184560a7c863431f863e0c82b2dc6a90e8a0eeab2cc22b2525595e11d802eacab183c8e144638c96118ab29c039007607622eec5fb0bb956162fd9584a4130c7490456518cce43aab27c1a927fd203e40788f0aaa7554c1f6564d86224beab25c4bf1299592636e8f3aac8f0f6c3b99647298e1a7c9ab564787b61dcc1c787890626449ca6388b726ae24d481b856f0f555916380894c9e771dcc3e3898b119e261447f89871112445c174843f05720e541cb883301563cea894c1992251423e847839896c70c4c5b1564384560adaae3c3db0ee6531a569c04f00a2199217cc38f0f120c4c202926f2b32110421f836905f2461211bc4030ee60f6c36787c51316233c4bf9051130e22242fd855920b219fc569829305ee4ed4abf823724a2110c340c397106508de3b983db0d9e1f144bf90512766261c8c8960f046d19fe3b985fb07b61b3c3e2898511fe1564b16897f122a41444c588cf130e251484986810cfd08de1ed86cf0f8a262c467897f20a2261c4a2888911d60a4c17b93b50776110c15b9631072a0e5c18a82369e770854a08886d0b023cec2c154c792fe41444c2893511520e3c3c4831324de449cacc87ab06d20a6c2dd88628d031bcc14a82f12b8e1c5a33fc3db05e21bd4b1192e5298e110c21f804301c24bd433f8681072e49ca82cc78920b159061f2963fac6e58f64c287c6ac770e3cacc4b7187260e3c5b8563987265662b1bc789061e15c293fc1a32a9d459e8b38536a16342c42934b63a4fe2d8a9f6c79927d9562622d9588a76b48cc87793b4ac6b0c8c20d92aaac67066421056318a66039c38b86a309e958be4c2830f2c2d45b68b68214906702240738832a59f4b3c09e5411821a058ca08562d806600dc2c1562b8cde1e143d452a78646106c9539402ac5319bca6353b587ce4ed2b04c60d12a10e46261877b0da21edc20382950dea46bca139609072222e40c3818921262534170863f0c82190c12988179102205ab13d5a722720ef2a6fc53129bd56863bb86d12b4243aab12c7b70626469c3ca9052ac47101c14a83bea5ef0a54203843f1192231c49a903b25ed588699882b8ac3f469c927869aa70f0fe4061938721e549be202926eac3b3ef47e483730f4a3e62a79c38f0f120c4c20291a7116e22ec82888a9126a207c46283692b3253ccad3561b87ae0e4c20295e7087d139e36f888909ce2532b0cc22b0bad24de36f83d70eda08c422f85d7126e))) (q (ReplayFast.packedGroup 6 0x25147bc8f811f091e8e55c86670cea19bc3d18be916aa2ea466a830f05e2102c37a87090cc6091ca8786a911550e4655c8b6907ee1f743a5839096d32dec6118bc316d218f4452cf8512dd0e4655c83910f5e25dc4b789451ef23e047c28be9114a2c827c2c78927853e0631e869914862d527bccb1b175222963668a428723199c33a866f17d22d545d48cd50f122a1c205870912de198c45295be845b0e441168c469ccf1edc189878925f62a1a116c22d1116202a700c31b026e0e741aa4a858e121982521c2f12b3923f64bb8971232223f43288581111b08ac0938358911731042ac888b18862cc436686750c7a1edc3b68407052a0bc437a871512b2255c4aa892d126a40ec1d1888d0ca24294a1384bd099253541158c3f170630d4063877d07fa0c6c1a9870d0c5214b41c384872c563112445c76d179a569462143918722222a520c4b308e128fe20383d707264d9ca1349018986156422f8a850afe183448087ff232223ac35f91ec947b5944951488b845a202c66385f908aa2b0c58783d910160c0c5ac840705d24ef45f6841f1f0a1f4c7ba445587fe1ba45ac8407111616d42db8cb30f3228f451f81851586107c240862d02a254543ff85ab0b5a084435f84550ec6546424590e1059a02040124a3f802a1ba426185f9147e290cb1395a7175a246c3be93b9232223ac66b85650ace45048f64a3d96b20a5420384c30bf215645208a3d0f6e1db45f683130f120e3c66b8a9dabe257ca445cb59052a1edc3b6888b15861204635870119ae130c2fc85590c7a1b5c22f967f1059222e3b68bed06261e2454389712aee18f466b4391a10a08b41c88b092bbe2f9c17b830316a2101c55b841f0902152c63285311f010e46842822d0492222c2da85b709861b443db880b06062b441498f6f07222d3453b8a9d16ad0e4614982f707b20d7426185f90f6e101c37a95d90fa60ff47c2841f1346267c1c88a8295a3130c7338ad69117130c368822d0f6e0c0c4458ad705ee0a4c7b78a7716ae107c24095150a962cec2e2957c9117202c11685f90606130c3db8407052a0bc473383d911162b445b687d3083e3e12445c6f505e2130c405876d07fa57647009487286e222c7bc4e6794de107c240854b1cce2be27b7c63f0dde562a4eccb212bbe2b5a445c6f5098617e42ac86d1279e253427589010afd186e54695df14dd092626185f90ab21b443b682490b7216dc2dd8f6f0c3627644ee8be907b20bdc49b92492c064f1c4458187025a02ac117925e9f370bc47cd5085a10a47e4661514597420e4c8a251f9aba62d428a2d1af16a14216116853321092b462618b6d083e12042a590c916362cec1eb83930a622b42864ce67170e421e1c991ae96db2a0c1c991af14ed14ce26182a916da16dc84384c30bf21b442994b6d898617e42ac8b6d210f2afc20f84810a9631a45aa8e678a621bcc36887b7080e0a541788e6721a6255487d459d8b3a1712842c2a9049216dc30d467187ae57a433850618ab24b6a30dc4c30bf21b447b78be90a67117cb079249125e4f1c4988939122a23b44a884f30c3614cc494883728dd3dbe368876d2bba32bc3cc8b551c1b0e3c3c48313080a0a5417886f52b7222ac66a82470e12198c333944b0d3509262fc855916da0922519cb6b284e2c82124c5f90ab21db45f48a37146610141898789071e1eac4b8896f122e40ec47e9577114a569c2c086410c86596c1b48187031220341eb815b108e04b2116c249045a301c124822d183a309c57787b509861b4417b8a7f152a107c240854b181a14c487d8957122e2544306889706062cbc6128e0d2b6108b640583f7045a4b040cb8f6f153140c60bf94a69f371bd438b4f6f832e06145618f6f1612330c5a882f72bc53dbe9248abe845b08b45e24f6587c646a25e2c76d188e2bd45e68bc518853b4e1f18f64978b19d4abd86f516612b3620e966692c3084c0eb4447acda2d42116cacd2d125a1c40583f70eda1ed42ac8bc50b6e08b45f68cd719661e241c7845f088e0e8495c95c91759111e3cc8a3f14862c3c1fb877d063a4a3c944819b033e0c0c5ac90c105d242147bb422d8b6e15643da876d12c20e8455c822d15d22fa48d48b6a845b387c368876d0f12577451b8a3316162ea417b96372b9223244748959045a111cb189660978b15643b68bc517da3b4c66b4bc58ab21db45b68be90f120e3c3d58bc512e20e845d48e1f2b213b663cc85a89d73065c55b4acd90160fdcb448eb90b6e2b345878cc71486335c51f8cb30dbe0f8c22f8799175a1df418e9289030a569c9e4891b056623ac95d4acd9ed22b344b0c31d2ab61df44b0838f1db22fa27b4cf232bba3d7658583e317513c8e57483e316d525863b6877d063a556c76c8be914722c2c657879925624a2420187f5030a2d54ad395b91236258466a4ed9abba49244ef8be1030a1e649444eb9ad121db475c8cc717da335c2ac8ed38f120e3c22f930b0f553ae6566855916da2fa4585878907c62ea41c78bc58eda1eac4b889172b4e061493e841d157d2db63b68bc495a32db45684bc588be47e4b074b6da87a50ec53985531fad2da63d787ab0cea1e245e24ad19f3a3e6ca1b84b724b92b3666195dd17cd2aee20e913c95730e4ca16424984922a2a551c76d184e2dec1c98a91126a5664b158c1b184a) (q (ReplayFast.packedGroup 6 0x2ec3148c1aa543470c30688ad15294a3e2a084cb0a0d471e6118b2f0dca2f0c8e3869b184a199c3cb9197150a47ac19395e1058e1ca4283528b87f21b943828abb1f02556c4d281daa3f3293c52981db1855425e1fc86e50e0a17dc2fd8a3d149e294c5ae8c6f03b6336c61587f1080e2fc448283198b6e0c62482c7f117e224145638fdd883e49842e28fc0920b13243f88bf10f3618f43b68ac7083e49848098cb70c1a1e1c2f1890512e23cf68849599148304ec79e45e38ab2245cabb83b30bc528f62a084cb24691fc631e85590f6a1db43c4838f1cce101418985b71132543c65b896f048e1e6434d920d0cce198c67141db87f20c7414f94e512ba08ec39d410f87f21b9438288010c1645dc0ed85b7021e332c656848517ce498455b44858eda310436d87c3130a24d44c388eb23221e641c7869b0cce330c22f920d198a4a8c5428c65089a12fc7e591ed07b60a7c60e410f83b616ec2db85b9100245dc30583f90dca0cb4382870f0eda12141ae8f81021e0c641ed87c712fe245444889510fe2183455f88ad883e404a448ca9924c230fa3f8c76d07b61f1c4bf8915130e46444c285590986569c22f9675076e3f2cb3b84b108e10c6665b9261158d087e36b863d0f6a569c448891b0df61c048c88ce3147a31ba087c5590eda30ac60389eb1846484436d845f130e26148c888eb11fe59d4875929329d64aec2c1821f021e0c6433e9388890b1ed48bb860b07f21db42428a411cae1fc45f88bcd17862f843e386db0986261c8c88b21052a253437d870117d62f4c51e8be88fe315643da876d0f120e3c3f8891f080a59c41898a4d22de22643a488c912de22b454ec441221a10fa3f8c2a90eda30ac60387f10f8e1b6c54e4a41a4b60aa43b68a411856301c3f886db0f862a764c3897f11d62454ad3942f2576117c6114a418f1215643b684052ce20c4c5268a51189641841da8b5d19b624fe261838f0f1215643da876d15391fc61c7876d1856301c60d86db0f321f0c4c3897f131646444758915119e254430687ff1846100c22f9293088a4aec11582e7014e0b1a242d17707f21db418e920b07da556c0c2819f0fe246a449f8971212e1a6c333890119b6294c5ae8cb7238e539467192a3150a121426e4901a4160614230897f122a569cac289f7097a5392230c7c324861b6c62141db900245dc30583f90eda076c6658c410db61f0c4c28935150e2f9c7c08c1d19860f6c22f8fdd14823f2a0edc55907f21b94400876d08c2084c8fc8f811ec224041ed87c7130a25fc47f891520a2160409381db030a588cad38b30a3f315641fc876d23f2492472b8f2b1cce2fc45e687c7130a25fc47f89150b02569c093818503b53cae6158bc30f8e484c54344618ab20fe4372870510021db42308f811ec224041ed8fdd1e5617140bf85cf00f6086c930c41f0c5a404a480c79b19b6312c480921f883e2b1a7b0cc071846484422f968088c315641fc8705100247e49248fdd1e5605fc2e794a7010212b425b921f1fc64994230905f1ec23e7c1c78beaa493492492dcbf107b62f0a924c76d150e25c440d921107b64916733923f8c7a336a908cc2b2486308a8fcc76d063a482c0c291a912e22a1c84bcbf1179a2fa484b95a6a353156448b881b2b4e178492d8c4aa34b0bdc1788ad6a2833fdc21a8f8c9e7b0e1c79e50858216056c9674ffb8c5e50ca48fc7b70f121014189891f24dd3ede7db926e954742145514fb7a49e2a1a3d1caf515d25774585422d901608b43d188849ef30ba41684f4b9fba29cc7cf48859ef21b9ca73876d175a335c4428b0f1e96309ca12840716b13d2e5d68b0f07c64ae41fb8ffb05462d64181824505d23d2a442c6e729ce2eb430483ff018622146138b591f230e4ca7695ab147d3de637394e716e32dc43b68cc7175a335c5f687b50ab218f43c4830f114a3e142db896f19661a6c90687990cce337c3848663048e543c201951515853db6073918e914b229454348a3acda2cba450c17f0435221620d94ce8f471e8c40586e729ce18243b6888519862e8433a839311423d941eb83111612228c1ff8f6c910b1e8c40586e729ce2da44428ba9072646bc5aa488590161e8c5b486e729ce18243b68675110a0f5c1888393235e3d944518f6d07fe2b5a7b6cf9f2a8a3f8a442c7b50dce539c30486cd0cea18f458d8f79052a0bc437a89572b4622141d1845b097a142c05380c315c60f64abf4b698dce539c5b488a118460fdc9608197157d22863b68f650cea0e4c8d289770f521d043d788a10dce539c304914105e21bd47b695a307aa15ec19d4f6587263d927b6c67505e21bd4ad185771f223edc7b68303262a544436392349f2350ecaa1958f1f2146963669191128a4a845219141965e2b5c842c3f71f030a7c7fd4b6996f60fdc960819715051e8e40586e729ce18243d1867187422ae45b495df062619c42ac8cc317422c2433a83d707fe228c7cf4b6995720e843b68b6b17d20f5c1888675114646a47cf83ff15d119c63b695df2b4a19c45d447a38f46202a455d3db14851e8e37394e70722330c5d08be72bfa2d421c8c6e729ce18243b687b50ab20e4445583f70fba1d2c3d148ab8eda2dec6118bc32a620c3c31e87892af11e8e3d188ab17862dac5f48b21234a2ba487a829f262922ae34d897712de) (ReplayFast.packedGroup 6 0x509c6569027116d4f0e4bf90512616498420f84812786404a9edc76d195a4f1c5f053cf8eda2adc54693c78ab217ecb3853c3930a25fc49a89150bba56641c98ba1274359545c35315813e1db49198985126a4c5430284cf1fe253249c4ca832c722ad298ac76d2466262c4678985126a0f9c04f88010e0a4c549b38ab92b324e249d093b117c259b45a653b18f3218b487353a194ee59b45465389965e59b45e153678eda48cc4bf8915130a24d4483879b26ce498420f92db20260c8c30685dd22134424acc53678eda48cc54a84c7280544261c3839307022e845ce813b0b6e1e1c88453158eda48cc4bf905105520eac8d3840114661db4919897f20a20f9c9858915130a24d4930841f0902404c30685dd0b6e56643f8839323862e82985ca77284e2a0a96dcc1b2c722dea2eec60d195a470c2ee44c78c1a25fc48a8985126a2a0c55b83930bf645d4acc8a00813f1db404f8605099e53247f8931525b62a5426392d7956a4b5c54652db813e3fc496d4fdf880e29da263c79b013e18142678681098e3fc4a6485c507b629bc55a83f92abe48d42db92250e462afc5428fdf0cd62b02340cff10c0a4b3c31195db2399131e04f93151fe2181426794c90eda48cc340898512fe24d4828930b098d4c560d1927d0fee49aa985d1a715191a0604f8ff10d024bee54a91178346106c93e46818eda48cc4c588cf12fe41444c2893507ce3fc430284cf2992137c55a8a772b322bdc20396230d02445a95cc935120e16dc95c52d78aae415a7f8c6271213066493544c78eda3fc45e1444780ea00fc01c806f22b24b5a04fc801011a111c6658909013d111e04688010e0a1db426385fb273248cc1f389851316241c49a88cf088e2f9c3cd8ab7083e49848098cad0c1a155c2db878725734ae4acc52cf8dc61504aeb44c7811a0cb438284c716a228bc58487c907ce25fc4c59051119e111c5f38ab724c22b346568c1d0aae59e295cc3872742165a7f8ca870b6e306a79ecbe12caa2f4a500c5dd154218a455a45dd8c5e53422edc935120e16dc3c38f3c898f027c2ac832d0e0a1db42ed84c7246625fc48a92b91146120420f90130c1a470c2ee8c0d1676280495848a389be0cb454a805514ed131e38284c715de0f6c3e3897f122a29bc240926115f2595458345db813e156426f832d0eda176c73588a3164201545e148a3a466262c46783e7071e59c44514e6b8eda48cc4c588cf07ce2b34546838f2cda29da2edc5590eda2ba4b388aef098f2b34537409f90022c4c9678bf10ab21b8c38288010f762d7417484c71856101c5638481083e498463790130b8a32dc264860d0b6e1e1c2ed8f831cd62464394809f120e3fc477185150b294b6e4008ac6921320042fb85fb12124e627f6c66b19c5242640092cf17e21e6c2ac86e30e0a1eec5ae82e90522131c6158407158e120420f926118de404c2e28cb70e0218342db87871cd63e0c3928729013e3fc477185151fda16542918909212646ea967c80116ba0ba49de928b98562b34563410f811a20043b6860b22ee043c6658c4116124a841f38987130a25fc4c5919111fe4144467844717ce4a2c60e8b5125770a4c1f3876d05d2101c1dd843f0e8e4f44661528b87de3ae49604447871e111a087c32d0e0a20043b6810f25164a844bf89152572268e3b692a112fe24542ac92bb12a2569c3069013083e2a545378a7713464ac295dcaf5180e015459852b9a8060fbc30692c1030a1772950d2330f861b6c57a528b9002043c2ac832d0eda4a2c950967107b62f3457489dd0f8e25fc48a95a716424ac614983db080e5922950c76d15de2f0c1f39233071e262c46788a2a5170fbc3b684611316233c84b86db238e2c2c5f48b5507ce47e61c7966ca12f2f341c79096a38f25fc48a898511fe261c47585592b4e117c0c295f92575425e57a8b311fbb0f9cb3649058eda2a1c2bf8bcd08be2fa2087c705021e131c6158ac7083e49842e28cb70b6e3fdc2038b5c898f0fbc9608319832e2b1a087cb1318962fc40878c2b05bf4ef41ec82f529e5043e589810f19b5087eadb914e821f2d741488bf1189615643b6845f017616dc65b821f030a49f420e8ac681771db49858a86811b1b94154832d0e0a20043b6810f018602ec5a88a2d1462332c5158a2f03b61ec46618c1d0c7a1b54a9d8407052a0f6c3e28be7130e26144bf898b0f364644849893520a2233cb1183bb0e820c5418b95670cce19ac6629197150a091c193928f18ca1c044a682e5011a131ca9240bb87f2030c372870510021db42ac9097238e0c641ed87c7130e26144bf88ff122a414416f89051fba16dc8fc848101762ad28fccaa124c2318a7eec7050eda15fc3f8845b251d24163da84c9238618348098403083e596c53b8abf052a1c0436a894c8fe32cec55084071fb90b7e3b68801212e15648e3831907b61f1c4c288ff2c5a262c467897f20a224d44c39093232259c41fc80c30dca0aa4196870513ba2c8420382952c462fa41dd86d50e820c54ab386670cd62fac3cb9197048e47ac16f8729058d0c661fc870519b61fc45f88319120902ee2a08629017524163828cdb0fe22fc45ae8407120a31bc2408ac6a38f4a2c40090970ab20fe406186e50e0a1db48fc9211130e26144bf894311fe24d448a91c7254230342a084810582))))) (q (q (q (ReplayFast.packedGroup 6 0x19c444255858f324e8437386090fb60ffcabf95312b0955fe3cc8403080e1ff43168a76aafb561420f8f86a28b451466353a1976233a48438b5c9e0b22ac04f87c107b641cc4c2897f126a24547829389014256641c98ab9174212049d055798f324c2ca98c62d083e1ff2839c76d0f8e4d5c2fd86cf198d22aeb0387df013e08b426f876d20e6171405085570b6e1e1ca988ce91d42399c5f88b5d05e2101c7c78ff9257a0c0c20f913307f23d047f08cdb08721b3433a88ab0f5554c62db832d0fbe08b41ed8fe107f20c0c7c791a5161e2d6402a8cc6814332cc6568cb701422d32839c7df013e08b43b687991e0a33a4563862d16ba1ff491b841f19c656ec5f84f058f321f7c04f822d0eda0b0431687fd0806107c76d85590bf659c45f6867f16413b6e1ed944b0fdd0b065618ab714ee0286203867e813f3c14382809f1db6133c16086e30f761814a9891f30fb6547c3a7875107ee41cc92580a1037a1424285854708da00b415355318c0a293c5298c2b0346406488f90729f4b0fbca044f059db60b0404f86051fe23c1456391f32a3e1d2cac2840323313c1676d8ff105821b8ca738ac69db70b0404f86e30eda55e476d93f52ace1ed42ac8f0507422ae47d286090fb6547c1ea83f718462bbc60d8bc316f618f4118878724d93e962e28c2b196e2b1c5f885b7083a3e942058b5c9e0b539c9454edb813e0b04abc85c50dc61db43db957d2afe18243ea951f0e96256c87f84032a621564ac29543040e08140f981ff07422ae4ac585b70f0e38bc76d8f051e4a3c3c070918f062658948b78ae315ae22dca13558b973a32bca128b06ab0b2a0c55f942514dd55fe3db85c50eda332c5d88cb7158e15641c983d70b6e550c1d08bf11c5e101494f88b712ea2d72abec7b7013e0b04abc86e30eda539c6658cb7158e15642db878716ba101caa18bf1071e0c4c66d863d2a72258ca878ce312e2091c3cb87ad2af7199c8cb55798dc625b4a748ac70806539c3048a830fb6547c1fb8abf14de509454a55318dc6332ca739530aacf332c60e95458c120fdc3ed553199961824a8f92d797422c24a128cc29cd7588c1de8b1a8583027c38287b105823cf473593f50b8a1db47f889a1134a2ad454a8a8d2812155c2db83ef1d42493e4528a829cd70f6c382809f05823cf42e286e30f761db47f88ab525ae16dc7518fe120e639ac9c4924f261539ae3b6831b07f239acb378a6ea9d7068c80c4f3d8c3e43f2735c79b21fe18343c385b70aae1c1448389350b2a165c852959908e604ec3338387150a0e0c39682251339177620f879b0ff50b063d8809f0eda0b042ee85c527ea53ac04f82c127ea1db42ee86e30e0a3cf42ac85fb24920fbc566955b134a39ac0ed8a6ea4931f043b68c1b0b6e492479553f58e0a4aa43cd953115293cf660e88a3959a2ada2eec6e30e0a25b4a9289a1134a2a541f383e514de076c54142c1813e1c143b683db2a4a55142fd87c70bba0b049e145dd8eda0f6c2fd87c712fe24544c289350ab259c437193db1e7a4fd485242c18eda0f6c04f95450bf61f1c4bf8915130a24d447f85592a4a0eac382879b0bba228c87f8ab514de18cc2a082c0aa8b0f6ca928cad156e155c82b8be72a871e6ca98c41f23315496382858721fa25b43068a01156e47c68e185fb23e153ae1d08ab91c7e3ecc2db8cad173a2f842fd9640a9cb17143b687c71fc239844c585b720f2233c34c53f58a82445298aca3d259e4a3605f83008fdf471466145db8b6e1db430687ef0c5e31bc8ba8919126a176c5438bf0a44b2ad4b1d8a8ca3f3155c3c392b88d332f8458391f9169917763cd841f0ffe18342ed85dc8643596c4b1409f90020c8434c8c2b013e2c4c55d8ac6813f0c844008b5d0d3230ac04f8bb10726489465b959912ee22248ec8cdaa44b200438293b1158d1a661908801013e2ec41c9870516ba509c45b89352b3232dc563812b24c22fc2340cbb107263de45ae43218dc61c1498a83210c0a133c7f886990d022a5422381a324964a3493589b30fee4fd234cc3210c0a133ca648ff1262a1ec404f870507b61a04a7291c526ae1a64a75955f246a48943918ba906220e4c98588b70ae254943c08660aa4b24d42b895990f0a32c2a75c76d160e2b8c82c85570f0e5932a72c321013e181426794c91fe244f64c2893527114166583963915c50c8698a809f0eda4164190913d07ca2e842fd9243175144f640087c70bf64e6460e8abb156d0c8604f931520b2539455c8705130a24d4acc832107ca2dec5ce93b115050c863b6809f262a4164a728985113e0c842fd8ab9126a56644c588cf07421ec4400870529d6549420e93b1227a2c1aa92ca8d14de2a0cb1b83f31c3d53ae49a8ab90742137c3b68b2f15de27ac5bd8bc31e56102c06194fb2c6e16ec2dc843f04ee344c177909e86432e845848be7183a0f941909316a9cb1db4a1685fb29a21f1c3828985221249845379635152953461ea83e516f63e045715109926a241c3cd92db0646500c20d92ab0c1a4424583542d961258d460e5059813e1c143b683db285a28cc3e385fb17422f9c0958b5094674f3c55c83db0eda26144bf893520a256649ed87990c5a1ffc201944b0ab217ec82c8a32a8971db4a638be6a85b0f6c04f87050eda4f0c3e385fb17422adc5a8839324c2) (q (ReplayFast.packedGroup 6 0x1524041914f15a60d2439644478eda1cac398866705ce10fc97b88c716ba41545a841839fee027c3718807013a081c0ff81f30c5618340a8835d030607661fc82a707b648fc2ce4183813e201c5168ff702a21db4371809d03e607fc0ec831b0f420e0c0278247040e1834196835d14420a9c0ea81d3088e151c2a485e30e5a199c1408083030616d492492a90f064f9c3f452a9813e137c678928d962a01545af5249999a2d44584859b8f0620722ccc2812491111e371872b0e62141cae284b5294e1164223802728c91166016846c888f013c4ce91df0cba16ba0ecc1d907f2030c0ee41d986361e841c1804f0dc6111c2a385490bc61cb41408083026e060c0ec85990b3602e4a5c812508b200bc924c2590d21178e13e8300888f1b8c39587310a120a0494642a79e0e3cbc78b8ee103c303848c7409d8c5618340a883ab0636201c87090a9088e39c4112859d1f8a0fe40f082a70382073404e82088b3b1db41ed8ccb19e231bc3c187e90992178c4c841e19cea39cc1fc834303c216747fc513d89962b2455b8ac71d862a82816d4a720de16aa7fbc09f0eda2b2455b8ac714ee10541ed85fb0f8e1bfc14a88b29fe354243994f058dc618dc2a08707235a1caca70828b0a5211fc2438690945b1b8c01f8039251e295c5278a2d13fe3b0e3c1923094430f6c1ec8b12888f39cc73a86c886333d040d98f1a83c33ff49cc857907b23bec1a08fc4813f3b0c04f81e1088e3c1492489210b8a2ae41d083190eda28842ab85b71c6638bc7718f7387ee068c8214ee396f622945e14ec383c2111c78292490b8a3b0c5b6c7b715720e843b685570b6e1e1cacc8e2f12e2399c4b1831116d524862e28ab90742202c7218e3f1f6616dc5ce8be1255232da223c1e124920c64267809f227a180ca64844711561b9c3ed8b6d0b8a28841ff85b7234a0c0c7c744478632133c04f81e1249244f430194c91242111c313841f090217c444b81a92059111e4908319099e027c0f09249227a111c20d8a94888f1b9c301879b099e450c2238a950646472c97d4a219836288451292fa92430c647f889209d872e748438b4c92430c64267809f03c2492489e86032992248420191431ee5248618c84cf03c2492404f913d0c06532455a85b70b8a1b9c3e089210fee17b42f895610ea21f740de850b0a1212c42364921899e174426f91431fee180449088372b3a030c91a8ec323de52dc771559da34a4e961818f82a27b1db440588ab274a44f454a81a3258544f69d083db0d9e44f49ab53a59016187c2b194c9110a4e942fa85f708064e841ed81850f8e44ac735557d92e2566297dc3f72811492604f83191fe22b0a782d57d063117966158c1b0aae49220f0c09f2c0e202c18c81e125f63c147f88a9503460fbc925926b2a9e4694181955b0bca3dfc4d983e714a556460d1927caafb133c30294c89e0b0784782502d983630348168c24a74b187c79e94c9110a48dc37685f7083630946158b2f0cde4d7617890b6a5f70c640f0935d11564bea9afc627115922163cc861f0ff9186e2db8fe0869f01ec9af41e186324d7444283ab099e027c3028ff12992078430d955f246a12c421091431ee61544adb834ea27f2f84aef8b06869f17147d48ff9071e16dc5f041e18632133c30294c91fe24d74442809f0f3655f437583f90186557c91a803f0962561489f93610aa2078487982c700ce04d4361834f274a15a49dc55858c464352abec5c5234a0c0c7c794c18b6e2ad29aec09f2c0e202a7b9c407169a2cec53b902d0c4e225c5ab48ab8f36107ca6048858632133c04f86052c0e53244058ce90b8a32cc1ed85b71fc20fe4587830316b20ba47c74771860646947b946719f663bdc2bd8fac872318b43fe43198fbe027c11686710ee20c649ae88ab0ab21ed455c83a10eda221471f839117622d745f8840b2b721e241878f852a1e338c4b782470e121a6c3cb92788723027c1c8556797624a7c5f8535d95720e843ef822d0eda1ec471f92250d9e4d742ac85fb0f86261449a95992a62559c5ce929f17c1559e3b686cf15720e8471f935d0bf61f0c4c285590f621e64aa2862d083a1ff2aa2ca83253e2a32a98cb7b253e2f0a9aec7b115722f9c5d092a98f120c3c9ae83e5251715c44c252258f622ae45d68bed07ca58dc4c2907296d31b9caa243198fbe027c11686710ee2131c4428b6918560c649614b69813e2da2455cccb0dce559a442c09f110a33a2263c79b0fbe08b43b688ab0d9e131c91285fb0f86261449a92db2552106c961870d0ffa065c31944c78d9e1e6c3b692250bf61f0ca98879b152a131c20d87fca2770e4c89d52258f362e8460e935d08364b0c3fe8197098d22ae61392c3032e2b0a3b8c6712c0e4a2c45586710eda55f436787712b222b34ac285fb0f86261449a9224ab2330742ac85fb24911dc6abe88ab0ce21f7c04f822d0eda564453b8a8d0ee22afaac8cacd0c5a2cbc5e19237071e56e4612558596a22f9c3b88cc2aafb19c4782c09f184e2b3456148abac0e19c43ef809f045a22ac60e8c2b013e309c59786f505e21db42fd90b70cea308a455c3ef2a7d19c604f88ab1e0a19c43ef809f045a22ac78293a10c121b9c3ed83ff060656142e28885234a55f47c784072b1f16dc5a65585813e22ac78287df045a5614338d3a10c12) (ReplayFast.packedGroup 6 0x1144188859b0f061a5ca9395290b3b1bf459d459b999a2d7c2fd952d12e914d63b68ccb176233c46378b5d0ab2132418887830dfa0a5481b93268a1b14343c187e9247a26445a8919d174114366668b5f18e22ecc8e1913912e913361ed83d71761036e04f913d01b60c8c04f8a2d0dc600a440387a10472150438391ad099a030c1f9823d20f11336371872b05160c0403d80672816441c0914239813e027411c445197422ecc3098b868473027c11c444787362ec41f18b1287370f941f38ae284732b2455b929d158d052619187a10dc6048c35f93d707a607040de850882471efc37186c90efe478206dc09f152a0154371880709be109c7398e7501b6143c2a08707235a3fd439594e10a6a0a2c77288f111e64c54072883d22ca52dc97a8ec5037e3c6206dc0550c6e02747ff405588122b22014c0550052309c17f8ac2813b2b2455b8613154100a604f8055013a132c01482ff0193307461681d90c263032014c09f013a132c22384cd0d7a1b1c3628a2d0dc6015418d88070f422a5431b83ef2522482439d81db01b6066c0648029073a0e6c1b781230e9a1cac39894a728ca0c0405f8f010b363f6c7708fd1292e3b02064c31b02920dc41bd82290472032431b86e3100e1cac39894a728ca0c0489980bf0a0a06ec228859b1fc23f442bd8ef888a316747f3409d813e28b43718055100e027417f8c1d185a0764309860d181a150438393fd0a4e1cac228847f069111a636e83e72a510bfe0cb94d283b33074615929d1859027604f8a2d0dc6015440387a1152a1efc1f7809d053e030caa790f512ba067c0cd82fd05fe53fc11d81d908d2473422381db23be1c7c28683270b6511a637186371e0a1504383928f0e560d1625a910683b301340a4808308d200ba04ec09f00aa2a5451688070f4202741a28029073a0e6c3a6865d0e061c1c1a1807b2a1240b43994029813e015454a83ef145a0c6c3d083830052151c2a09613026e1d3412b834280530fbc04f880703b21c0c38380db005201fcae2813720f61cca1a2c7bf0dc618dc78285410e0e191c361872b28ca482428181bf0a0d027604f8055152a0fbc3df8a2d0636201c3d0804d029202741cd83711e7e1afc3618f05068a03262a39154813b0524026809f00aa2a543df831b100e1e8404e80c90e0e036c01485470a921c6438f85cf043640442cd8fd28053027c40380290b9e529c7f84029813e201c014870709be1aec2cd8fa31dc23f847ed8395072e039428b85b913fa491a35dcfe71f76404421b871b1f29032604f8a2d100e0d142a385410a9247bc2e7821b01060994064859b0b3b3d147dd459b8a9e16661f38a6e819300a47708f2f1fc2267c5508a77019259822a7d1d319e10d163df86e30e561cc4a53828b060201eca0591070d9247843a883270b51027631b859f0b4a3c142a08707235a14a4a09828b25b1015604f876d00aa33ac6638ce90f0610241ed85fb0f8e25fc80e90ab0dfe2d6202ac055013e132c2238ff702a228b418d809d068a0fe4061955704425782223ca5b14a628c47618a02868b13441a2409d813e28b47fb81830d7a054437188070f421db4510809d070e0e741cd84470e9a1cac398866705ce10fc97b845996be4bf45ae4447813e060c3068446868b153c8ef8135054f064c092409d89a2132c35e8ff702a2027c51686e306360cb440387a10706091c027859b0c1a07642a385490bc61cb49b8859920a901567fb81510dc60c6c3d0809d0d7e1c0c02a82a707f2030c87982cf0e3e0bf411d850d04ba0c9c1c185ab073a426a153c055013a1c1c3818ff702a2027c51688070f420a9c1ce839b0e9a0d0ca848733294e12bc2d543438b9e0d0a153ca2100aa027438387030d7e027c4038ff702a21b8c18d87a106ba0e0c8ea82a70a8e0d0c2e7807d026e09740168221091616721a1c5ad0b56159424542a78e0e1c0c2c384df08b23f6c7d18f07072e050c42c88e10a6a145c2898ee11faa5464ad94055813a1c0c35f8ff702a21b8c18d87a10c1a47541cd805507f2030c16783450476097487081f303fe075a02ac7a10dc63fdc0a8809f100e28b404e86bf0e0618348ea86b90d760c6c196835d09be28842cd824721c207cc0ff8207054e0cfc1a182290eca015488d91de80ab26cc5298a3100aa270a8eac31b065a0e0c123859b07f2030c167822118ad166e04f84df249215642cd85fb20664a322cdccf11626166c5ae44598e0e1c0c37184590e660a0412e802d044254148ea83570ea24e0c2d751d583a6073c2844459aa1226742f184592815027604f8807145a3fdc0c181510dc60274228839d07361d343958731294e16ac83782ff0cb91d362a385490b9e4754041465d8dc61cac39894a7229e16ac193940a88a30544371831b0f420e0c027865d07f2030c22885470a921d3439690f30b32089c1509055a3be16ca3a6c3f9009e09f46a78083026e38041a8874d057a1b22228c6e30e56141c113946508a216ca32ec31b0f4205441c1804f0dc607642a385490bc61cb414085990106097409b865d20fa16762d9875106ad0766371872b0e620a0496c95c5239a529c2d685ab0aca54120c1c409080e2d7a04ecff70c56183404f880702a21b8c3d0835d013a07cc0ff820703060e741cd81d9088f0e1c04f8a2d0dc6201c51084470a8e))) (q (ReplayFast.packedGroup 6 0x97231ac611156d097612e84f90b39097604f802915420c8c12e8ac9013e201c3b6827b0c6a18343088ab7034649aa31ac5b70f06201c2e2876d0fd2402c4c989910c6a24d440d81a32b32482c1c98ae324662ec213dc783173a32dc1c983e525fa10fc17390f512462c1c8d684690dfa318a12ecaa1013e201c014859d0b8a0fbc55a85b70c72132c12e860d0c222adc0d186052b6909762db855707de1e0c19185c50fd2402c4c98635120e24d40d18605130616542cb9599214a492c9c786bf08e604ec1c386670ea21d5c330838306a609ec12e4aa1813e201c01485c515422b245b485b7084e3fe231cc639034e402a5b4cb9d0ae2306a550c59d013e201c01485c50eda109c7fc85b7196e306c5a683db25e655c436e83f9160d248e6598cb7160e23be3788468834f069c55a471f996e48cc5834601934a00ba2cec09f159108e637f859c81b74144364828f077d00a60148563099e027c3b68605249644742f681850346183406d878300aa1fa44c8903b1036248c38788090c02146cb03871f047223ba300c1a3030a181426785d109be1802491c76d013e00a42b184cf0c0a447406d87832496068c2f688b52c0e248c61385711759248eb0386e70052158c26786050bda18343b6809f0f42447406d87832496068c02a87e9132240ec49183ff2abe030c91a87db0fba503425887290ea611b4163802d1ac24224142837e9247581c04f81a300aa061454a82398ae208e245ac60d034601543f48991103640ec0c28605099e174426f88070a36180615480c3246a47f42138ffd1d8a3b9406f80b51076248c30090351529015602a8a948a371fa44c8903b1036146c91992511855146e5898aef07b622d206dd24b034630b402a924b030a068c61680db17660e4c1eb8311077a22dc44f833b024e4144462912f1316181422082130a3633c453c8b1507fe56f253ccbb311e70e4c7bc8b5e8a37471466e40dbac0e33c466e83db238a25fc828962316bd00a604f80290a36036c387850590122da206dc8f30a3600a41fb90f7013e146c01486090dce0fdc3ed880901b61f743a88505145b1e0c541839314ee29bc4cfc3e320411c6e5a88ba119862c241c9871a91e7146c014809f19d6581c5d9839317661b9c30483f70fba1f6c3a88cdd16be141458a871b0806411c38ec197159114163d0829f21ea030c51e895d0e3a1c94394931d2112198c282802d211611b48508637096616a238dc3e323b20ba4963451b8052027c3b6851b0e1e202438d873b01b62dec477c6e70c121f6c61183ff1eca2bba3a6c7830eda552c611473b813e1c3c40484090ae2581c38fc6e70c121f6c5d483ff27460bdc571471b813e146c387880900521b9c3b680db176618243ed8cdd07fe3d9458a451b81b600a43d0876d0d761e0c38d8c1d16f6309c5978393081e1bfc8558995132626644778935119e1ea43d58a9502a216d41c989eb13ce1b9c304814907aa0f8c3ee8aef0ea228f406185ad0b5e30343068473064e132428d85048e371e0c01486e70f421db42048571175a2c6c14a86ff215626544c989910c12424c49a903b15060544362871921c20e0c1c387a90cce0dcc5d5920d17511c6612382e105ce0ba457183ff0186422416346c58ea60c343ee83d507751aee04f876d185a2ecc5af83931ef22c5430483ff01863e4222bc457228d15c620487830f660e4c18883d7041e15c432ec8b70cb919fe107874922de44bc32ec99327bd166e86c93ab132108e69288ae2841f1aa49924149887e110413b82ef2cc1036eb038029813e1db4014870f0472166c0a880db0646475c20c90a914f2091c13f8387287a19641d4817d0612197429a820f0292541c207848716ad197640384fb1f0e0bc45ae465ba74230aa2cdc59b0caf13e4564459b958e13ee3b686cf0b361e0c378837d2a5226441f2881b09f62e822cdcbb322762d7a11cc23905fe036e04f80db0a1b060c6168459881e2cba06dc029013e116406d8029013e1db436781490f061bc41be952913220f6c40d8c1d09f717ec3e140db80521c3c04f80c901b6153c1ed907312fe40741be8ccd0cfe2d7a06dc09f0052036c22cccf116ba55bc66d40db87b6036a11cc029013e08e45638459029213e62078a7688b32b1c0148239013e1db436781490f061bc41be95291322553440d87c30bf6330a0a4c76d199a2d7c2fd82f10dea42dc333866f02474a8c67240db8eda1b3c27d86f10d5500a604f87a10eda00a406d8ceb198e33a45d687830bf60e4c1f2923d24621f1c3068c6b130e26144bf8ac3128624d480e81510f521eac33385b5254616ac2d68cdf08e61d8c86c86f708063dac32d40db8052027c40387a1145a036c0a884590646475c20c90a914f2013c13f943d287641d483f817d123a052410787070996048a107c419041e183428641499ff23bec0a4857b0af23fac27c8ffc8a1b14d41cd850c841f083c106809b01ad0e6e1ea9533073514d6678840f16b914363b684fb0f06103c91e8b5089f733348f88c7082933fe477d857b0af23fac7fe84fb0291116604f876d08b2132c28644598dc6027c40385350a821c1c8d6862b0e5648ec17385270cce11cc22c8c2d165e3094207865688b313340c1859b07260b4422c843e8b372ecc32b8baa8a6b027c3b6850d8192060c26685350a1a) (q (ReplayFast.packedGroup 6 0x23ba31ac02903b20e8455c809f100e38fc721876d17662fcc6788ccd0f120c3c1f285fb0ab245bcb1e439b805207641d08ab9013e201c4ed876d073618d43f749db8b0e16dc2e28fb28fdf0e6c2e8809f005207643b68bb3185a2fcc67883d7080a0c621cdc09f100e0764014876d1ac20e6c5e18c2d16f630ac60e80c90bf60f94775439b83b21fbc2b8839b176207cc5d047ef8052027c5f98cf103e633320ecc1d90fde3c0401481d90fde276c1ea955b1f22556c93f89b31f493e461f38a531f493dae2068f05881e2c82477cbf111de2fb277ccfe10b6e32dc97e869893b707641f7802903b23be43f7809f100e276c267831d1e0a068cacd4f058352438caa785c50c362c1a4edc9db071e1e0c81083ef2ab6270c7d249db93b6277c7d247efac0e1fba774c61322e926f659d82390c26486485547ef83b200a404f87ef137a3dacaa981d9013e201c77c8f05081a1e0c3b68b13273248c457c8a6f032e482456b86b70d7e1bfc8558ee913262c3c49a8541222a1a6a7b5c1d90fde3c1477c83e71ecb2b1c7a2ca51149a0e3c20687830eda065c9048b5d051e3cbe37f82e91e2f42ac4ca89931332424c49a88cf05c60b84770ca870d36111407089c184da59824decccb2aa626be1f38b088fdf00a40ec809f0fde554c77c8f05081a26f458989b1135e3b824decf05071e3be43c190211df210345ae89c1137a3b823f7c02903b2027c782838f1df210343b68a2b145e332c3f7955325fa2614584843f088224d417982f51e0f59845434f0580522f9c2ac802913ba0764196809f07de581caa9880717e22ba42fd83e7151a065c93e92091e2e2c84201828f2c913be60ec809f14b6295c7d28ef89e031b9c3be83f10c061f7277cc09f199a027c0148bf314aa29640ec960719e2554c58a83e71dc2102c5af4ee18bf60e3c3b687c7130a262c49a88cf2cc93b6e37e90aa9ceb1c1c2a0872e916b15641c787830f661db4abb950f12e2091cabd869a8cff1ecc33f439b80523b845f341d9873600a404f876d2c0e201c0ec85870aae16dc2e288b51cea2f0c20692771ff2183448484249ceb3a842048e671ff239d421248b583b2161c2e2809f2c0e201c1cd85b71d42155c3c180290eda3b6c66f86111cce48f45f841d9ac0e0e6c014809f0eda076431ac8b50c6a306a45ac783081218d45f08cb706260f6c34bc6972a6918d630284cf0f06158c88e924b116a17b20ecd6070052076460d93db196d076676d809f2c0e201c1cd80290eda18d45e18c2b03b2032420685fb0c1a3bac61186d52a9a437461393fd18493bae1c7840d25fa1f1c21f897f05ce40748d6921d184d18d6b038ee1062607ccb0384090f061db466d863d16ba55dc37f86349dc310243c180290eda2fc41ed9231247a17ec5e9860d0f8e25fc80e90d906fa2fac9fe8bec9db70e6c60e84092c0e00a476d8cca8737027c1cd8c2c9d870c844b8439b813e00a45f984050eda581c67883db03e60c66b23825da98e1f1a0f9c76d278d00a604f80290b8a09740f9831907363b0c38c85358b6e106419188071ff2103c3b692ab0a6a2c6cb3e8ad69d87097418c8719005207cc1cd8319013e1db4403827b081e2d321cdc09f03e62ecc1c98029197216dc12e831908321714acc897110360e6c38cc3f721ed0e6e3b6880719e20e6c9198fe107e62c5218cc3190e323b0620484588e3307cc014809f19722ecc61686c586221edc1c987870aae1db4acc897112c618f466e431986321b140148ec103e62da42db85570f0609740cc924b24d6410c3b187570c1a18941ff87e9132a264c8498907126a165c96d959920b204ec2b8838705262c6c11c871907051b160148ec103e62da418c86c509e31e0c96d837909e225ba362c6090b6e155c3c186e703e615c458d8ba1052a1bfc30890ab132a264c4c89093120e24d481d87190b2e1654acc90a50d8a04ec1c383830e961e7c3ee8bab07fe195440e8ae29d8307cc014809f0eda32e45d98c2d0aae1e1c1c983d7062255f4190c7b720760c8218cc1f304ba00a42e2835d013e201c18c8b690b6e3fe46b08e75899e18140cc81e10be1358618c8b690f06337c2b88bb117421676308923c8633201c2e2876d19722ecc61685570b6e1e1c1c987b706223a84b0a41f384ba0bfcb03859d06320974014809f03e6100c2048cdf0aae1e0c0cc924b24d61d5c3068625257230344c990bc99bf0de40ec41f3813e201c2ce85b70632097401485c506ba07ca635cb590cea2d52459c6ff215518d64c890aa83e73fe40f0900b0c22242431a837883c307fc10281f3040e3c6c7848f4103c23baa31acccb16a20f6c14a86ff11661fba2cec0291836581c014825d063210243c1809f100e32dc1ed859d0c6a32b2491c783260a25fa2cec7830eda17ec2ce87c7196625fc80e837c8c6b0664935860d0fd2264440d91c5195d1676918923d0bf6318c30687c7235a47344c382e7018e424c5a686ff25c90c66014809f19721e1c2db855704ba171426f876d05fe581c616880719e21edc1ed8fe11d420fe458a9233130a24d48b79599072e16741db843306311676919898b119e25fc828829307b60efcb418b5e84bb31ac2ce825d00523dcc55a86350052248c2ce8ab509f21e0c3f48993126a56641c98a8298d716744918aa1952a15c45414923ac0e) (ReplayFast.packedGroup 6 0x1a6c597840b02910766014860b22ee0764755823f18421db411b8bf119961e24189855922de0fe445b91a7162508de1ea802922ee1db43e393cf0d761e64a92862d2afe1ff41fc944b046e07cc5f646bb8052182c8bb85c527b618d62db90088c07550c563423f8f360f5401491770eda076411f8c2b183a301c59787c7130e25fc4a2891512a2183487f9237184e58a4612423f83b200a43059177047e2d74203921f1ff908fe0ec83d50052182c8bb876d0f8e261c4c2897f1316464447f9051119e0fe411f83031f2613c68d28b0f078f0ba45ac423f865a00a48bb8705134631045a892bb161100ae014860b22ee00ac616880719e20f6c7f2402b8052182c8bb802b047e0e8455c8f9f099a2dec1f28c2a847f08fc22384cd05525344615423f805245dc3058fe510161c1411f8b7b07263d2c2db8c1b0583498454a423f805245dc3058fe510161c1405e8a4d14a22ec45ae8393147e0b4417682ef2cc23d2a05ec76d27861f1a046c6db2a4d00ae014860b22ee08fc015808d045a0b047fe842124b60e3c7dc95031f2610ec7a1926503de0a3413f8eed201e02f47b142c1885a10bc2158f931e863ee4051c28924c9023611f827b0052182c8bb808d014610844b685c50bca40241ed81ad8b6e32da051d4e91ffa17941ed8b28805700ac116802b005208fc13d831b0c1645dc051841f152a0b0456340bd85ae31aa051c79b23961fec7fe86b10d7e10b4217842b28e63e4c7a18fb9069e25aa015c23f0e0a1eec3cd8029013e550c8cc827b0dca0d7430591771d5a0f1c7dc83711e1613c405e80a3035a00ac23790050a0b2a6422f8abe89e3418c081915e817b3c747a181dd231e02f405b80e101a63bb21e3c439086e3d0c7c9913300fe04dc0bf83c588e23bfc1cdd0090af6401213dca21260508fe014860b22ee3f940ecc80b013f043c014c27b047e3dcc13d823f0c0600a40ec8ab907420f1c1ea839b0f661e0c1e2840d013e2dec1879617132642ac267c6ff165d027e1cd83c5081a1e0c1e383d504f608fc30184cf0052076455c83a1013e1db4189956b0cfe25bc2ab8a8716d215bc88e84250e990f1e13d823f0c06133c373802903b22ae41d0809f0eda1f743a885ed0c1a0f1c3d98783078a103493b87e90b6e264c5b4911d084a38947d3856f22de0c4ca9843c784f608fc3019043030a00a40ec8ab90742027c3b68bf311de30b47cf8e230c6a15bc7db423f84f6027c2788505047e1cec1f1809f0052076413d84f10d760c3c47783d50dce18243ee874b16ea0f1c206859b161627045864b758c120f1c584473b89e208fc1ea827b0052027c30483c704f608fc0ec89cb139e027c01488ef09e21aec206878315721db45718b1b0dfe0ba414890ab132a264c4cc9093126a233c1708ee113191aee1ea86bb1e4513c604f802903b209ec11f88ef07aa1b9c1e2840d0e7615c41878c1d09e2166c3048c250fb6308c3ce89c110111cee04f802903b209ec11f88ef078a10341ea86e716f62e8439d83130b3618245d68bab0fba1d2c5d489c18c7a22d2477c3d517660f5c1f18c2d162a1aee30483c78fde10a4a67423f84f60f1c1fb86bb047e10343c187b3078e09ec01481d915720e8404f876d1c3e23bc18796371192264c21f8441215603b437f8b510ab249b4452950f006a099c023966091df3e5c58d842920422b8c3f7c6e70c121f743a9939c847f1aec1e3827b07ee08fa3a6cfa90fa63e9a11fc0290f063c1401481d904f62ae41d0809f1f2e2ae41d08fa310121b9c30487dd0e961d4c5f4823f15d21baeb35920a847f2dac55c83a1055208c49d78f4f0cce19ac11f919717d51aee1e3809f199a15643da827b07ee18d604f802917e607645d9830f04f62ae41d0876d1c3e3e14452889b067615e43048f9e878f09ec01481d915720e8404f876d07361e0c1e2840d078e15c41878c1d09e2166c612879d0c6a38fc3a688b5184d18d618784fb081a1e0c3d988090fa622d4b0b86a1132642aa27dc40d1f46387c45a8808878f2dec5d083130ab219fa1e2c1d900522dac2b88bc2873709ec0ec86ba84f707641cd83c504f60f54223829f0dd651cc1e38a5328110f1e1ea83e513a2502213dc4fb078a0e6c01481d907422ae404f880713b61db47d18635081a3ea41e3924b0ac609ea31ac3c5099e0e6c01481d907422ae404f880713b62f848718a8c89f70f141cd802903b20e8455c809f100e276c9cd8cb8878b07640148635078a153c206802903b20f142a78ab9013e201c1d0844701863af4018839b21ea0b9c31a87831c7e390c3b684fb14a2332c5d88559061e22947c2950f118a25bc2228b7501ce270227dc39b03b20f14223829f0c6a1e0c0148ab9013e201c1d08e451c7e39041f28ba124622e1ca7784fb2449153e5b583e517e10f1601486351ed600a40ec8ab90742027c4038fa307360fcc31a87831c8a38fc7208e430eda3ea41e287ef0a9e2b8c58993992c7d153e1cd802903b22ae41d0809f100e3e8c7d483c50c6a3914720854f29de23bc5d8954119d123be01481d907422ae404f88071c7e1db49da92248a9f18d43c1802903b20e8455c809f100e38fc72188ef1762153cb1b925691df1e0c01481d907422ae404f88071c7e390c3b6923308d2261437e9637170d1fbe5f38bf124620fcc5e98ae929de)))) (q (q (ReplayFast.packedGroup 6 0x1ee420487830eda2cc437f90ab1326264448b903b2bea3ba411f8295265623fc11b8c3515ea0e1c383801506aa0d4c9d381270476134c2c086c90b6a16dc1508c3f0f42250211fc6ff08121e0c149902105d21f9c9958387072e110c4418353045620cc15a4123805600a48bb860b0eda1024091823f04920f542b882ed0a662ec436d92f3163514ce1ea840907f20ed65898ad705df1b6c97942ed8eda00a43c1917708121f7c403860b024608fc2618eab0dbe40ac5ae92fd0f8e261c4c2919111d623fcb398b5484931db401487830fbe201c2048eab0f663f941ed8249058342ac37f8b5c849315644c9899122de0ecc8d4423f8812332c1ed86db25e62d42091c02922ee10243c1876d18960f6c3e3897f203a42ac054c6ff166100ae01580a9185a048c1fe8bb307fe23cc58a41d987263de2091c029189a048c66e845f03b21f5c3be8bb307260f5c16041d999ba1b843748ceb162a19d41ec8fe9278a3f42091cccd0ab229540148c4d0eda048c5f98789080a0c4c83081d9076a20243878029189a17e452a8a5916be24fc66e41d9862610141c787890eda0c8445388c712e22a72091cccd0ab200a462685f914aa29643b6812317660e4c1eb831116be509c51f82d1116e0bb417788ff113e24d4b3087af0afe288c66e4129989a3e7c66e943b08be11c47e5412390121c3c66685590f6a00a462685f909861db43be831b024607cc0c48ac916be0a540ec891912a2183466e86d708be18f4474876d063604a41c38a5714b620b427b84f30df61c0407580ad0a5e3394638883b2aaa23e465c853d0b6e566433d88fc846f0a543b683bb087e11043a082ed05de5044b3087ab261216020ecc92d11fe337422f86d703b24a4a0f9c5590bf2569c48c88ff19ba117c36b93c903b322342c1412986aa0d4c66e81270456117c36b91f72525048e14983d90252048c4bc88cf16be060c93341238052313436f83d905261ed4261876d2b3232e45af818305d24bdc21f86671196231c81d965b129a433c37d812318e104a60148c4d0dbe0c6c1c38353045604a444382b705d22d7a094c22b0eda24b49498cdc815300ac05081f303b202a4613824916f60e4c09483a107fe1dc2094cc270052301c3688c1d09861ed45518a91165e2bbc8d28303126a1bd41488f6f1c324b6c1d18c2512ae2a6a054cc1d005229c438283fd16f60e4c9fa83a102520ffc05441298dc2301c17c8c2308be3eaa054c76d07aa0e842ac8b7b07262f0c18787892b9e2bbc0148c07098607040e681d5129e2a544b685c5183616dc7928ebb1dea039c0b180a90252443a0ecc1f300560284124823703b208fc32d85f915720e841ea8fb9038207340e981d50c6908fe1ff823e83b308dc01491450736130c29983ff0726130c3db802903b20a4c36f8f7916b229dc7b7841f226e2d5a299c39b175a2c6c541841f0902152c864439b9706311c8438b30849307cc1fe802a846f1edc3b686e107fa08dc1d08ab90736156430187d50e96169c4ad860d08061cec2fc824912a238d4299473b80522e0c621942507fe2bd2301c39b0ab200a41fe823715720e841ea876d0bee07040e681d303aa0ffc31a86028d7717143b6929722de32c42db8e2e8c6b3c447938ef71d7a039c0b1942f28223de4a798b208c072ae41d087b717062f3457a83110f12101448f91a7064222dc453929f06d2344c6db815d10650e6e1fe823717ce10141ff92d6846f00a41fe879b2a86169c306839b2a862ada0f9c02b014200a43b682370e9607cc5388c1d180e308c54482498dae117c26187050dc2169c306895112364644475860321d507ce3be874b03e60922299c91908ab2fa494f8ba885f34f1423884b10e55092655c83a1014200a417c8fa313b60f641eb8b9d17062b8c124845512da2a0a0f9c0a100520be431a80a10052196c0f9853308a907ce0f981d9234a0f1a32dc0291116311a31ac5a72a8618341cd46038cce4f521cdd30b153222ec40f895085f300a46208ba119860e4c1eb845f05833e8c7e8943b08e108de01580a100521f5c3708a8b01421f5c35886e10dd208dc014823f05820be41ec87a3161d0be618984050f1215643db876d1cbe0c843a488a7118e25c489782f9234e2c3a160c029179a09245f6423f97ce2c24aef8cc6846f00a43cd87fb083e4d3c0f9c3031efe0f6457a8b0903b32b4458740a1900208b2015c0290eda45dc305802b07aa02846268ccd185a201c678855903e61f1c5f9898512fe227c48a95a712a218340ec8bb31ac20e4c18887a11f720ceca1d8a7324720e6a0ecca59065a0fe458a80bda5622d7a050c3d503b2028401491770c162ae41d08e3518421db405e8bc316f658fc61540bd87422ae401491770c163ee440587050eda02f45268bf11762312c66591730f121014af3961b0ab20c848308441114e25c488640bd8eda28cc3e340a183b20f5411b80a118564fd426340a18142180c32d40a18052182c8bb876d0f8e02f44bf90512af2171431a80a0846f076420082a907aa00a48bb876d10161c1411b8c2b0f8e26141609108846f202c38283d50052182c8bb80bd149a29445d8839316ba28fc16880ed05ce0bb45639661083e49842e29140817b1c1405e41d9847e0f5401491770eda07645e189e713d630ac795838f0f8e26144c58935119e) (q (ReplayFast.packedGroup 6 0x553c087c915030a569a04fc23f005600a4305917701920ee422c809f021e08b47fe8fb9083a56dca8190631f2610ec7a1410f805245dc22c802b0052182c8bb8acd021e3ee4adb90631e8610ec7c9959f00fe04dc0c083c4813f00a48bb860b013e3f9222cc5590eda0e3c5f886db0f86261c4c2919111fe4f445f443b9805654fc04fc09f045908fe01580290c1645dc064876d199a332c36d8b510f8626144c58935119e061c5f3838f2b3232b47ee8b09090a1b94b428cc2830f106c7c089af1f8503260648029189a00ac1fb802902462e0c1c983d5188215643b691770c16312c3e3897f030e2f341d087892b0d061e014812317060e4c1ea876d22ee312c3e38985126a566401583ab098e1c14448412387de00aa064c029189a00ac06484030246028480d412380523134064812317060e4c01583ab22ee182c62583e51fca3e7c11683a10e0a3e049b38af4824700a40158b3108162f3417f8a98819300a462085590f6a3134015876d01922e0c1c98123014254fc5988c43179a0e8431e95fd0f120c3c7c289db188e543ca9c896f187e1c141238c450d361e6493c4123970645dc3058c4b07ca3f0c8268f9e819300a4626802b019202843be93f72a7e4abc3708bc4819300ac18e8029188227cc3b691770c16312c0648af52a9e3e040c28bcd23521e241c789710f52310c9068675188a311c38486e51201032615483e724663f0c4c5841b119e425a015c02b024611640c38123005603242678b7b07260f544f589e70f061db48558993133224d446796630f5103260c383fd0191061e11f8123030e2bbc0648029183a29c401584cf0dd2301c26187830f6642ac4ca8c23055723ac8c8863d0dae57ac8f64187824600ac22c8186847f048c22c802a84332dec1c9899f165d061e0158123183a061c2678029180e1b7c26187830f661db485589952322308c31e845f0ca60aac4a64187824630740148a710056133c0148c070dbe1e0c3b690ab132a264c4cc919111d623fc4679673184503260918c1d0052301c538802b0fbe1db43058c2b0192337c36d87c3130e46440c383d508b2436c61292a30cce43ac611418798561b6c3e191c71845048e0158783081215c4091823f030e0f5410c8ba109860b7c1ff8ae285bf083c36f8237a0562c6a10cc18707fa048a0c3c02b024608fc2b884090f061db42998559098617e416f818704321f5c3be8ba90c7a1b5c58d87b3052a1bfca97932707664f3210cc6e10dd22c3c585837d2392583a0c3c02b024608643ef88090a6608fc2ac84c308121e0c3b68237030e1a8437f86f716ae2c845aa8313116a18d43ce8b4c830f17e42ac84c308121e0c014876d215646d44c9899111fe22a449a89172c5a569c0c48187076655dc31e86410c8628dc5f48905102a0e3c1b485bb288508de33f831317d21b5c59082950dfe4c9a10cc02b0fbe202416f81230a6608fc2fc84c30ae210243c18219139a27445508565215646d41dc899116d2245c77495a712a22e1c1d9860d0b3608dc5d545658dfe2c6a1dcc76d00561e0c09185330ab210242b8823f0bf2130c85589912bea0ee499382a18dae2ea210cc7df101214cc11f840904320a8437f86f7047229dc4df89c316ae2d5431a8b4d0c5608da150c5f909861e0c3b690ab236a264448b8ee92b4e25441d9860d0b3655dc31e8a39195e28d455f8c6919aa08de95187232aa9086618d87df101208fc20482370dfe086211bc6e10efa0c6c299823f0bf2156426187b90ae210243c1876d215646d44c98991133223fc48b903b2bea233cb168ee907724c9c36b8a3916aa32bc5858a35146e31a411b87a1002a1c1c1c3876506a64e9c2b2823b09a600bc15086c885bf00ac0918533047e130c2b884090f0600a414983d90dbe4f04107932720561bb416f8b590cb71b8417c87d71fa21df4301c45f17510b7e0158123047e14cc26184090dbe0f643c1820f20560b7c3018b208c6b184491046038056048c11f85330986102436f829307b24c9c3b687830ab219fc186820f205615c458d82198fbe202437b87b900521df47008a77047226fc4e18b570c8a1e7c3b28b5522fe117c30186670e4a1a1c34492ff1eee020c21e82191e51180e9518fcf0b8a5872299c57108122e843be85330fae330c37086e9198e0924584453388121e0c3ef876d101214cc5f3838f06262d4437f90ab132622a449a83670d3656641238667195a0934ae58cc48a6715c45d0877d145e28ac11f87b908121e0c3d9876d063614cc5848015198618f436b8b51052a1bfc85589951326485c335867d198a46444a6879f25261314260876512ca178618b8315101a21c411945338ae22e8418d87830dbe2d441ec82930dfe408417487e7070e220c176d64306a508fe2b8802917060ff4014857117061df4204823f0fae310c37086e9188e2bd4124c2f7274508fe0148c410fbe202411f8bcd04920ad631e8c42849300a420483130b3631142ac876d1cce22d42db879d187d08fe0148c410ab215c45c1877d0fbe202437087dd0bee27dc4f987b908121e0c3d9876d063608fc1ec8af5002a310c31e8b310dfe42ac4c9899122de245c1d98ee912d2178461a8c3f097a1c1c3d086c90eca0a8414e91de847f00a42b88b83063615643be87df10121b843ee85f7153227d44f889f713e6) (ReplayFast.packedGroup 6 0x1df419680c90ab2043c3e0878307561db490483cd051e100c1dc84c3078a18441e486130dfe42ac4ca89931322266484988ff115224d448b88cf2c5a569c22289b113662ba45838485071e2a1c34d8b0d0b720524126867307d60b94170836b117e038ca854445879a100c3c186ff2156266446789931152265484986df05d2263481591b30e8a11541c7836913f2111222ac9df17c212145f543c9879a100c56b89c30dbe2d342428b570dee46ca1e2d0b30fd10ee63c180290eda27c44fa8af516622f3437f82e9071e3c5a060c029005602841f8809f063a03243c1871909f203041e8818515320b0653b95a70dfe207c4cb90aa818300ac050809f0efa1c6418e80c9021e0b042618a77134a268437f80c1236a2ad2160c0290056028438c8a988193027c3c18b09019200ac58481f31d722f9c1c7809f081a00ac5178a2b0f061db4904828f1e5e2d420f9c0a100561c6455b410f8142027c3ef802b005217dc08783f5053e061c3a983d103e617e411fc197153108b66228667254630d20f9c02b021e0a7c05083f50bee027c3ef81870ea60f2c20183d10dd21f6c404874b28e6460400a87bf005231045188ba119860e4c22f92ff0cce19ac0cb819b033e331438186610d92114c1e484dc821f17dc050809f0f061f7c0158029021e17e457a83f7030e1df4091cb830726267c598410f8bee028404f87830fbe00ac58483f7030e1df4064cba1072608b2050c02b03e60fcc04f8783024602845898bb10726267c5ae40a1813e00a48bb860b0fbe201c09182c10142032426185590f0600ac3b686db206647d44c3897f021e08fa160c3a115723ee211fceab047e13e453b902b14dd048e09181f2847f3aac3d9841927fe3ff414787e3129907ce06480a10052182c04f87df100e45dc755878300561db47f281f3088e0a7c11f91f517620e4c7dc83a121422b1a0f9c0c9014200a4305809f0fbe201c8bb8eab0f0600ac3b681f3053e0fb4aa7823f080606148fa91a913220b020f9c02b005245dc305809f0fbe201c7f281f307722c4c7b28bf08773027c01491770142032430587df100e3f943b686db23ea0f9c8e38b0a83e70bfc2cc8ac681930284014860b013e1f7c40391770f0600ac3b68ccb23ea25fc80e80c91fca07cc5d0839307e62e84584822d933e2d420f9c3ef1fc903263c183e507ce2e8458483ed080642ac37f8b508143027c3ef88070052182c8bb802b0eda312c54c80a101920fcc7f240c987ca55445c140a198961f7c40392a11316233c84b84191ffa103c598409f8056027c1fb80c9014233342fc809f005600a4305880707de2ecc1c98fb9287a2d7c1f98b15229e0ba47c940a1813e00ac1fb809f00560fcc064809f024600a4305917707aa00ac3b680a107422ae471a8fb91c7208b438281f307720f149508b12878b156455c80290eda0ee4950956717e22d74464966c8773156455c876d130a262c49a88cf2b321a649d8954483e71db46658ba117ce47d405dd6371309028604f80c9024600a48bb802b07561db405080bb162647d4263897f0e0a2454b0494028177032404f8123014200ac01491770eda02ec0c281972b4e207c4c48137a5422b1a05dc02b07561db496192a70c1a1fcc4a893671232207c5d8893513120e4cacc871f0c5a2b1a050c02b0756332c58484c70e0a4d9a04fc0c90056027c05d80a1199a2ecc3da8559026e2fcc1d081f3162a17e426185590f6a1c74374876d19ba4c7c31e845f0dae029c7c288e709ed07ce3c48bb307261db41f195c90462337209bc0a10772027a050c0bb013e0324015876d0142406ca9f840307422ae471f8e431f4604dc2ac84c30bf207cc14f86e925aa0614ad3891b1232464447591ed08a907ce55c83a100523da45b887050dc20be47d6845f1eb904de55c83a100521c6c66196870dd2117c38282f91f5902ee015831d026e02ec201871d079902ee06481370056027c3be8ccd078a1c745f9876d03e62c5436f85f9098615643da8a5714b60c741e8828f16be0ba422c8ce5090a32e42db80bb08be3372242c79d2511116631f86fb049a25220f9c31d03e50f1604f8137077300ac38c8ac883e7553c0c281f2830f1f6488887dc826f027c3be80c900560284a9f87d925924fdc95785f7030a06ec36586e120920c0c11596870f6a130cad393c9103e2d545858cd705d20a4437a8e19105d027e064802b00521db48bb860b013e061c09b83b9078a0e8455c8e351f3e111c2a7829f0f12102c11f91f516b90f1626187b5080600a43b692c11f0256040c284472b4e46a472b891b103e25c44c492a117622d7458983930dbe56648678a00877300a48bb860b013e061c01583ab19962e841c983e51fca3e7c11683a10e0a4d9ca164187900e33c45d983e51fc904de014860b22ee00ac3b68137030e0e8455c8f9f1c6a3e9c223854f083a0a7c3c4823f23ea2b1a11fc5590f6a26144bf916f122a0c3495a95a6830f106c7c084471f8504de6658ba107ca061c1c983a11f3d027e014860b22ee0324015809f08060fb409b880719e2440c58a413780560c7420183cd030a3cfc35f83ed005245dc3b681372b4e207c4c492a116ba102c5f88ac72a7e56049d885db196d04de451802a813f00a43059177019200ac3b6823f013e201c6788fe50db60f9c3e18b1512fe))) (q (ReplayFast.packedGroup 6 0xb041818b3116b212048d28b3b0a96560a064c09d005603242c2cc2d162a16145d985ab8efa181c0c345858052313449b8cdc898f117c2378e4c819300ac01484c7019216ac5778b2f07c60ba45bd877d0c0e1f6440085848b5700ac1ec83d715ae2b8c303877d0fba2c2c370845f161e1bd48d295a2819300a426380c915de2cbc17485ab0b8a306c2db8fe11ef6200418145ab95de2cbc174879b0056187c2d38585984e1bd4278d5d11845032601580c909e2171458385b71fc2200418185ab161d13c656b879b0ac6187c2d38303161e421c8d28ae31c0613c2064c79b0192107c01485850b8a16c417481d90b720c0ca608f7a8b731c14400865a8b6317145a685b71fc220041818b590b5746947bd45858f3600ac2b1861f0b4e0c0c2c282e91c0613c40ec859b975a1bd42ccd5d1175116161818b59234a380c2788b1b07264eea278c77d277103264ad84f10191131e3cd8c0715ea2cc41ec82e90192107c54c40c992b60c0c7ba409d805609ec04e80c9098e100c2b289d7077208dc44245658eda15946158c1b0bfe16dc79545658b8a00ac3b687b7080a2a345f88be10bfe47d42ab85b70f0e2614729916f076e066478a44c78192027426385338eda2bbc6158b2f178617fc8fa838f09f743bc7ee44c784f61db422884dd0bfe1b6c8fa84c72a4e262c55c8ae316d6233cb3644dd96262fc4267c2e92779131e19682950eda17fc36d91f512fe414489396230776277457487471e751156311943288a300ac2e8876d16ba2c842ff95c723e9111601585d10eda17fc8fa95c712fe2dac574905127650fae01585d10eda17fc36d91f52b8e261c4c2897f13162ba48c888eb20a2233c92881850bea12f45f4845f056a573494943b98f324fba064c02b0192100c160810f05cb060c61642c19fbe2a52087c627021e22aa11bc705101504de442861f021f202c3829012819302743b681370f360324087841f046e17fc8fa897f20a24c2c54a423798561a04589413784f600ac58a880716be3f1405082e9084e158c31087a102a242647bf85ad2b8a5112064c31b04f600a43b6879b0192043c20f8237026e07ce60d85570b6e3d8209bca6f058200a43b6813705261edc4c3898512fe262c49a9051119e596c92883bb030a1d1c0f99599087e0ba45a641f391fe222436f802b070e0ad417287510bea2d5425e84d503e50b963b6835306aa08ac09382b70b020ba4ac742c18b8a1fdca608fe0846f1e6c08780c904f608dc5778b2f1846484436f82e9130a262c15a91b0846f00ac30f841f046e2b1a15ac38708be1db449688ff252643ac11587a506a2049c2c242378eda1b6c8fa8987130a25fc4c588ff20a2233c11b843f14de0ba453b4237a3221db411b8b0b15ae4f4414a823f8e8e0eea11bd65b23221edc01585630eda0a4c92883bb030a1d1c81f85f527a212f45aa81f3a19e31a2087c27b00563f1440587050ffe187c31385c529823f02064c27b005617fc6158b1316ba1edc14982e9243e1b7c2fb8fc51c8e450c7ba880b18de1ca425f87011f7e434c27685b08143171430d8cb8813f05bcab6409d84f600a43b68c0718962bd4919897f131641444678b31080e2bdc174967b2c4500ae3b6802b013e1e0c0f98237030a08fc04e95a71232207c49a8997014210341c7869b21564364acc86670dfe08e45ab92a3169902860cb8a8c813b08fc0f980a1013a1ba401583f5021e027c3c187b30eda2f9c206838f16a21bfc8558995132624d43d486670192330a11fc237005600a411f423783e60274050802b07ea0a7c3749473021e027c3c187df0f661efc3b692d52a9e4e3c1e883cf10120e8455c830d0eb21d8c1958403046e0ad42ac84c3078a166c30686110c260b0437f90ab132a264c15589350f5616d4172870304b631a42438cae85cb22a45f586bb06d204ec2d642c1938626f49658b56856b00ac050809d07ea0a7c1e7840307a21d640f9954f1572027c3ef92d510121e0c3b68ba117ce2d4437f90ab132622a449a91a30f52091c1268667232e331211bc02b014202741fa829f079e100c1e88759061a027c3ef92d5101207cc0148c41179a166c62282b5116907ce015809d053e02841fa809f0f0600a4191953321420f44201818515320b040f940c9ab3232b4155920d097e33149518c64813b028401583f7013a0b940648559013e1ecc015876d077208dc0c295a71232065c55c83a114de2a0c1f18e1f2a8908de1dc82e5013a032404f878300564e3c7b583c5046e18443098ae315d22c1c57c830f0b362c341e4c4870f3a1c2c12d42378056027c3c180a1021e027417283a1157203241dc84c30dbe08dc9c787df078a184430983c9061a1d642cd83eb133e11445ce8bab0e16121c12d43eb95720e843ef8b1b16420fac5ab43c98dbe2ae41d0878307a20a3c1e4899f2056273471f8d990f9a11121e4c3d1051e2c6c4df83e307921f347d142379c6a3e7c82383e3080608da1f5c3e309f50ee604e809f0052048a1b5c40f11650b9604e80a1013e00ac38c8a2c82471e0c0918af481830e4c4cf409d8192028404f87830fbe00ac014831d07e21df40c380c105ca06140dd819706aa41245468a99050a10341e295a7074e1834308809d103e05cc0c08ab5132e16ac86c848715810b96015831d01420fc4060955b013e) (q (ReplayFast.packedGroup 6 0xd6e06e82f50bc63e3a1a5c985064b48cc563422d8f36027401587bd0ac6187c11684010c0e17b435e86c107723cf43e78765064a0ddc2d685b300a212b4ab280710b9d08b6015809d07fa04dc20f8a6f00560ff409b85630f7a1e6c18d861f00521db426381a1038217b4ab09041097a1b1c360822d0eca0d2c1e3844504520d6c2d143c7949e17fc1e344c78ac61ef43cd831b07fa187c81f8315032212f436386c109b2136c2fb81d30eca0d2c1e384450452111c1ad802e888f053c09242298d8e558c114837b0b6612b48ed44458c3e158c3cd93ed0b5a01440a7837b045200ba116cc0718962cc461a8c430f6e0a4c91986dd04590f1e4f98a4f13d226fc4ff8a350dbe1ec48fa8293045b1c04064c63d21a10276015809d019208b4124427b85220ba494142498c0e09ec3a98186845b032404e81ad0055087e17b83c6835b068c30390472b6a1fdc3ec87510ea608b2064c0c9013a00ac014876d035a111c18e955b034648241e68403043e10a41248af5162626cc5748b150bfe1b6c80b8789062f183444a424987ce2fc47a28cf0843f00ac04e81ad0346111c90486c7062a0324014876d049200ac04e81ad0346111c90486c7062a171418e83cd0192556c1f38a5317e22d7465b9017071e0ba42db87f713b6087c7c743158ac6187c2fa41ad8192027401581a3035a201c18b927d062a100c2e28ef901410c5e1d08ab91f450c560d1831d2412566c36390e284932bd45898ae9160e17fc8fa838f2c0906b612485c501921db40d683a11572387c7118f9d0b6e2f8438f80bb173906b6124809d0056068c9c780c9063a556c93e9209159a43c435b86bf0d8e06b42b4856b0c0106b62e2802b0be617d42fb87f71fc253940d642e5989648cc87790968493027401581a3019200a42b187990c3e17d436386bd2412439c1d08ab9089e14147cc40c981920274191802b049209ee303822d0ea2061a116c1a30c0e0f4436385f28193027411680c9088e0f9c17f8ac6845b00a43b68af516262b5c2ff91f512fe40741168b150f060daa116c76d00522bd458985ff23ea261449a809d0056106c3cd820f2b022c1c82c860d23f1032604e802b0eda0924403822d0f0603242e28fe10b6e32dc5a6840f0dfe11a2064c0c904f6068c81f427b89f208e42348ac6845b00ac04e8249100e08b4050424983464b02116c09d0056083c40380c91591083e20d8136813b083c577809d0f0600ac3ef827b049208b45e1838f20422cba124c3e30b562dea116c20f15de00a460386df04f602743ef802b0eda08b4303818718461df45bd92db046225dc8c89292845b1e0c01580290432301c18a8647098e308a107c27b013a1f7c0158571049200ac04e87df04f615c4172820f045a171422281870efa2db45ce422d852600ac04e87df04f615c4172820f081200a43b685db05262f349f2961f0dee1bf411642e587b20922107c09d0ae209ec3ef802b041e09262d58ae2841f02742b8840904f61f7c015820f1012398417283150b8a3f842db8cb3049232ba18ac7bd0ac61e841da42e5975a09245d4420f85260274204820f0ae209ec3c187b30eda0b942e2861b0dbe18d45ce8b1b1396273c2ab85b70dfe0ba4815867f1fc242ac3f38f7b098a130418b8315132a220c47d87291026139c15c857f1fae20d4a4e4635813a09ec3ef85ab0055186e2b887df005600a42d58b8285cb09ec3b6802900561ef404e84090ae2158c3d082e50526176e36f85850fbe16ac2229041170d161637e84bf264d111613d860700550ed63be93b685cb1e0c5c1877d06361d9462186450db231149fc90d884f702743c187df005600a43b6827b100e0b946038aef18561b7c2ff91f512fe40741f58563076a2f0c795840d2382254c2da8469184a18349f586fd18190ed604e827b0fbe201c17283eb00560ed43d085630fbe100c02a819902a2426431085ad041a12b4a5443eb8b8a186c60d43b59f8a032421342e5813a09ec3ef880708123f14014876d05ca10941da8af516262ba436d9534876b1f7c40380290eda0ed436f83eb0b8a3f842db8cb72a6a2f821f5c4090ae21db401483b5088a0a4c01585630c420fac5f893e503321bf481f8c6e888b11145d844cf899e338c45e8bf0899f102486d953517d50ed66258bcd0dba54d2172c09d04f61024014876d05ca0ed457a42e5813a09ec3ef880708123f143c1802b00521db405486df084e03242e28fe10b6e32dc9798b4c8193158c3d08151213218842d69447095a173c0bf95c51fa502a662580a908d10276015809d0192161426782e50b722f0c2058b2e8b73101c2028b20899f00ac01484cf180e2bbc1f18b7b0efa181c3ec880114fd133e015802907b20f5c57186070efa1f743d186e1161d0b9601482e5180e2f0c1c78a7f100216e4a588fa285cb0b942678ad715d22c3c1c783132bed133e01482e50bb6133caef89d905ee1bd4ae88be8899f2fb42678b588bb72bd45e695df188d0b9638282e48b6344fc65942e58eda00a4172802b100216e479e832d0b8a2db4ac542e595ea2f34aef961f277a311c33382e70dc2200439640c9813a03241728403005600a43cd895b0b62176c6038c270c0e450c611892f1819176e20383d915ad16c601485b1180e2bbc61382f705820c0c240854b2b0630322d8c029080e) (ReplayFast.packedGroup 6 0x3c6a0d3c09d07de01bc1ea802b005218940d38c4b18562c4c6788c6f0dbe102417241a780561894306809d07de0f54014876d034e1e0c0f086db04721aaa0f0cc0715ea30d420486fd08d1069e04e83ef012e17141ae806f100e30b465c85b703c2060c7fc40a9958e02a4037809d07de015419680970b8a201c01580290eda0d34950898512fe23fc80e841b0f0642ac95b86ff034e13542fa85f10aaa07340ea8b4d09bb1db42db8f1b0b023d04230c4c71d8d106e0378ac8869b1714403802b005217dc2ff85f1189a30fc26a85b70c7102a6563806f0c1a02741f7805500521db405492a112fe40741a640a980521db42ff8c4d15ea1e0c054409780de02741ea802b00521db42b180970802068c191903f021e08b42ff91f50db625fc80e841b06b61b1cb2783d308062b24228c783047254a220dc60d0c42195c1a6d2b7159108b65898bb119e22d74091c3930f06267a087c1231899025e015856300de0274014876d07de025c1ad84d5045a06140cc8055021e2b1c11fc5ff043e2bd2116c09d00561e842b1809706b6136c26a83ef00de06442fb81cd021e054484c85ad041612b492e80d6821f00a43b68055158e1184116897f162a4074087422d80aa1db4919897f203a2b24087c783047242aa04bc02b013a0fbc03780290eda1834310861d00aa043c2fb8097030a08b458a821f19e108b63c1851a843f48cc2ff897f180e4144928410f813a0f54014876d047e043c10f8c4b045a30aa172c2930b09087e014876d24661b744c3897f13164644475901d119e4adc21f8c4d19ba31c422f8653097e087a11fcaf516262c5436d92a4821f00a43b6810f24664844625822d99e231bc14986df0b09043e014876d130e26144bf919111fe407482892b7185a313466e8293047e4f4204bc02b0c3a18842b187bd0f420c6c04e83ef00de201c01494cb223e113c3b2834d0582109c77d8ffd0afa3faa037c02b012e068c172809d07ee0fbc037810f0b8a2ae41d083d50eda08b42fb81cd03a6075419285570b6e1e1cacc8e331c5e3c3c7928ef51d7625c407381631066258ca08830f08a10c9638f90ef0d3108b608785c515720e8401580290eda26042f7822d083a155419285b71c6638bc92742e5812e00ac0d1809d07ee0fbc037810f00521db41728af5162641642ff921323e90b960158627012e068c04e83f707de01bc08785c515720e84014876d083617dc0e681d303aa0b942288ab50aae16dc7198e2f1e1e3c9477a8ebb114a131e073941088a31db45f88be12c0a47d220dc10f0b8a2ae41d080290eda0b9411683250aae16dc7d88e331c5e17fc4528bb0864b1e2404e83d50eda32dc38f8b9d0f6258ba116c5c517c2076447b410f813a0f5401580290eda1e6430f8191062a08dc2fb86b5097a1af4201841d1e7a202c5378ab905ca2a3419287890dbe261c4c2898b2cbe23ac44f88cf0a5e59b421f84f516360abc98b406f813a025c1f783f70056068c1ea876d0646106c3cd820f021e472c1e9806f0bee2ad454183932b3225c440d83250f8e2c4a037c1a300de406204bc09d00561db404b822d07422ae422885c5098e306c2ab85b71c6638bc77144c7812e08b4015809d0802181c22884dd09ce066426344e78b8a00ac2f787570b4e2db42d844dd8056189c54a802b0c4e131e2e28b6d1569114620086070c3e0644a6481990d7a48041dc422d812e02741fe83c7098e0d2c149832d013a0f54014876d05ca114420382e909ba4ef42ff89dd17c2155c2db96490459131e04b809d07fa0f1c01580290eda158c3cc861f06b608dc25e84d508420b940cc86df0a6606443db84510bee0ba426e93bd23ea2fa45e992b3130d0f1e04e83d500561744014876d15de2bd45898ae90bfe47d420294c6872f32dcb388be083b307645e6434b8052301c61585ff0bc907662ff8bf0822b00a43b6811503b218f422f8e670afe2fc447f898523e90c86014876d180e30ac2ff8f2a845b00a43b68fb724a22f345f8912f0bfe262c8fa421f855e13da0ecccdb2ce22fa208acc4b2ce22f3204bc09d07aa1db41168115012e2bbc5838ae30aae1e1c1888ad7080e0c844b89058812f00ac04e81150802181c11685c50f3600a41a585a703b2087c18185b71f1e1f4404b841f2251025e10f83031f1a55843de82c11f061fd404b84d50be206e4778857d1f12113423584b10a4d025e10f83031c22152c54c8f8b09da13a475b8f89012e031403d846a869700ac04e81150802181c11685c50f360d740148627058207642db834b0fee40241cb8efd0afa400c9e2847100f6020425883010e66087c7c74397838a06e40e790911e823c6c7638f6d1e110d2e4ad821f2749076660d8b4d03b22e72037c06f00e2086cb294115845a0274014876d07fa045457a8b13160e17fc8fa85570b6e261447f857f08be2c2a08ac09d07fa08b43cd8115046e107c55a85b70f3608dc20f80290eda0d2c47f8a99157e117c9268ac686b717b40e085f4846f1ff411b87fe822b0c6c04e83fd065a08b42e2879b06ba00ac3b6860d0c4e2ad42ab85b70f0e0d2c48389352572165c2ca90a52b321fdc09d804509360e1c1ca83971d423a941c1916f022a0d6c1e385eb1e36463c7a081c523ce3bf21e3c38706361e6c09d83831d460cb49dc907d069a3d4c77e935328a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc1fc80c91e7a48dc9e986b10d7e1af435c868b29920c549dc81bf036a06ec16782cd068e4af41a784710b9e086433884391e821e947a342199fc23fa43d28fa2819300ac037821f026e100c88b83f90c3e158c014879b06361db440587f50dca086411c80c9069a08b40d0819d04760a7436384d509b217a4a3982f305ca27b411442e580de1edc14a83db19b60b94637429d869a00a40158403043201bc372861f0f7a1db419289ed13d2308c90890c1130e26143649191126a0a74875920d0cce3094acb8a84864b01bc372840300561ef43db829507b6293c5298cdb21821b2414e802f05ca31bc24194fd0a4e03e4a2f42e58dae117c31e86e50eda12fc38082ab21a61abc4bb893111ce208490690eb09e6338c333852f237508b630f834d0806086420f8315207e064425e85f7158e1ec41ed91f51846303406dc9870e020aaa064c239005200ac3de806f222e087c09b84030432202c37287f5083e0fe43b6822d0bee03240c281a1033a06fc2f480db057a588c6158c2324221b6c4c389851316464449a88cf21d64a4c906843f0cce08ac61282e706e6575215ec8b9225e41448c8898b118a1f1c21f8cdb05ce1b5cb2c82c681b72cbc5ae89bf138647d486080db12fd03263b68029005601bc1fc9117043e04dc20f8403043208b42fb880b0dca1fd418a903f097a1b1c26c84db28e60bcc2da8a77152a1fc45638abf0f6e0a5438091f50db6032211cc02900561ef40379117043e04dc201821910161b943fa83f906360e1c1728439086e08e419281b50bd206ec1aa83510e9e1b2415e837b1e3e117c1cbcc2307b6336a1bdd3c508e212c43974325805601bc1fc821f026e202c37280290f36187c88b840304320b9411c81a1033a08ec1a6856306364104a649561097a1b1c192947313da0bcc114c2292ac908ee30f85630f360c6c2fb85ff20825324ab08a4f14a61b1c16f82f3045308ec114434d965e0f6c5ae4239805601bc10f83f90c3e0c5481f8191097a17dc11f8239064b00ac037821f07f21edc14a83db19b631bc31e86d70e020c92172c029005601bc88b821f026e100c10c841f07f21db411685f7047e0b940c2834d2c4608e66158c23047248421a6c76d116e44bc4c587c719b61b5c15a42e5805601bc10f81370fea202c372876d00520fe488b841f0806086411682e50bee08fc18a903f097a2a543f88ac7157e1edc14a87010db618f4192c2b510590bce30f85630f360c6c9f685ad088a01440a7965685cb0e1c1fc861f0ac61e6c18d87bd0b6a1e949f685ad00a2053c1bd955705be0c540d081b503760d541a8874f007a1b240179597057a11f483d8f2d1ef90b7e36384d909b651cc017423f8eda2d745aa91f504731b6c15a8984845b187ca648191158e113c0c285ff23ea3f2c4bf845f20a2308cb118b548433301c5988c430432312a10fc6072301086631e82950f6e0f6c8e286d5130e25fc82883bf030a0c5481f84bd2c8a30d20f0c6bd0629069e5d68531170d043e2ab85b71d42399a05dc8c30c2d02a62108884813b135408740978dc220043ea406f813a025c1fe802b07ee01bc0548199154102a6037809d012e0fdc760806f01521e0c04e809707fa00ac30383f707aa02ec10c8783005600a42b8829317061b7c16f8585097a2e1c087c6250be102f63108190817701bc04e809707fa0fdc55040a9813a025c1fe83f715de15c4571406f813a025c1fe83f700de30b453c8b14812f01bc04e83d50056201c04b80a908020e8455c81a313b638fc72180bb17e22ec46788cb7081a1e24b1b903f13263b6c63740bb80de025c05483a1100e2ae47218e3f0056027420081a313b60f54014876d01763dac192810f207e1b6c22840bb957202741ea80290eda2fcc3d380bb176502a604b806f100e027401580290eda0fbc1e380a9030a06640e081b9084a01547fe8efb1ce2076410f85730af2399c61540a9812e02741f783c700de0f543b680a9185629345288bf119e210241c7956b277a23144b782f505e63c1c22040a9812e02741f783c700de0f543b69233017a274c04e83d500de025c1f783c70eda48cc05e878312fe40744c288ff0dba02a41968807005600a4a9492b70dfa18340f080c1207e412c2e2834b0aaa08e41cb40c197a654d460640bd805617443b68c2d17e6275ca6340a9812e02741f783c700de0f54014876d00aa02a46258c2b17e233c436f8293099e1e24189961f0b0a19fc3338c6f0aae4a8c65b40a980de025c04e83ef084a201c02a8f19078e0cb401580290eda48cc4bf901d15921e0c95b860d03c23ff40e681d303aa3cc477d84c71d89025e037809d00521db404b85c501521004087822d0bfe47d44c2893520b24e2405e87830a6a2e740608b4c817b2eccb1c8cb8815301bc04e802b07de02a40c2819903822b1c02a880700521db411f84271ff902a604e83ef065a025c2e2806f100e0f5401580290152069c05e8c4b18562c4c65b8cf10dbe102414985b70b0a3c6c63784d50be207340e981d51e82118477e40bd8152069c04e83ef065a025c2e2806f100e00ac014876d017a1e0c0f092a1130a23fc11c8c1b0812248a11cc5570b6e40240e681d509b907862fb85ff0be213540f040bd813a0fbc19680970b8a01bc4038029185a2c5452c8c4d197217fc2ab85b7017a) (q (ReplayFast.packedGroup 6 0x18f436b86fd097e2c6c855829520510236050818301420454015802700de02340f083ff0ae22d7ca1388b7113e175c115802b0eda0e4ca76860720a2231416882e7062257dc675806f0dd2009c01480c9223a04a4a7b837b281a15f47de41e196362ecc14a86ff0f0642ac4c8903b1cd6061481f8b8705421612046c0a1022a009c3b681e10ae233c40468b5e83c32c6c5d882ef176504560138029189a15c45c140a18f42009c01580290c3e028426683d70b4e04545c141918052009c1cd81159636043e5d686f501b70bc42cc40a18056028420182c1022a0ee2050c02b0c3e158c2c3802700de1db405083ff06b61ad436386bd01b6043c060839303c22d74a1382d1116e0b9c44f85d704560b2c0ea81bd0321078618883930ac60d6c36386b523ea1b6c4c2898b2446227c46781850bae10fc0c8822b05ce452a087c02b0ac60d6c36386b500de0ffc01385f70bfe06445d88b5d037a0e4ca1382d1116e0b9c44f96190595036e0148890814300ac30f87a1004e01bc01480a10b4e181c1cd94c90322061473588b9116e41448c8889f118a03245d4960f175903261c985d7087e08ac173935881431db4014802b00de009c30f80a10f4208dc20f835d0ac61ef43bf80c901820e4c06d85b514e63d2c710876514ee0ddca138a3f05a23c0c15e80ed231e06fc78640db8f423b642d6844d06e2424477940c98056187c3d08237083e0862060c7b716362ec414a91f50db625fc8288e6b2cb6061418a903f097a49ec5c340a19706312c598839312ea0b4445b912f05ce227c4c585d70f8e08ac2fb93592991009e0158027043e01ba013c06f005649fc0134055aab201b402680690685009e013876d00aa496c0508807018217141a583db021e32da060c0a1004e015492d8789005208e43b680c9185630b42ff91f50db610344c2897f21ba24d480e8c250d3642ac33386fd25460302064c0a1004e015492d8789005208e403783f900561edc1ed840519e2032406d8199207e42fc63786b5097a1bf485583970556265206dc05507b62b1a064c0a100aa0f6c678802724b60c4c20287b70f1200ac3b685f7208231bc37e90ab132624d4543856f22de18f41cb40a1804e0154050834b07b632dc2ab85b707b6009c92d876d248902860148055047201bc1fc802700561db43cc861f014208dc054880b01921b94615842123ea06644c38315232223ac25e86c723da308a064c0550056187c3cc8237080601bc01380290472028492d838f07f2202c1a68421033240fc1724055804e0154403806f07f2036c5e18c2d081a032206dc055004e036c0ecc40913ad036e013806f07f2015440380c988463f1205ec1990179015601380db0696171403783f9005617443b680550aca07640648fe10b6e32dc12e8be08193009c03783f901b60d2c02a81d90aca171401580291016032411f845f03c2066431381f31f9216dc65b953b17c107ce227917f0be9078603786e50e0a00ac3de8029084239247de822d089a113c1bd862329c214b20ecc5c500521db40ec85ff196e155c2db8e531ccd01560148bcd080a015206dc0270056036c054c0a91e7a04560cc81e081b700ac03780270f32187c11b840300aa02843ef83f90052202c372842103320c5481f84bd09b211bc08a8c2b18462cbc9088c0d0f62036a08ac02b207e100c2b185870ba2032422f8fcd1e261864493892510c2219c0f981150ab60634044808b1d7e546476f41f38b6a16ec2d681eb04023ca476f80e10429032601585d10eda336c12e8be881431e6430f82370bee58cc0c8405580561744014876d179a312c18c8c06804f01bc015821f00de00ac93f80c9100e01bc014876d014208e401385c5072e07cc22f8c2b196e33c420485b72a9a400c67493c50dca0be480687031fd9009e01480a104720324403802b0ac61e841cb845f004e054484c8621089a16b4a2384ad1f5a52a421c8f36804f00a4050823900561e842b1839708be161c03783f90192201c02a940d1fd6113423793c508e23fbc0138449200201ec24984b30962012433e866b01a616a47fc8ff508f63b9430e85bb01ca237428a89fd103108662ff8ac6814301bc1fc80c9100e00a43b682190b8a02841f58fe1081216dc65b8c3f0bfe248c3e3421980de0fe4064831b0056158c3d082190332054484c8621217e16b4a2384ad0d6a1b1c26d8383131e3304a398259088e565a10cc76d005208a43d0802b0ac6201c02a8fc5157e117c7e8844d278a11c425985af06e20862114cc4d1886312c60386d508124bcc59840c980de00ac10f80c9005601bc3cd83f9222e08ec45582b5005656142e2876d1cbe398c7f0829d07d616dc11f8295196e318c2ff91f50db608a215acac703e700a411c876d07b617fc0f9423b90161c1411d88ad053a2b1c38288ad00de0fe4064876d0bfe47d436d8985157e24d415a9599156908fe3b68b4d16ba17fc8fa823f2c090a760148a98847700ac03783f910161b9488b80c900521db430686230c4e1fdc160822d069a08e411d8c2b184630343d885ff23ea12fc06d423b81921e6c3db829507b6336c6378cb70c7a1b5c25f87010aae1e1c95c882c8473301c1ed8c4a845b17143b68e471c963f042db8cb7187e306c5a68c630bfe47d436d8295045312fc38090d0819300ac30f85630052) (ReplayFast.packedGroup 6 0x1f6c3ee874b0d36199c3ef8809232e009c1c78c93241a3252150c37707b60a821cad577084638921bdc4130f120c4c3b783d7150e162433f4377804e326a1b9d5b720c50db63838528869b0584485434b806a57bc8c64347808e01141b643438db6592a19ec63d0dae0cbe3db86ff052a2532195c77d0fb10c9631593ea86431edc14986d3129908a620983130f6e0f0c4be8229116e1a844b24319926a197218bc2c10c26115a186c6e907f50bce1c7836885bf0b7c01383d50f120c4c0d68b4905431e241504131a4be04c2150c76905410b7e16f876f07aa0c4c3c481ad004e0bca17ccb9b2b962e92179c3fd16310bbe076811e85bf0b7c1fe82e5804e2e4a16fc3d50f12104c189867f0cba24d4454889f004e0e2ca7d833b0f560da408584a70b1215b2168c4870b650b0637e86130fd90af62f785f10ea247ea15ac6fd0c2a1fb2150c31308261a5a14ec0b909a2142212ec62309aa56bcac242498dce490211fc63d24ea490a114c413062617b42f9860d030a08a43f4423b849a22dc4548366828f051ca534239852a0522116c4bf067908a681e83c2843317dc05e420f8c4e50120d5c1510f421d443a981aa83e71e0c88041e18c8a1a2c75941d9900225ea0d6c4150dfe0a5499141ab819242a20d3c3fd26a906863038627225106463be83fd0fad052638084bf21a504de2649644825718149fd4115862219fa087d01d20a24f7a06dc1a109b617d206ac611156903262d694470b6502363c385b70aae241c49a8595245a4292037c6052abd01563cd823680571b344a6402584fa0092014c0f501a9009e046806f0056015401383f50491009e02a808d004e01bc40380c907422ae44ed83f300523e8c09583e5196d00a601380c91572015440383a1011a01bc01580290eda068c1f980c1207e3e8c2a7878901b6152c7d7810f07ca312c637853119d1043e0d38b8281b70a7c1e784030dca51cc06d83e514a6432c310842881b727445c18bb11766432c36d85ff062d0326037808d00560c8c060c1a324150156037808d005601541fa81ac80ab009c02a80c107422ae4064880b1242276c65940c980de1b94382808d053e00ac3b681a307e64e3c9059473061a1d8419590ed20f2136426d82df2ab2294c4ef89c3144a28ec50187b10f12155c12686fb14f50306037963501190156046806f0056083c0d180550d6a0c5202ac7990c3e0a7c0d183f3271e0c54905903f035651cc26c832b00aa432a046c027011a030460d8787019230b496d896f203a0dac59740c9818200a4603808d004e4b6c4bb91910192309cb078c2281930304064810f1855032601480c1180e0234013876d0142484c96d40c18182023406485710d8a32e2064c06f022a1edc01382a90eda272c4e78bb3173a1e0c204855716360a5437f90ab132a264c8c889352b320e545d4863d0dae4afc8b7894d098a13042f040c18f6e02342e2806f0eda030406480db07ae0c440878137169a155c2db87872b3225bc44c83ff1ca504dea139087116e409c659410f80de00ac303951e81b7009c037802b00522e0c58d86072a3e043a064c02700de00ac014839317062c6c06484370c0e547c2cd40c9804e2e742db85c500de03241ff8fe0819320040138bad16361bd401480db1705030604680270eda1334060812b062204dc0a49427169a03245ae41498eda22dc8978935131656640508cb6826f00a43b68c3f1662155c3c39599080e3b0a095c02700521db45c18bb1173a0326b0280a08183009c04680290eda0e4c5c18bb1173a17fc0508557130e26148c888ff27a22ea2046c08d01822f0c3c4802707422dec1c9802b0eda032461687b3081a04ac59784230dfe38948558993126a54c4543856f0c0e3e9a095c08d019230b43d9802716f603045e1830f0f120e841c98029180e1db4615880707ca028471f928a819302340608029180e00ac3cc861f0192169c53f40c98056187c3cc8027011a2dec0608bc3061e1e241c98029180e158c3b68c2b046e0f940508403064226142da93be8183009c0468b7b072600a4603806f00561db459780c1185a1ecc3c1840f0dfe42ac4ca89931322464449a881b0f56028461586e901920f5430390411846303431e92bf097e0cbc155856f12c503263b68c2d165e103c3c186ff2156009c5bd8393132624d43d587a91332233c4f589e702910306015861f011a2cbc3d08029180e03042d38c270dea0bc427840c18056023409b841f152902862ff91f4811b009c0468ab907421edc01580a103b204542118fa91c4a201c0608f9707ae2ecc58d86070f060a5437f904121562ea45c389950dae592a060c02715720e847d4880707fe01ba050c08d004e00ac014876d0f32187c05085a7073603041eb8b6b175a2c6caee86d11c190306050808d0b72009c55c83a100de03041ff802b0f32187c2d3802715720644064806f0dd21f7c1d085870ba23e8430c8929108606640f040c188420ffc7cb40a1805602342dc80270ba21db426680a1018204ac2ff91f50db6549ca638b2082572fc40958b5c83c30b9c18a903f1e1a1b1c9ac82cd23d654647ad8ed70253038ca7c40c9804e2ae4b0d82d1164103062668bb10bfe0302050c02700522f345c1812b166102363db802b004e028408a808d099a0f5c5d986070f0610248208ba9170e))) (q (ReplayFast.packedGroup 6 0x76c3a881490346304460f84c7152d068e0ed874b0346319c9f88abc8347068c3a5812b0e0a14143a8834709aa2a921a3c5f50c462a920a4c1db04b6161436a87b10c7a1d9c3a98347199230a42b88c490bfe12fc0a485690f96261c0608b11219e2d6a2b4c3d5245505263d8828f053e2d6c588814907ce25fc3e5434783b604ac382874b191e305c2828ab283b732645ad8569068e13242c2856302561c1412d86d50f6218f43b3874b1496291c614856b20460d8c48d83d507ce4644475813716220a3c37281db23da31222b5c60d21ce2b122b4c3470b0a158c12d86d50f6218f43b383db0f96261c5ad855b852a04da1a3cac518da161412d874b068e15a45a343478b0a158c12d874b18da490c4c289871ff6100c240862f02561c143b387510ab215ac1a381470ab62d3c82b8b26868f424c36a87b10c7a160414a953b17fa1bec4a684bd098615bc5e88327068d16065b18b268adf0a54a9d8bd117fa47341de86fb018e030c4c68aea8ad71d2c63693f11851158e2fd8c9886c7470c2fd9202864b01ec03f821a847f156422f85f90b0506ae3d9831320a64272095cc99047e332409581ab0c1a1d4463684d50bea095e0cc8ac4825706ac2c2860d19ce1d4412d8257025631220d5c77d19da0c9412d87510356028492191c5189217dc82281a307b630a20d5c56319ce1bc44bf901d0fd61f943c681ab081e2d3a0d5c56319ce1bc44bf901d0fca1e3c3f583250806158c3a983630c42401c0d58409178d0d8e2b1840f14f90c9611f8cc884af1b342ff845f0ad6028211fcce70ac6161412d86d50f661d9c3a9875104ae18343098611158a31b464c8cb50ab217ec0a3924319c2261c3c590dd128608fc20190c3048e0d8c8708bee84af32642b1858504b61b543b387510e9616042b7923d0f1e1e2c6368cb517de338495184870e164b4412b84bb064a2b122c2c77d19d916063c6859c8ae718f41f08321130e47122b1c563158915c63a892548adf15642fd93f285c70a541ed82f1238a4394171456ba176537a2b1c56316ca158c67d877d19fa096c5338a650a2215ac619451185e21bd43d886cd0c7a0f6c2038295238a261c4bf898b212625144a69051119e429c9728f9b1486588c21f844304da0394288867725ea05a4939456b8ac61df467e88050ea615bc20c8cfb05e211442b5456f8ac633ec178877d19fa20141f6856b962e0c0c1f383ef1efd15a624093f117ba54ec60b456384b61df4405856319ce1d2c2b2825b0efa1d9c3668c9919da2d6c63685590bf61bd417893f3216e1834334923719c1159631790d48ac7202c6768a4b148e33245ad820f115630a42add53b17dd096e12d8cd889f713ec919454fa6be189cac6454187b6588c895935684b7009c64942578cca198412d82570d29051e9518325028e08a229ac4370e2914ce17390a68a371d4c3a883ef03460f4436385f48a0b189c87344f9ab8a44ca27ac7670e96241c49a859714821eaa278c0f501a5139e3c1930703e513766508cab0cd6329a26dc83919451366256848c89a3135431185ec899f0e4c3b787a8899b1b4452144c78332412a02ac41f00a9131639787330dc2201a260c26722ad120e42b887f26e911f610a916914d111c6259803f009603dc8a44463a41a19ac917413182ce043409844618996150428140578932015a19ec33d0c0e53aa22bc81510ca062a228c6eb2555113e2a08707220911362ae860f228d1126ab4918b2485111e8c19470888b042c4154441804e327220dc3db083510a6261894c884f1da45438971083740ec40d91270d3e1f12107c41d041d0ed63dc83b487f70ffc3f743eb8eee4a4a1e7c4a108c50f1e207956e856b1e3415a43918f320e42050c77301410ef6371928e87731ddc875439b9002551a19ec60707ee068c1e88753067a260a1cbc04727210e561c3937e86f7058c415423b862608ec8de4369896e15321b3c6e91f690d1e2a08526867b1ad43ee42df82164b32168c29507750a8636890fa822f009c08b42298f3a0b4208bc33d0452104c3c4811721561bb486c913506260e3c64a8c870c2231fc3ce84872546324c33286670ed6091c34d951306cd08a6013833d09aa0a8430382a1022e44d430684130f1242ac35282df0fbe061c3b38228867b045c209878921561bf462e42f98c0e02f2114d60b04510bbe2c4834c822f009c4c8903b234e2c0c15086e9022e087ca7382ef0e721db44ca8c871872079c5a284c3065d0bbe0138789132624d408b82a10dd206443ef8809043e22a420983130f6e0e3c34d83670cce091c6438c930c7a48348b78c950aba572c63f4117822e1db43b78b92822f0d741d0899108261f7c3c4831307560bbc1c78395132624d434d88a908260c4c3c4838f06ce09b41b48a8702c2129c17785d105420d1c4cc88cf132240ec44f899505f2182408b8b952a562dfc19e8b18822f0f5c1de843f088219fc19d811701da20aa17cc9931152104c1898789071e0d9c12382a10dd224d416f839685df264c49a88a908261e24189838f0d360d9c333824707360bbc2b895991746433490682f9174d0bbe4c989350d3622a420983130f120e3c1b3826d06d22a1c0b084a7068e26644678b9114120f5c1bd843f05de11021cdc9931152104c1898789071e0d9c123893505421ba416f8607072f) (q (ReplayFast.packedGroup 6 0x4ae38586450f3a4a8c0a3848724761d74332852d09720a041e480f9044a4e14a778694811b13d404640db808e1302046c2c10f62113c095825b0c7a1d9c60a83db238a26144bf88a9126a41440468bd70f120c4c20284270d360bcc937916f0cf6044c177408d8582096c2278c1507b647144c3808d1556036c36a87b10c7a120462e855b168906761ed842681b7036c6438c5d168a113c60a825b058204ac3a88701052a1b543d8863d07b615048e28185130e0d0c9258c3881b70b9c046877d0e96036c2738c8c81b70b04175825b011a036c5a1953b17aa120455440db82560b0412d86d5011a1d443a584550c46135420185f5030a114406d854115a9036e3a884d5011a188c2fa84d1033a036c160825b0bee490c4bf9051030a1d2c22a84c708061c343a786e51e720a3c1a842eb889e1d4460984c715250b9e160812b04b61b543d8844f0c7a1df43b384530a0a321c60a8c5d168a0a5437a82e722ee30e492184c321a10b9e33a86d5099614442fb82e712b2255c496881b275a471422d83e12aba2c0a173c6f50e2a1c4c17382eb0a5e4e1c58145118dea19d49ae45058de619d436a87b10c7a321c60a8b450992146c2ad82950ae60e8c4168c39130e2c0c4ab892d2486030c38993ad0bee5622229c2c10256096c33a86d508a6144437985330a0a261c4a287150e262d14175852f24b22c0a282c2c10a0a096a299c25b02560b0422985111872146e36a82391689144662e870f011a1df43a584e790165612229c44f182911461f089672256471211cc63d04722554060444f811a0f1e5668aaa81831bcc06042398f6e08e21dfc50303aa141a171c6f50a22010c171408d811a13d464e437781ee178a1a8c3db077d02865e7845f0142489c9264307848e14ca0f9c6f10f06261c4c2897f128a24d480e87150f5210c41be408d89ea02320cfc99121bd045e60a811717ad030633a9600811b04ac3c1877d011a326c5a281e70ece1d4c37f840f2a5211a41ed8b0301823052046c77d1936067c12d808d2389067e095878312fe40740cdc36b168902361f383db0efa1f7c403812b011a1e0c12d819f078e0dac64b8995132626448c889351036490c2fb9177182a066c183861318b9067e5958ad52a9e065c53a408d82560ddc12d819f0dfa1b5435584f5011a0f6c60a408d82560ddc12d8783033e1bf43f289911036490c2fb86d50d560f5404683510fbe1df43a98751089e0f9c9cc949303e5113e0d4904483e711449cc419f82560ddc12d86d50f061d9c0cf84530256067c3c181f312fe407420687e883e704ac0cf811706ba13d41bb83510fbe17dc3be87670ea61d4462e8c15271a11449199398833f04ac1bb825b0daa1d9c0cf81f30de219d44ca86ab09ce0d1e4a28534833f13d41bb825b033e47149218c5d06ee17dc27a808d06a21df43a8938d068e305417f8bd6868f17dc1f09399147a325a0cfc12b0f060ddc4bf901d0fca1bfc27a835104b6067c59582ff16390cbe1ed8c0a85831df464d408d865e023416083510efa13d417f8bde865f04ac0138347025602343c1825b0c7a1df461e8c1919221b5c26184090fd20cbc4ca4347868e04ac3c184090fd22654046835104b618f43be8751098e13d461e8c610dae12fc197c32f16910d1e046877d18550236160812b04b60d1c0cf808d004e3052046c12b06a21e0c3a987510e9606a4825844f130a25fc80e91230fca1fa41b586ed0dfa100c59f8b35200e023459b444f8352553c095825b0ece471491983d5004e1724573434782560b043c18347089e146c5e490af06d62c7228dc51b05fe0d42227c3470a360b041a882ff17a90d1e28d812b05820d443c1923d068e0bfc5e5434782561e0c91e876704b6113c36a85ff014222544c3898512fe100c2079191203a0ee43f286670dfa2c7c1a38b5316964a8c59c451b84b604ac0cf86d50f061d9c28d923d180a17fc44a840f1659146e609851b1805067e3c1819e8a371e0c2fe90af112a0dac2048b2a85830b04095837704b61b543c1877d0ece10348bb8894858304ac1bb825b09ea045c1a88767182a06a4160954f135a26ec1c784fa85830d740d4851b12fe4074160451ba38a490c1ea85f72ab6444a1bbc12b0efa0dda27ac0270255114e2068894889f1b543c1866b224626544c98991232224d440d864f24850d1e1a3812a86a304ac0138aaa868f16dc2ab84f4833f0f6c8e2897f203a0d1a0cdc3ef02561e0c3ef825b0ece1d4c6468b012a9e0a7c372819b033e114422787a92ad20e1c11595c106a1113e3728a0d141604ac12d874f0e96199c3358c8b0e06465c83c866104b2114c0174307889e4b3c8d68a3d01fa0c1a282c3db23890d1e20487e8858310344a941478c56051a155c1bf0a05068e5ad90df17dd052626186fd1dd20aac48d412b84b616140d1812b1322206c2b19242825705240958c2883b708a424381da825704ac56241dba4764b440a784d2825704ac0ed90df05fe2fba0edc1db05fe2c9a0edc1a302561d443c7840d12a60b0486c860d0c2231b467081471969068e66481491852161409581a319320284ac8851b12fe100c3068b5b203a4a620d1c571189104ae0958cee829304ac12d85850daa1d9c1ed8cef03064bcc5ad412b8b0a096c0a4812b03b63324562870526be2fbca9d8b5a8293) (ReplayFast.packedGroup 6 0x207c22685f706cd0ae60c38c29041e2c441948ced061a2ebc18883e30f6e47a465a855d05462b14240862f0aca2fbc91b878107123384ad68b5a841f061c61483e306421a7435186a70986132463682b923d2326465a85592c4a083a15ccc6d0546061c614832919da2924522880119ce083c17b83d90526469c1d288b920a222244a288c527b20ae48628717087e039c13984a50a6e0e348a94321830e30a41ec83e3065233b4221842710020c8467388b9234e2fbc260825b2cb513063cd82f70da6061c61482930f6e1abcab9882119b2199c3348ce10e12198c5ad8247080e0b82213cac5030e30a414982a90f6e109c67386d305ee11544a688b9234e2fbc20f8b5b0606101c7c3442788aa109a190c18718522004673832108ab18f466c4427865233b44008187084e30a2221c6a107c60ca4676818718520ee46738801158a109e4b69543196a2fbc2ae962487c732641e6c77719b10ee637a8b5a8653158c19443b38172142a1d6c7b70f8a261c4bf965d0ab50d8e31e86d521a24712194cac505da061c61483db0f82113c3e3832912fe32d4828862d06c50ca62ae832886c71e6411b8b5b083e46f45f743298292207c0c38c29089a31b4151848125f22fba0d6c3d703590c7e2fc8c9885df191434842e788be336210cc2190c42292c52389090332312464c90bf0db61dcc36087cb12fe41441778baf011a0c7c173879905d90bbe0c38c2904b64a6c5ad42ed85da1b5466c42ed830e30a41ed8cef030e30a42048cef06c633bc0c38c2905de064684a81910e7a4c820c8d0ab0e6e42520a4c149079a33b20a4c329032220241948cef05da06446738939030e30a43db83ad051e1aa4356829316220c3437483ff06ce2ebc3eb8c99237217dc303877b0ea2312466c8cc92b5205241dc8559129631b4334878d19c22b140a38cb4875b0ca467782ed1176061c614840907760f5c1ec8baf061a2c42194c8bb030e30a41948baf284e2d6a194c19119ce257c449818718520ca45f7840516b60a5437a82f105c2091c1268ce12c0e1e5c38486631892199c26643298322339c4af960718922b142408c6d05420bc45ad42ed8322339c45d818718521cf41888baf05da0eb41d9832919da4944588821f2c0e32646648c492bda2d6a194c18718520f6c176c1871852096c0c88ce706520bb43668cd885db064467381871852257c4668893149229145ad82eb86260c4437a82f114863e6c221843f25ca0b84252826d01ca05a48474191879a33b41768c990dca265c49c818718520bac1eb8baf0322087cb038801199231246778409056e4364308861319c232d463692a30cce0ee466c42eb879a33b417686e5132e22ec0c38c2916b6509c20382d1175e1d040c8836b05d50f360c38c2907b626248e28cd88653061c61482ef852a2d6a176cb1105da2c4445d818718520f644c48b5b284e101c1688baf0e7a48cc67686e103210bb65ad818718520f644cb88bb1312101c168873d0e8248cc1b58ced05d7200467742b7830e30a420483f28547061c6148405041f2fbc2408ac483b310448de824d23420b820d1c2870481067e19482a307a5061e5628b5b07c6061c0d181d908322fbc67786ff033e2c44174901f08a907660c381d907ee33b20eccb5b034633bc37f87b3030e067c5888291158a0bac1778a4b148e1f0436e88071e3239c41f78427175e183481c9405130e33242ec894c83472b145668a4b158a291c1078cc90f6a10745ad83e3033e2c44174829105de2ebc0d18387074250f4240914f18da381421f88cb026e1b743698ced03b2339a0d1cac5083a2d6c0cf8b1105d20a4417781a317de0c8c240879b18da0dfc380824705c2223c40d90390e3233b20d1cac5083a067c5888b5b05d20bbc1ae83891ece0c0c0d1879719c2417c8df41a38712256c676877509f5061e5ad83e3033e2c441748ac505d60bbc2e48bef030e10741e68f75063a571488c953d175d061e56282eb0b922fbc1f1819f16220ba467786ff030e407c5d7418799de1bfc56282eb0b922fbc3c783e3033e2c44174829105de023418e818719da1b748559021132a0e1c44482ec830f0bac18e83cd011a33bc56285c917de1e3c1f1819f16220ba41488187034640844ca838711120d4c11582b70dbe182462443e3833e2c441748291158a0bac1778a4b148e0f541f183e70b922ebc6768bef011a2b34112833d2c0e061c67786c71992334c62485f70f1e1bfc36f84c3205e11648da860d0c26338465a812b18d911561f78bae88a7581c5d7445184fe4bba227c7731931109e0cf8b1119da1b7417783d507de2ebc3ba922907e71fac1b1c6ff16b50bbe1778b5a86a31be485142ef833e2c441778baf07c6292c5628a47081e33bc1078cc908162fbc2408c6d06a20fcc67686dd0eea0d8c64c43f3958a102c38c8bee86a30bbc5d7840f19de102c5f7879b0806067c588860d046e225c2d38ce119ce4f8466c42ef8806599c562419f99b20fcc0cf41a38832068a0cfcac506a20bbc5d7829f21422fbc1d08389084e067c5ad442799da201c1f28fa2833f0d44677829f21422fbc3c782ef175e0c3c3bc863d1496291c19e8c99199255dc0cf435195762b121a1c095005d0bbeaa782eb832e2b12173c7bd2c210b06201948d16b610445f7425b880e2d6a112c1972411)))) (q (q (ReplayFast.packedGroup 6 0x39dc2758d1c863f356c2bd8e0885f31acc3a781c903961f72176d4391d5101d603a806d0eaa1d7c3b0875b0e9e071c0da91e285d7072c28142e79bce386c1578d2885c307ac10d42c19bce390419a8d7083cb1d543af87610eb61d3c0f581e523c50afe2d1911e857b19a4ad042b9977e36ec6dc84371b690ade32482bf056b0a0c12041219b9604846da42a59cc20a8e72084391b990a866f0864b1cf90a4e36086b30c8e12c4148c50908dd09766df8d1b1b42039c0b1844684b7047450f42578e16121ca8b423f888200aa0cfc4b905dd01c6038819e847704048a7422d896e4532110c0270055087e36e93568413009c508407180e2475c20c90f904fe0bfc1d4419fa3ae106487c827f0f420c8c8e5815105fe065ca1d943d07a6067ca9182a501ae082210cc341073d07ce3b486cf0de21e0c0f98219085610b49ee421983e61da436786f10f060df4aa48347132907ce367876903e64d5a0cfc1510c5610649ff819f054a56548ef822883b30a4436e840f0dfe1ecc2fe84c30f92261c4bf894d203a1cfc45941ad852226320d5c78f081a468a0c8c1192509061e02894b482931bfc0c841478dee0a4c36f91b2822b1ba41fa829f25a61f7205ec3e90e6902a6255848c813b1e441a8402b80562b12037c1c706b100b63de90c70be900ae0168ced005633240c38c2900de32d41ed821880df00b46768c990ee6155c054802d19da0bb40158cc9030e30a440590570e0a4d7c5f7402d805633240c38c290f6e181c0168baf043e581c0d38b1118921ad4370829319b2339c562863d03320be404e85f1196a31b431386f3045a33bc4ca90bc805b045405e8c49030e30a4188832d00563324303814703562c4492983ff00de496406187510ece410c66c845b09620614236802d263a0a3c1e188b9225e46444cc8653029208ac67782c72a3e13449b041ab828e02f462480a9030e30a49d983dd117244bc4448999029233bc4008ce72a6e33620a4c02b199205241f94147817a31240158cc90152061c614814716224ecc369912f19ce26644008cef056e052630689091589051e05e8c49005633241ff8257208502f608a82a3017904560c3825b185102f60c38c290622045458883d7005633243038cd91932117c92987670ea20ffc26f80a9029231b405e8cef2a3e339c2a585311f7e3f1c3fb956108dd02f60158cc9030e30a40a38cb5017a2b120a4c02b1992061c614904109a232d467781478aae1e3433f4115830e30a49d988b9232233641188114815302a4562411587d63262054c0a9022a113c676411581521d9c0158cc90332061c614860724a61f548f98147013a1f6458886cb0dc231243138c6d07aa0a4c67384bf278233ba054c02b199204545d780a919da181c1fe832a828f181c15e40a985da00ac6648199030e30a431388ab04ba48dc5f78c6d16b6338418987010f2609340a380a91969051e0c38c290f6e11d4a418557193104560158cc9030e30a41eb811519de189c45582c1246e2fbc5ad8ce1071204ae3c9823a822b00ac6648199030e30a43ef840905da33b430382f906ce027465a8b1118da4ecc81e82b4805732640158cef0292061c6148409065233b42ac82a1022a0f541fe81d8822b0524150802b19de184c6368ac50c1a045465a832919da1ee40c38c291496291c11f8bef062606ac670879d0256121c38581470d6a1b1c33287510ec6159c965822108a20d4c5ad81ad175d06ae5ad802b19de1bdc31f8187185205243068ac50c2631b4150823f17de0c4c2ac84090f6e0a5412683cd12c656b40d5888f086e0b8211fc559022a32d41948ced030e30a43db8a4b148e1e840a88b5b047e338431f82b90b6616b423f85cf1d920ed45d783110ef6414ca1342b9805633bc1948ced0ea2092462484c318921bfc0c38c29052a10248d982a38dae3362150c02b19de184c6368ac50c1a045465a8a4b148e1e2c3c78ce117de08fe24392d10e16051c8ef820f89ae034429641498292207c64c8951189200ac677832919da581c5d7820f030e30a420482b7132240ec4ba8b5a83b32ebc188877b0cfd04560158cef065233b40a4881f030e30a42ae878d0c220764588840907fe32644a88c49041e581c1248baf0ece04520ecc187185200ac67784090c221e341948ced056e264481d93b3175e581c64c83c5189100ae5ad832919da07644008ce7047e31b437984c9030e30a43db829505e200ac62486d10542255c22a83a280570ca467681d9030e30a420382951002339c11f8c6d0de613243db8a49148a083c66c863d0d9a00ac1d188b91196223c4ab82eb05a100ae31e802a847f2b145ad8187185212045f78313065233b40ec880119ce0ee415c82a30e1a0f8c3db8149120623b45248a45052a0bc41908c490da20c7c22c8ce10f2e57ec64c8cd90ab20b9cad0863d0cf219dc11f894b09ee15fc279879501d65792190c32919da07644008ce7030e30a42408bef06260a8c10795f70712114a15cc32919da0764151870d1002339c0c38c290d5a1a7425e86a3098631245ad82f1041e2b14240862f17de46f445c9093128a535485c8716841f061c61483d708a507661078b11065233b41868baf057231b41908cb5158a061c614839112da18b45ad841f19ce48dc1eb82950e020bc45f781d919c10c861948ced0292) (q (ReplayFast.packedGroup 6 0x191c12d8da10762309432a8e770a4a169424840d9a72e094c69f8655040603642928e76803b0d1c1b88e6502e601341ae804710fa0a341cc8dd9043a4e5c1278d3f05aa080c0698e090032024c00e8d1b0926054c4124399851a192401e8083033e124c73c882501d603c41afcd1b25ba38221a8c26904da38242198e80868f05cc026864500f60d1c133826904da37647048e810786483a1a3c0dd00f6011c322882505eb17bc1a48e8083230d7442a8190848f161c32286470b1a164c73d84d91ced07de1ba835d032329a46c04171808e09b441240cf808e01146f783751b010186080806106c20d7c6c083eb1cc901860808061070e091c36086b30e9e033c2198e810f4a39ec0bf85c922660bd40b88d81210a358c0e281c3035e071c3ee850b0a6505c60f581e91cca098c69f40cf83223a040fb8247019e05c4080838705eb1d543b0834683ef19145fe84fb17f105c66ec83870ec21d3c0bb81711ac60d5c994833516e50646080828b1d061c9418440cf84d6011c324828325ba51b468d832d073222c40678e8282a703ac06f8e791a7e012c82d40cf8062040418487250e5239e44ea80eb221501862ab806102b205a40af8dbf1b02013408c85ff06a1018617a80cf00c209ac023864902a60ad496e82a91a3600c4412881922ca21ec127800f0159054e0238dd928ce087490340cf80c2155c01d826b008e1b04361864906ba0d841af8d811cca013408c81912182054c10081f7014a36fc69f8da125ba05a43008f3528ce49ca030c26b0c8a124c74185f51b020d842f185f51b02018402e84931d02275424d81050e5239dc2a8850f0a3e34fc06784831081180607080e71a7e346c100809301ba034a2abc3870bca155c6b18dd9066a1d843a78357071e2eba2fac645092617bc2f18e808bdf124c2ac849b0bd30ee473b45e58ec21d3c15b835528d9155e6b1816528ae09ac12380471bb2087419a824f10fa21ec43988af0aae0e6417a8433103219ec74045c9865a51b46ec83350bd110ce32291871d050ece24984bf13a90cc632a8e8085eb09ac2f78dd9043a17d4704843305ea36fc43d85c9049e36041af81710766399217ac87105ea22bc2f78dd9086636fc2f28d3f01be039468d8e790c020cc42f8415386ba0d841af8d811cca05c40f58152866310cc6df85ef1bb2016406e826b066210ac1cc8e831cca0d843948d810d1a0b82300c2a905864b841988e4c8bcb10cc6df88710bde376410e85e505524b849ca85e98662358c0e28e4c8bcb10cc6df887105ea22bc2f78dd900b209ac2f28e6506be10ac1cc8e4d066a07146b145e583de13e2219c43901de039c7268e831cf2346c39482c306050bd62f78dd901ba091c1c9838f0aae17949708d8105ea38242f48dbf086603840738e651a7e346c10094748bd303741c387550ec205c43008d3f01ca39e42f482e106fd18060b885ff83d244ca2f7c5ef1c1217d607680e9086e36fc68d85f1839239322f7c3870ec219243a782b725ba51b47268d1b06aa10e421580df1b7e399469f81770bd707bc89945e5870e091c09d9329071e0e4c1358dd90aae0874970824f05520bd44408e0910b617946df85e91cf203ac68d82eb01ca34fa175c6c10d660bac98745e98c8a5444740866b0cea3a0c3948bfa8bcb10e40738e4d14d2346c0e78d628bc70a2c392868e8bc3058c09645db856a0aa405645d98a82167471485d7887a38222e4c26b06c2093a2ddc1952181098e322864905ba098a065c6450c92032c131c2631bdd16e607080ed1a6d109e36186b3084d16de5998cf31c410d4601d83508b6b0a040cf45b19af604646ad45ab86ca35f22d0cd5d087a356a2cec6450c9209f412f45838b0636e22cdc03b0c92191c04d811b005d166610081248b2f1914324828104bd16560e891dc8b0b35e46c686551b05160e7738db28b0333446b7406f8ec21acc3a783fd00de069a2b7c56f1d0915fe2b48dc08ae715cc25384a51d2115ce9788e9e8ae3191c777456f9d2e19546f9456b8c8e181423745699b6619546e5456789be11ba2b1c06d220d13f627e8eb28ab701fc88345598942129c73d45579bb246346f745418c8a1924a0745359cee192c6ed45339cfa146e88f91768a23377c2bd8d568a0b346c690857b1a0913f66fe86551d1d13ee335802a89ef0a2418244f5a3263552279ceb31d06192c6f344e786ce372a18fc31f1c210e3636187610719135632284b9288113460f79062899b12eca53807d05dd132e25d84be898f1ae4359872d0e62271c260c28d033d12fe14582ee897b1b0435990e8856b192415a447f88763932236cd1b09da39e222ccdb5055a36ea22ac0fd0586453a229cd171c9a13ac7284451a35635c2227cd0b1b6a0abc6d844479b2e366c21e8d908887364c6cb82af1a11109e05b82ce88330e4ca1043ff89760bba1fac3d308010fce03d807905dd0fae0b882e087c7384c6f082af1a450f366ff8dd3055e34521a3c34706fd0f1627e846a8787192401e828322a209021dcc6450c8e168424643b382020b821d4cdcf0c9637ba1d2c2a906010e8e322864913390e462589106871b538c1e8437d8c8a19244ce932886cf50746d84351838606bc8ee434785c20e0a195c6c30d660b2c17e891c86531b0435983b2857f192432382be86470cd46ef43219d0a) (ReplayFast.packedGroup 6 0xb2c20040d980ee3824037801d001e4594360875f0d661d3c0d981b1036a393468d850b1cfa1f7415880e9015a021c69f91fd019717b48bb407780de003c424864900ee346c01c809525ba06f46ec8e4d066e06c46df8163025a042408590c1009a360203bc01d001e459406c80cb1a7e021c03b80ac81970364065806f001e21240258255013607dc6df8163269604b41548109233643020fbc7610e9e05f4835911881b301bc07380df1b7e34fc0be81e32265032e037832d14c2376419b8e4d0196039c067c1b31b7d032e1968a611bb2007426a8e8104e601bc0079165019602b400680871a7e47f473f91190146003c424803302b206040b9817d025e39ec2ac8d811b7e091cb3094bc8197007403bc2a900ed01be06780cb1b7e003c8b28da100de346c06c8e09021a21240fb812c819f003c8b28da100de346c06c80cf1c1107de02c946f055208ea06cc0e901fa51ba067c0cb1b7e0cb40be9118819736840378d1b003a003c8b29471055203f470480778512041418587291d0501be6d0810d01460074007884900ee36fc0b1812d065a29846ec80cb00de09bc1398e0909aa3a02065c01d0c8a191c249805d09823a042f7849b01b239dc42c848b1086143c28f92f51a7d028e02380cf0a8237ba03bc0771c12028c2f8810d001e2124096832d066e29846ec40a382fa007407f8039001e21cc0b3815b1cf6360425b907522ba37bc1428dd903923934156948080ef007401c810d001e21241448077025a059c0ad8e7b1b0212dc8ae40778c924b746ec83370be101be6d0810d001e21246df8163025a0cb45308dd9066e393403784551c1101be0198dbf02c603b467c401d801e21cc09380330ebe1d843248647014637bc02381530196382413481f71b7e058c21a8e6505860b5c69f804b00de007401c80f3012600bc2cc80d2803b01bc0fb80a31bde032c7048269008e00740198d1b01fa0972037c0cb1c12028c6f78033008e003c439815304d207dc6df81631cf210d473282c305ae34fc03781fb28be481403d80770a1e2df42e78e7a858739e4037801d1052210417d843b055203f47268d1b0d821acc1df81bd261e368479a8d3e83ef032c704800f10e6028c6f7815322ca1b0435981f71a3606c417c81cb1cfa140c28d41f7814e03f4a3780b51b4211b40da8e7c81fb192415482af26323762065c00f10e6028c6f7815322ca032c69f80fd1a36021c1618dbf015a0aa415a81f71bb10b0e0658d3f01fa346c043800f10e6028c6f78153008e00748b2803302c6176c6ec826719f103f614480fd06be0b0c180435f8c924b746ec80a31bde003c43988491c9a0cdca4082a906be02546d0810d025a058c11d8dbe86bf1b0435995c30a0606fc0e58da11b7e093e08685e08197003c43980a31bde054c424804b04aa37640658dbf02c6093c01c8093218204241a38e4d06a30cdc09643478d821acc16181d50a064c3a127c033014637bc007887302a609546ec8267003a011c0658dbf22ca346c1278e4d05aa0aa412e929505eb11b4175c1c11cf90b5607b914e84ab012c144800f22ca192401e8a6104824b7419682a91a364d2ca37815b1b42096c6c040cb801e21cc0518def1bb2032c68d81f783ee3934127c2b3290107de68d800f10e6028c6f7815322ca06cc0e68da11cfa11b4a4d40cb83920bac0658e4c82a739e432480f101ca03ac0778e091a7e346c6df81c925ba0bac7268dd901970aa4a4040a384fe247200ec4930195003e42a800f03ee1502007c855006637bc023801d001e36040ad835101b220940a980a31cf1054e0078d810216054c42a84b70956093c73d40a381e203bc70480a31b7d054e0078d8110aa042c3aa87610eb619143a781531cf6505c8f2824fa68e39da0a9c00f1b0221540c0934912e503666c086450c8e124c06584c11d02126c73b848d0b0e25ca065c6450195003e00781531c11003e0078e6501b2037407480ed01c6346c6df8d3f012607ac06940d99bde09a40078e65003a37bc02380330c8a0364412849305e90366361816302ce36fc73d81eb2102108490483a081970d244ea400f82e600746f7800f05aa567c704400f880600743aa86b90d66054c704800f1cf201bc06587ff01b208fc397840d1649032e21a8dbf03da0dca037c6450e1e1c443458e80801f3a0c6f781531c1209a435c840302e6007402380330eaa19148338e810bde003c3ff806f104a037407680e31b7e34fc0f4821a80df058c0b38dbf1cf652541d08807050a01ba007c87d107e191c9a0950d1cee34fc12880e3001e032a0a9ce83051205cc00e8def008e00cc32286930bea3a041cf949504da39ec0b3882501ba054c73c81918e520c220a9c7610c921d3c07780eb1b7e346c96e9068803b37bc43e87550d7219241ae819106e200743ff8e8301b23a041368153049e08746ec82850482005440341539cca1d5435c87ff081e08fa06cce7f1cca1d5435c8e831bde1b043af864520ce0d248c38e79095e12ec7048e770a4e16a473d82d50b16144c59b401d86e239941ae887d0c8a00740b181671b7e39ec8db81ed26da39dc01180d927d23a0206cc25509e234fa00ec3711cca0d7443e80330c920d1c1a8801d1d0217bc0b880d9043a376401e8a61050a090419f83ed1c9a054c69f80e301be0d7a0a9c04d0c8a))) (q (ReplayFast.packedGroup 6 0x34fc247804b040e148473b905b1cca009474083b11bde195461240fd9b7e05040c28d1b03ba039c0fa918f06ba03f410cce2906c217646f740fd800e358c07e8e09051208620fad51d1a35054e0678e7a8283057408980071ac6074c0e88e4d1a36022400e9471106a20c442b887510be04f40c5835d07ae10e42ec8e291bde51449708dd88253001c6b185d10332368488f811303a6071c0e88e4d1b7e346c073801d265d0366394937a819f05eca4540cb8c8a50a2056c119218102a63aa875f0c6e18c410185ae814f1c8c34540099cfe002473e80a71b42174c360875f0bda1acc32480a9002a069c12280ad1bb102a636086b3001202a42858e7d0ebe032a056ccc3174208c458440a99cfe002473e80a71b42174c360875f0bda001c6b186c30ec21acc3a781cf1c9a0f443ee8c1d07b6332a053c0071ac6029c0db8d1a814f001c6b186c10ebe00242f68e7d0d661d3c053850b0372028e3ee917680c310e47264009800e358c0048e7b0376074c0e381d11b4239346df8d1b02d6018204ac04b0b3501be32286470151002600480071ac6018e0bd8574801339fc73c80631b7e03bc0048da100de3604123918480df018c6df80090ec21d3c3aa875f005a001c6b1803b0d821acc0268119218201bc04985070c16074c00a8e4d087610e470482d51c5101be0038d63023200ec02680090b29018e00381c71ac50186a17801d85520acc1588dd9056a3822007c5bd004e1702004c0070376358a003c007001e38a4093827504e238242f28dd8800f007473c800f1c5205940038d810216018468d8063025a2134004887701e2054c7048def06fa1672031c00f1c52192419683350666376472682c5048901860038d810216011400e8e79001e38a40b28127006633fc35c86b30c9203ac004812d065a0cd41998dd90bca422497482451c1237bc9948e8113aa1cbc154801506c21c4484f8bf705f6300427182d905a60d8a004c10b008a39e40078e2902ca00cc3228647108e2134429910b0926275424b8e77091a161c0a0835d06c2165c6f74007803a39e40078e2902ca00cc02680610012213403180071a7e010c412916510e601bc6ec8335057604b46d08109002608cc03b8d1b296e0acc23682eb1c9901de324864700720d0a037c01d1cf2018c0198061001e38a40b280071a7e010c41291650012213402681270ec21924323874f007a01bc1968355025a0424086802f1b42025468d82f5296d01be00781270bca38240218e2902ca00cc324908925d209146f78e81055241c2003c01d1cf2018c004884d00c201340078e2902ca00cc324806f1c12001c6ec803d04b63684086812d065a0ccc84492e9048a39346f78e8105520b140b88d1b22ca0082003c009109a01bc704801d1cf2018c030804d001e38a40b28033066a0aec0968da1000e004c12d8825007221cc68d82af046501be0078e29024e17946ec82bb1b4207d4a7f406381ba039407580ef1a7e346c6df80932725002600e8e7910ee002407881531c120e8c6f74009803a39e4030800f1c520594019910b008e37bc004808112390026019801d1cf201840078e2902ca442c0248e770012001c0028877106e238409386450c8e122c24683b90a1e161c73d856d0a7a15e473e8063272a02b46ec8d1b0bca072c0ea82b880c7010c69f80471bde0aa417b83771c11018624984a3092e17a473d401d801e38a40b281270ec21d3c0318da1021a0074196835706aa04b42f288471c1220f40308d3f07f204a483e8dee80c3003c09387610e9e00741ab85e51c120d54714864901f210f42188dbf1cca07bc10d83f900fa090200ec00f1c5201846df85d700c63684086800f1c52059400e812d109a21dc09385e51bb219143248e830e5226741818def05524b82030c00f1c520594322864900de01844ce8dee80df01dc6ec80631b4204340078e2902ca0074096884d106e38240378d1b055e0082037ce09001e38a40e4806e80ef018c6d0810d001e38a40b2801d025a213441b81270c9217941228e090552008468d82c500df10dc7264021811203a4056401d80c636840078e29003a059409380330eaa1d7c3b0875b0c8a1924323874f066a0ccc6ec8e4d007a179412192e90042091484482c51c12020474082a91bde346c074804728de20d441493630bde39dca0f91e280c7003c71480631b7e01bc19981b31c9901be0318dbf001e049c36087610d661924323874f00de346c0518dd906ae01dc726823d056626ac4d481b50b4639f42858ae115be17e456d40a380c636fc037800f024e1b0c35986490bca028c12281b30599028e0078761024e1d3c1aa807780c6033a037c063036236fa031c00f1c520594093806301da039c0708e091a3634fc2f28039037a012c8fe825b118239fc6c0824705bd018e0078e2902ca00cc3228649087210f47418e4d1c121ca415b81bd133a376468d8def066a087418182a900c6036a00ec64504ca09e413a8e811c121c9c25c868e801f3a0c03b8e0901b236fc076816300de028c00e80330c8a419c7408277001e36042f7910b1222095473d825d1cfa15e464a8c930cd6170a12ece09038211fa12ac01d001e36040b985748477143c23b400f81b236fc0b1806f003a003c424810b269a04b41968a611bb20cdc72681c11cfa15e44118e7a83ef) (q (ReplayFast.packedGroup 6 0xb6e74b85151d190b66209823e85af0fe412042d38432086a161c50f143908c668e85191a490406322850f2116370428a82c2810f001c0438101064e3702080c0070722040210cc1930b750406003864728ca040406386b90d821b0c3b08645064e14a4746821903f2137c0d880c303920be46d18e4f07a20b4c1188c7b184a0f8457e42d398ea2bec1f08c0e846312940728669101e14e210cc3271d1a07e408084a50d821ae4063852901ca08c2080c3271d09021e003808705860e4408081ff8386071c10c4101868a0e4474b849b0d8211cc35c80c70a5219146b381ff1cd20b4c0be82d702020b642b78df305ba2cfa16cc03f20ea1674259835d06ea3a446c2935114c621548b282d885af39a474b86b90d6619143978e0f05b62cf459f866916810b4e73486c108e61ae406385291c5a0b4c2188e0e85a738b46b38e970ec219143a785e51bba0d5c19a8b8b171219ac5c641ff9ace1b0435c80c70a521d8432286490e9e0b4c4ce856f03fe38b42f28ddd06ae0cd45c541ff8c8a28140808d67007e25ac2598e9118be15e40ff81e520c50b4e0198e970086031c7078cbf04ee0b5ca7a8e9102ce20a441a82d905a620ac6c2810903d652fa16cc6470af211bc74984df0a0252dc68f42d7a9ea38b474b86451d221e9463c84fb18e50b4e0ad844484bb191412e42c589325402161c3911b850976393917c83730dd42a04087800e125c0dc825d1b8e0d1429780e50c8e441c23784df0a02342c04380af107623e429c870f069e048212ec1b904ba001a131ce9b0b1e362212ec6c108e61ae4063852f0a52125c072864703fe11bc118c0c7043206d436181cd0d8202942b581c729ea00fc324864709be12f4883946500da01ec03f808100ea00bc12e82312662341212ec4df0eaa1ae436190f322660b840a681ed0ffe4cc40ca823e846300cc0218649048208c46ce8d171caa39746ea808b015e059c139918284631d3c3b083590d860f441238337266234320ffc6c10d861d84324874f0362072c17c81c903860f4472c8d6b03f248d498d8649048a09546f041b98d8211cc297849701ca010c00386b30bee06e40ff82190362070c6a981f9053a48d4118910684ab0cdc123cb77171e0f8456e4231807e1924323806d010212d4259802f048236b46d381091b26059c2bc82731055086636086b30c8e0a420ffcd9103fe0394685808709da459c05741ff8bee1b0435c80c70a5e14a401f86b30e9e06f43ee81ff140e01dc0c98aa683ff00746ba81b71aaa1b0435c80c70a5e14a407286490c8e08642d181ff0bf617f49a6884b0a6d086636086b9018e14a4322806d00d6013c50286910afd07fe0de8dbb13f6538c19741f98c8e11ba0dcc6470ace125c072853711e220f4a304195943a349209cc64709620f12094cea71d12164c6c4411d882a08fa08dc23f0eaa1d7c322908b0b662872030ce950a2a3a2a012c9c5004a162c2c68d82804b3a1c2c98d86803b013408e80768013145c28c8e84800f001c6b18009004a161c0308e7b0236169473b8499025206ec0e981c703a236847268dbf1a3605ac00e9471106a243c0074129800e358c08d811902de009403080fd007639f415f81388237009403080fd0eaa1b043af86b30e9e36042d7811b025239f40ca87dd22ee140c80a9416832b018408d8e7d000e358c01280fd0252028c6df85870372073c6d08d1b01ce461207ec7550ebe013402885ae80c300942c380090c8a42342cf8e7728323604030804b009e34fc6f781951b7e057407081f91d02126c32a826d1336269c40c80fd10a63684089813e83f301840fac06b00da0bba0cac0250012167c6c0811b1cfa001c6b186c10ebe06bc0a0c5f3014501860038d63004a00242cf8d81023639f409480a31b7e05ec09c813503f2423473b86c10d6619140a0815322ee07fc2858e29039e01820a0c0071ac60094004859f1b02046c73e8129014636fc0ca81f902820862051c6c10d661d3c051413980761acc86081390652069c8bb4195804a00242cf8d810252046c73e80071ac605ec36086b30e9e06543ee81f483ff15048e783311bdd07e635980250012167c6c0811b0e9e0d740ca87dd025239f40038d6302f61b040fad1770aea140a0cac0071ac607140dc81cf1b7e36847b68d1a82a74c3467141418d66069c53940cb8c52201a04fc0cb005500962e280071ac6009404f8d81023600ec73d8141057e014473b858f1569028e0e181c5014505060038d63004a027c6c0811b1cf639f400486b30c8a2aac55b8ab50bf2163c54c85231ced046e0038d630376046a094c0071ac600ec3248647057e168c08dc1c71b4205046df40258012001c6b1803b0d821b0c012804d02de04640f681f9040a080c8608dbf1cca02940e7842f1c9900960038d630c8a19243238d8101fa3684012807f00fa05e40bd848d1c52353c73d8e7704be163c6f7836117c103f600480071ac600ec3aa8761023602540ca81ff218234fc732804f239637bc1318365136d009609480071ac61b04359874f004a071c0e181c51cfa028e28580a2804b06140948009000e358c36086c30ec21acc3a78dbf028239f407e81cf1c9a0f443ee802502a6528a0eec04b250d054e00480071ac619142478e77230a163c0a94025800e358c01d864501de03b40708e791c12) (ReplayFast.packedGroup 6 0x427c29f82a905ee1c3c1858dfe801b0024073803102b6001c323800d05f635a4237832709be3a1c9b1883504a9098e6b381bb1b490036004815b000e02fc2b88573064e0bec74382790012039c018800700924d8c41a8031104a21243248647220e11bc04084df015e427c00682a9025a0904191425f864e001a12ac0af296e02246a280951b4d091e322864928a2467c6ed825f0b1e0dd46bb41ff9a1a514468a40ad809a02b205fc0070c8e51940038391017d07e607680e71a2107a602480471be102fe05f802a832b098c74440fb8ec21d3c1ea952115b102fe05f83870c8a08840f38c9519261dac23140bf800e07a40ca80fb017d07a60409106832b1b043248647048248d423740bf801204640ad8573000e02fc6a58d391a6609e401a8cf900920c9c6a040bf801202fc0adc16b023705a471840bf817e002408c8573000e1b04359864702b6046c0db829082b7010c00480070c8a0854433886d107a4bd4287908b02b6442c01a8ddd28c2376a0adc265123a467a08dc0431b5a366c6c98279006a33e208cc0ef109d02fe32486c1000e07e491a874f220e020412081190ec20d5c359829d007e01b486081090d720c9c2948509017e137c0049479123a513c08d94e3037a1f74460815b032a352c72e8de505b609520adc6c10d7214a46958d651abe359c28a824682371924120891d233e04640ad811a832b1924120891d233e15cc0ca80ef00ca20ac47c853f06020bb438885791c21056ea2794790ae6056ca5981958c8a3a4c7488e2d0ade15e43d28ca882b734ac6b28d670a2a21ba08cc033006a355a07dc007007e1acc025910700f603ec0fc8293053a430408c95190666034a09ccc950cd6324a090c2e50055046e2b98e9f1d5238f46d68e8d1d2e35bc6f28edd009203bc019857904e204c208cc04b000e00fc35981f9053a43043b0910705261d7c09282192bb503ee003910700f60c9c00486c10d66191c2378509053a073c2db80f58d721b04a8c80d3040e149a04dcdad1d2e363449d80759d3e31dc74640619bd616ac7134009800e026c0048061220e01d40e1829281e71ca4405407581ea00fc2ad910705260bbc10d40618136001c2b894f5001203cc0da81cb038e0184883807f010212a403a40a58c8a413c16e84fb0cea2eea03ac57301ea012c01f87550d721d7c36186490c8e0b8410d802f03de07a40f891d1283216bc3ff8025123a08fc08d8df9032a3a5474e8d8b1d5e39b46b6826d06ca00c4075816723fd002604d8009000e00fc3aa86b90d821b0c3b080fb0ae2350c0da81cb039a018488383271a5e029469d83d100da01ec03f80751a8214a4860821b03d607b40a68d3d1a921ffc1d8917b02b503ee08c855b02420c9c2b180fb043600fc3aa86b90d821d7c3b0875b0e9e0b4c09c81c903ca478c8ee814d03da35243ff852d02c3287411f41399a5e35046a381f9007e1ae4360875f0d861d8469d83d103be04e405c8d430a52430409281eb03da34f46a483b10ba6056e2898c0a824303ec01f86c10ebe1924323911f298a168c034821a81f7191c03d80fa82330e440ff40f3868a001a059c1130699026e00480070c8e34c4a3283911b960bd46d88273006a012c01f86450c92370c252809b29ea37140598db502420cbc07880f310ea542c6ba81192182024c227815b04fe51ea0adcdb325c20cb484840f381e223d432385670a7d02cea7a8dc51b9602cc17d8db88167026c02586470c9200fc6e180b301d6342c049802f023235d4a7a8dc5074603dc3aa875f0c8a0a2483f84a91b8215fc2d7858f196102ce17a8db1074636cc04d94f51b8a02546e58dc3094a09cc01a804b007e192432380b31a16024c0178109023235d40b0839706ba0d846dc81792b3d02ce6d980471b22372c6e184a51b6209cc01a8647011202cc4129165295e11ba059cd91011236cca7a8dc502da05846dc8d7503f2137c848832d068202cc1598dba8137372c6e184a51aaa03cc68580eb02b6026c0b281671b7211c46e2409b85ea36c41d18db3008e372c1398035007e191c4129165013636442b3949a81370e8c6d980f700961924323809b04b600bc6ba8109072e0d94a2f8dbc82b7370c0798d0b01d635546e584a505ea36c41398035009600fc35c86c30d660484397844f059626d4198825b1aea056c3238567213d0cc64da8d0b1aaa3644a3788351052059c19840f38096191c324803f012600bc079875f0ec25464069833304320492199c6b90d821914101814d21610cc6a7a8dc4865f36e417d8dca85eb372c17a8db929ea371417dc7a500550bd66e583911b861924323828514c25144120832d1aaa53d46e2816705ea516c01982a9094a342c075934b02e224746d942f58d8248d40fc4103851a41fa07dc46b0d821acc08180fa85df1924323804b012600bc175c75f0ec207a40f1812485c3012c3af876104360b4c0f4812485bb19145de904e82031d543af821b03e2031e0f485b2810f1ae435986450d1612fc39840618ad6447a004c007010e0404003910709621914287908b00120184323946500fe01ec036846f018e0b7474785151d310b7600381ff007e1d5435c875f0ec21d6c359874f05c21cbc16e913285c3001c01f87550ebe1d843ad874f04360b4c40581ed05f2478a16ec2d303da478c09280b92181))))) (q (q (q (ReplayFast.packedGroup 6 0x6c02580390126430408480a7074603dc32492dd00a6016402e805b01ba001c01b87550d7218ec28785210a3e04a409d8e8d1b1a37ec6d68de51a02112c0568189043a35bc3ff8e6f047e1f843f18eb30e5204f40968847109a237442f880d10ee11dc048808f20ca46342c88611129a19340c783b7129504f66b7864925ba379419b8edd1266397209dc649014e4b74049801b0a1e148428f80dd02760e8c00387550d721b0c3b086451b2a364c6b98da308f208740c4865511c61ffc1e98d9f184a220411f841504a104ee32480a725ba03dc049804b00724304084801b0a1e148428f81290ec21d3c3aa875f005a0e8c06e813d031204ec06941898402034a09ec0070ebe1d8432281251aee16140e8864b286a333a09dc649014e4b7407b8093009600e486081090036143c290851f02521d843a787550ebe00b41d1821300b21ae436187ff041a0f4c11f80ad029604ec6b28df11bb63a3c394813d10ee213409682bb066e38ac4998e4e827b001c9b993428277012c01c80932182042405383a30c924b74029805900ba001c22d844b027635641d48dfd0e5204f442388dd260211da09ec3a30c924b746e7804b0072024c8608109025a0aec19b8deb126637b209dc0070896191432a8479184a237c09d8dd7082a104c591413b800e00dc322821d0c9620440c48cce82531d843a787550ebe00b405383a300a6001c01b86c30c8a37e46f18dab1b163a2c757821d0896192c32a84791596333c46f820110220f4c0c48c2e81ef12e412e401b814e024c025803921821d7c3b0813b024a073c32492dd0212074407b83a300b2017406e800701ae143c290851f003637e46f8844b0b2602ee05d813e80371d7c3b0813b024a0424053805901ba04a4a0d813d004a0d8400d82891c76164c7154129814e017402d885b10aa216443c886111aa04a40fc8e8b1bb6393c2e9821d031e0f641eb823283f304ec003844b08ee11e42c980251d5e12dc12e4129800e36aca488da2824f112c23b40f781ba035c05fc13b00b20174003850f0a42147c0948e89027e112c05dc85911aa11da053c0ed01de1d7c3b085b903f2383c025809300724304053813b0176384c0df81d1024902ee07685b903f203bc70780a7009600e404990c10212016400380bf0afa356c32f8d9701ee143c290851f1c2a382c2e98593017604fa07bc1f90b720374a2640bf81da16e40fc80ef1c1e029c55585f70276012c01c809321821b043af87610d661d3c05f8e0703f6081c6cb81250be638542e981cf026a1f747018b9107ca324205fcc59017e073c6ad40bf82761d7c3b08127054d029e0258039012643043aa875f0ec21d3c2d88d7b003a45e46cb802d1c2a029c04c884710be02fc70985d31552063c0a5820117aa101470340bf83aa316470382011555029e6bd801d0ec21d3c3aa875f22f200b40258039012643042d880070afa384c27f930f002a182a04dcdad1a9647f4757405f8c8a029a01fc64904ca09bc1218de0801338b421c8e50800f001ca7a8007068a001c05f864728b60022006c64928924b748cf4009807e03dc136809b001a002402f803f04ca247202fc05f00b609943248d591a1e467c5308241065a0aa40ff40f7813600fc02f805b04ca003400486491ade03dc5308241065a0aa40fe8d2703ff4d2c43441fd813635bc004800d007e03dc530833f1cba192496e843b1c2d03de02f805b0012467c2a0835d06ea11f46c6409b807e003400380bf0ae20024a288327233e06ec2a0837501ee026ca28919f0a820dd402d826504e6091c6bb91851b2503de74f82731bbd00fe0068007017e15c42b98009007e191c07b8e911d3e03bc0fe945b28a2441c2378d21037601ec04084df1b4e52b4a4d8d87107602b447c81d3084e14fc3878711061638420fec0f704be3a1c0048007017e15c474880ef1d3e51e46b4803326c608520add4bb104903de00386470ace001c05f85710012191c14880bf000e15c42b9800d04aa097c14e8293001205ac1c382dd02b607fc162882500ca459447c949b01ee35940dd8da281ef15c407b910704c606ec03d80810a7e1c3c38883091b2d03de2878d671aa614fc28a85130e2234ac6b68d5b01ee07f2162c293001205ac1c381ff00ca23e4162415b82b6001a16ec0bf000e15c42b9800d04be0a4c004816b006620a410ac86b04290b1600385711a3e347429f85150e1e1c446818d1101ee4dba10ac21500110a76149800902d60e1c0038571007e191c883846f00da1404a3181ff104a01948b288f90a6e3a1468f949b1b4a02bca5b905d1a86163c12d8d8483ff00cc01a803103fe3412149c1e903725062148d45b28c5095600383270012001c05f85711d2e03bc0b585731d1a012412a8d27006233e212ac007017e056e323945a801b001c05f864702b6003412a945b1a4d09fe086882a84ab001c05f815b001a191c23785011a420bec68a415b8d861acc322864904ca056c13b827904e609b46ff8dd31bd6090415b8c5682b738f413a826b1c2e0e8c6fd400d8012056c00380bf0ae215cc0068e9f1d2e38f400480e70062001c323910708de0c9c03d808109be3a3402482c5213e23d476a82a90a7e1c3c185400d800e02fc2b8800d1c5a0024073803102b615cc1938e2b00924d8c47a8647220e11bc03d808109be) (q (ReplayFast.packedGroup 6 0x161c2c7951b1a41006e68380091a1605dc00d85870b26163c6928d210076340c072948b1a3d006e003844b1a0e006c68f80e51a060254684811300ee349428980ba80ef0394681803b8012342c0bb80dd293d006e0048d0b0076001c2258d0700b2017400d8d0301c6344407b8d27035e3424089813f10b2217446a891308f61954687804f04fa4774a44800f1a41006e0048d0b000e112c2398d0701ba1d543af87610e9e025468481130176143c00b8d250b6600b40e3800708b61b04359850b1a4652142e98d210aee31f200bc04b0076001c22d87550d821d7c0f881c722b20afc25b85af0c65002602e800701ce0384053800928c6340c07b83a31a4e343c04d8d1d0896195400b8d0701a63424089801b00ee11ec9c0941a80ef026c68e85870b1e033c690401b8012039c00b8d0700ba518c0708d03014e0e8c68780f71a4e026c68e86550036001c225804b01ba1d84322874f1a0a01dc2c78d21096e45242f28d1506ae0df4686833506c22dba069c00701363474225809523fa3414692859300ef24344b9401781ce0024053946301ee349c0708d030746343c04d8d1d0caa006c025825b002d006e0038645007a01dc52e40178012039c05380e11a060e8c687946301ee349c04d8d1d0caa012c00387550ebe1b0c3b086451a12005c01d816f0036345c1e88c2507623464100948f2a1a16a41168283159601de3258d0c8037002407380a701c2340c1d18d0f28c603dc693809b1a3a19540038645056e3434325801b04022b2a00dc7550d721b0c3b086451a320f4c6128acb04061ffc08e8b60802f039c0048d09014e038468183a31a1e518c07b8d270136347432a804b01ba001c3aa86b90d861d843228961056e3434325801714ba06248608d1907a63094565820302961ffc16c8bf4802f002407380a701c2340c1d18d0f1a1a0874003946301ee349c3258d05021a026c68e86550896014c02e80370c8a021400b881515962394432820308f211ec0c6860f1a49002605380ef01ba001c22d801b02320d1c0258093074639446f9807701ea00240c480d281eb192496e8ddd000e116c36086b30cbe359ca4082a905560312004c0ef0036029c003864925ba3774004864b1d2e046402580390126430422d83471ca203743af8761024a02b4069c42f1cd102b6145809300721d543af86450c8e034c07a8207294241bc0bd85ac80ef03bc00d80070c92029c96e8ddd0012192c74b8119074637cc025803901264304084845b068e016406e87550d861d84322887110ee213403b8d85271604a41ae83611cd238b4349945f01a6035c2b283d1084501de7288039015900260778649014e4b7400d8ddd02320e8c6f9804b0072024c8608109000e116c1a38e5100b21b0c3b080091cd20f2c03b887110ee21340948d85015b02b41a88d66825301641b2938a80ef087402d80dd0e9e463411a82a907d20f740628249186100260538009051203bc32492dd0036377408c83a31be60874025803901264304084805900b603743af876103124b64a2f80d301ea361409282a9040e41fc11a8e95095a21c474888530b1a04fa004c01b01de029c08c800708b60d1c004401b8c92029c322899d01c2006c09480771a82001c05380f71a96192496e8d330c96037469a8655030a0a240c88d4c830b35146a586451a7204f63d28cf48253038400d80771a82001c05380f71a96192496e8d330c9600e406e8645096e04a469680bf1a6a195452f914906fa34e41b08bf4825312dc094800701c2006c03b8d410896029c07b8d4b0c924b74699864b0072037402681752292020c69c827d1a6a195409e88d9294a0f3a09ec21d00ba016c44088791256094c8c6838b0d0504a6070801b00ee029c32492dd1a6600e435c86c10a5a04a4a3e80390036192405392dd01c234cc03b8129009a143c6a0800701ee352c325805d01ba1d843a78d45027a061469a827d0372020c69c816f072a34aa0c2c0070896192c23c88df10e6234c8c68465065a15ec8488d2a827b150c070801b014e03dc04f8d4a8253143c0708d41000e029c07b8d4b0c961d543af86450c9234b409484b71a8a16bc2c78cbb0caa267469a412981c234b4003844b014e03dc6a5864b00ba037432281291a8a505c2c784771976289c46f865511a634d4232859d04fa15ec1be808302f234aa094c0e11a5a001c32580a700b6037432280bf1a6a11e432a88e314be22048a493331a7102fe027859d22920df205dc05900ba02ea03bc007014e03dc070801b1a96192496e8d330c96037403784ab011e147403b8ecf0e52353203bcd4900a2001c6a3904100ee00741dc8d2f1a8a174c2bb8c8880ef00e410987550ebe34b42d6914906fa34e42ce8d3506c22a3c105819300ed006e00d809b8a3e023a00dc6b3014e006c0de874f037e1f74003804b0cbe1d7c36091fd0bda00740c280390126430408483a301ee192496e80e100b21d5432285b30252143c04d80bf027a35446b68d571ab2359432586550b2632ea05fc0bf1b1104f602c805d000e15f40978847109a237446b813d191232942fe8466827b001c22d853508f20ea204dcd8d1bca026c6b78e5d1d1a164c09dc33705bd04a6053804b0072024c860819322410246003845b0a6a19541d4401b8126037400d80d6811f191432394d88037) (ReplayFast.packedGroup 6 0x19146ba8d2d0b0a1344831838503e200945f14017807a03dc00c807700de006c06f800901ba19141be859d00c201cc00b8d871b1a35f42c280a680e702ec6dc401786fa167407b874f00ee01bc359801700e60244a0980f3038a071c3ee40918c8a2fe45fe8be5012201d205dc6451b8a372c2bf80a78f4a2ff200bc2b5002a17941be859d01ee01dc037864501e6504c5fe8be525da163c0128d410a42005a030c37d0b3a03dc03b806f0b0602ec03080a7056a00540798d8f06c237f2053c645014e361c6c68585023204f2053c0cf014d01861be859d1a7217ac03040cf800e116c1b08df11bf60ea42c787a5197901de3aa875f00ee16ba05dc37d0b3a03dc03f8177282e1794037807301a6029c06780bb1a9635042c7945881a7001c3b0874f1b0e36346a88d771afa04641ca40cf814e02ec0678dfb06c238f2067d459023200940f88aac8177001c288857b004e35bca1f864b1979029e71883611be901ce00386450176144405392ed00e63a7a05dc7610e9e0d5c3228bd917b62d9c0488edc814f001c2bd8027287e2f9201ec019003603a406f80eb0012037400387610e9e370c6c28d431c1e3a441d18df3014e38b41be8361007a05dc6b385e506ae15ec6ee833516cd00f67488d850eaa1ae43af86c30ec2086c0f881ef03c63a542d687ff007a39a2053c3a31be63a446c287550d721d7c361876102fa134410d8e69070a07c40f183651d2a16b43ff803d87a616340c18bc08033006c07480df01d6002406e87550ec200f46e18d431c1e05fc1d18019051213441c283a680331d543b0874f014e1d6c32284ad23ca161c00d80eb007a00640748e0f074637cc6c28e2d06c203ac0048dc302fe037c6a1805901ba1d5410d81ef03c6050c7348ffb1b4a215411f811301122184204818a814f006400d80df01d600f46a180091b8605fc0748e0f0d721b0429381f12265006601e801b01d603a470780df1a860e8c0048dc301ba1d543b08019010212ec256856f014e13441c29494814f006c07580e91c1e0e8c6f98d85000e116c36086b30a0e1914716837d06c22fd45e7845f17b500661d18df3009605fc6c280070c8a191c24580192292020c716837d05060a2c1b08ddd1d2e15bc039c64b17e9006600c80d6807b006c07480df01ba12dc039803d1a6e026c0bf87550ebe086c0f880f4807b006c06f80dd00e6029c04d80f71a9612dc028806f211a352469680cf06fa34e42ce8d3506c200f42c3817f00b21d543af87610eb61d3c1698d2f23c6022443181c70ba6351a01ec007007a02ec4f040cf82fe03740038289229200f4699864b22b5029e0678101074603dc05380d28203033c07b837d0b3a0404069cd4b1a82195469a40cf81ee12dc1d180cf0202034a08cc00708b6192c1d48ed106c235da080c17f096e04049b440f58b66171a069c37d000e19146968d4b1a6a34e41b089e517ea278c3259161050634ca067c28906121ca40538d4c8177192c69940a782fe086c144866d24c901ce25b801b01d2037c00480dd1a6236d403985210aa21ca46e640738136002407b83a30afe372c6e0804b1aea12dc06e800708b61d543af86451b9216cc2c98cbb14520d9c8a482830bca05ec116403b89de15dc61b401b803634740048d0b007601cc84681f11a06039468f809580de01de255941680e700ec00d8d1d00a2341c0048d0b01ba001c3aa86b90d821d7c32286490c8e02542c385ad00ee12b4682848b12e6216c43c80a71a0614ac0718d1101ee349c05d81e5133a01cc01e8d0f1a1a0e949a140bb800e116c36086b3042234a439481b50a1650da053c0510012342c3aa86b90d861d84324864703de078c17580d11a320f4c3ff802f137208fa04acd250eaa1ae436087610eb61914323874f00de12448f2852b010212b40f7891d1a423464687866d0b1a0d945f040778012342c003845b0eaa1d7c3b0874f035e00b40e380a31a4500ee0048d0b000e116c360875f0076071c0d781411a4500ee00d8d1d0c8a191c01d8d2500ee01bc04a849080ef001c22d801b1a3a00ec692908d0a0a341403b8d06812b149468f80e51a0501de2c3810b00b24cda01dc01b1a3a341c0048d0b00ba03743aa875f0c1a00ec45085ac80773414085800708b61d543b0875b0c8a191c3a794a123ca349c25685051a42163403b401b9a0e1d543af847300363414085803b0c1a16cc04a8593156902562c9860d000e112c23980091a161d5435c875f0ec21d3c05d82311a0607bc0f187ff005a0b0c11f403b803600246858d250076340c0f880951a3e03c468883a31a1e029c6828d07000e116c3b0874f02fa05fc2f28d1506fa14146868357066a50c2053c0091a16037410d40959a4a0024685803b1a0607c400d805900ba037404a84df1142341c682810b000e116c282936a812b14846838d05021611cc003845b0eaa1d7ca7894850972141469085af1a4e163c03bcc830b7d00ee00d8d05000e112c68380091a16017406e845b0d821acc07280e31a3e344407b8d270076025403b850b1a46029c3258d0d056a0adc00a821b22ee06640ef40a7800e15f423288db10a24d3204ac0f71a4e34143b0874f00fe05f40bf94170bca34541ab8d21173e343203bc0091a16038c6888d0500b2073468b82df065a0cdca368d0c8077039468f80091a16))) (q (ReplayFast.packedGroup 6 0x174017408380ba020a07ac05d096e44c206dc40705c502b60be80ac806b00d406d40c18d9a0302078c027022d01ce3c482f28093012403940e5882204aa057c76b015d038e24a812681bb0f9c10f401f84ce007a06cc08d06a5035e046835881a702341aa40cf811a41a205fc7b5026d02be3c1954a80c31dac8664011806e51fa005d16d28d10016275800b106a02bc002801100c101de2758076802f087400b40bb811a0d5a056d43d0435003e8b5800e815708845554073893601ca018c03102b5029e325857b1729028624e803701de05a441240958f4216a42d781510c6d02463b4877521ad022e25b80d880ef039ca4d4073806a4b12030c03709d6127490d405d8412291a02dc6cd0471016620a82950291014e1b58783005500f612681aa80370c3c00d403b8de21c5200dc63d22e1005e9ca93350575004e00480070ebe1d84324874f0026005c6ba81cb038606c40e48d891aa204946bf857d003634b4071803b1af6363496e8d7720d2192ca35403b802e03940718d8501ee35ea01cce1301c6351a012c00708b6114200cc51d011d005e009800901ba001c22d86c10ebe1b0c3b086b30c921d3c00b81c3036e07440e78d911b8e1f742f98dbb07a2006496e80251b86140c07284e91a62006c09a8039181231541d884e7015a36f201ccdbb07ca2e042fd8b7e804b002400980170386192400c92dd1b6206dc6c881130ec21b0c0e783d11b761acc3a781d10fba371c029800708b6191407b84e7004a34c4045803d1b82112c02c803b1b9a00e46d9857f043a30941ef834a80731ca401c86490c8e013c2ce802f06fa02dc27b40598c8a192467b899d0afd00f6004805900de023c28e85872676372201dc013002e070c00481d11b8e073c6dd81b70032192496e87610d860f443af86c10be61acc3a787dd22ee030c07d40258c924b74003845b038603dc2738761036e1b0c0e783d11b761acc3a781d10fba19141d1801b013615fc09a8c25176a0f7c67b40198026005c0db80090386364408987610d86073c1e8875f0d8207442f986b30e9e1f746e3805900ba001c3aa86450c9236d407180f11a62370c00d809b026a370422580190aee0094a289089048a4ba41c1858321e615a45ff8bf501424cf2012c6b30e9e1f746e386c3059236c422c9398803336ec36186b300320b246d8845915be2c141ef8aec80331d543b0864528a2422497483830b0615fc5ed4017802600e4004805900ba001c00b81b1037a06fc6aa8dc7021615f4097884711ba00646da80e301e234c46e1804b013647f410c8dc11b924cb42258593047500660048dbb1aaa004c003845b0ec219243a792dd004a36c41ac803b1a61005e00b80130072002402c80dd000e116c3af87610c92049400d80191aaa34c408580e501c6370c6da84b725ba03dc05f8db109ce36cc01e81d51b760cdc0969335231900f606e8013007202fc0048d55000e371c2be8a1914c645242c140198ebe1d840928017002600e402c80dd0d8219243a7817f0396072417c85f3003203940718061096e171c2c3803d25ba03dc05f906900b635ac72c813b1bc1016e003845b0c8a054c8bb84df06524304028858100a2001c085857d26d6272472783371bb500f60038d971c26356c089857d266d00663b086c303920f443af86c1039617cc003817f003619246958d470afa006496e8d37197e12dc2e3858722c50066003801b0396351c2be81c91a760be401c87610c92191c3a7906900e634ca00bc0130072001c360875f0d861d8432486470e9e005c96e8025007a049402d81cb03920be483485f307a200646a28d2b1a8e34ec699857b00e70cdc4e48b7917222e6401783e10bfa02dc05c8af280331d840098017004a00f402d81c903961d3c32492dd20d20be400380e500c203dc00c8e9f1ad2377c72a8e9b0c960cdca0a40618ebe1b042f9800708b61acc28191771d250066324801325ba001c03b806f01ee00646b58d57287e35bc2bb8c808033001c22d857b00323a347278ddb0a6a51aa00cc10b0031016e0048059000e37146aa8d310af6042c072812f1b86211c03b806f10a64d1c6e0403d8c924b74003845b0e9e00243b081b1037a37146aa8db11a6236ec1ac857b00770cdc0728b951b8603dc2734025802600e406e875f0ec2012c00d81250432485200bc009002e36d46e28d5501c603c40858d311b86026c6e080198b1e006200bc0130ebe1d840d881250036005c01d8d450b1e009201dc58701ca038c7078e1100de163c70540259a6e350404a8cbe802f017400b80e31a56042c00c8d44803700e4324864703b9006602e80070af615b200bc00708b638446ad831f021615b2009c00900b2001c22d86c30d66006c0748019007a01dc03780131c1636d46bd8e110b1e005c0e381cd1ab60c7c166810b26d602ac57f4017800e116c36086b30a1600ec7094013807a006403b806f0036037c00480dd000e116c32280f7002e004c1ae859d00c235d46988dc51b9636cc2bf8dc106ca163c6de8cbb06ce517c15b945103ad004e1d18017007a03dc00c807700de006c06f800900b2017402d80dd000e00940308dc51b6615fc6e0844b0b1e11ec99e88e300264ce2030c17d20c60184acf866d1a9901861448190804b005c01e80f7003201dc037801b01be002406e87550ec2) (q (ReplayFast.packedGroup 6 0x7f60038e551abe345c6ea8e5d0af607f2149cc590876392205ac009008634dc21d8d3a81330c2c273857f193d01260048007006e116c14982df104a427c42485051a0a02646844031800e00dc14982df104a459402480b50062110a024c00708b634342828d051a3a012469340e9801236d40748d0a82c3536c0b0431f8aee15f46b44309847206fc0ee42bd800e116c36086b306110986003946f04c23692021c043000e00dc40c883d00024b7a105d0f30c1507ee10581fa8567192498c41fb8c8a2b0c55f8ac105662a6437781fb057907de36186b314c207da16fc2df000d0c6656c931115c90a466dd816b1ca900d66f380351bf9087e6ea80351bd905b63b080d70d861acc1648ad915ca0a4410f843b0615046e0b6811b1b890c3e003849d093e3a42058d47901610c2e003845b09e90c263e9825285f736c46dd8d0b0332372a0b6c16d02d636e2022c047008a35e217ac06d00ce154a09cc02b004e04e2179c6e127c50bbe0158027071e2f5a07dc4c5020e03ec1b642ed805628e43358a3a85cb13cc1738b0a83c71ae435981e285c71ae435982e30e59057e1728db902be35d2172c15d02d235f2171c4c10e6104ee0ba948b0275078e2cf826303c50afe15f838080b700ac0138c39059e317460a8c9700b6324a170c4ff1d950b7e24a849f1d0d0b7631994e90c6d0b6680a848a858f09c413c8f54814b078416080a4858b0b141638b96823f00ac0138a0f1426047a08bc645022d0b4e0a892e721510b465eb840d1939023e04781dc859f00ac0138b44823f128c08f42c7871e2d9a162c38907262f7209fc13f2c9d06a63c18393062210240879364827f06a409f425f8096014412f4101870a0e04a1d8100828719bc1c7840b2b761cf4940412f835204bc0a14299880a1da414c429b9172095214cc313033a415c20d8589114e01ca00fc66f0f0a18fc3db876f07260c4426782c30cb225c42af8561207622741e0833905360a6400f42c38ede4f2a04ec795049a102c896809c857f564c1c2413b8b961caa070c75f0eaa1d8409d802c80df1ae4037852c81bf038406f8ecc83bb001c22d81dc85672ac45368aaf15024f84556418b83164ea2001c08100fa000a155c761056a035a001c10109110006a6b800110322104001853a854f150c2a2907e853b030c8bb4291960a0f6460c428b8a92151c04141eb8c5a07ac3ff4283813e0782140c00708b6379c6fe82c109e6463213fc335055e2b6a13ecb8518a5021e35c86b3010e1caa061c00708b6030c10842738f06102418883192049099e0c0911884c712ec25b872e84bf1c1c296425d800e128424a8e8c84b7088464d42598986051a02cc0591689095e3718e7484ab101c168414d809a0534100812684a70efc30542518056009c61c4249a0fa0fe484441ef839e03bc75641838ed254a2077c17722ed00160758004801703bc005413183de060a073c6f52bf500ce01981308063039c01841cf8e9e073a123c62d21f9083601580f1047d08261068208836f06dc58a42238446091a01dd0ad216a00ea123cbb918a5090e987906d0189038607080e71d6908ee3a787610ebe04a211cc5e70c1508d611981d103b908ce35986c10a05084635986c10a1504963b0875f0249082610482111e9209cc7b8423182120dea116c0071aca35740b4801082cb3ccc6dc81651aa908ae35986c3059d08a635986c30599088e33a866f189d087e56c83d71862530c578421d82c609fa107c2430446083a104c21104110866273844f1615085600382c71a22380c70b81991ba1084e55c802a824b04940894203aa321204a3b41fd8942192c10181fc842309dc1378275041a3d42104c20d0411083e3248764841b42240ed420984e209e47a64203906a234423341ff80665172099ce1d1c361d92024c133009221320f5c1eb0b6507f615780b483f70bdc1788a6a83270abc0c941f98c921d8412080ba8143212405041e58dc611820d2c1a51765078e0ba85cc829f0224225814e83bf1fdc40341dd8d661b0428340e38a2a518442280e283b7076c0ee827704d23d7a0eec1db1eae09b47b841db84d609e413a8f5882cb05944154005893a0012066c6c10d7214a2000c04529ae033400088188207014425781028217042ca0d41cf8d661f520dbc1b71611035606a8ac8836f184458341a5974218445ce40d581aa2ada0ccc2b30327192c5854191811a0c741f894cc831f181c0d3418d8ed624b449a86510f5208ac1c380d8831701fc9314187850e0a3405d41558112062a0a9d4991ff605520a7d49d09d64df2095c40707b60eb208bc79f0e162b4c12b848725460964140818d022e1d7409584d7247614b425c80f90e4241da08bd2a304ae0a0412c84870f3e1c2c56981530b5208a40a78175022e061c296418d82a2083c09585b2803f011c40b801e83131ed4214402181d209a48c1802080bb017410c418780ba08b20c2c05d29c5060e02e81e482f701741c6417780ba0afa0b7c05d05dd056e02e818682a701740ed414b80ba0cf20a4c05d0909050e02e9406828301748a4413f80ba405a09ec05d0b4504ee02e81a4826f0174413412f80ba432a096c05d128104ae02e91de825301748f1412780ba477208ec05d12d5046602e9112822f0174269411380ba4302080c05d20e903ee02e906e805f) (ReplayFast.packedGroup 6 0x2542578135015200bc06880aa812b041c322868b0d721b043af8179051a0e9c08180fb012a18c2032c023038e0192056c2691bd209d46f540658046001c22d86b90d821b0c359864900ca07440dd82cd015a018c2e28cc1046a020425d82630c16090418a880305c902b603282b9004601940e8817b015a1b0c35982cd016b514414840ad8d861acc0e882cd03761d8432481a3015a13042da80d900430c6401040ad8d66191434586b90e62077c02d8dbd1b6a10b46dd40998d861acc164800708b60aba032c1d30047008c03281b5039607c4934406580ca005401187610c920264938824101ae29cc15c409980ca008c3e983fd14e6271a032c0230eaa1d7c3b0875b0e9e0264032817b036a072c0f880ad03c64cfc09440ad8d861acc0e582cd0ec2191434580a701ae0c8a04cc02300ca02b40f18099014e08a405b8338814f1d84324821f0489026601180ad0d661ae404c872f04c6029c032817b0d861d8406b82c906460b8415c818101961732056c80b014f019415c806502f6008c05382b3045202dc0df94ab0249029e359876101ae1b0c1a0409980ca008c32284bb06920ae2032c0230132019401180a7015a07540e08362815b008c35c86b30302202c13185ce814f07541728099a4e20592032c4cd00471b0c3b086b30c92019401181b503960b340f8804301a60914460807d042a064c21b80071c62357471e80a71ba501f63229345064a1a42021c761015a0acc06b402380ca0ae4086806503b6008c00c8761002a0acc06b8609074250f4a1d854d29e2143c02181bf0521010e16f80b1000e116c32286490086564c04c805b98b20a4c703404386ba0dc41b780132892010c05a8d30804701943b0810d002a01f40ed82b301ae18240bd86b30d721cbc15987550ec2191432483a1287a088c4049379018a008c15f817302a6016a0edc015069d043603282b9021a019436186b303b606fc18482cd056607f412f41db821a019403e81d70d721acc403880b0e5e13fc1ac860a821b01943b0810d01a64ba40b6c8c10241043603e806502f619141a4805f0ebe1b0c403834f02da4b8c87981bf0c16153c055407d8d721acc1ab86b30d7219143458731033e01e403e8353036a072c0f8821a80cb0d541b5837300320b7c0ea81cd01d202c40e087d3000e00dc361876103be202c1e9835f0c16137c2a3854901060d8c12481db03d2019441288db22ca0db40868dc51a1624f46aa410d85be001c2238f210b4215ec08641f78c8a04e41778e3c810703a4058800708b61b0c359823903ee0b2c10c832d00620994a248083073a15021b1c6c30ec21acc165836286e71f4c35c86b30e5e202a1b6cd192936367a1b5c3550fa6017c1b2c35f05790d8e05d86c30ec2077c1fa435f900e0d6631380aa86ab1ae4359835506af1cb40f04355839a0d4e32284c70d1502963b080bb01490b56a288179223208ac09a82d5024d0d46a2882b884471acc35c872f0d860b34003845b042a086421d822285f70bec74b41e1800e116c228830303c105b636186b3059a1d84324816d01a6091418c827e82db1b0c35982cd0d720d3c39782b302da088a1a7c7610c92068c1a6c0d728550d2e14487550ebe1d843ad874f25d64b6409443278e560292181c64509b60d2a151c23905c9087e15980d2810f035c19387610c924b7406b8645055202dc092966911820a8c4ce821e80ff01fc043868c80f7453c181807b010d002e6e58e971d5e002c6a5422383ba001c22d864508a609b472e822318a10d161a2823e843f36ec004821e8697191426e4347800e2a7c559845f159d0d164e98e72855b001c13694151abd005e72c8e131c6e37dc6f08d6b1b520ab400b43438332396a1a0c2c9064d0cfe72c8e37086e384a13fc76101a608f40ee800708b6380c6af8dd51a2e114c13f8e20834b06940db83dd06f106660038eaf1a4a06646f1431f83ba182a175ce151c7610c473641f18eaa1d6c0f8412d8d861acc16583e31615044e3aa86c10d8619248e88113024a04b417581ed00dd07c60f881ed047509e618f800684c3001c01b801302be20948b2826100ee10e468a426d800e37543258e5c84d709ac13c826d1bd509ae71e826b1bf501de0038e511a2e01dc6ce433d8b6e36f46dc842b1b75093e0bd85e511821d8405d8007006e004c0af837d024a167405b919f0632442c6dd8d5f1b3a213412740b981720ce60df8124866f05ec18c4335a8a20744199c22b0663001c7308eb31a5206646f3432f9cc235c419b8de6864f0c647304323842a0c640c942d7800e2e4c3018b8285630ab41588d0c85771924323860b027a075a138c3db1cc105963aa875f0eb619243a782d7041d0436003845b021a08740b2416982c605a46ae40a1800e373474c8de71ae236bc720827101420aea172c6c30d660b2c003845b05c90c166e68d71043a36ba17dc4eb1a4d0bd61d181e884d309ac1348dfe855f36c4273845916150a4610a81930876097a142c2890e520c12010c007006e39546ce82911a2e37547018ded093e0abc023802084bf08ac17d800684731d543af875b0e9e0a1419f820e8327001c68b8dd5032639720fec1bf042a002417a81fd0d821924323860b047204f412f806d00ce153217ac1bf042a002417a81fd89be10ec0fe42f58c92191c30582f50279)))) (q (q (ReplayFast.packedGroup 6 0x3acc160800902d2128401a4033802a1b0400c875f06b6001c22d86b304a500c607b80a0804700541548003056e002c00c87550d821d7c3b0875b0c8a1d3c011835b03820fe41d182672cd250ec8cf80b100260324022860b23ca137c12e909f0092342a011c3f92855002e001864925ba075400588c10ec2035c090400b8ec21d3c3af80190eaa06fc01681d50006002c27f80950c15002e00c800303aa06fc018864925ba008c3b080d70c8a59a488c80b9024a056498780850272002a018c7610e9e1d7c00c8755037e00b4001864925ba0754361801512ba182a011c76101ae19148c3832f0241000e36186b300fe000c01182cd014e0a42011c0030572000c00c87550ebe1b0c3b0874f037e00b401180ab014d008e36186b300060b2435c807f00461cbc27f80ff0ec2035c04c80190c8a50ec170824307421d7c00c8755000603241b8805a8047008c001876101ae1b0c35982c9037e00643aa86b9101620241d086090ffe0dc410181fa800701bc3248031048a0cb403f82492892059400181d501d2070436080190ebe0d6c01187d31016182c93884df04ae046c047825d03d201e46c88d551b8a0c2c0194079844207fc116406f80461f4c40380310006006435c807f0ec202ec200940303ed00c600181d503821b0400c875f06b61acc03f80230fa6202c3aa86c30eb61d3c15483f90596083c844820901d2001c22d860b24e2137c12b811b011e09740f4909f0a0a02d2001c1d501d2070435986b900fe006401187d310161cbc003845b0eaa1b04361864704720b2c10c8807046e021c19683ef010606e49759449010201e404d8201029a000c03793770a9a02c426f803081370dc421040838eaa00643af86b30d7201fc01187d310161cbc0e081d50eb608ec04d85b301f21b0c11c82cb100e021c1f786c106b6182c2e284df0a8e020a043c6b90802500c1d0407f80fe02a432486c30d660b340d18086815301fc00c87550ebe1b0c3b086490e9e06fc01680a9034602ae00a820a815301fc043c2b90ec20d3203fc02300be0064360875f06b60af2011c6b90d66008c03f80870e5a032c053822901fe13fca1b81e0810f1d3c3aa875f0ec213040998e61086e390203fc07f03aa0a8c4e3407f80461d84260819f030e0a1c0ea80778d861acc16582c105ce2b8a011c6b90d661cc41414019804601dc00c81c7039a06d40e581f1005e4c4c2f2822b01ee0cc200cc07f004601dc017801903a60a92017c72901e600543049124803301fc01185e500ee03dc017833300fe008c2f286b30e9e00bc3eb80a500ee03dc00c825d05ea1ae40df824f010e167c09d40878bca029438794130236001c01b845b1b9a390475984f300120b1c342402f838207540118087005e008c03f85e50ec202ec054800708b6390422882c48153008c03b80f700fe35c43248645133a09ac0e081d50032097417a800708b60df4a8681271b9a34a422880df0461021e03f80230bca02940e081d50eaa1ae43b0920b0656021c3fd837f0689021e011807f0bca029417e81c10ec2482c0ea80770152021c2108ec901e9021e0ea81c101521d84905802303c20bf404340a98eaa1d7c3b0875b0e9e081c1028128810f008c03b80f700fe504c0f081c103aa10841be950d024e0514145834680ff008c03b80f700fe02540798335010d0256359874f0151021e011807700ca01fc0bd828901ee001c22d80f3010e075c15d85e700ba02540f0828b077a0e7421082dc812b51b404a4087804601dc0798065016201fc0bd80f7003209743b0864925ba06fc043407f80ee008c0e981d5038202ac1fe807e81570e8c03282b701ee0064003845b0c8a03cc279845109fa327a03fc3a30eaa1d843ad83a12cd20e1411d8521040e47ba03bc077039a072c0e38023036a07c498985e5045613e203bc0230156005415a876100fe031406c86450d661d3c3eb918702f6001c22d83b301a207440dd909104be0df42ce826b008a0cf40098007006e057c412916500ee206442f87f7084a081c0938261087204241ec8d9b02aa3452068c0230156005415a807f018a18243b080d911820b5a062c0ab002a008c14480c503a206ec0bc9119026a4b6409340c580fe02ac011801505120aaca1e8300815702ac03f802301a203140ef833c81a7001c22d876101b208ac18c826d08a609f471040d1800e116c322918701a2074411a825128463a62068c7610bca034c0b640cb9d66001c22d87610c8a13cc06b832f176d02ae011807f02f602ac0e881bb05a902ae32480ab25ba0c240eb40ab815603140ef82890eaa1d843a792ef01ae59a41d18384818b1ae4359872b013e3aca055c645230e088412d8271182901fe011800708b61b0435981d5077e02ac00a87d307fa01fc88c80b7800e116c01582d708320942055c0230156074c15b81c101420d943b080bb0d721acc19340a18c8a461c1108a13014102ae0e081d50046074c05583f906ca01ea05acd0b1a123414004821c81570e8c14487550d721d843ad86b328560e84b34823b070a077c39594548153005414287d6812b08f41984065820a12dc0a0402f8eaa1d6ca55927125b208ea011c02300ca07440e981c7005e0ae400a80b4805f008c0e980650d661d3c3eb81c703a2181c322868b00be0bcc15c86490c8a191c9f483492856) (q (ReplayFast.packedGroup 6 0x14001800d000205fc00387550d721d7c359948724e2173c2e2815b0aea098c2c38e891d2644cc02e81eb1b52201c07182f91a8e07c4063400d899a000c04f8ea8800b0004001800708b600141198211038606c40e4800f001900160018645000a00ba008c0030066514419f4005800600040038005038a070c69180111d2613ac1284011800603dc260833e800b199c0018e9b000e1acc3228d6b0af6059c0088d230032017c8c38e931c2613ac0028c3b007e09bc0d384491879004600082f90392006432291870006201c19f83f300021d543b086450c92418c1a492e300aa107c0f682be801f000c07b84c1033e16d41438016801b000c754800708b6084411984df1d36000436086b30c8a191c6b580250af6059c0f282d91d1200643948011007205bc0498028801313ac0758c5b293900063228009009e01440fa80010afe28ea000c0090c8a0bb400481f500a20974026801300ce013c020806d0006001c01b845b0d823aa46c6802d02ba00042879159001a33e2000c1f5009a36340258d4b02ba013c6fd80031d52014412e801300d20104035800729ba349c006800106ba0d841d38e3c8013000c003845b0c92003c0188035046612dc0618cc1001249c42e78d5507fe09040c0857d1b9607e41b38a17172900260018035000e116c19480c3001e08cc25b821100621acc324874f001249c42e78667048206040ba81f9024a06140de87dd11820c6415640098012001c93885cf07fe05d46b78d8d0afa420a01ac0350087191409c40358062003c00185c5290e49c41ff8dcb006a3a5c25b83690b9e41040c09177039e022c76a4035800e13a412840338006001c22d82a1025900c6001800f0c8a49c41ff802f82723aa2007c6450272003a008c003000e0c0c008872904ee384a007c00f0006001c01b8ea91b963a7c004849f0aee05ac6498a1302ee007414e939919f21924132822f0482379200ec02b0c8a32543c28c9300061acc00a81a716064ebc090400f8006001c22d86450c8e1a2c00784df0466151c0f2805f01ee13042da848b023602b40158027192a3174747844b002211d400481571b89003e001800f00be07ba007c003000e094400784e5003a03ba007c00304a20c3c32280070c8e371c74d8e93001205ac270801d001e528425782270b0e12fc1a48df704d2047a00ec6450056009c64a82510d16000c359874f002a1f7404b8b0307ee143411f81471829003e0018dc71d3605ac004800f0056009c0018c9b000e324c22e8dc71d3605ac744805709d6348c3b58195003a447c8ca8c86805b012c02880cd0006001c22d823303ea3a5c6a584e905b627ba012c6450d16000c0038e9b1d5235ac2bd830280470c0c75940199d5a000e001806900da173c001800b83ea0144026864501fa2894176807480071d543af87610d6619143a780190006002c0e881d3037605ec01680230fae18248c3802f002a1d5401285a7004308fc3228020804b001c04f82fb04a1008e3b0874f0ebe00643aa8003037600b40e981d10016008c03180f301ee1d5435c87f90506009407b828928a20a9c11581610685008e00181d100450096a09802a8017000c0e3800300160744012400b8016005400180190eaa191434585a7047e182430381d302f6008601580270a1a30541288c871606096464a400b8006071c0108003001600960e983510d861acc16682908043002c011805f0041008e3b0874f0ebe00643aa8003037600b418f402180161b0c359800303a60b3432481a30c8a1a2c0bd81bb0d721d84171873101b216d4031802080170744001c6b30e9e000c0058023002a072c30481cd036a1f5c1558033005e02da011c00b0006008c01881cd036a05ec01985e5004a03cc01a4033823a4c4c1d192e3026219b409b40318046002c00180190eaa1d7c3b0874f01ee07740da802d0c15002e00180190ec2002c0188015039600cc053821501ae064c15881990c0e010c4608ae2808700543aa86b90ec205f402183a1287a04c40808151115a06da019c003001600c40e586b30e9e1f5c00a80190eaa1d8432286490d16068c0ed807d00be169c06b88c104fe085c09880e102f608fca5382eb15c606941e682d3042500c600586c30ec21acc01182cd0062029c10a80d7066e064a018c00b0d861acc01182cd00061d8432481a301ae00c402f9401066e09fa018c00b0ec21b0c3598023059a19240d180d70c8a1a2c17180768047072c001400b839a000e00c8003001600c40118033002a0aac15a86450272286c090403583ba034a019c0190006002c01186490c8e075c09e805d006603cc0ee82ba806700c401286b90eaa1fe40188007006e3ac46e68d711d6634a406a800902c612842c3833328da0ad419682a9269621540b8810b1bfa06e46c740258bca0cca011c6c100321d7c1ad8003056e008c00580310c8a19244ce8025005e0af2012c007006e37347598dfd050200240b484a110e605c2011c02300060adc00c800b00621d543b081c106960e8c8cf802507fa0e84b348384804b1d5435c87ff000e201c03d8dcd1d6637f403280090942011c01283048063001c22d87550d721b043af8645099603dc25f81dd095e00ac0138c9504a216a4293832118fe11d462e402380060adc00580070552008c0e08031006600bc052832b1b9a) (ReplayFast.packedGroup 5 0xe0088c9d0622284c1eb840900561dbc1c987830006001c33f810f113623144b7960d067610fc3d4811104de03b4253837a80232aac008831103ce326c1ef939f12fe414412a8b4480230f5c01580150726325c38288010bba2f5c0088c5d0c5e48dc5a280e51929004640087050bba2f5c202824718fe1e1c37083930ede0f5c18887b7168a0954380809d117222dc64a9093115224d43cb801100e6199c64987ad0b12006a00cc01d18ba079c00c8b44803b0f6c00f897f203a4144893801d15562f5c3a084810336327200fc1e70f89007689383bb15562f5c2048481193900661ed829502561ce439e80bf05350056006802b004e005a006c02b004e1c3c0068019182a0074015802707fa04841c98014803b00ac013848118ba079c64d80550ed2189c643812b059d00661fb819710164b0a006c02b004e43dc60a841f1926006400681a1190d00665078c9b01b62d12006c02b192619d431e90f7182a1edc2408c5d083e0d740f3800d2a2a31fc3c3855d05862e4cb03831b04a206344ac80c0801b3174264802b192619d431e87b70e1e079c5078c950d161e1400686092c0e04841c983d7235e0b0c00f85d51fc5003601586750f6e1bcc38782510a9614c40068ff3075e3f6200bcbd70056079c20282cf02860a541788c950f2e1c24073897700c2324a00ad1af1689004e177802b004e1c3c00983f7159a2aec09083a116064694769401385de00ac013844105a202bc64940118e06465c183872c801f17dc8c4400d8c7a19d44a3400b894e02ca004c40d081e2c72000c0010769001e1eb81a8800b102c13d400387ae09ca000c00100da01a42e7800b0003000400180070d661d3c002800902fe003400787dd05f207140d9948724e2173c021815b0aea124c6b78e971a4e3a346d6857d029d003e000800902fe15d40018177000a001c22d823322ed0036000903100130004001800708b61b04359874f02ee003c00480150fba0fdc17c80970a160082004c00f001a0024002800302ee0004003845b0d821acc322864722ee137c10881e503620b6409c80071d3e35bc6d68e8d02ce4ab2007c005001a09e40018001000e116c36086b30e9e0c0c008800f0fba0be40d9850b0316044c2a5400f9016003a008c00d000a09e40018177000e116c119801d22ed003e0068009000a09e4011400d800605dc0028001000e116c05140098cce001413c801d000a000c0bb8001000e116c3b0864922ee0a741198211034613040e480cf02d900160008003000e116c36086b3000a133475484a1001a1c3c00c800f038a06bc0e18da90a16348c008808901160024749400f8032))) (q (q (ReplayFast.packedGroup 4 0x2e0008c15063a02345558197142a0fbc5a282ff17ae1e3c0029551160620741268c95029231fc00486ff0fda264448b8995044a0a3c0f3844d017e17dc39c819108d2326a002c60d001a321c308861318fe31745558001182a01c45eb8197168a1bfc86f89951326424c454800719360fdc9c783c9192a00f40028b932a9e2c0a003cb451556000460a807117ae437c4c8881b082e065c37f81e70016553c58183e7000d002e0f3800a801b2aac5a286ff000230540f38a15029604fc0978c9b17ae00241ea83ef0f1e0244a94400b972602449ad400780561e0c0c14003801e30e2000c00300020eac10640018006000400b8c968007000c0008c97005619d464940039556000464b800317260eac0f3802b001a327428688090f0607cc01d8c9b05ee0c3458140018002001c64e8705002a0f6c0058b45052a004200ac7690055002e01581e726ae25fc8288985126a22a43b48bd706260a640ce84050d3601cc005926e80230064643935f1555001e00081e707b60162000cc9b00062e4c0468001193a0ff417940018056000c5c986e1075603c43c18b4500a626544c889170002063c6434001968a0a5437f840900062e4c0f380012c0e069c61c85f70312130c18b91890c7e46d462e860d192a045c63f40018aaa157400087a118fd) (ReplayFast.packedGroup 3 0x2e4c0028b450dfe079c14f957517ae0f943c787348013000460a8aab0006065c5c98005168a1bfc0f38a0f14261c645eb878f082e1fb44ca8993132222a448b800916060fec08a8c390bee130c0d591890bbe092c3a1855f0ac2062414b845680132d140018b93024600aa001c00515562d1437f8001182a079c50a808d063a065c1f782ff044a55440048bd7051e2c0c3c7881d0fda09344ca8991192a22248498917029206b463f800f190e157400580111936581c001819080230ba40ec83e72c41003e0028aab0002305417f8009168a1bfc5eb878f0fda264440d955116060fbc0cb8a150296046464d85f70f91)) (q (ReplayFast.packedGroup 2 0x32740028b0315762aaa002c0050006327400083c71829001664d802b168a03744c38889172647646494003968a000460a81e7142a1bfc555800500062e4c0038c870296003464d86210122002c63f8b030f1a02f2003c0091936002c581800301222d1437f840f08d2001c642400b800602440008c151556) (ReplayFast.packedGroup 1 0x442000460a8003193a0014555841d07ee1c641cd8013192d00160008c150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43176 : (runProg 6 (evenMask 217) (s43176,get4 s43176 0) p43176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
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
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h48 h64 h78 h87 h96 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43176 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3292,(R Z7796 u64 64),(R u1 Z4 1)⟩,⟨Z748,(R (R Z4527 u48 48) u112 112),Z748,Z748⟩,⟨(R Z1548 u96 96),Z5504,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6453,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3505,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R (R Z4942 u15 15) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1799,(R (R Z5755 u106 106) u114 114),Z1799,Z1799⟩,⟨Z2684,Z6622,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z377 68),Z3712,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5149 u106 106),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1968,Z5947,Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R Z7171 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3874,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,Z5355,Z1390,Z1390⟩,⟨Z2159,Z6202,Z2159,Z2159⟩,⟨Z2999,Z7654,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z4594 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5564,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2440,Z6494,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z218 65),Z3568,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),(R (R Z5775 u106 106) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z6685 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3746,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5215 u48 48) u87 87) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2012,Z6010,Z2012,Z2012⟩,⟨Z2897,Z7429,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4094 u15 15) u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5390 u48 48) u112 112),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2224,Z6262,Z2224,Z2224⟩,⟨(R u121 Z3041 121),Z7694,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨(R Z913 u114 114),(R (R Z4659 u48 48) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5680 u48 48) u112 112),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z270,Z3603,Z270,Z270⟩,⟨Z1114,(R (R (R Z5037 u15 15) u48 48) u112 112),Z1114,Z1114⟩,⟨(R u53 Z1877 53),(R Z5811 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2747 117),(R Z6847 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,Z3787,Z517,Z517⟩,⟨Z1326,(R Z5264 u87 87),Z1326,Z1326⟩,⟨Z2059,Z6074,Z2059,Z2059⟩,⟨(R u57 Z2922 57),(R Z7482 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z688 78),(R (R (R Z4227 u48 48) u87 87) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1472,Z5422,Z1472,Z1472⟩,⟨(R Z2267 u48 48),Z6322,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3158,Z7736,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3443,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z968 u87 87),(R (R Z4683 u114 114) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1734,(R Z5715 u106 106),Z1734,Z1734⟩,⟨Z2660,(R Z6566 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z339 4),Z3647,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1151,Z5080,Z1151,Z1151⟩,⟨Z1925,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1925,Z1925⟩,⟨(R u117 Z2781 117),(R Z7000 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3833,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5298 u87 87) u114 114),Z1349,Z1349⟩,⟨(R u57 Z2102 57),Z6134,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2943 121),Z7593,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4346 u114 114),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1509,(R (R Z5474 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2320,Z6386,Z2320,Z2320⟩,⟨Z3230,(R Z7762 u64 64),Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7845 u64 64),(R u1 Z10 1)⟩,⟨Z752,(R Z4557 u106 106),Z752,Z752⟩,⟨(R u32 Z1557 32),Z5530,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2394 78),Z6462,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u1 Z180 1),Z3531,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),(R Z4948 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,(R (R Z5762 u106 106) u114 114),Z1813,Z1813⟩,⟨Z2699,Z6638,Z2699,Z2699⟩⟩,⟨⟨Z387,Z3721,Z387,Z387⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5165 u48 48) u112 112),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1974,Z5966,Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R Z7286 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,⟨(R u32 Z1395 32),(R Z5367 u114 114),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2193,Z6218,Z2193,Z2193⟩,⟨(R u57 Z3003 57),Z7662,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z4602,Z859,Z859⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5569 u48 48) u112 112) u124 124),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2444,Z6502,Z2444,Z2444⟩⟩,⟨⟨Z238,Z3575,Z238,Z238⟩,⟨Z1076,(R (R Z5013 u15 15) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1848 68),(R (R Z5780 u106 106) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6694,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,⟨(R u121 Z1279 121),(R Z5220 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2026,(R Z6026 u64 64),Z2026,Z2026⟩,⟨Z2905,Z7445,Z2905,Z2905⟩⟩,⟨⟨Z641,Z4126,Z641,Z641⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5397 u48 48) u112 112) u114 114),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2236,Z6278,Z2236,Z2236⟩,⟨(R Z3074 u64 64),(R Z7704 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3413,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z922,(R (R (R Z4663 u48 48) u112 112) u124 124),Z922,Z922⟩,⟨Z1659,(R (R (R Z5690 u48 48) u112 112) u124 124),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6534,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z3616,Z291,Z291⟩,⟨Z1124,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1124,Z1124⟩,⟨(R u53 Z1885 53),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R Z6900 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z529,Z3803,Z529,Z529⟩,⟨Z1330,(R (R Z5275 u87 87) u106 106),Z1330,Z1330⟩,⟨Z2072,Z6090,Z2072,Z2072⟩,⟨(R u57 Z2929 57),Z7501,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4276 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1487,(R Z5444 u106 106),Z1487,Z1487⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6338,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R Z3182 u64 64),Z7743,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3470,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),(R Z4728 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1739,(R (R (R Z5732 u48 48) u112 112) u114 114),Z1739,Z1739⟩,⟨Z2667,Z6578,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z346 4),Z3674,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1184 32),(R (R Z5095 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1935,(R (R Z5848 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u117 Z2788 117),(R Z7021 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3840,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,Z5319,Z1364,Z1364⟩,⟨(R u121 Z2126 121),Z6150,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z7636,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z736,(R (R Z4394 u48 48) u112 112),Z736,Z736⟩,⟨Z1518,(R (R (R Z5488 u48 48) u112 112) u114 114),Z1518,Z1518⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨(R Z3234 u64 64),(R Z7768 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,(R Z7852 u64 64),(R u1 Z14 1)⟩,⟨Z757,(R (R (R Z4562 u48 48) u106 106) u112 112),Z757,Z757⟩,⟨Z1564,(R Z5539 u124 124),Z1564,Z1564⟩,⟨Z2413,Z6474,Z2413,Z2413⟩⟩,⟨⟨(R u1 Z193 1),Z3540,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u53 Z1027 53),(R Z4962 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1817,(R Z5766 u106 106),Z1817,Z1817⟩,⟨(R (R Z2716 u114 114) u124 124),Z6654,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3729,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1981,Z5982,Z1981,Z1981⟩,⟨Z2878,(R Z7352 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3882,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1405 32),(R Z5374 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2200,Z6234,Z2200,Z2200⟩,⟨(R u57 Z3013 57),Z7683,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3372,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z882,(R (R Z4624 u48 48) u112 112),Z882,Z882⟩,⟨(R u32 Z1611 32),(R Z5575 u114 114),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2448 u112 112),Z6514,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z251,Z3585,Z251,Z251⟩,⟨Z1090,(R (R Z5017 u15 15) u106 106),Z1090,Z1090⟩,⟨(R u68 Z1857 68),(R (R Z5797 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),(R Z6706 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z464,Z3775,Z464,Z464⟩,⟨Z1299,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1299,Z1299⟩,⟨Z2033,Z6042,Z2033,Z2033⟩,⟨Z2909,(R Z7460 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4163 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1450,(R (R Z5401 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2240,Z6294,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7723,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3420,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z940,(R (R Z4667 u48 48) u112 112),Z940,Z940⟩,⟨(R u65 Z1694 65),(R Z5694 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,Z6546,Z2582,Z2582⟩⟩,⟨⟨Z322,Z3620,Z322,Z322⟩,⟨Z1128,(R Z5047 u15 15),Z1128,Z1128⟩,⟨(R u117 Z1907 117),(R (R Z5825 u114 114) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),(R Z6970 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z538,Z3809,Z538,Z538⟩,⟨Z1335,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1335,Z1335⟩,⟨(R Z2081 u112 112),Z6102,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2933 121),Z7520,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4288 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1498,(R Z5451 u124 124),Z1498,Z1498⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨Z3199,(R Z7747 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3488,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z984 4),(R (R Z4921 u15 15) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5737 u48 48) u112 112),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2672,(R Z6597 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z353 4),Z3689,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1191 32),Z5113,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1943,(R (R Z5852 u48 48) u112 112),Z1943,Z1943⟩,⟨(R u53 Z2808 53),Z7113,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3859,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1373,Z5323,Z1373,Z1373⟩,⟨Z2140,(R Z6166 u64 64),Z2140,Z2140⟩,⟨(R u57 Z2951 57),Z7641,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z740,(R (R Z4485 u48 48) u112 112),Z740,Z740⟩,⟨Z1533,(R (R Z5492 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2345,Z6422,Z2345,Z2345⟩,⟨Z3244,Z7782,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z786 78),(R (R Z4568 u106 106) u114 114),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1591,(R Z5549 u106 106),Z1591,Z1591⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z6489 u64 64),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3553,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z6670 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3737,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1256,(R (R Z5198 u87 87) u106 106),Z1256,Z1256⟩,⟨Z1995,Z5994,Z1995,Z1995⟩,⟨Z2891,(R Z7369 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z629 78),Z3886,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1418,(R Z5380 u106 106),Z1418,Z1418⟩,⟨Z2216,Z6249,Z2216,Z2216⟩,⟨(R u121 Z3037 121),Z7689,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3378,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z892,(R (R (R Z4652 u48 48) u112 112) u114 114),Z892,Z892⟩,⟨(R u32 Z1618 32),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2452 u112 112),Z6519,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3594,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1100,(R (R Z5030 u15 15) u114 114),Z1100,Z1100⟩,⟨(R u68 Z1863 68),(R (R Z5801 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6830,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3782,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1310,(R Z5260 u87 87),Z1310,Z1310⟩,⟨Z2053,Z6058,Z2053,Z2053⟩,⟨(R u57 Z2916 57),Z7472,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4198 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1464,(R (R Z5405 u114 114) u124 124),Z1464,Z1464⟩,⟨Z2256,Z6306,Z2256,Z2256⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7729 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z958,(R (R Z4671 u48 48) u112 112),Z958,Z958⟩,⟨Z1706,(R Z5699 u124 124),Z1706,Z1706⟩,⟨Z2635,Z6554,Z2635,Z2635⟩⟩,⟨⟨(R Z332 u87 87),Z3639,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1136,Z5074,Z1136,Z1136⟩,⟨(R u117 Z1914 117),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6983,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,Z3828,Z546,Z546⟩,⟨Z1339,(R (R (R Z5294 u48 48) u87 87) u112 112),Z1339,Z1339⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z7576,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4341 u48 48) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1502 32),(R (R Z5467 u106 106) u114 114),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3207,Z7757,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3495,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4931 u15 15) u87 87) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,(R Z5744 u124 124),Z1788,Z1788⟩,⟨Z2679,Z6606,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z367 68),Z3696,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R (R Z5141 u48 48) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1955,(R (R Z5857 u114 114) u124 124),Z1955,Z1955⟩,⟨(R u53 Z2818 53),(R Z7136 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3864,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1381,(R Z5330 u106 106),Z1381,Z1381⟩,⟨Z2149,Z6182,Z2149,Z2149⟩,⟨(R u57 Z2955 57),Z7646,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z744,Z4496,Z744,Z744⟩,⟨(R u78 Z1543 78),(R (R Z5496 u114 114) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2353,Z6438,Z2353,Z2353⟩,⟨Z3258,(R Z7790 u64 64),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3311 u112 112) u124 124),(R Z7811 u64 64),(R u1 Z5 1)⟩,⟨Z749,(R (R Z4528 u48 48) u112 112),Z749,Z749⟩,⟨Z1553,(R Z5522 u106 106),Z1553,Z1553⟩,⟨Z2382,Z6454,Z2382,Z2382⟩⟩,⟨⟨(R u68 Z174 68),Z3527,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,(R Z5756 u106 106),Z1802,Z1802⟩,⟨Z2690,(R Z6626 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z378 68),Z3713,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R (R Z5150 u48 48) u106 106) u112 112),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u117 Z2833 117),Z7238,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z595,Z3875,Z595,Z595⟩,⟨Z1391,(R (R Z5356 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2161,Z6206,Z2161,Z2161⟩,⟨(R u57 Z3000 57),Z7655,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z4595 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R (R Z5566 u48 48) u112 112) u114 114),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2441,Z6495,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z219 65),Z3570,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z5007 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z6686 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3749,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5217 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2014,Z6014,Z2014,Z2014⟩,⟨Z2902,Z7435,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4095 u15 15) u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5391 u114 114),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2230,Z6266,Z2230,Z2230⟩,⟨Z3060,(R Z7696 u64 64),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z914 u114 114),(R (R Z4660 u48 48) u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R (R Z5687 u48 48) u112 112) u114 114),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6531 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3613,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1116,(R (R (R Z5038 u15 15) u48 48) u112 112),Z1116,Z1116⟩,⟨(R u53 Z1879 53),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6851,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3789,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1327,(R (R Z5269 u87 87) u106 106),Z1327,Z1327⟩,⟨Z2062,Z6078,Z2062,Z2062⟩,⟨(R u57 Z2926 57),(R Z7485 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1473,(R (R Z5424 u48 48) u112 112),Z1473,Z1473⟩,⟨(R Z2268 u48 48),Z6326,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3179 u64 64),Z7737,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3445,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z969 u87 87),(R Z4692 u114 114),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1735,(R (R Z5718 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2661,(R Z6567 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z340 4),Z3649,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1153,(R (R Z5081 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1928,(R (R Z5845 u48 48) u112 112),Z1928,Z1928⟩,⟨(R u117 Z2782 117),Z7004,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3835,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1352,(R (R Z5304 u87 87) u124 124),Z1352,Z1352⟩,⟨(R u121 Z2121 121),Z6138,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R Z7629 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z733,Z4350,Z733,Z733⟩,⟨(R u32 Z1511 32),Z5476,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2321,Z6390,Z2321,Z2321⟩,⟨Z3231,Z7764,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7847 u64 64),(R u1 Z11 1)⟩,⟨Z753,(R Z4558 u106 106),Z753,Z753⟩,⟨(R u32 Z1558 32),Z5534,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6466,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3534,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),(R Z4954 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,(R Z5763 u106 106),Z1814,Z1814⟩,⟨(R (R Z2713 u114 114) u124 124),Z6642,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3725,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),(R (R (R Z5172 u48 48) u112 112) u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨(R u117 Z2844 117),(R Z7289 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3879,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1398,Z5368,Z1398,Z1398⟩,⟨Z2194,Z6222,Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z7673,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4621 u48 48) u112 112),Z864,Z864⟩,⟨(R u32 Z1607 32),(R (R Z5570 u48 48) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2445,Z6506,Z2445,Z2445⟩⟩,⟨⟨Z244,Z3577,Z244,Z244⟩,⟨Z1081,(R (R (R (R Z5014 u15 15) u48 48) u106 106) u112 112),Z1081,Z1081⟩,⟨(R u68 Z1851 68),(R (R Z5783 u106 106) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2734 53),(R Z6697 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z456,Z3756,Z456,Z456⟩,⟨(R u121 Z1280 121),(R (R Z5225 u87 87) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2027,Z6030,Z2027,Z2027⟩,⟨Z2906,Z7449,Z2906,Z2906⟩⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,⟨Z1447,(R (R Z5398 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2237,Z6282,Z2237,Z2237⟩,⟨(R Z3075 u64 64),Z7708,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3415,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z928,(R (R (R Z4664 u48 48) u112 112) u124 124),Z928,Z928⟩,⟨(R u1 Z1663 1),(R (R Z5691 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6535,Z2576,Z2576⟩⟩,⟨⟨(R Z302 u15 15),Z3617,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1125,(R (R Z5042 u15 15) u114 114),Z1125,Z1125⟩,⟨(R u117 Z1900 117),(R (R Z5821 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,(R Z6916 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z531,Z3805,Z531,Z531⟩,⟨Z1332,(R Z5277 u87 87),Z1332,Z1332⟩,⟨(R Z2077 u112 112),Z6094,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2930 121),Z7502,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4285 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1495,Z5446,Z1495,Z1495⟩,⟨(R (R Z2292 u106 106) u124 124),Z6342,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3183,Z7744,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3471,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z978 4),(R (R Z4904 u15 15) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),(R (R Z5734 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,Z6582,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z347 4),Z3675,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,(R Z5099 u124 124),Z1186,Z1186⟩,⟨Z1937,(R (R Z5849 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R Z7030 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3841,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1366,(R (R Z5320 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u121 Z2128 121),Z6154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z7638,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z737,(R (R Z4395 u48 48) u112 112),Z737,Z737⟩,⟨(R Z1525 u14 14),(R (R Z5489 u48 48) u112 112),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2334,Z6406,Z2334,Z2334⟩,⟨(R Z3235 u64 64),(R Z7775 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,(R (R (R Z4563 u48 48) u106 106) u112 112),Z758,Z758⟩,⟨Z1566,(R Z5543 u106 106),Z1566,Z1566⟩,⟨Z2415,Z6478,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z202 65),Z3542,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),(R (R Z4969 u15 15) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,(R (R (R (R Z5768 u48 48) u106 106) u112 112) u114 114),Z1818,Z1818⟩,⟨(R Z2717 u124 124),Z6658,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5176 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1982,Z5985,Z1982,Z1982⟩,⟨(R Z2880 u64 64),Z7354,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z3883,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1407 32),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2207,Z6238,Z2207,Z2207⟩,⟨(R u57 Z3014 57),(R Z7684 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3373,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z885,(R (R (R Z4649 u48 48) u112 112) u114 114),Z885,Z885⟩,⟨(R u32 Z1612 32),(R Z5585 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2449 u112 112),Z6515,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3589,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1093,(R (R (R Z5018 u15 15) u106 106) u124 124),Z1093,Z1093⟩,⟨(R u68 Z1859 68),(R (R Z5798 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),(R Z6710 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3776,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1300,(R (R Z5255 u87 87) u124 124),Z1300,Z1300⟩,⟨Z2046,Z6046,Z2046,Z2046⟩,⟨Z2910,Z7461,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4164 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1453,(R (R Z5402 u48 48) u112 112),Z1453,Z1453⟩,⟨Z2241,Z6298,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7726 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3422,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z941,(R (R Z4668 u48 48) u112 112),Z941,Z941⟩,⟨(R u65 Z1698 65),(R (R Z5695 u114 114) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6549,Z2585,Z2585⟩⟩,⟨⟨(R Z328 u87 87),Z3633,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1130,(R Z5058 u87 87),Z1130,Z1130⟩,⟨(R u117 Z1909 117),(R Z5836 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),Z6971,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z540,Z3823,Z540,Z540⟩,⟨Z1336,(R Z5287 u87 87),Z1336,Z1336⟩,⟨(R Z2082 u112 112),Z6106,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2934 121),(R Z7560 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4291 u114 114),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1499,(R (R Z5457 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2299,Z6358,Z2299,Z2299⟩,⟨Z3200,Z7750,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3489,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z986 4),(R (R Z4925 u15 15) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,(R (R Z5740 u114 114) u124 124),Z1765,Z1765⟩,⟨Z2675,(R Z6598 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z361 68),Z3690,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1193 32),(R Z5128 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1945,(R Z5853 u114 114),Z1945,Z1945⟩,⟨(R u53 Z2809 53),Z7118,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3860,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1374,(R Z5324 u124 124),Z1374,Z1374⟩,⟨Z2143,Z6170,Z2143,Z2143⟩,⟨(R u57 Z2952 57),(R Z7642 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z741,(R (R Z4486 u48 48) u112 112),Z741,Z741⟩,⟨(R u78 Z1534 78),(R (R Z5493 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2346,Z6426,Z2346,Z2346⟩,⟨Z3245,Z7785,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4572 u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1592,(R (R Z5552 u48 48) u112 112),Z1592,Z1592⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6490 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3563,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R (R Z4996 u15 15) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),Z6674,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3738,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1998,Z5998,Z1998,Z1998⟩,⟨Z2892,(R Z7391 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z631 78),Z3954,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1422,Z5382,Z1422,Z1422⟩,⟨Z2220,Z6250,Z2220,Z2220⟩,⟨(R u121 Z3038 121),Z7691,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3380,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z895,(R (R Z4656 u48 48) u112 112),Z895,Z895⟩,⟨(R u32 Z1620 32),(R (R Z5666 u106 106) u114 114),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2507,Z6522,Z2507,Z2507⟩⟩,⟨⟨Z264,Z3595,Z264,Z264⟩,⟨Z1102,(R Z5032 u15 15),Z1102,Z1102⟩,⟨(R u68 Z1864 68),(R Z5802 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z6834,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,⟨Z1311,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1311,Z1311⟩,⟨(R Z2054 u48 48),Z6062,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2917 57),Z7474,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4216 u87 87) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1469,Z5408,Z1469,Z1469⟩,⟨Z2258,Z6310,Z2258,Z2258⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7731 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z964 u87 87),(R (R Z4672 u48 48) u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1712,(R Z5702 u124 124),Z1712,Z1712⟩,⟨Z2639,Z6558,Z2639,Z2639⟩⟩,⟨⟨(R Z333 u87 87),Z3641,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1137,Z5076,Z1137,Z1137⟩,⟨(R u117 Z1917 117),(R (R (R Z5841 u48 48) u112 112) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6987,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3829,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,(R (R (R (R Z5295 u48 48) u87 87) u112 112) u124 124),Z1340,Z1340⟩,⟨(R u57 Z2093 57),Z6122,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2939 121),Z7578,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4342 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1504 32),(R Z5468 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2316,Z6374,Z2316,Z2316⟩,⟨Z3208,(R Z7758 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3498,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),(R (R Z4933 u15 15) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z5745,Z1789,Z1789⟩,⟨Z2680,Z6610,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z371 68),Z3707,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1205,(R Z5142 u114 114),Z1205,Z1205⟩,⟨Z1961,(R Z5870 u124 124),Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R Z7144 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3866,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1384,(R (R Z5333 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨(R u57 Z2956 57),Z7647,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z745,Z4524,Z745,Z745⟩,⟨Z1544,Z5499,Z1544,Z1544⟩,⟨Z2354,Z6442,Z2354,Z2354⟩,⟨Z3259,Z7791,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3312 u96 96) u124 124),(R Z7814 u64 64),(R u1 Z8 1)⟩,⟨Z750,Z4536,Z750,Z750⟩,⟨(R u32 Z1554 32),Z5524,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u78 Z2383 78),Z6457,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z175,Z3528,Z175,Z175⟩,⟨(R u68 Z1010 68),(R (R Z4946 u15 15) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R (R Z5758 u106 106) u124 124),Z1805,Z1805⟩,⟨Z2692,Z6630,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z379 68),Z3718,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1231 u87 87),(R Z5155 u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u117 Z2834 117),Z7243,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,⟨Z1393,(R Z5357 u114 114),Z1393,Z1393⟩,⟨Z2162,Z6210,Z2162,Z2162⟩,⟨(R u57 Z3001 57),Z7656,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z4596 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1602 u96 96),(R (R Z5567 u48 48) u112 112),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2442,Z6497,Z2442,Z2442⟩⟩,⟨⟨Z225,Z3572,Z225,Z225⟩,⟨(R u117 Z1069 117),(R (R Z5009 u15 15) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),(R (R Z5777 u106 106) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z6687 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z436,Z3750,Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5218 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2021,Z6018,Z2021,Z2021⟩,⟨Z2903,Z7439,Z2903,Z2903⟩⟩,⟨⟨Z638,(R (R (R Z4096 u15 15) u48 48) u112 112),Z638,Z638⟩,⟨(R Z1444 u124 124),Z5392,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2233,Z6270,Z2233,Z2233⟩,⟨Z3072,Z7700,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3390,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z915 u114 114),(R (R (R Z4661 u48 48) u112 112) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5688 u48 48) u112 112),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6532 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3614,Z277,Z277⟩,⟨Z1119,(R (R (R (R Z5039 u15 15) u48 48) u112 112) u124 124),Z1119,Z1119⟩,⟨(R u53 Z1881 53),(R (R Z5818 u48 48) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2749 117),(R Z6855 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z522,Z3799,Z522,Z522⟩,⟨Z1328,(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),Z1328,Z1328⟩,⟨Z2066,Z6082,Z2066,Z2066⟩,⟨(R u57 Z2927 57),(R Z7487 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4243 u87 87) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1475,(R Z5425 u114 114),Z1475,Z1475⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6330,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R Z3180 u64 64),(R Z7740 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3446,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z970,(R Z4725 u124 124),Z970,Z970⟩,⟨Z1736,(R (R Z5725 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2665,Z6570,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z341 4),Z3651,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1155,Z5086,Z1155,Z1155⟩,⟨Z1929,(R (R Z5846 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u117 Z2783 117),(R Z7008 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3837,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z5311 u87 87) u124 124),Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z6142,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),Z7633,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z734,Z4352,Z734,Z734⟩,⟨(R u32 Z1513 32),(R Z5478 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2322,Z6394,Z2322,Z2322⟩,⟨(R Z3232 u64 64),(R Z7765 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R Z7848 u64 64),(R u1 Z12 1)⟩,⟨Z754,(R Z4560 u106 106),Z754,Z754⟩,⟨(R u32 Z1560 32),(R (R Z5535 u48 48) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2401,Z6469,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z188 1),Z3536,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4959 u15 15) u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R Z5764 u106 106),Z1815,Z1815⟩,⟨(R (R Z2714 u114 114) u124 124),Z6646,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3726,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R (R Z5173 u48 48) u112 112),Z1235,Z1235⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨(R u117 Z2846 117),Z7343,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3880,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1400 32),(R Z5370 u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2196,Z6226,Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z7678,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R (R Z4622 u48 48) u112 112),Z875,Z875⟩,⟨(R u32 Z1608 32),(R (R Z5571 u48 48) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2446,Z6510,Z2446,Z2446⟩⟩,⟨⟨(R Z249 u14 14),Z3579,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1087,(R (R (R Z5015 u15 15) u106 106) u114 114),Z1087,Z1087⟩,⟨(R u68 Z1853 68),(R (R Z5789 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R Z6698 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3757,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R Z5227 u87 87),Z1288,Z1288⟩,⟨Z2029,Z6034,Z2029,Z2029⟩,⟨Z2907,Z7451,Z2907,Z2907⟩⟩,⟨⟨Z651,(R Z4152 u106 106),Z651,Z651⟩,⟨Z1448,(R (R Z5399 u48 48) u112 112),Z1448,Z1448⟩,⟨Z2238,Z6286,Z2238,Z2238⟩,⟨Z3076,(R Z7711 u64 64),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3417,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z935,(R (R Z4665 u48 48) u112 112),Z935,Z935⟩,⟨(R u65 Z1689 65),(R (R Z5692 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2580,Z6538,Z2580,Z2580⟩⟩,⟨⟨(R Z303 u15 15),Z3618,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1126,(R (R Z5043 u15 15) u114 114),Z1126,Z1126⟩,⟨(R u117 Z1903 117),(R (R Z5822 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),(R Z6945 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z532,Z3806,Z532,Z532⟩,⟨Z1333,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1333,Z1333⟩,⟨(R Z2078 u112 112),(R Z6098 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2931 121),Z7510,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4286 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1496,(R (R Z5447 u48 48) u112 112),Z1496,Z1496⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6346 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3196,Z7745,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3472,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z980 4),(R (R Z4911 u15 15) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z5735 u48 48) u112 112) u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2670,Z6590,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z351 4),Z3677,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1187 32),(R Z5105 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1939,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1939,Z1939⟩,⟨Z2806,(R Z7033 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z566 4),Z3854,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,(R Z5321 u114 114),Z1367,Z1367⟩,⟨(R Z2131 u106 106),Z6158,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2949 57),Z7639,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z738,(R (R Z4396 u48 48) u112 112),Z738,Z738⟩,⟨Z1531,(R (R Z5490 u48 48) u112 112),Z1531,Z1531⟩,⟨Z2342,Z6410,Z2342,Z2342⟩,⟨Z3237,Z7777,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3323,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z4564 u48 48) u106 106) u112 112),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1568,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1568,Z1568⟩,⟨Z2418,Z6482,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z206 65),Z3543,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6662,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z401 1),Z3733,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1253 57),(R (R Z5177 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R Z2881 u64 64),Z7357,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),Z3884,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1412 32),(R (R Z5376 u106 106) u114 114),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2210,Z6242,Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R Z7686 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3375,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,(R (R (R Z4650 u48 48) u112 112) u114 114),Z887,Z887⟩,⟨(R u32 Z1614 32),(R (R Z5656 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2450 u112 112),Z6517,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3591,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1097,(R (R (R Z5022 u15 15) u48 48) u112 112),Z1097,Z1097⟩,⟨(R u68 Z1860 68),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6730 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3778,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1302,(R (R Z5258 u87 87) u106 106),Z1302,Z1302⟩,⟨(R Z2051 u48 48),Z6050,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2911,Z7466,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z682 78),Z4175,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1455,(R Z5403 u114 114),Z1455,Z1455⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7727,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3424,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z942,(R (R Z4669 u48 48) u112 112),Z942,Z942⟩,⟨(R u65 Z1700 65),(R Z5696 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6550,Z2623,Z2623⟩⟩,⟨⟨Z329,Z3635,Z329,Z329⟩,⟨Z1134,(R (R Z5063 u87 87) u106 106),Z1134,Z1134⟩,⟨(R u117 Z1911 117),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),(R Z6981 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z541,Z3826,Z541,Z541⟩,⟨Z1337,(R (R (R (R Z5292 u48 48) u87 87) u112 112) u114 114),Z1337,Z1337⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z7566 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4295,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1500,(R Z5465 u106 106),Z1500,Z1500⟩,⟨Z2302,Z6362,Z2302,Z2302⟩,⟨Z3205,(R Z7753 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3491,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R Z5741 u114 114),Z1782,Z1782⟩,⟨Z2677,(R Z6600 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z365 68),Z3691,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1196 32),(R (R Z5131 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1948,(R (R Z5854 u114 114) u124 124),Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z7123,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3861,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1375,Z5325,Z1375,Z1375⟩,⟨Z2145,Z6174,Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z7643,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z742,(R (R Z4487 u48 48) u112 112),Z742,Z742⟩,⟨Z1535,(R Z5494 u114 114),Z1535,Z1535⟩,⟨Z2347,Z6430,Z2347,Z2347⟩,⟨Z3246,(R Z7786 u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z4579 u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,(R (R Z5559 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2438,(R Z6492 u64 64),Z2438,Z2438⟩⟩,⟨⟨(R u65 Z213 65),Z3564,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R Z4998 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6678,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3739,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R Z5212 u87 87) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2008,Z6002,Z2008,Z2008⟩,⟨Z2894,(R Z7394 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z632 78),(R Z3963 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1423,(R (R Z5383 u48 48) u112 112),Z1423,Z1423⟩,⟨Z2221,Z6254,Z2221,Z2221⟩,⟨(R u121 Z3039 121),Z7692,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3382,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,(R (R Z4657 u48 48) u112 112),Z901,Z901⟩,⟨(R u32 Z1623 32),(R Z5670 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3596,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1103,(R (R Z5033 u15 15) u124 124),Z1103,Z1103⟩,⟨Z1871,(R (R Z5804 u114 114) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6838 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3784,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1317,(R (R Z5262 u87 87) u114 114),Z1317,Z1317⟩,⟨(R Z2055 u48 48),Z6066,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2918 57),Z7477,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4225 u48 48) u87 87) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1470,(R Z5409 u124 124),Z1470,Z1470⟩,⟨(R Z2264 u48 48),Z6314,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7733,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z966 u87 87),(R Z4674 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1718,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1718,Z1718⟩,⟨Z2649,Z6562,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3642,Z334,Z334⟩,⟨Z1146,Z5077,Z1146,Z1146⟩,⟨Z1919,(R (R (R Z5842 u48 48) u112 112) u114 114),Z1919,Z1919⟩,⟨(R u53 Z2762 53),(R Z6991 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3830,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1341,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z7579,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4343 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1505,(R (R Z5470 u106 106) u124 124),Z1505,Z1505⟩,⟨Z2318,Z6378,Z2318,Z2318⟩,⟨Z3209,Z7759,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3500,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4934 u15 15) u87 87) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1793,(R Z5753 u106 106),Z1793,Z1793⟩,⟨Z2681,Z6614,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z372 68),Z3708,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1221,Z5143,Z1221,Z1221⟩,⟨Z1963,(R Z5872 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2820 53),(R Z7166 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3868,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1387,Z5338,Z1387,Z1387⟩,⟨Z2154,Z6190,Z2154,Z2154⟩,⟨(R u121 Z2979 121),Z7650,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z746,(R (R Z4525 u48 48) u112 112),Z746,Z746⟩,⟨(R u78 Z1545 78),(R Z5500 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2356,(R Z6446 u64 64),Z2356,Z2356⟩,⟨Z3260,(R Z7793 u64 64),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7816 u64 64),(R u1 Z9 1)⟩,⟨Z751,Z4548,Z751,Z751⟩,⟨(R u32 Z1555 32),(R (R Z5525 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2384 78),Z6458,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u1 Z176 1),Z3530,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R Z4947 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1808,Z1808⟩,⟨Z2698,Z6634,Z2698,Z2698⟩⟩,⟨⟨Z384,Z3719,Z384,Z384⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5158 u48 48) u112 112),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨(R u117 Z2835 117),(R Z7256 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨Z1394,(R (R Z5366 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z7659 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4600 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5568 u48 48) u112 112),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2443,Z6498,Z2443,Z2443⟩⟩,⟨⟨Z228,Z3574,Z228,Z228⟩,⟨(R Z1070 u87 87),(R Z5010 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1838 4),(R Z5779 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z6690,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,Z3752,Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5219 u87 87) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2024,Z6022,Z2024,Z2024⟩,⟨Z2904,(R Z7443 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z640,(R Z4104 u15 15),Z640,Z640⟩,⟨(R (R Z1445 u96 96) u124 124),Z5393,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2235,Z6274,Z2235,Z2235⟩,⟨(R Z3073 u64 64),Z7701,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3412,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,(R (R (R Z4662 u48 48) u112 112) u124 124),Z917,Z917⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5689 u48 48) u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6533,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z281,Z3615,Z281,Z281⟩,⟨Z1123,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1123,Z1123⟩,⟨(R u53 Z1883 53),(R (R Z5819 u48 48) u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2751 117),(R Z6877 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z526,Z3801,Z526,Z526⟩,⟨Z1329,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1329,Z1329⟩,⟨Z2068,Z6086,Z2068,Z2068⟩,⟨(R u57 Z2928 57),(R Z7488 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4275 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1476,(R Z5428 u124 124),Z1476,Z1476⟩,⟨(R (R Z2290 u106 106) u112 112),Z6334,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3181 u64 64),Z7742,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3469,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),(R Z4727 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1738,(R Z5729 u124 124),Z1738,Z1738⟩,⟨Z2666,Z6577,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3671,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,(R Z5092 u106 106),Z1182,Z1182⟩,⟨Z1933,(R (R (R Z5847 u48 48) u112 112) u124 124),Z1933,Z1933⟩,⟨(R u117 Z2787 117),(R Z7015 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3839,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1363,(R Z5317 u106 106),Z1363,Z1363⟩,⟨(R u121 Z2125 121),Z6146,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,Z7634,Z2946,Z2946⟩⟩,⟨⟨Z735,(R (R Z4393 u48 48) u112 112),Z735,Z735⟩,⟨(R u32 Z1515 32),(R (R Z5481 u48 48) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2325,(R Z6398 u64 64),Z2325,Z2325⟩,⟨(R Z3233 u64 64),(R Z7767 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3318,(R Z7851 u64 64),(R u1 Z13 1)⟩,⟨Z756,(R (R (R Z4561 u48 48) u106 106) u112 112),Z756,Z756⟩,⟨(R u32 Z1562 32),(R Z5536 u114 114),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2412,Z6470,Z2412,Z2412⟩⟩,⟨⟨(R u1 Z192 1),Z3538,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1023,(R (R Z4960 u15 15) u114 114),Z1023,Z1023⟩,⟨Z1816,(R (R Z5765 u106 106) u124 124),Z1816,Z1816⟩,⟨(R Z2715 u114 114),(R Z6650 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u1 Z395 1),Z3727,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),(R (R Z5174 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨Z2859,Z7348,Z2859,Z2859⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3881,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1401 32),Z5371,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2198,(R Z6230 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7681 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z877,(R (R Z4623 u48 48) u112 112),Z877,Z877⟩,⟨(R u32 Z1609 32),(R Z5572 u114 114),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2447,Z6513,Z2447,Z2447⟩⟩,⟨⟨(R Z250 u14 14),Z3581,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1088,(R (R Z5016 u15 15) u106 106),Z1088,Z1088⟩,⟨(R u68 Z1854 68),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6702,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3763,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1293,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1293,Z1293⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨Z2908,(R Z7452 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4161 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1449,(R (R (R Z5400 u48 48) u112 112) u124 124),Z1449,Z1449⟩,⟨Z2239,(R Z6290 u64 64),Z2239,Z2239⟩,⟨(R Z3078 u64 64),(R Z7722 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3418,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z938,(R (R Z4666 u48 48) u112 112),Z938,Z938⟩,⟨(R u65 Z1692 65),(R Z5693 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z6542,Z2581,Z2581⟩⟩,⟨⟨(R Z306 u15 15),Z3619,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1127,(R (R (R Z5044 u15 15) u114 114) u124 124),Z1127,Z1127⟩,⟨(R u117 Z1905 117),(R Z5823 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2755 53),(R Z6958 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z535,Z3808,Z535,Z535⟩,⟨Z1334,(R (R Z5282 u87 87) u124 124),Z1334,Z1334⟩,⟨(R Z2080 u112 112),(R Z6100 u64 64),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2932 121),Z7512,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4287 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1497,Z5449,Z1497,Z1497⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6350,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3197,Z7746,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3475,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4914 u15 15) u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5736 u48 48) u112 112),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2671,Z6594,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z352 4),Z3684,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1190 32),(R (R Z5108 u48 48) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1942,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1942,Z1942⟩,⟨(R u53 Z2807 53),(R Z7036 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3858,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1372,Z5322,Z1372,Z1372⟩,⟨Z2137,Z6162,Z2137,Z2137⟩,⟨(R u57 Z2950 57),Z7640,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,Z4472,Z739,Z739⟩,⟨(R u78 Z1532 78),(R (R (R Z5491 u48 48) u112 112) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨Z3243,(R Z7781 u64 64),Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z785 78),(R (R Z4567 u106 106) u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1571,(R (R Z5548 u106 106) u124 124),Z1571,Z1571⟩,⟨(R (R Z2423 u15 15) u48 48),Z6486,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3550,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1039 53),(R (R Z4976 u15 15) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1825 4),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z6666,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3735,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),(R Z5191 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1986,Z5990,Z1986,Z1986⟩,⟨(R Z2883 u64 64),(R Z7361 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z3885,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1413 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2212,Z6246,Z2212,Z2212⟩,⟨(R u121 Z3036 121),Z7688,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3376,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,(R (R (R Z4651 u48 48) u112 112) u114 114),Z888,Z888⟩,⟨(R u32 Z1617 32),(R Z5663 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2451 u112 112),Z6518,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3593,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1098,(R (R (R Z5029 u15 15) u48 48) u112 112),Z1098,Z1098⟩,⟨(R u68 Z1862 68),(R (R Z5800 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6824,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3780,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1305,(R Z5259 u87 87),Z1305,Z1305⟩,⟨(R Z2052 u48 48),Z6054,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2914 57),(R Z7467 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4196 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1459,(R Z5404 u114 114),Z1459,Z1459⟩,⟨Z2245,Z6305,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7728,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3425,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z952,(R (R Z4670 u48 48) u112 112),Z952,Z952⟩,⟨(R u65 Z1703 65),Z5698,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6553,Z2634,Z2634⟩⟩,⟨⟨(R Z330 u87 87),Z3637,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1135,(R (R (R Z5066 u48 48) u87 87) u112 112),Z1135,Z1135⟩,⟨(R u117 Z1913 117),(R (R (R Z5839 u48 48) u112 112) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6982,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z543,Z3827,Z543,Z543⟩,⟨Z1338,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1338,Z1338⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z7567,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4303 u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1501 32),(R (R (R Z5466 u48 48) u106 106) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2308,Z6366,Z2308,Z2308⟩,⟨Z3206,Z7754,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3493,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z5743,Z1787,Z1787⟩,⟨Z2678,Z6602,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z366 68),Z3692,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1197 32),Z5137,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1949,(R Z5855 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2817 53),(R Z7127 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3862,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1379,Z5329,Z1379,Z1379⟩,⟨Z2147,Z6178,Z2147,Z2147⟩,⟨(R u57 Z2954 57),Z7644,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z743,(R (R Z4488 u48 48) u112 112),Z743,Z743⟩,⟨(R u78 Z1536 78),(R Z5495 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2348,Z6434,Z2348,Z2348⟩,⟨Z3247,Z7787,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R (R Z4580 u106 106) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1598,(R Z5563 u124 124),Z1598,Z1598⟩,⟨Z2439,Z6493,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z214 65),Z3566,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),(R (R Z4999 u15 15) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),(R (R Z5774 u106 106) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6682,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3741,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5214 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2010,Z6006,Z2010,Z2010⟩,⟨Z2895,Z7426,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4093 u15 15) u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1441 u96 96),(R Z5387 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2222,Z6258,Z2222,Z2222⟩,⟨(R u121 Z3040 121),Z7693,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3384,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R (R Z4658 u48 48) u112 112),Z911,Z911⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5673 u48 48) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6529 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3601,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1113,(R (R (R (R Z5036 u15 15) u48 48) u112 112) u114 114),Z1113,Z1113⟩,⟨(R u53 Z1874 53),(R Z5808 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6840,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3786,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1325,(R Z5263 u87 87),Z1325,Z1325⟩,⟨(R Z2056 u48 48),Z6070,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2920 57),Z7481,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1471,(R Z5412 u124 124),Z1471,Z1471⟩,⟨Z2266,Z6318,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7735,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3441,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z967,(R Z4676 u114 114),Z967,Z967⟩,⟨Z1729,(R Z5712 u106 106),Z1729,Z1729⟩,⟨Z2659,(R Z6565 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z335 4),Z3644,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1150,(R Z5078 u106 106),Z1150,Z1150⟩,⟨Z1924,(R (R Z5843 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6993,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3831,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1346,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1346,Z1346⟩,⟨(R u57 Z2100 57),Z6130,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2942 121),Z7586,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4344 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1507,(R Z5471 u106 106),Z1507,Z1507⟩,⟨Z2319,Z6382,Z2319,Z2319⟩,⟨Z3211,Z7761,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3501,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),(R Z4940 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1796,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1796,Z1796⟩,⟨Z2683,Z6618,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z373 68),Z3710,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1224,(R Z5148 u106 106),Z1224,Z1224⟩,⟨Z1965,Z5923,Z1965,Z1965⟩,⟨(R u53 Z2821 53),(R Z7169 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3873,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,(R Z5353 u106 106),Z1389,Z1389⟩,⟨Z2157,Z6194,Z2157,Z2157⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z7651 u64 64),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z747,(R (R Z4526 u48 48) u112 112),Z747,Z747⟩,⟨(R u78 Z1546 78),Z5501,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2365,Z6450,Z2365,Z2365⟩,⟨Z3263,(R Z7795 u64 64),Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43176 ok43176)
