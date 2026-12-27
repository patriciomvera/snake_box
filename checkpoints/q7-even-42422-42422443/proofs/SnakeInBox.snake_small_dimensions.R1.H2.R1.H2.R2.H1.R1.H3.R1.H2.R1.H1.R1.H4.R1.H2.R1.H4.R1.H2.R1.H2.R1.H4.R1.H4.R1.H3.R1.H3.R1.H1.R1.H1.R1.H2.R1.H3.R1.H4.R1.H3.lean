import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s15069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8560118003799113007142) (lf 90117) (lf 90117)) (lf 34637904994343) (lf 57731139018789) (lf 8926298140)) (node (lf 918813498284261508) (lf 33539064504365) (lf 16175194287) (lf 1035947769988956250)) (node (lf 14563877013) (lf 15638143177) (lf 3178765) (lf 12483264570)) (node (lf 92370051022980) (lf 48934106488855) (lf 3440975) (lf 6936669403027247153164))) (node (node (node (lf 1335443) (lf 1153025970560024632) (lf 1335443) (lf 1335443)) (lf 8781505959783715651726) (lf 62129454227497) (lf 95666571755566)) (node (lf 3288604689) (lf 69823216705583) (lf 141303419117745) (lf 11677319196)) (node (lf 1946378261) (lf 114912724082829) (lf 3162391) (lf 14630715482)) (node (lf 3288670247) (lf 1008925627905540248) (lf 3195229) (lf 1153012773601722382))) (node (node (lf 1171591) (lf 33538930286613) (lf 811051) (lf 112159112134710)) (node (lf 1812127763) (lf 1630279) (lf 66527500640313) (lf 17046683676)) (node (lf 1319067) (lf 14027448519) (lf 3162407) (lf 1035951066443448416)) (node (lf 12416589993) (lf 15101288655) (lf 3408241) (lf 1153018271562596372))) (node (node (lf 1384601) (lf 12416516248) (lf 8389501005) (lf 927853682350473292)) (node (lf 1677910037) (lf 7047028807) (lf 141304291786976) (lf 123156980039726)) (node (lf 10625756950164750401552) (lf 123709085573325) (lf 3391803) (lf 140749300523056)) (node (lf 90673421238057828838834188) (lf 6510288977) (lf 3416479) (lf 7010591498306157215776)))) (node (node (node (node (lf 155659) (lf 7010591507102250238000) (lf 155659) (lf 155659)) (lf 91277957943850287122169894) (lf 57731273252903) (lf 783720902088310828)) (node (lf 9961448974183116652550) (lf 68723570860077) (lf 17114718383) (lf 123154362826848)) (node (lf 1269787) (lf 13758980291) (lf 3326221) (lf 117661435084876)) (node (lf 56628540203047) (lf 14564384967) (lf 3244369) (lf 6936714439023520940044))) (node (node (node (lf 106501) (lf 1153049060304551992) (lf 106501) (lf 106501)) (lf 11215841098488869093392) (lf 108807751456828358694338600) (lf 8925921332)) (node (lf 10805715087) (lf 17114325167) (lf 9445818464106941382832) (lf 8053506076)) (node (lf 18143888187405) (lf 1062963875027697860) (lf 3293463) (lf 15033368672)) (node (lf 3825541157) (lf 14698496154) (lf 3424613) (lf 7674692289463813898254))) (node (node (lf 335889) (lf 11363464596172608782356) (lf 1941675) (lf 12483338298)) (node (lf 1220629) (lf 98531217785703672605851654) (lf 1024123) (lf 126450683117596)) (node (lf 1319055) (lf 14027448463) (lf 3309863) (lf 846753702403866636)) (node (lf 3959791659) (lf 1843407) (lf 3391859) (lf 7674728321559367811092))) (node (node (lf 1138699) (lf 12416516248) (lf 16175177901) (lf 1080976069681348684)) (node (lf 2214797333) (lf 5973352521) (lf 17248944352) (lf 14630469684)) (node (lf 15100813457) (lf 8265082710607389065360) (lf 3178821) (lf 891816086956720188)) (node (lf 97318390243469) (lf 15101272273) (lf 3359103) (lf 1153049058693939232)))) (node (node (node (node (lf 548883) (lf 1153029268558086192) (lf 548883) (lf 548883)) (lf 97318524477583) (lf 130857454854342) (lf 918828890909671468)) (node (lf 1187857) (lf 68723570810909) (lf 13577312605488510992464) (lf 8926462052)) (node (lf 12550627475) (lf 1679437) (lf 3260687) (lf 123159127523406)) (node (lf 127005338427555) (lf 1777753) (lf 3424599) (lf 1153024868095590412))) (node (node (node (lf 1155205) (lf 1153035866433257532) (lf 1155205) (lf 1155205)) (lf 132503030849709) (lf 131957033582760) (lf 123154228576308)) (node (lf 11879456909) (lf 13624713411) (lf 13651140118577370775602) (lf 14362001436)) (node (lf 2214830093) (lf 1062962225558880396) (lf 3178785) (lf 17046683748)) (node (lf 7046897705) (lf 8389353549) (lf 3228009) (lf 1153040261392826382))) (node (node (lf 79791760605869320014184452) (lf 34638307680279) (lf 130857723052202) (lf 14630821978)) (node (lf 83572884127876) (lf 8486430125394151096454) (lf 1711436586065690684) (lf 131949449314332)) (node (lf 1564827) (lf 13893165199) (lf 3178801) (lf 846759199962005526)) (node (lf 11745452195) (lf 17114554575) (lf 3375481) (lf 1153024868766679062))) (node (node (lf 9597722763) (lf 94905178115550791936065562) (lf 7584210991) (lf 1008919575154917454)) (node (lf 5972959257) (lf 14027399367) (lf 3416479) (lf 12482723894)) (node (lf 11208532131) (lf 6107619411) (lf 3293509) (lf 140750105632828)) (node (lf 103915460010125) (lf 15101206689) (lf 3473791) (lf 7674674287159932289060)))) (node (node (node (node (lf 1597573) (lf 1153049059767681072) (lf 1597573) (lf 1597573)) (lf 131403384938639) (lf 62129454243941) (lf 1080958477495304236)) (node (lf 5435957263) (lf 1548460) (lf 141303419347177) (lf 126452763689062)) (node (lf 33537319477275) (lf 5436448781) (lf 3195157) (lf 14362312790)) (node (lf 1035923583082487942) (lf 12691900403601495359512) (lf 3277145) (lf 1153002877996924942))) (node (node (node (lf 122887) (lf 1153035866970128452) (lf 122887) (lf 122887)) (lf 3691421747) (lf 909421) (lf 8926462004)) (node (lf 14027202705) (lf 97926681079912863791333380) (lf 8523800663) (lf 15435874332)) (node (lf 4093878293) (lf 12322920481182758551622) (lf 3178789) (lf 17046683772)) (node (lf 15637749927) (lf 6510190621) (lf 3391851) (lf 1153006176934510612))) (node (node (lf 1646725) (lf 1515577) (lf 7584194637) (lf 16107217008)) (node (lf 10256777044238889312262) (lf 1646665) (lf 1720444884832141374) (lf 11543740460)) (node (lf 1564815) (lf 62128917192783) (lf 3424567) (lf 846767996055027750)) (node (lf 1417261) (lf 2089175) (lf 3187075) (lf 1153024869035114522))) (node (node (lf 42334217805837) (lf 855787295844155546) (lf 7449731119) (lf 117656670470230)) (node (lf 12416393367) (lf 14564270277) (lf 3211529) (lf 17046683702)) (node (lf 55528894341157) (lf 1613973) (lf 3227975) (lf 5903624713299868942348)) (node (lf 8707709976289488437388) (lf 827491) (lf 8925904924) (lf 1153049058962374692))))) (node (node (node (node (node (lf 155653) (lf 1153022670817132582) (lf 155653) (lf 155653)) (lf 26941189316623) (lf 13134568226422340206628) (lf 131950321729564)) (node (lf 7527046280383705464964) (lf 33539064504349) (lf 17114718439) (lf 1080983766262743130)) (node (lf 12416458905) (lf 5302231115) (lf 3195149) (lf 139650460008506)) (node (lf 94569275629700) (lf 65426915254295) (lf 3457359) (lf 6936696424625011425292))) (node (node (node (lf 1597587) (lf 1153030368606601272) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 66527500738601) (lf 11678031918)) (node (lf 5436088337) (lf 69823216672815) (lf 9445818464107210014896) (lf 426012)) (node (lf 33537051025421) (lf 130306155323589) (lf 3211543) (lf 14630748250)) (node (lf 3825541159) (lf 1794139) (lf 3318163) (lf 1153018271159943182))) (node (node (lf 1237127) (lf 31339638464533) (lf 109412288176133264657432618) (lf 119855693643830)) (node (lf 10134659219) (lf 47834058006599) (lf 1693419988264484952) (lf 1008918473160097820)) (node (lf 10805764239) (lf 131405666967751) (lf 3211559) (lf 126452159529060)) (node (lf 15637815465) (lf 1843419) (lf 3457393) (lf 7010591491709087449108))) (node (node (lf 1646745) (lf 1515688) (lf 8389500973) (lf 963882479369502796)) (node (lf 2214797335) (lf 5436416069) (lf 17249059056) (lf 139649654702126)) (node (lf 1297089471455625232) (lf 132505178595533) (lf 3522875) (lf 846777891659677752)) (node (lf 97318390292645) (lf 6510288929) (lf 3441021) (lf 1153022670414479392)))) (node (node (node (node (lf 286731) (lf 1153022671488221232) (lf 286731) (lf 286731)) (lf 97318524510375) (lf 131407277777095) (lf 94566925893676)) (node (lf 9961593089371192508422) (lf 68723570860061) (lf 16040714415) (lf 1080987064797626464)) (node (lf 50031738724379) (lf 14698520779) (lf 3162383) (lf 123158993305676)) (node (lf 88858040197222780681601030) (lf 14564384919) (lf 3342673) (lf 7674584201973245181964))) (node (node (node (lf 172037) (lf 1153025970828460092) (lf 172037) (lf 172037)) (lf 91882494582086001678942224) (lf 132506789404873) (lf 1089588)) (node (lf 11879456911) (lf 1597507) (lf 9445818463007429755056) (lf 12482723868)) (node (lf 33537319477269) (lf 936861435992506508) (lf 3326231) (lf 15033401440)) (node (lf 7046766629) (lf 6510305357) (lf 3457381) (lf 1153024868229808142))) (node (node (lf 598033) (lf 34638441930791) (lf 1958091) (lf 13691297868)) (node (lf 83417800140907063963435012) (lf 98531217821732469624815622) (lf 1040507) (lf 8053882908)) (node (lf 1564833) (lf 131405666967695) (lf 3457325) (lf 846754801915494414)) (node (lf 3959808043) (lf 2089185) (lf 3424627) (lf 1153049057888632852))) (node (node (lf 1006739467) (lf 12416516248) (lf 15906480301) (lf 112159112495180)) (node (lf 3825410069) (lf 7047094345) (lf 3162371) (lf 15033172020)) (node (lf 123156108083344) (lf 8855378520966094717072) (lf 3195205) (lf 936852083230507068)) (node (lf 130304007577765) (lf 17248821465) (lf 3383707) (lf 6789149506826970382372)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153030368069730352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 131403519221927) (lf 130857454854310) (lf 981879285692973100)) (node (lf 1140973581) (lf 68723570745373) (lf 13577312605488510992432) (lf 8053882887)) (node (lf 14698373275) (lf 42336231399437) (lf 3293455) (lf 131955220676686)) (node (lf 783718705347707014) (lf 53332287348809) (lf 3178841) (lf 1153029266142167052))) (node (node (node (lf 1220741) (lf 1153040264479834172) (lf 1220741) (lf 1220741)) (lf 132503030833321) (lf 128108541313192) (lf 8926298164)) (node (lf 14026940557) (lf 13624729795) (lf 8523817079) (lf 14630469660)) (node (lf 4093911069) (lf 1062963875027648652) (lf 3211553) (lf 16107110512)) (node (lf 11342766245) (lf 6107537437) (lf 3260777) (lf 1153049057485979662))) (node (node (lf 1187973) (lf 34638307581975) (lf 1941613) (lf 15033475168)) (node (lf 1237015) (lf 8486466154191170060422) (lf 2089087) (lf 131949717749788)) (node (lf 12819030159) (lf 1712209) (lf 3244337) (lf 846761398985261082)) (node (lf 12550791339) (lf 1794255) (lf 3408249) (lf 6936696432321592819738))) (node (node (lf 10403029131) (lf 105016045559963) (lf 7449927759) (lf 1080977169192976462)) (node (lf 5973155865) (lf 14564270279) (lf 3514795) (lf 14630469686)) (node (lf 11476983971) (lf 1777861) (lf 3342661) (lf 140750105829436)) (node (lf 6936768500368374268044) (lf 17248821409) (lf 3506559) (lf 1153022670682914852)))) (node (node (node (node (lf 1204363) (lf 1153024871048380472) (lf 1204363) (lf 1204363)) (lf 7010555477762724118670) (lf 66527500755045) (lf 94566926450732)) (node (lf 2214731789) (lf 1564735) (lf 141303419314385) (lf 131950321827952)) (node (lf 2214830107) (lf 5167947789) (lf 3277077) (lf 123159932829786)) (node (lf 1035923583015338118) (lf 12691900407449987383320) (lf 3293529) (lf 1153003977508569102))) (node (node (node (lf 188423) (lf 1153049061109858372) (lf 188423) (lf 188423)) (lf 3959857203) (lf 892971) (lf 8053489671)) (node (lf 1204243) (lf 11953940559313576148996) (lf 8523800631) (lf 16107044892)) (node (lf 4093878285) (lf 100949364581849158054887438) (lf 3195173) (lf 981896877275037772)) (node (lf 11879653541) (lf 8389402653) (lf 3457387) (lf 6936696429023057936404))) (node (node (lf 1253521) (lf 66524279136309) (lf 8389501029) (lf 1089656)) (node (lf 14429659287) (lf 4899528773) (lf 1720444884832075838) (lf 139649520484396)) (node (lf 855771900466610318) (lf 62128917192781) (lf 3227961) (lf 936839988602601510)) (node (lf 26941055082509) (lf 2089167) (lf 3219847) (lf 1153035864151556122))) (node (node (lf 80999653353768227677749252) (lf 103366643761306) (lf 16175194343) (lf 1080981567239487574)) (node (lf 14563877015) (lf 15638012101) (lf 3227913) (lf 1144037459110920246)) (node (lf 88255274378863047984037892) (lf 14497120404) (lf 3260743) (lf 6936642381429482881036)) (node (lf 1433647) (lf 843875) (lf 9060122652) (lf 1153018272770555942))))) (node (node (node (node (node (lf 90119) (lf 1153024869840420902) (lf 90119) (lf 90119)) (lf 34637904994319) (lf 13134568224772871192612) (lf 8926461980)) (node (lf 918828891648401540) (lf 68723570860085) (lf 16040911055) (lf 119855693889626)) (node (lf 14563942553) (lf 6107553867) (lf 3244301) (lf 9371954898024021098554)) (node (lf 1368103) (lf 12618104419557713788998) (lf 3490127) (lf 1153009474932572172))) (node (node (node (lf 1597603) (lf 1153035866164822072) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 66528037642281) (lf 95666437914670)) (node (lf 5436219409) (lf 12819325103) (lf 8892402629997261095088) (lf 8321925148)) (node (lf 1946378253) (lf 114912724033677) (lf 3227927) (lf 139652607492186)) (node (lf 7046766631) (lf 6107586587) (lf 3514795) (lf 7010591488410552565774))) (node (node (lf 1368199) (lf 33538661720085) (lf 1958125) (lf 8926298166)) (node (lf 10403094675) (lf 56630687948871) (lf 1693419988264484920) (lf 1144027563506122780)) (node (lf 12819112087) (lf 114912858267791) (lf 3227943) (lf 8322482276)) (node (lf 15637881001) (lf 1843415) (lf 3482023) (lf 1153022669609173012))) (node (node (lf 1646761) (lf 1515672) (lf 7315497005) (lf 981896877879017548)) (node (lf 3825410071) (lf 5973286981) (lf 17249059040) (lf 981880384600621102)) (node (lf 10625756950164750401552) (lf 132505178595473) (lf 3350935) (lf 855787289937690684)) (node (lf 97318390292621) (lf 6510223393) (lf 3473789) (lf 1153024869437767712)))) (node (node (node (node (lf 548875) (lf 1153024870511509552) (lf 548875) (lf 548875)) (lf 97318524510351) (lf 131407277777063) (lf 94566925910060)) (node (lf 13892968591) (lf 33538661785629) (lf 1974385) (lf 123154228805728)) (node (lf 10404224881745549475850) (lf 13758980235) (lf 3211535) (lf 131955086458956)) (node (lf 88859811084653856798556166) (lf 119311441649815) (lf 3359063) (lf 1153018271025725452))) (node (node (node (lf 303109) (lf 1153029269363392572) (lf 303109) (lf 303109)) (lf 11216124826914795094032) (lf 132506789404841) (lf 112159112134708)) (node (lf 14026940559) (lf 4765294659) (lf 974947) (lf 13690830876)) (node (lf 2214830101) (lf 8707800064226900869260) (lf 3162395) (lf 139653010145376)) (node (lf 3825606697) (lf 8389402715) (lf 3178857) (lf 1153029266276384782))) (node (node (lf 598041) (lf 34638441930775) (lf 1958059) (lf 13825515598)) (node (lf 10182728842672787832836) (lf 127008023109831) (lf 1007707) (lf 126451891093532)) (node (lf 1269911) (lf 13893198023) (lf 3522861) (lf 936826794463068174)) (node (lf 11745468587) (lf 14698602703) (lf 3539315) (lf 1153018271696814102))) (node (node (lf 1812045835) (lf 1531963) (lf 8523751535) (lf 112159112527948)) (node (lf 5972893717) (lf 7047159881) (lf 3195139) (lf 1015860)) (node (lf 1335331) (lf 8855446076609906933904) (lf 3227973) (lf 972880880249536572)) (node (lf 103915728511117) (lf 15101272225) (lf 3408255) (lf 1153018272636338212)))) (node (node (node (node (lf 1138821) (lf 1153035865627951152) (lf 1138821) (lf 1138821)) (lf 131403519221903) (lf 130857387475110) (lf 1008900883457245228)) (node (lf 2214731791) (lf 1548474) (lf 13577312605488510795824) (lf 8926494820)) (node (lf 18143888236565) (lf 5436448837) (lf 3326223) (lf 13825441870)) (node (lf 8486285992611741450374) (lf 66526963769431) (lf 3211609) (lf 1153035863212032012))) (node (node (node (lf 1351813) (lf 1153049060572987452) (lf 1351813) (lf 1351813)) (lf 1080961229026295952) (lf 1080992019110232232) (lf 6711312391)) (node (lf 11879587985) (lf 1613893) (lf 8121147495) (lf 15033171996)) (node (lf 33537050976269) (lf 1695823) (lf 3244321) (lf 16107143280)) (node (lf 11879653543) (lf 8389353501) (lf 3309929) (lf 5903651739295679725588))) (node (node (lf 1253509) (lf 93696104730989123407855654) (lf 7584194661) (lf 1089636)) (node (lf 10256632912558071889926) (lf 8486466157489772093574) (lf 1720444884832141422) (lf 11543150636)) (node (lf 1237135) (lf 53331750412365) (lf 3309873) (lf 846764697520144416)) (node (lf 11745452171) (lf 2089179) (lf 3424633) (lf 1153018271965249562))) (node (node (lf 11476770955) (lf 104466222637226) (lf 8523735119) (lf 113258624122958)) (node (lf 10268893333) (lf 15638012103) (lf 3383707) (lf 15033172022)) (node (lf 93469629776035) (lf 14564237461) (lf 3162439) (lf 1152999579327774732)) (node (lf 8707709976289488486564) (lf 123709622460577) (lf 94566925828124) (lf 1153024869706203172)))) (node (node (node (node (lf 1335435) (lf 7305766438277950718008) (lf 1335435) (lf 1335435)) (lf 8781505959783715651750) (lf 66528037642343) (lf 94566926483500)) (node (lf 3288473613) (lf 34638576148527) (lf 141303419314353) (lf 8926494840)) (node (lf 15944730714125) (lf 7315496973) (lf 3293461) (lf 14630551642)) (node (lf 1384489) (lf 15101272279) (lf 3342681) (lf 1153011674090078222))) (node (node (node (lf 319495) (lf 1153049061244076102) (lf 319495) (lf 319495)) (lf 3959873587) (lf 909411) (lf 8926494772)) (node (lf 1543675923) (lf 11953940561512800755716) (lf 7986798679) (lf 983068)) (node (lf 10805797015) (lf 114912858300615) (lf 3227941) (lf 1008918475039309900)) (node (lf 12416524453) (lf 8389238813) (lf 3506539) (lf 1153009475469443092))) (node (node (lf 1384593) (lf 66524279136297) (lf 7315693645) (lf 1089660)) (node (lf 963853893275631750) (lf 5436416071) (lf 140754603065534) (lf 11677384750)) (node (lf 1318945) (lf 101553310987325458780586000) (lf 3309881) (lf 846773493613166640)) (node (lf 59927477723173) (lf 1144037465285902542) (lf 3375485) (lf 1153049058291286042))) (node (node (lf 81000833945388945089052676) (lf 104466155389082) (lf 17114734831) (lf 117656670634070)) (node (lf 10805780629) (lf 14564335817) (lf 3260681) (lf 119859250413626)) (node (lf 88255274414891845003001860) (lf 1761367) (lf 3293511) (lf 7674512144379207122956)) (node (lf 26941189349415) (lf 811075) (lf 1089564) (lf 7010591501604692099110))))) (node (node (node (node (node (lf 548871) (lf 1153049059096592422) (lf 548871) (lf 548871)) (lf 34637770711055) (lf 1892455) (lf 8926494748)) (node (lf 1171471) (lf 33539064438813) (lf 16040911023) (lf 123154228609120)) (node (lf 14564139161) (lf 13893214411) (lf 3260685) (lf 113263388508236)) (node (lf 30239724216359) (lf 12618104419557713788950) (lf 3178833) (lf 6789140486433576091660))) (node (node (node (lf 7158066364012550996100) (lf 1153040264211398712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 62125695688749) (lf 108807456308923179341512744) (lf 1080959577006932014)) (node (lf 9731956877) (lf 17114325179) (lf 9445818464107209818288) (lf 442396)) (node (lf 4093878299) (lf 130306155323533) (lf 3277079) (lf 131956428636256)) (node (lf 3288670245) (lf 12765696388194831515674) (lf 3391845) (lf 1153022669206519822))) (node (node (lf 1630343) (lf 11363464596172608782372) (lf 1941707) (lf 8926494774)) (node (lf 10403111059) (lf 98530627489893313900199942) (lf 1693419988264353848) (lf 1144031961552699420)) (node (lf 1319063) (lf 16040730831) (lf 3260711) (lf 126452159676518)) (node (lf 3154485291) (lf 17114603727) (lf 3359091) (lf 1153024868632461332))) (node (node (lf 7379454317793767374980) (lf 12416516248) (lf 16175177933) (lf 112159112331340)) (node (lf 5972893719) (lf 7047028805) (lf 141304291786976) (lf 12482723892)) (node (lf 15100813465) (lf 132506252353741) (lf 3547567) (lf 882808887701962812)) (node (lf 103915728511141) (lf 53332287299617) (lf 3539325) (lf 1153035864554209312)))) (node (node (node (node (lf 286739) (lf 1153025970023153712) (lf 286739) (lf 286739)) (lf 105015240155303) (lf 128108608413863) (lf 11543814188)) (node (lf 7600842263877932630150) (lf 68723570810925) (lf 62129454063665) (lf 131950321729636)) (node (lf 10404368996933625331722) (lf 14698537163) (lf 3244303) (lf 119860592590926)) (node (lf 88859811120682653817520134) (lf 14430036119) (lf 3408215) (lf 1153022669072302092))) (node (node (node (lf 565253) (lf 1153030368875036732) (lf 565253) (lf 565253)) (lf 11216124826914660876304) (lf 131957033582792) (lf 119855693643828)) (node (lf 10805715085) (lf 13356277955) (lf 811059) (lf 13825064988)) (node (lf 33537319477261) (lf 1062963875027697804) (lf 3195163) (lf 1015908)) (node (lf 7046832169) (lf 6510305309) (lf 3211625) (lf 1153030365788028942))) (node (node (lf 598057) (lf 31339772698647) (lf 1663147) (lf 14362386518)) (node (lf 10182836929063844724740) (lf 7896134315035445444742) (lf 1007675) (lf 1144040757645852700)) (node (lf 1269903) (lf 16040714439) (lf 3408175) (lf 846758100450377748)) (node (lf 12550774955) (lf 1794263) (lf 3252619) (lf 1153022669743390742))) (node (node (lf 1812062219) (lf 94905178124558541550665770) (lf 7584211023) (lf 981897977390645326)) (node (lf 3825475609) (lf 13490512069) (lf 3260675) (lf 17046683700)) (node (lf 2617548835) (lf 8855446076609772716176) (lf 3260741) (lf 1044938474623098940)) (node (lf 130304007577741) (lf 17248821457) (lf 3441023) (lf 7010591500505180471332)))) (node (node (node (node (lf 1335429) (lf 1153040263674527792) (lf 1335429) (lf 1335429)) (lf 96218744414351) (lf 1908841) (lf 94566926286892)) (node (lf 3288473615) (lf 12685099180) (lf 132507191877809) (lf 126452763656294)) (node (lf 18143888236557) (lf 44535388872717) (lf 3178773) (lf 119861129461846)) (node (lf 1035920284480454790) (lf 12691792317210438467608) (lf 3227993) (lf 1153049057351761932))) (node (node (node (lf 1613957) (lf 1153049060707205182) (lf 1613957) (lf 1613957)) (lf 1080961228892078224) (lf 131957033337000) (lf 131950321729588)) (node (lf 14027071633) (lf 11953832472922519257092) (lf 8121147447) (lf 819228)) (node (lf 1946329101) (lf 44535523106831) (lf 3277089) (lf 1015928)) (node (lf 12416524455) (lf 8389402701) (lf 3359083) (lf 6936669407425293664276))) (node (node (lf 1384581) (lf 93696104730989123407855638) (lf 8389533805) (lf 15436128358)) (node (lf 10256777027746147745798) (lf 8486466157489704943750) (lf 14093884496544902529086) (lf 102266124582956)) (node (lf 1564823) (lf 62127843434573) (lf 3424565) (lf 846766896543399972)) (node (lf 12550758563) (lf 1761487) (lf 3449251) (lf 1153022670011826202))) (node (node (lf 13624254603) (lf 104466222637210) (lf 8523735087) (lf 113258624155726)) (node (lf 10805780631) (lf 14027399365) (lf 3178761) (lf 1015862)) (node (lf 1351717) (lf 1777813) (lf 3211591) (lf 5682263784414951669772)) (node (lf 8707655931444491223180) (lf 1153045214162190496) (lf 95666437472284) (lf 7674728330355460833316)))) (node (node (node (node (lf 1597579) (lf 7674701319752812838968) (lf 1597579) (lf 1597579)) (lf 8781442908838841073806) (lf 66528037642341) (lf 95666437521454)) (node (lf 5435957261) (lf 69823216705591) (lf 132506789224625) (lf 11543085084)) (node (lf 33537051025429) (lf 114912724082885) (lf 3326229) (lf 131956025983066)) (node (lf 2751782949) (lf 15101272265) (lf 3490139) (lf 7674593210272011567118))) (node (node (node (lf 581639) (lf 1153049061915164752) (lf 581639) (lf 581639)) (lf 33538930286629) (lf 909355) (lf 1089590)) (node (lf 1812111379) (lf 918844288368394372) (lf 7986667575) (lf 1015836)) (node (lf 10805797007) (lf 114912858300559) (lf 3309861) (lf 1008926171620704346)) (node (lf 15637749925) (lf 1567305452923486236) (lf 3285391) (lf 1153011674492731412))) (node (node (lf 1646737) (lf 11511025036863824265240) (lf 7315693613) (lf 17046741118)) (node (lf 1253401) (lf 5973286983) (lf 141304358904033) (lf 102266258800686)) (node (lf 1297054836503805968) (lf 101553901350691461164236816) (lf 3359035) (lf 140749300326448)) (node (lf 90673421238059478307651620) (lf 1843297) (lf 3391869) (lf 1153018272367902752))) (node (node (lf 774698310208405636) (lf 1548349) (lf 16175194319) (lf 119855693725786)) (node (lf 12416393365) (lf 15638077641) (lf 3326217) (lf 123157785346106)) (node (lf 774711505958748292) (lf 48934106587159) (lf 3342663) (lf 5903651734897633214476)) (node (lf 26941189349391) (lf 811043) (lf 1105948) (lf 7231952430489609371686))))))
set_option maxRecDepth 524288 in
private def p15069 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x147246cc24f02de063a46bc06b011601f4446850c91ab0e2416744af8a5a1402256c4ad095e210e438884304dd1b0e1d883b50d85234e07188cd0182143c29280d690ff00dc43f48d18b461312467c0c101a92336037808a9197168c2f748c985221a7a389c70d06aa1c4a13cc1cf04f1231e28c8522918b029c04248c3835621e2460c5070a35121602d8234859b12141668410917f05e420144cf850a133a26dc47709b522f60e6822090f7073422844f588f213d2434c87b02bd1e06081826884eb073c13a45eb80ea01fa2f4c5e909a1178624384108bb70abc16745d989060bcc1808410882b120c20a8411037210da2ebc5770a820ae22eac1b90325098607f82608b9f0adc2b280508b9b13c42e945c7883613122e2c1c104c1170e110822303a2065a2dfc1d304e916f62aa822c8b7313b4286459187120e822c0c5810b220e1227ac1c709e916d60958780899f133c2dc45b3807621a2107c045041d032e01580ca82f700b40bd417d805a05f215cc02f05710ade01782b6857700bc15d407b805201ea03ec02900f9035e01d80d681b300ec06c40d580760352067c02b019d022601c8088811700e4045418d807a06320c7c03d031d062e01e818a857b00bc15e40cd80560332138c4cf04e10b2601f82c8859700fc16542c7807e0b1a26cc4cb09b1169e2f085a689f317ac27c458d8bd61632009c5bf002515be2df856e8a8f16fc2a345078b7e141a2d8c5bf0b6514462df85108af716fc2bd45798b9e16c22b6c5cf0ad915162e785448a4b173c29245678b9e15e22a6c5670a9913d62e284f48b5317142e145a38bae17522abc5d70aad15ce2eb85a88acb15942b9459d8aca16722c5c5650b1515fe2b2857e8b43168c2da45558b4615522a4c5a30a9114fe2d1853e89db176c276456b8bb616822a0c5db0ad514be2ed852e89d7176427544ff8bb21502258c5cd096113e62e384b0888716f4221405189fe014227bc4f900a113be27b8050802713bc00944ed89da004a137c4cf04dd0e9e26683a688070fe420142b3808e0aca459c4671165221e0e68886842706d410944fd808a13f243bc47510ed217e023885e869b011c1a640c58066031242bc1b910ad2136019884c90a303fc4284193808a064a0cac0450329065e0228196833701140cd42d3808e0b4a16bc04705ad0b4602382d0859f011c16742d5808e0b52218c047086106660228198810300c404040d180660342047c041011d037602180dc810700c40414085806202120bfc03502fd060e01a8182830300d40c042bf806e0afa422c4c910891ffe23487fe89d713ac009433d8fca20c41f3883285670cf415982d083bf117c0bc81de91771f5408b878c91731f1408a87d6916f04140b548b582820fda459c47f06c6129a458c45b09a3132426848af839e07da2a5c5c50a9522b63fa87c70486206a455c3d51153194c1d686508fa717f43e983bb0ca516e60e585b8914f11ec25147d38fa60ef41b3864a8b0717142c147d3806200dc1de83330c951e0e3c08783023a1f4a3c0c11502521e02400c4cf03960a7413747ff806200d411881cd03ed11f623e84dc8fd700d401b87eb100210043ff48a588f6104a2d5c5c50b55142e01c85d90a16022a27dc5cf09f60142451c0f900cd083e10781949143164c290c5d90a4117262f085c90961227e44f86d7050a1b5244fc289051e1b9a44ec161111f223c29245958b2a14662ed851891370b941cd45978b2e173c44cc53502c9225e2aa85a30a2521a605e80d68a0721a428145598bae15622e5c5d70b9612c244ac5cf0b2d224e29888918bb2142a447c5cf0a6922362ed85028d1302dc03346878d0e1a24033440d8736014420685988a7b173c29e488b815a019a444c10700cd221e1188885890208822d2c48309b9167e267829f0b3d16462eb85908b0b16942c248838172019a2b1c5670ac521ce267829f10e522062af85dc90ff0bec033487d82c20434298852d8bb214b243dc53710f31034028455b8b9e156a2aec5a30ab90e1e1b883868b7711b426a44f58b76110a187c469061e13d22efc481043913c627885de8b6f0d5c24a44db8996136a2cfc4bb09b1135e23b84cb09760a8c26b44f588fe1142279c4f50b6e110a186c4430bba17ac2db430989e6167a013c30d0612009a43bc4b909a917062ef85e10b8121d6235885c90e3132c26b45e990e217a2104c1cb04110996132844290e708f413744d589961352438c5eb0bb913f60c98487032d10362df84fc842701142068213032921be01a81b302e20602436c0b502d521ae28c88698bb614ca433c09b02bd219601980ff00cd215e20782f510ad218e02382b3060e0b3a1a6c34d05660b3a430c2ef05e20ca242fc34d086121760e7845090af011442b485b808a06dc03340c5818a03fc06848598616114242bc197004a0b4a42ac2f106820db2429c04705ea019a3f3c7e9091e1f9a428c0311099213e0f8807e909b0314068407f806201fa29dc5db0a75212e0d9804502e2065a2bac5d90ae9212617f80668abf17ac2af440587f2117c20248478a4a173c28743a986160ea2422c463051e1342421c5ed0ac317842b045b9847609ba202c179080909962f085b884c70994030826284e308f413848418bd617a2218c2b305ad08de02d8061046d10be21780650861) (q (ReplayFast.packedGroup 6 0x3ce17680f2913b030444e49bb896612aa4ccc099133125e604d897892d701bc4b547b3822e1eca48ec093123924a60778918920711d449444ad8602240a21ec43d095909be11e826e93370bb44dd468980861a224b0c0eb12c125b604c899a92cf02644b6496385ce259a4a6c0e712c52456055894c846711a411948d78126235a464c1a512291b0e1d686c28b8f0a3c46444b5896a171a4c9c2f5137d242e17f890a86870bd41a14991837e06024bdc10512f525960e2899290970bec15f45b3837226422a8c0e10b65083e0da820e845b025c116884b0aa124e60388964804300e401045db814e24e221dc2ef0bb50ace17882b284df072414f826e887310e421d88429113070444445b1816602122d7c5410b5d16662d88598938b0bc41a082d4886710cc1cb49c38076039c27d49c1834a10040b7817a937f103c16849bd817e03b409080cc81e706c407984fa937703cc260839a800f00bc2b684fb000e0ada4dcc0b1135926de0008003021d26d605b816a885f14cc0af4415882a10ba4d9c0b7116d21260e188488687102c1a182d0932f02cc4cb49b1855e2352470c17111c126be05683688d1303dc3444937926e0ada244c4890552137247fc2f105a11136426837a8447017c47f421b8446113410d49ab93560ca24d6c07300fd26ae235807f065526a6087852d0a2d251605e8944934f038447149a5863204dc4d1c06b134518ee030863a9347024c03e49a191ce02024cfc2ad05b60ada281c50300f926761798066933701bc4b64975822e00a405180e312e9266618c891c91bb0bc446e459585e20d141674399819a16541cc457f8afe01424cbc32501012416179810507120fb41d041f9862e24144c541f383e611240fc434b820a0d2a4cac407032d24de49b83969327041c13342158596085415d4991881e065a08ec11d13111ec63d8815e90d721ac0af498f815e01fa4c6c32506d1262e04f831700f92626036807c913b038c44e80d692b30714033494581c225644a2498780d6024c045498585e60b3a0b2c53302c9260e05e8952930314cc0b1497f80e2029c040497d837e214a4bcc88d0a8225e24bdc2fd07ea0e824bcc31b02620adc006807c91db00fc4764977863601f24bac03b10d10ac615882be91ab0bf41a088d492e7002403e4909807e0ab42e74237846e0734242407781d2242203ac07500ee11424b8c207011124c60d9893092df14d40af496d866e022a4b5c20301112506015894092d300ac07682e91281259e156840905912596053807e869700c40578066867f0cfc1a584508aef0b6c15682c7056e08562a08576841b083410a845092c70e0406b4961817e090c06549438346250a461c02d01ce00ec17688c292bf038c060889d01a9257607680cd0b2a0e5a4adc19f02de05f24acc8c70199255e1b6836912ab119c1984953825a25460b0886b0199253e17783510bb5212605c8848929b08440ca801d011d252e01782e510f11dde03780888b6b16d43bb81190ef5234e04a88d29293090407580ca928f03844a2c0bd01a9250e125825e928321e449fc51b019923de03188f6927b02d407e816a9277146c067493980e2023a3d9c09b00da1eca489c4190e65228606b88a1072d1b2620e841f0d91243e07a89389097224404447b380f6140e28181608f63243c29847af84b61a9a3d6c25b0de91e8607180d68da302042fdc01b01a117e62fc85fb00cd1b3617b82be846708cc0e284a28d971b2c36884190d991e761ed83d905fa23fc1b6479b80a2159415e479985ee02cc192836e8d2702cc1b4463b80ba05aa010c03b00421e6a31ac44508920882219c57b0b31008601f87af007a1e84010840f0f66244c43787a70f3a18ec3d8837306ee1eb431a8798804300fc3d7803d0f4224ec0cb802111be1ec4425879d12261e9c31d87b305ea10ca31dc69309821eb431d837904861e6246fc0fb11bd24ee01e87a110961e7401f87af00ca018449d87b1071a0b4c01180dc927700f43d081b70f4e06e43d98061098218ec12187991273030c06846938982100434949378ade166231ac243080218d249ac53502c524ce06180f501b924c60b8817e9247040442645f392461742184c3090be621da255c5e909a912a62558445095124be11c84bf09f1226627d8898925b107c2614403847e100a495c871087e09ba0c1c1bf030524a616288770be2160c19c4927839209ba492c45709a1234646885ee8ba7107c20184c50b4f169c2e9492390821352490c28509a1247e08983a8923b049446b491b840e062a48cc09502bd1456183848b10f5111e2bf8514866707440c8848704390cae19984470655245e16d82ad019a23cc15b491588120632489c0f9122306dc133490f8a420352486c029013e13ba485c323057d242605f81150199165e2cb8396920f0ab415b4905856e15942844903886a240603083a091ff016c1d048fd81660db2242c0610909003e06a800f031523ee17a82d491f3041447888f780be05aa47ac44508960cba43dc46b10f523ce2b2851e91e304141d0450b80de142a477c0af116d23b617084fa91d7019411a48e9888e113c0fa48e786420c9c22848e5835200b401d80e510f1238e05e80cc91c306cc0c948df871a0372460c8c1019923761a0838f059d236e03980808a7313fc29c451d8a7e) (ReplayFast.packedGroup 6 0xb3632a865b08de106c20b84f509860154019803700b20dec45e83a1059a1a02261c6550cb611bc20f8653079a014c02c836909861ffc32c44c380aa00d402b84c3076e187433b817906aa099c32387f089870edc31e446f8ca61eec32d84b3079a139c261846f09aa0edc33b44e78f76134c029805700b21ffc21b836f09ce169e01880370f2e20ec18b883e88df13d432d8655117a184c321862f08de169c4df44c3806600dc2f785a3098513d61d583b10d19120e019803706f50f363dd84d309ca197432983cd08c60eb42418053006200dc02c836d0655120e24089cf0ca1118e1858031006e120c45e83ad0d06107c33f430b882e01540198031006e0164348830b090621a434b82cd0f6d0c2e34e872900a600c401b8059075a1a14185895706550f363dd83cd09021ffc23187290d3a0eb44e7868488c700c401b848309ea118c31b86710c2a11d4318828f137518de0188037090613d425980330c6e130e261839106f518de01880370906174442083ad0e621d1c26a866e89eb1a5430e867709aa17c42d5846f0c790f3602c805500a600cc018803709ea1ca434e837b06560e841b683ad079a1a1227ac03500ae016421b87f900661f2c3dd84b313a21a6c347845b09ea18da4e8c0350ff200cc3e589d30c8e27424e9c7bb0966115c27a862a93a3015402b8267105113d6122824309e9273e3988746917b0154019803700b20dec1e683a08f77197c1e58055006600dc02c83d90f6f0e841bd477b8ef61eec08b87b688c7116c23186168c8f191c31e825b0d39223e0198037073a0dea2fdc0ad0bf50afe17782be822304443c445fb85e20d141b5407f80ba01842fd807e8f6313f445e81928b77038c3d8446d911e057a201c41f08da116c25985bb0be226ec2f485ab0805256e0b7804b0092152429f85a1031e256c12d8428939b0ab4163418b831603524e5c0e9025a057a4e4c49b06d926d64d1888d085d267605f895092fb03a44d3851902c925ae27b888d12b3045c4c4492b87c60582494c2df11311cf6060837e8e770714432458781fa161a2e5c0e10b95144e2a485128b0f0fc44da450b86ba142c2c346c387ea26ca310c2530c4108b6102822c87671b0c39d83af07661cf239dc6c30d7d0ee61dc83bb0e75249607e89b492272244298816291d7028c0b048e9807a069427b46df83e224e214fc29f0dbd225e32a846f0c1d21a620d89128b830454434449389261704492427384e60a52115c897045521b6298815e8e07040c43646f98e060a7437c44f589ea13122f1c1b9032915ce2b985e3108908be0d680a1045d234611c825491970bf41b6488b813603a4094815e8a8f0bf444542778a8e09da45fc28f052617e226ac47509a9228601a897c90e716e404548018102021423480748e8b093c0c74741808e2672398c44f089224aa396c26310411bc614784aa874f0dc41d3430d87f2116c18688b08ddf06fc0bf44df83ae09f223ec4df08f9117e1fc845e8db7204420087ec89eb173426842a185420a8c378445f88be13d2352c4b30e82232c49645e9896623443a0455f883a10643a2455785fe256226ac4b309a9003e2928545001d10f6035808884e307b44dc424781fa21320e4c7390d8207241dd872c83930ed4439417782ee138c138417784761b0439c88010e5a072436d828b047a09b421e86ef052a1a9437185e9046223a40bb82470aae178c458873083930a2c23184d10bba157c0e4480184761b041dd873884e308ec39c86c1051609b421e8800839307241438271021621ce1e187249003098c47546a5853a08ec377828108b61cc22e5c0bd1281167e04b896a899f0464494448388ce120a237c45f117d10fe23384a2887b096c3774439891a13a2142c23d1001095e22c846e8477167c11d8439050a0a2c351424987621aca11dc5ed0ac208ec2f785a30ab20a7c25b823d0dda1afc12d89bf04ae09540d28248857f0abc15f437f81ce2282124c5ef0b46131c2ab82830b96091c21e8249087e0dfc2948550896b05c44c8443f82de10fa222c2ed09f508760e684810462087221cc4b7087110fe2a4853f031a12d40bd4439847a0a7c21c84d1087e1112137c1e303d6114211dc29f04de08ec35244458872133a21fc5dd087e157c4394331888a23d419882f706d9271e0e08864925700dc018833084df0a1c137492781f2037248ac2ff06d1210e0dc81988e8312cc2dd45cb854211dc0e5884289e711e418184f28ac711a40fb44b1883e1d02220c1b5122910f6265843d0962172c2b185ef125510f6220843c8bd312042f448eb852a206a42cc05f11d5151e2a3827c8eff119c1b1885889070d8c183832c826b04d43bf4411890610422a3c1cf0531062e0c585470a4d2486297810c9103224c0b0450380da026c08b8502819702fc06544138906104a438c1d1032205d20f9c035006207ca42cc307065d1d1e23388588b6f02c404143a7860a0e9a237c46f0b6d174e20f874688ab11542e94329888a112c194478983a60a9413e44a788d2129a2f4c1cd08d211422f3c2f5059d153603c828d0f11077e14781c7044e21140ef854d0bcd133e2f488708503248444084ce847708ec1408926937f096c25b84c493070fa42c8493785ca24da4a8c0e912a10e66071898281db03b41cc490985b624224a9c0e912a5))) (q (ReplayFast.packedGroup 6 0x10400a424181ca02f412080ce88bb0ba439e445b866e25b422382c888b30c944cb801f0d99115e05982f713190dae17f89c8856303c42cb426f8172127c17f836a842705c4109804505f624c4137802705610236245808c88970ba41cd40ab8156019a21ec7e3104e0f9c4124435808a06e4033408d811a170a20fc2a30d41106e3ea87db091e1f7212ac4bb04a9106612d84b7098d0a8604d8117058d01d603a89a0853f0f8c0788936823b027c08e418b85420a7c36e400f8182043a005c1a1001e143c04480090016062a06cc24d01b11016049888104bd0f461788345135d0f361c483dc878f248428643c1849e0b1a0b4c2f706d5059e0b3816900cd0ee6060810c85a30814133419b8332066c032802505a10e1e25e82c508e60c141b8858106710b061d982c10e7d005600a854686f700543a0433b802a1a22198c01511110cb600a8848804f00540134313802a216a186c01510a5019e00a806686170fe411c85c885a7005417e8882859b039406a42c7818216ea0f0c11503c10b061d783b885030b6c4e6402385e6008a133c0950eed097e049843c8033112c198400d85fe260a003c02f1211001618b80070a0a01f4002800d003109460f489b8848b0c5c02941df83be0a4c14886d4846b04544b04227805602842e0422581e2046c49541ff885a229a0fec0150aad07de014896a83c302544ce41df8b8e1a8a0cac5110af6022c00682c682f303ac121825e80f30ab416d82ba80b300a404984ee80af16c404081ef00e9015602f805d0869014e04d895880870b9415b40378256252201ac0e701ad00ce00a80431145008e1c688df00460b4a018c24d128d0066017831705c6173a00bc3cb09d1005600c801700ae01541128033082e005434d86950832094434c4015802a192c018860f0032188c31581f703be1952019c0550cb2099c00a862b08e2197432584570062183c1478227092500c600c805300ae015411a817903c1005603c864d04ce07dc32e835708b2014c02c805500f20c441b5862b006600d401b84c9002a1344018831b0fee09143e44031806600c401a877d048a1e2a00ac35708b211e4181805300b2015403c831106d6089400a8019011e005c02b85e50bba160c2d484950922105c0ff833b0e9a0b04279841103fa06543cf41ff86ae116400c801700ae07fc10184f303261d6a0f9c44f065901e603c81f30cbd09ae3d282030ff907de02a865883e719741e383d11151078614a81f280ab18ac03c865f00ae0154135865d0caa196c0fb8417050219240f0849d09320b343078573112d0b360188035115d07860fb841703c218fc45885cd137d07de32a8019002e015c0fb82cd0cad07de00c8623002e015c20381950c7e096c0fb428188b600643118281053611f445542cd832622920fbc1890fd507860fb81e084a3064c209422580f2197a0fbc033006a08fc12087be83c300cc01a87f3048a1f1203cc0790cb905e600c8053006200d402b846b039e08d40fb407982f201e424684d300aa014c02b805903c20c441b784e1086e169c1db82250e5107860f080790cd618b42018666844b107c34341e180a6016403c848d02f200dc018832b06da0cd4019837b0722134c02a805709c20e8421b837d03c220ec42a8577107907860bc807900aa014c02b80590616118c352868682f300cc018803706f60e1c019803706f60e440bc80790cd61a94333417980f20154029805700b20ef42fc86010806181203cc079059a05e403c81e1111e19ea0f0c01900f2189c16684cb09720ec434183c10ce61a3c112830310ee186422f85f082f30edc3454079879a0b3400c80790c3e182431281790032182430f8031006a17dc14c854c80f30f3403c86170c16094445885dd1082135c306407980f218cc42285dd1082135c322407980aa014c02b8059117e071c23b82cd09960154029805700b222c418685e50b56078403c8313080a17e20f0c8b10bba210426b85e50a960b340e3846103c205e431443cd88d21f4a166c6590c96119c3e942678032188a12bc03b0b95094614885f48033095c00c863d0d2a05e4128860700f20154018803500ae099c3238786803300643dd825104ae11940ec82cd113e13442ee8841079a19441e0888f0c9a21dc32743cd876a17f200cc7bb0032095c259825100a611940ec87bb00aa015c02c88bf053213442df85dd0536210426c4257803209443dd84d300ae01641e6841b0ffe138c21b845d0762095a22ec031006e20ec18d879688370ec430e43cd8032094416687bb09a6015c02c860f0ffe138c21b83cd0ca20f0432643cd89660c440298059066a0dac2d3888f04ae089433c841f0cf5095e34a841f0d35089643b85f10b5211d423084ab04fe0ef40f9822504ae180a00cc6910d3a094422e82cd0f7600643ff861b079a0ec434243cd911e19f425c83c10cea11d4378863880330b34447867d04a21eec00c805700b21ccc21b83b10d0a0f0433a82cf06060d5c48185e10d2d09461668033006200dc12883cd0cd5094616682510cce00cc0188037079909461668033006200dc12883cd86f60e1e1f4832a84a30fe43dd84b309060e441ce82510ba2177449686690ffe184433688450c59094633187bb099621042c688770cc20f043328371070e136427c82510c810b3616683cd0c95) (q (ReplayFast.packedGroup 6 0x12b6487814d09b911ce0ab81510fa20fd43ec42818502205222ec7c1025a1f7a140c8130f46204414087d48803103c2f143af8356100212dc25b075e117203ac0b300e90c26184828b078a139222ec7290f5a1baa22dc097014a1ea20f3c1e710e10e561e2828a800700ec29885350a42000c27d436d836e13f2194c3e708b90c261ec828a85230db4194428b88b60c241ca829107aa0a2a1cac3950dda116e18483bb05210e561848291072a0eec38c439583920c2414883bb0e2a1cdc43b83950bde168c20c86f686130f4c184844187760a2e1d7872285070a0c373828b0dd9096e37486f304b61c82148c3a907960a42185c02513210a461d484410522133439c87190e2a1bb41b88877097217b437b830b0e5d11061d483b50523110422d829107861ba2220c44108b70f0c39144418786110439283c308b617b427888b10e39116e43b871688830f0c38741d1890e08820c8c1d103210c261e483a882170ea41e483a907960ea41e184410e721c0439187190e2a0c240854441876a0f0c22043bd90c20b521d4c6b504771cac25683d50d6a11cc11d811307521cac1de870a874f0264285423b8dfe116c394823b0de9042e08583a688b7116c39444f58b7a14a2253c4810462129a26ec7c70fca04543ec44cb91761f7a256c3b50e350a26256879083af0a243ec417583ae05d2005c097001508b60d6822c86530ca4393436d86521c4a031c06300b60db2262c06d00de1dd2116c06f04590d8e21d886312a90bee1b186cc859b0bec21a40cb817e26a4065424d849a0b32256c1310fc912ae05c84aa893b02cc24e85b08957015c27a849d8bd6239a09dc1330275087e05988da8323064410f4293896617cc262428d8e561ad414886ea8513046c3f241df83be1afc36c828d0dd9046614481190dae0a4c38042898d561a7c14486be892b0254255448989121c8c1d786be891312141dd8460890b1c6c39583b50d6911ce38d83b50e55116e38281770df511060e486fd0de608ec390441388261f1221cc5250aa1107616e845a8317062c37c849488370ab416d82ca882b06b4239441382521e3a153c2a70f8106562a881950a4d035e29885330a4222344b980d68823038c0af43f581821e8206cc0e301b1016601c805882f306a40bc419f833e23620fbc09b03ed0e8605b836c870f203c3e6824d1015066e207819a86e702b4465400380061e821adc531096d003e037800e86b30f94475435781d20332195c3bb075e1b92194c35b06ad0aa605b83f511950a1e20987de8447088c19487bc844704b4154412f813202943d1409d813a027c40a40eb84ae03ac3e74119850e0a2c36c4019823210e4246815107961e7400c8373025d00661e581190446236c2a5848d079610e408c83db02a2088c00c84dc865304cc3e342a982721f92153c1290f1904661e5811884d305cc0c941e9870e2062097c32909b904662468119025e0aa4242412f82320a9c246879d0a8e0f6c2a584390b4a12b4208810106ea0cac49988f902b6110449c81e904d210743fc88070fd220d441f88371052028c099823f0939046621c854b023204041d085d9091a1e741ed83a90996088c1c888b70a9a0d6208cc4390a8e12343ce82a707b6152c1d4841102960aa408c8415025d04661c8848d095a0462153c37708220a9c14a441191f2152c24684390b4a12b41ed84890f3a0ea42428411083612342568391083a1f2c08a83588813038c07787ce870f1fec2048812823304641acc359070d155e05b80af11e90d5e1ab870a8a9b104408d841a8233104420d8119022a1f1a2a5c3cb058111c61f2889888931b6c40c429784fa0a5a209c7c1022a1f52208c7e70fbd002e072800a810701cc04141f3889207ca1c3c6b90d661abc1c386b086b31ad41ac86ae85830f5409ac2c108c5002e127800a825f17642098410823f04bc238811f026a1ed22a3c065120113e60e1804087631af43d786a2860f0c1c4bf428385060a4438042c185820eec1d844e184ee0a5220ec4e1083a0eec274441388260b3c012819289eb07940f7845089e726ac04044e9891a1b24365443987d610e2273c2f305a91216242885907410cbe235832e81d703ac4a044e18abe174c3a14415860210dc20a806109c10d6e1ac835b0e0d1386179859089b3093416344ab80de12aa200c02d08020b9c3cd44d7808a06d40334421829a1f52002c3171316001428284210ada0af2268c1d1039a05fa20ec41d0e5107e617181f881570b8c15d4041808202aa122c7d50f1a091440844b1808a019a202c0e30809107620e84b089970c041d044c787ca20520f0c7a30fbe1f040f087d487631c2c1d8871a86af0d5c38844c3864a212a25ec04705de019a25bc0e902bd12ae045889110d9127607789430ab625ba24cc0b306dd12560c586e2892703a408a886b00ed12461d0837d0917154446389a689070bcc1c6847d81f60e82223c02f0b9d0a0619b896d088e0a021aac09f09de13ec4488505130e0d5403e447583d216da239c8030342202a12ac15f112602220c4c8f300f104be238812f0b69048e12d818904a9047e08f81230ef111c63c1877a8017080c005446f88de0c6418a879288df20e418d879488cb1e8c19b881288c71ad435f8461875a1aca09dc13b0f09117e013887483fb040c05b81fc802b) (ReplayFast.packedGroup 6 0xda2069c7df01c6055c3e6402381921f7c3c681bd0fda00b402e806500c20c4c3fd816f038a067440780230f46034c0aa87cc81a7067402e806500c20c4c0e281bd0fda1fec0b7802d01921f7c3c6880f00461e8c04d881901c6034c40b88c30a4e0354094c14f0fa9034e071880f0f1a026c0e2881900ba019403083130ff606f40ce80d30f820a9c195815e81a71fb4016803d06ea204417388790a4e035406287d48047026c3fd803d103201ac10389710a1e151448d818d04a6101c0f487cd0046205c07884448193001431d407d8faa04843e04005800a1f3403e81d70f81027617f843480fb00143e683df019201f43ef845d04ae254405f842080fb00140a387cc803b026c04a878d118a1e8a002c0d307be0fc40a083ed102e00743e08005102a0ba439e87d4800b205417480e70faa0df41c0881302521e3404e812500da0c6403e85010a1222442c5836306ba0d7c408833503f2001415585e7103104a61c088130faa02bc0a487a3025e04a41888315034b0afc40841298702204c1c1837d05d2039c07e803b074e0cd421d8811023a0c3440c83af0fda04a40d2886f0ff504a601d80e7075e00bc17489c300a210342c4856509820d7c22a82bc823b01940ce82cf0556111a00ec1410faa048407080c107e220541ef80cd0a2e146c448850707da205c174895d06fa0e04409836310220c5408e878d015e0524097801d02510d8e4a7843b0f4604bc1a3c335119904de09b88c11349034e3ef80d307d20d1c40b8811078a0eaa069c0d307ed0d1e01787df01c6018c01d83df07d2205c17283630f4602544be8161056222643e085330a6a0e040ce8347112a204c3c6889b008e0bc4059832310ca1f54405825d12bd0d8e1f488170fbe0f7c0a783490faa0d8c39e878d06fa0e042ed8813138a0bc4243834d12fe21ec49c42fb86ea08f64d387c081a70e843ef8063102a028c1ef810912be0bec1d2823d01a61e8a11ec0a3113a257c25f80c101c60d64298852d11220e443b0875f12da01bc1c2810d0b1e08f42e440d381a60564407838704a6041c48887fa85f71f7c071806307d220541ac85330ad614c429683df0faa0bec3c6800f0f4625fc18883be87570f8c19187d506aa204c16f83810e790e8619187d486c703c41f18063013605842998347102214642988521137a1f040eb87cd018222744a6837d10260d561a0843a868f0b944bc432b8a6614644d3432384c60c7e0a8814d00c60e1c353430985d20b741718817102620441a883890875095e04a824182aa1e8a0f0c2af11b9008605983251001007600e83f11029007603083df01ee041407e810301be02bc40b87c105d204bc015880b0f9a00840df87ed003a145c28d851f0a4221e42ce844b04ba251a00ec241101a213c0f8801c837f02f44728243127504a607080bd04ae03340ce851b0a3e0c3425e856f0b3a206440882bd0846226a065c311023604240e181c5101603bc0df87ed005a06e43fd803d033a01740ae8087012a032c0948085061104a60e181c5101603bc0ec812907c60ddc40b41298f6604a43c640cb8f461f5403787c103c2090c1d580ca86131e3418d881106ea205c1f18929057e204a17dc3190a050356060825301a909560358039013600a412a8898854708141174295868223fa146c51304bd0a2e03186a085130c8c18f8450850711a442e4279883e1a9a13bc4b309761aa20bbc6bd0d5605dc353427388620ef2138c77f06c508e617d84a8824708e4091412b87e204aa12dc11711ad0646243819084ab00e41aa400585c60012091c2a3024508be04a8254844f03a4113422d81720bf4198422b80c61a8a114c3b70d6907b605d80dc83af0f1449941d386820da20bfc441090904ee09d8288827302dc42a413390660f84418412b868e0e8200ec01d02fd04a602e80610da1018e1318062822706a40d887f881b30a940e9888480c70a2c1e2812b00c6052c0a0827705160c241e7812880c70a2c18483cf00c6096c06c822f022609c440d412b80c624f41458309079e018c095829904b607b43f181310f1d04ae1458309079e096c3f18133103504a614a822a80c70a2c1e28062824f04a409381390f7104a63ec81210f8d044e20987e281b31f8c09587c480c7018c47b80d905160f5c0a08149028e052c1d084e1061208b43ec87d10f56206c406882b08b60304102824d108e1dda031c0d906120a2c1be83d9079e0f5c0eb8151029a053c089829903b2072412d87e3101620843e787a70142081403187c5025215443c7852903e215543f981a70451018e491884d00c6209421e87270e52123c2f4411386120a2c1e7828d022508ae141811384b6206a06cc1130c76036414c81d905160a54184848d079e05040a4814b04b6221c26f87d7101620843d38193012e081420a822b0eed044e06c82950612075c13981130532053c12d88870f4e202c410820506561b82117c8b90fc5075e1458309079e096c3f1811b0fad036624680d9061205040a4814b03ae08b6141827903bd075e40d880d0fb21eac116882a81b30c24145848d06fa08bc0ef87e5103620340eb81ad014205440a6814f10561f443d580d9040a13d20ebc30903be075a117c1d9051612341e7822f051b1104146422f86120a2c1be87e51036203411785530a4a11cc41580d90fa2)))) (q (q (ReplayFast.packedGroup 6 0x2f403e880f070e00c429485230a42157428c853102f200dc44587ed101a1b7c3c6407d803e05643d140458482007e1d080070fbe02043e6806301c602540428003008a001c3ef807d01021f3403182611016007c043847901820a6c0378095001e043418281cb00c607ec00387df00061d843af82c707821fec104826911c2153c3f6856104ca0a1422981dd04fe08fc0fa86d4810f001c3ef80810f9a018c0718494810b14bc217408182ae01f600380450212021c0ad801f101e081c3fd81fb000624cc1ec819309be062a022c109000e1f7c04a87c1050e0114032c5190a6612da022c7c1000e01dc3ef401f80c6001c3ef8267112214c400f87cd01c6246200fc01f000e1f7c13388910a620254022880b01de011e031815e808b030c00387df124e0e2c1128816803f001c3ef8267112214c40848095003d008e127801c803f1f0414384b6803b038c46740078292052c3d1880f000e1fec10d82070515001e003837d028e1f340a087d50182052c0a487a30076000c0028045003a008c012816d032205cc0b88885044202343f682d7005a204c1c08817020a0aa400f8067102a155c1484023800e0df40028023008e23c440b4047800e051c3e6838110260014001814b0292007431a81fb0f4600ec0cb87b109fa16cc0e884a31032075409c898f102a1e34097802904be143c079880b02062442011c01d03f6001c0a387cd02821f540a487a3029600ec00182d90046205c1c0881305e20bd4177881510322044097802f0eee143c07989c3101606ac1b687ed09a20882011c149000605043ea87a305fa0be417988151022204c15689950839007600181930282052c26f801c803f01bc17e82f9102a20444b682ad0b7100760a5880f000606642d2818a800f05043ea81490f4601bc0a387cd0182052c407801d102e00d42938511000e2054097896d12e21ddc04588130ff607ec19a819b02821f540a387cd0182007440b80350a4e14440a487a3000e2054097814b101e01bc4b887fb0eee07ec40c88c311c21fb2003c1410faa00740038816803b051c3e681410296203c0a487a30006041400f8023016e0072011c1410292007c3ea814b028e1f3400188150046011c1c4834b069a1e340328811062e1c2419781f304fa0a5c08c880c80cb0e241b183750a1e10e43e040238292205409781470f9a05043d188130502008c16e81950389007e17e82f905e60a0200ec4b100ce1fec10d82070c41001e0a387cd018200d4291851902120014492807d0479000e00187d5003a096418f40038196007c001800700ba01940028081064e020c1f18817068221541c481ff05a9020e00283a88103001426383a8803f000c1888109003a1e3406487df099603bc029888d0a66219a001c007003a0174032800501a61e8c06481d30fbe02540778109033a0174032881501d6007c0018335119a22442988082803f1f7c3c684cb04a9000e3ef80850102007c167837d00060e3c3e64003812a03bc06087a10006149c26788e5101a07c43f640eb85c60692069c06100ba0014069816b0fbd034e003800507a220544bf878d033a05543e6830912e9001e00380cb81921f7a003c0d30f1a026c0148323003a03bc3ea80071026067402e8065000a03ac3d181bd102a0da419a825b119a143c47680cb103103ae069878d01360c8c3ea88bb003a05543e684d902b2203a069c00701a603aa0dec083112625b2075c0050269034e031801d01de0c8c3ea8007102600fc0ce8065000a0e8c1e98693102a131c16e80a301062264298852d136d001e40980d30842051c3ef8063003a03bc188819d01d606f41f18817000e124c40881c586ea1f020dec1470fbe140c0b0878d0a6222440de8811004220544b68240837b00fc01782db113103ae0a382570fbd034e40980c9003a096418887cd01ca1f7c03183230faa034c3d180c102b2203c1c384d9049a0a8402580a30a461e3440a8541064a241c40840d38f9a0674002809501a60fd4469889d0a460cd4263888d000e014c40884570f19034e3e680c1007e06741c08817000e204417d83750a2e1f0444880eb05862332011c14908c9007640580c90fbe008c00e88150146071406981bd0fda00b402e806500c20c4c3fd803d033a018c263889901e203a440b83770f81020e0318358803b202c0e2802301a603243ef81bd0fda00b402e806500c20c4c3fd803d033a001401088110892007434988fd06220c9c246843f03fe12042ed87a3012a020c47f827305560df415c829f0a82205c27b838d01c61f32041c819102607a415684270b5e0ae200ec80b037a071401180210892204406980c90fbe206402e806500c20c4c3fd8005066a00741b783110106204c15685d712c5020e40580230042017400280c90fbe215400ec335037a071440880d30fda00b402e806500c20c4c3fd803d1032067400288b308fe08cc041801d118a1f543d188cd0a1e159c27d896301c603c440987cd0906205a010c00508ae1e6423f802081a7206400282eb05ce0b8440a88111026115c3cc82af0471008e40580c90fbe06f43f6802d00ba019403083130ff600f40e288190f1a008c069815702a205643e687d50f46075c17582ed05ce0b8440a8817102226c440941d78136067402e8065000a13bc4ba81f7112220541888987066a) (q (ReplayFast.packedGroup 6 0x15c40008751007601341fd83f905e60dec0ce8051013202943a5875d09f2135c04181bb0ede1d643b1895b0ead011e000875107f60b9417182e705b61db43b5876f0ed2041405b809d01d622843ac8763033e1d5a01ec063134d00e601780130ad100ce1f98770802700043a8803b07fe0ff40a081490ea61d2c060807c8003051c0008767005e0ffc1fe875500261d3c0aa814d0e961d4c01c809500de02fc08a84eb06b5004e000876707fa0fec1fc893306fa0e2c1c7876d0ed20b9410a4001829a00cc3b680130eba00043b580a5009a1d4c0a3815502ae1d543a5876507ce244c1684033829a1d4c0b5803300de05b2019c1470eaa05b408a80130eba013415181570ec90006009875d05ee00043b680330eaa0cec09e819d0ea605140a187650e96081404b806f0112143c2b3853d0a8a011c3ac81b7036606e43b187570ede059c06189330e9d00ce000876d05ee00cc1ef847d00020e2c3b6403380021db40b580130eba0284096804d02c214cc28c8077029a1d4a000c2f7007a000401580290e9e1d2407a80b300890006000876f05da004c3ae81af00661d5406d80b8800300cc3aa80130eba02ec0008759018e1da406580db034e12d43ab40cb805a032c185875681b700fc050804d07fa0fec43c84ef0a6e15d4165837d1266272c3a740cb8052130c3a440c7855e0d0c48580c68003068400040c78b66103c0b982b308a1011e1ff83fb008d00f6009875d00661d5402e8061033a00f43b7809d0eb2000405dc2df017307843b44047831a0804101876502a61d2a01ec19d0142013417680010eb206dc3b1815f0af214d40234001814201340b6803d07fe0fec101818d09fe1514277850f0002022203ec06f09d500ce17b833b016e04f43a9819d01ee004c3ae83ff07f605140a187650e96025c10287770a1e15142bc818d0eb206dc166876302be1dba009c3ff07f6004c17b80b900661d8c03e875501ee0cec04084d7033a1dbc3ac80bb0eda057c2d684ff031e092c0a28764817702ec4bd407d802600cc3b1807d12661d3c09680c70eda04240a6819d03761d4c3ab89610a3a059a063c01300fa24cc3a7812d07c61ad41f7877080fb004c019876305ee02ec3b683e300f902ee05c80fb0212020426b819d03761dbc3ac81790ead00ce0e0803280fb004c1be807d01760bb43b780db010102ee026839680fb0e44009837d0b36164c2d0857502be1dbc040849f00fa0b7c3b482af0686212c11b828880fb01f40ae801307fa0fec05d82cb01361da43a482af098501f600980b905ee04b43a780f5019602043b183750ede1db40af85991335004e3b581470eaa028c009876d05d20f9c03e837d009a0e5c44a893481771db43aa804d0b2d01f60a387550ed6004c3b683e7014601341ff83fd12661d3c01581550e9600e406e80bb018e1d4c08a806f00f903760aa874b007224cc3a7802b028e1d543b580130eda0f9c17480a301f21d8c0268935009a03cc27d876f0352068c3ab82130eb101f6275853102c1004e0a3875501f21d8c3b5804d07fe0ff407d82f902b61dbc0e184f900fa1d2c05880390e9200a4035838b029a037449980bb0e9e047c009415b81f6028c02683ff07fa06c4175817d0eae06ec022804101621d2c3a4803900522434035815b03da13aa0bec1b1005a056c0a689330ea61d3c0b3851d046905e601683fb07f2030c0ad895b0af905b60aa874a82d70dd43a740f981f21712019c2f7017200ca0b3c3ff07f2090c0be415f87f60fe426081b105da10a20adc38d0ed200fc02680c305c215fa097c0a301421dac3ae80e5836a0232061c3fd07f60df41c6876905c20b2a026c0e50eaa038c3a880e90e9e030c078876d009a0ff41fd83f91266237c1be83750ed208543b340e584c61d8c07281470ea104a61ba87668233046412486be82331afc1e18228822f0f0c359410d846207342b14013802624fa084c0fb0119009e013887a806f00dc11640eb806e07f2069c03702cd032e01b89c6819300dc22f408d806e0b4a043c0370695021601b873a810700dc1984081806e0cb203ec03710fd009e01b802680cf00dc432404580ce00de03185fe8063046c44e401f8312033200ec2dd08e100563cc847f0d25001e2d284e6800b102c1a788fa8007007c3d18129003e1e8c0188815000e1f7c00e878d013600544468003102e01143e680e3000a030408b805306220f44409846d129900c600e8015111a000c40b80450f9a007c3d180070fbe0c8c3ea824506520df41c0894f102500760018817000e1f7c00e881507ce020a00ec01f0f4600741be8003102e01143e683811026253c40880150a8200141e8859500430c441558042803b0074295859d0006205c00387df008a1f3407183230faa0ca440a802110220b941f18396803b01143e680070fbe01f400e855107ea0e1c3e088510fa9005602287cd003e1e8c00387df0a4600541fa8128802b148c03e880f008a1f3400e82530ff600542998003102e001c3ef80e3003e1e8c002838110260d442ed8217043200c440a80a307ce08ec0b0403191ce0f4200ec0070fbe01143e6801f0f46007409440158a66001c3ef801f0f461e3404d8015029e132a00ac0070fbe011420887cc8007020c00387df098e001c3ef80450f9a007c3d18003002a040408387c11016) (ReplayFast.packedGroup 6 0xab441783c9059d00e617182b70a822602008c7e500460f7c01987d101c60fa4419803900621f64039821f132e0c44416893705ca00441bf403987d220cc05987e5004600cc3e880e300760df41c0882f06aa0d04178882d059e00bc1728025055600e43ec821f018a213418883671036018422384370302044a01cc7e500460f7c01987d101c600ec08d82251132257c29a819d112a019c1cd825d103500de41983e30d69008e05180231061005604d80150f21008e050809b012a00dc40687910f560d8401140378142026c04a880d0f221eac4bf85db06420c9c1064033828e1f9401b803307c620ca019c155029a1f6407d87e5095a1eac03780390f8e03a4019815710560a8c2e2880c8067011c417814d0fb21eac07d84ad008200ca023c03707be120a01bc14d0fb200e43e380bf0fca00dc2568950807300e4499404180de1f9440d80ef092a08bc1518337040e203441880e51009004e40d81a900261fd201cc38b10660e3c41787e5006e12b41f1883305be1f94078837d0b2d00de04a81550f5500ce0ab882a804723140ec8071014e11d40f281ef0fea0cfc2ed826f03f608c4108883502d217ec402882d105e05bc4e085391191005605180a1012a20c440687ab12fe24e4235832103ca0cfc10685da8027206c0d181b1100a12d441a400b83d61bba004c2df05ca20bc157882c8003008c01c800b0e9e004c01b8755006600543a580090ed200043a8803b06e61dc40a7849b09421d4c3b7875d05c206bc1134037802a05243a54033802600541a4874a802b0ff41ff80010ea2002c3a780bd009200ec00a874900d613b4291850d09d600243b48013009a00cc2a8894704be0b0c0fd8059030e1d64470875700d206a43ae80370ec500ce000875100161d3c05e8049007600543a4806b01260102004c013001226c43b3401580121d9c00982f7064a02cc01c8499002a2002011c76d006600243b380010ea201340258749008e1d541f1809b0262008c15881610ed20bb406b82af0ede0c44425404780961d240238033009200043a8803b07fe0ff4060806d09da148c01a404b80121d9c22c801280670df4019402385be10cc0114033802600243b3800100661d42024c01300121d9c01484590e9100ce1c083550ed1004e019874f00021d4405e80130eaa1dac05183e512a500e61f58770806700cc3b680090251004e019876d00121d9c0b580010ea200e43a980c1009a00ac09080cd0026145a01cc04900721d22024c0330eda00243b380010ea20dd43a780bd0ed6013409b813f0e9500e6019876d00121d9c1ba874f00560be43b580010ea200ec0268087027e06743a58099120a1da416e857f010500ce3b583e100721d5401983a8808f05043a9404187fe0ff443940398ed6028c1f3800b0e9e00041cc875080470ff41fd83810595002e00483790ecd00261fe83f90012002c3b682e50575002e00483fd07f20aec011876b05fa00e43aa8105016e01140ce800b0e9e0b9c16d80470ede1da42a180eb114214ec3b181670ead00e6000875100161d3c05e800907fa0fe401c83df12a6012c15d403980161d3c011876b025a0bf4000875100721d8c08384908073002c3a7812d001200043a883fd07f20aec03c894509160b9c3b4824f06fa1dbc42b8758804700241fe83f90155002e00483fd07f2002c3b782e70575002e00483fd07f20aec180810107fe0fe4027804b05c60b6c3b5876901021d740058755008e02dc2a18045114214ec3ab817b03b2076c03f874880170c04026800b0e9602b41a2804109fe14c40b1877107be0daa005c10101021d7418080010ea2008c04284350ec6002c3ac402387fe0fec059874900461d64101828d0319008e207802306ca0152011c993004a16ca004c5710ad215042a488910a6600e43aa800905b2013c02582e505c60b9c16d876d0ed61dbc3b480230eba272c3a78041015a02cc3a5874904be261c0fd8203066a066c3ac404180021d441ff83fb0202021421a87630e8a1d62011c00905ce1dbc171876b05ca1db401c87550aca147c0008751009a0204080807d0e9d002601c87550ad214842b8853f00021d44004876d00b61d3c080804101220284051812f00921d743b587590ea600dc0118762808300bc2b280090eda00043a8803b009a014402080690eb901060008751007601342b2802f00a20674004876d00b61d3c0808541011a1dac03b874b00820c043b788e903561d643ab821111c101de004876d00b61d3c08080390eaa15b428285690aea00bc041876900ee02c43a4806b0262262a041c3fd07f60cdc164405b80721d542b2851f0002016c3a8407d825a238a034c1ad035e1d8c4b2876e801300e43aa85650a3e00043a880090e9e016e05e812d06ad00261fd80010ea215a42ba80830ed200bc2b280390eaa01a43a98521112215c42d0853f0076013403e805b01fe1d8c0af876f009201440d481a3035a1d5c3ac875d02e2103c200820f03f608443b2874b049a002404440838702106a024c3ff07f20124050809b0eba1d244d6825103b205ec3ab407d805e15a42b280390eaa01a43a982b507221132034c52100021d4401d804d07fe0ff41fa80c106fa0e04275876900d201bc036874b0e920d44053808f02b21d9406a87590422215c3ae876f014206bc02840778aca))) (q (q (ReplayFast.packedGroup 6 0xe14c81df0005004e2408469039a129c03a810c80231b1436782c50d8d003e00b84e2801b018c1d8400b84f21b02004c1190d59001e1ef8488800b0f2c1d440038006001400a87e4800b000c04881490f560264049809710621e4440683f1000a001c47b812a800f127402b81e511cd001624b8801064212aa001c0330fa2001c3e380bd01c2003c006883300661f440088381105e0df4004883105d2001c3e380e1005600ec28d88790006206c0df81a3035a06c43fa8805101a20d40b8840f08020014005885f04161142001c0330fa200ec00387c7005603840068833001220c4174851b10f200441c0882f06fa006c19e83df0e06000c0d781a100310046006883300661f4400387c7017a004428b85210069004601987d1000e00f43e3400f80c60332004c0330fa2001c3e380bd01c2003c00487e4801f006c1ef8021002220bc178800d106600cc3e880070f8e02f4070803b016e04e41b484670622003c1be839308760b3c4e2834d105a0aac23d811d088e0adc22880450aca040c28f881b019e06b40d888ad101a20d40f18182801f00cc3e880070f8e122c0a0800e8023008400d83df001a20cc01987d1000e1f1c05e80e100760b7c1c08011004602dc009882d00c6003441980330fa20e0416f80070f8e02f407080ed122e007c1888423122a20d2010c0210066003441987d1068220bc1c083350f56001c3e38195001a20cc16f8341105d004e17b801280430084012882e80270674009810300890096006883300661f441c081490047001c3e380330fa2088c24540218036001c3e380330fa2008c245802306a20f7c006883300661f4400387c7017a03841be894f105a033428d856f004a02b4178859500420da2012c1490679008e0a7800e8037006c012800d0036001c11d83f1116a049a00dc01b00661f44003848b0f8d006e006883300661f4400387c7017a038401d837d070220bc066851b003625a44a580411061006e01987d1000e1f1c05e80e1019a147c2ce800d1066013c1cd801b0fca25140ce825d0f02206a00dc0330fa2001c4be87c6801b00cc3e880070f8e02f400683df00361f94011895100360096003822280370fb4006c01b001a20c400387c70fb200943f280a3092500960068831000e049c3ec80330fa2001c3e380bd01c203344a28517112214b40a4814b0f5620ac0378025053a0ee2012c0990eed006e0a0800d106200cc3e880070f8e02f407087e50146002611180088023018c4a0400f800e049a006c007001e1b0c006400f9366088a006c0070f8e1f9400a80330fa202f4070800980ca0332003c00d000e161c4184007801200443ec80070122003405a800301521eac05787910052003c41982e900360cd402f8337105e0b3c012805d005e1ddc2cf81fb03262012017c00d000e02bc3c8800900221f6404880b5000602a43d58029001e20cc174801b066a0cdc417843b105a0c5c02f82cf0556143c2b68042803700cc3e880c1119a143c29289c3129a06bc0d0882f003320d442b8804801f00443ec800d000e02a405784c50f221eac1a9800906ea20b4237891d024a0cd419b81f9105e0aac4c2400780361eac04c80110fb201bc00c80330fa20dd44168007005e1e440928977095e003a017c019001a0fb44774007803200341f6801b0f5600443ec83a3000e26644778790800f003400c83ed00361eac0048335066e0f74417814b000d006e0a4800c803320cc17480330fa2039c00887d906a6003407e803b026600643c88029024a0c6404f89890a0a142444a84fb0b1606741af8045072e0e6c1c08425105e0bd441a401986a604cc00683a9002203f41bc80d1003613cc227827b072a0f2c0bb4009801a091c004882d06ee20cc172801907be00ba00cc7d900661f440608009105a0ddc41982e506fa00341bf8925026500460a0800c80130dd4004879110660df4006801900661f44060806d006a149c288800d01fa05240a587ab1056024c12f8971040a201440680b5036a12c425e82f7105e259c418400990660024008802f86fa003401987d10e7a00660a087d880230f7c00881328013003405780fd05b20ba417682df001201144188835105e0a541f8842d0f3100461eb8456801b1f9401b883302020dd4416803107ca20c400882e705b620d4006882e802300dc419810100321f9401883e5106202cc17e8045033a0dd4416802f002a00cc3e880e3007613ec028850f0aca0044188899f056e20bc15588d4802300dc41987e500620f9441882fd002a0064008897f043e1a4c3d583470fb100de3f283e3006300441d440198fca004409d803700220dd441680310fca0f9441882fd0f220c6c09d80330fa200e43ec80c100da014c28285010a4a15b429683f5133e043c1be882f07460eb41d98341079a09c400c86d280731f9404d80330fa2038c0a789b50f5500c609d86b5002300cc3e887e501c60f7c01180110f2204ec018837507d220b441882e312f20592018c7e500460f7c01987d101c620cc1fb83530072053c3ec80310a060df41c0831b105e01061aa882c807300cc3e887e501c61dcc00087ab080a01ac0b085310a662244446808b134601ec1818479063a071c221858506720b7c1c082b08023004441883f706ea20b418a839d073e1f9401183df00661f4407180390556) (ReplayFast.packedGroup 4 0x136c2f785590246006c35c400587be001200ac01507b6005401186a10a2a1a8c0e78135006e00940e44023802a0cd413681fb001a098c272800b0e5a05440a5815702b21f5c3f187cf0f4e030404a806f078e233200ac023002a1392011c263001a008c01587e30282052c4108789001500ae01186af0d6a1a8c35386bd039213542f785a307c61062012c6bf0d7a100c35b401d80c613940068263004a00c401e84df005605d400e814f007100760dc80631086002c019840f103e20243f780d3103a029401681a70fc2007406f80e9109a1f0a015c4df039e05c401d828b001620240a7826a804b139401583ef004900f6131800d00c600f40e78991007e010c01c8111019225fa021c5d50516002c404826b060e176a020c0630031006e452801a8027004c00d403f8ac6006a01ec283003500ee2ef801a8073036400d4037861e006a01ac21d0035003e246800e806710ac00d40318936006a017c481003500ae234801a805308c400d4025894a006a011c3cb0582247c1e5817f08c5007601f801c80431324422892f0bb9007e147822a8037006c39a83b50d75006e00d871f0786247c39a870d076e1c9a00dc01b0032042c1dd873480370f3c38f4019803205da003c00507aa001a00cc3cb0029005e1e586c0802b1ad435f83d508c1)) (q (ReplayFast.packedGroup 3 0x7c14c80010041002600483cf0d6500261d683c50d69001e00386c080070104001800580c600541ef826d001a098c002800f0012002c39681510296055c0ac87d70fc61f3c3d380c1081201bc04a887c801300540068263000a003c1e483c5054a0444009801700220024243827503ce009a00bc015001a098c002800f07920a9400983c5002e0046004846b04e6208c00886bd09d217a200bc111054a0ccc24380c90011004e009886f0069003e00a8005001a1a8c0078017005e00a4152801c802f005c13b828b0016136c2f785590046006c0c288d10d4d008e23b82930d79006e00b800b0516003c35e84170d4e) (ReplayFast.packedGroup 1 0x18c35f8001000e134c27280028003000400c80050d3d0006353811700121ac41b881d90d46)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15069 : (runProg 6 (evenMask 217) (s15069,get4 s15069 0) p15069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h110 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have good : Claims4 f s15069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7586,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1134,Z2576,(R (R Z4026 u78 78) u114 114)⟩,⟨(R Z276 u78 78),Z1505,(R u117 Z2836 117),Z4630⟩,⟨(R u68 Z587 68),(R u68 Z1864 68),Z3372,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨(R (R Z914 u90 90) u114 114),Z2198,Z3683,Z6769⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7704 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1179,Z2679,(R Z4196 u91 91)⟩,⟨(R u4 Z351 4),Z1568,Z2905,(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨(R u46 Z659 46),Z1954,Z3422,(R (R (R Z5629 u32 32) u96 96) u124 124)⟩,⟨(R u4 Z976 4),(R Z2293 u124 124),Z3743,(R Z6970 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1300,(R u53 Z2732 53),(R Z4322 u91 91)⟩,⟨(R u1 Z398 1),Z1765,Z3072,(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨(R u111 (R u79 Z735 79) 111),(R u111 Z2008 111),Z3498,(R Z5838 u114 114)⟩,⟨(R u68 Z1013 68),(R u111 Z2429 111),Z3827,(R Z7117 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z1441 u90 90) u91 91) u96 96),(R u53 Z2761 53),Z4470⟩,⟨(R u4 Z548 4),(R u4 Z1828 4),(R (R Z3311 u124 124) u126 126),(R (R Z5240 u32 32) u96 96)⟩,⟨(R Z780 u15 15),Z2058,Z3591,(R Z6491 u64 64)⟩,⟨Z1101,(R u46 Z2465 46),Z3875,Z7435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z7634,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1151,Z2623,Z4122⟩,⟨(R Z302 u15 15),Z1509,(R u117 Z2847 117),(R Z4652 u114 114)⟩,⟨Z599,(R u117 Z1903 117),Z3380,(R (R Z5589 u32 32) u96 96)⟩,⟨Z935,(R u111 Z2220 111),Z3691,Z6796⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7732 u64 64),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1203 u32 32),Z2690,(R (R Z4254 u90 90) u91 91)⟩,⟨(R u68 Z365 68),(R u79 Z1599 79),Z2910,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨Z663,(R Z1971 u110 110),Z3428,(R (R (R Z5635 u32 32) u96 96) u124 124)⟩,⟨(R u4 Z984 4),(R (R (R Z2346 u105 105) u110 110) u125 125),Z3778,Z6995⟩⟩,⟨⟨(R u4 Z153 4),(R Z1311 u58 58),(R u117 Z2741 117),(R (R Z4370 u32 32) u96 96)⟩,⟨Z440,Z1788,(R u57 (R u53 Z3110 53) 57),(R (R Z4889 u78 78) u114 114)⟩,⟨(R u111 (R u79 Z740 79) 111),(R u111 Z2012 111),Z3505,Z5989⟩,⟨(R u53 Z1032 53),(R u111 (R u79 Z2436 79) 111),Z3835,Z7146⟩⟩,⟨⟨Z175,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u117 Z2783 117),Z4498⟩,⟨(R u4 Z557 4),(R u4 Z1836 4),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨(R u79 Z793 79),Z2078,Z3632,Z6541⟩,⟨Z1114,(R u111 Z2485 111),Z3880,(R Z7488 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7666 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1161,(R (R Z2660 u113 113) u123 123),Z4142⟩,⟨Z334,Z1519,(R Z2880 u64 64),(R (R Z4682 u114 114) u124 124)⟩,⟨(R u79 Z637 79),Z1924,Z3386,(R (R Z5601 u32 32) u96 96)⟩,⟨Z956,Z2242,Z3719,(R Z6847 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7758 u64 64),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1212,(R (R Z2714 u114 114) u124 124),(R Z4286 u90 90)⟩,⟨(R u68 Z372 68),(R u65 Z1692 65),(R (R u57 Z2929 57) u58 58),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨(R u46 Z667 46),(R Z1975 u110 110),Z3469,(R (R (R Z5642 u32 32) u96 96) u114 114)⟩,⟨(R u4 Z990 4),(R u46 Z2356 46),Z3795,(R Z7030 u64 64)⟩⟩,⟨⟨(R u4 Z158 4),Z1353,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4438 u32 32) u96 96)⟩,⟨(R (R Z487 u78 78) u90 90),Z1814,(R (R Z3180 u58 58) u64 64),(R (R Z4898 u78 78) u124 124)⟩,⟨(R u111 (R u79 Z747 79) 111),(R u111 Z2021 111),Z3545,Z6193⟩,⟨(R u117 Z1062 117),(R u111 Z2441 111),Z3858,(R Z7256 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z1472,(R u53 Z2810 53),Z4526⟩,⟨(R u4 Z564 4),(R u68 Z1851 68),Z3331,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨(R u65 Z840 65),(R u57 Z2095 57),Z3639,(R Z6565 u64 64)⟩,⟨Z1119,(R u111 Z2489 111),Z3884,Z7516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7687 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1174,Z2667,Z4174⟩,⟨(R u4 Z341 4),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z2896,(R Z4702 u126 126)⟩,⟨Z655,(R u46 Z1939 46),Z3413,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩,⟨(R Z968 u91 91),(R Z2266 u42 42),Z3729,(R Z6900 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7807 u64 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u57 Z1239 57),(R u53 Z2721 53),(R (R Z4302 u90 90) u124 124)⟩,⟨(R u68 Z379 68),Z1735,(R u57 Z3011 57),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨(R u46 Z671 46),(R Z1998 u47 47),Z3488,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩,⟨(R u68 Z1006 68),(R u46 Z2363 46),Z3803,(R Z7067 u64 64)⟩⟩,⟨⟨(R u68 Z167 68),Z1394,(R u53 Z2756 53),(R (R Z4454 u32 32) u96 96)⟩,⟨(R Z518 u15 15),Z1818,(R (R Z3234 u47 47) u64 64),(R (R (R Z5125 u32 32) u96 96) u126 126)⟩,⟨(R u111 (R u79 Z751 79) 111),Z2038,Z3575,Z6409⟩,⟨Z1076,(R u111 (R u79 Z2446 79) 111),Z3866,(R Z7361 u64 64)⟩⟩,⟨⟨Z248,(R Z1497 u125 125),(R u53 Z2822 53),(R Z4598 u114 114)⟩,⟨(R u68 Z580 68),(R u68 Z1859 68),Z3352,(R (R (R Z5442 u32 32) u91 91) u96 96)⟩,⟨Z882,(R u122 (R u106 Z2182 106) 122),Z3645,Z6733⟩,⟨Z1128,(R u57 (R u53 Z2512 53) 57),(R (R Z3986 u78 78) u90 90),(R Z7566 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7587 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1135,(R Z2582 u58 58),(R Z4034 u78 78)⟩,⟨Z277,Z1506,(R u117 Z2843 117),Z4634⟩,⟨(R u68 Z589 68),(R u53 Z1874 53),Z3373,(R (R Z5520 u32 32) u96 96)⟩,⟨(R (R Z916 u90 90) u114 114),Z2199,Z3684,Z6783⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7717 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z2681,(R (R Z4202 u32 32) u96 96)⟩,⟨(R u4 Z352 4),Z1571,Z2907,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨Z660,Z1962,Z3424,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z978 4),Z2295,Z3756,(R Z6981 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1302,(R u53 Z2736 53),(R Z4338 u91 91)⟩,⟨(R u65 Z415 65),Z1770,(R (R Z3073 u58 58) u64 64),(R Z4842 u78 78)⟩,⟨(R u79 Z736 79),Z2009,Z3500,(R (R Z5855 u114 114) u126 126)⟩,⟨(R u68 Z1015 68),(R u111 (R u79 Z2431 79) 111),Z3829,Z7119⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R u53 Z2762 53),Z4478⟩,⟨(R u4 Z551 4),(R u4 Z1831 4),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R Z5246 u32 32) u96 96)⟩,⟨(R (R Z783 u15 15) u32 32),Z2059,Z3596,Z6493⟩,⟨Z1103,(R u46 Z2467 46),Z3876,(R Z7443 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7642 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1156,Z2645,(R Z4126 u90 90)⟩,⟨(R Z303 u15 15),Z1510,(R u117 Z2848 117),Z4658⟩,⟨Z609,(R u117 Z1905 117),Z3382,(R (R Z5591 u32 32) u96 96)⟩,⟨Z938,(R u111 Z2222 111),Z3696,Z6800⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7740 u64 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1205,Z2698,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨(R u68 Z366 68),Z1659,Z2911,(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨Z664,(R Z1972 u110 110),Z3430,(R (R (R Z5636 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z986 4),(R u46 Z2350 46),Z3780,(R Z7000 u64 64)⟩⟩,⟨⟨(R u4 Z154 4),Z1346,(R u117 Z2744 117),(R (R Z4422 u32 32) u96 96)⟩,⟨Z461,Z1789,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4891 u78 78) u114 114) u124 124)⟩,⟨(R u111 (R u79 Z741 79) 111),Z2013,Z3531,Z6061⟩,⟨(R u53 Z1038 53),(R u111 (R u79 Z2437 79) 111),Z3837,(R Z7172 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z1446 u90 90) u96 96) u124 124),(R u117 Z2789 117),(R Z4502 u124 124)⟩,⟨(R u4 Z560 4),(R u4 Z1837 4),Z3317,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩,⟨(R (R Z810 u78 78) u96 96),Z2079,Z3633,Z6545⟩,⟨Z1115,(R u111 Z2486 111),Z3881,Z7490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7672 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1162,(R (R Z2661 u113 113) u123 123),Z4158⟩,⟨(R u4 Z335 4),Z1520,(R Z2881 u64 64),(R (R Z4683 u114 114) u124 124)⟩,⟨(R u79 Z641 79),Z1931,Z3388,(R (R Z5604 u32 32) u96 96)⟩,⟨(R Z964 u91 91),Z2247,Z3725,(R Z6862 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7762 u64 64),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1221,(R (R Z2716 u114 114) u124 124),(R (R Z4290 u90 90) u114 114)⟩,⟨(R u68 Z373 68),(R u65 Z1698 65),(R u57 Z3000 57),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨(R u46 Z668 46),(R Z1976 u110 110),Z3470,(R (R (R Z5647 u32 32) u96 96) u124 124)⟩,⟨(R u68 Z999 68),(R u46 Z2357 46),Z3797,(R Z7036 u64 64)⟩⟩,⟨⟨(R u68 Z164 68),Z1358,Z2753,(R (R Z4442 u32 32) u96 96)⟩,⟨Z493,Z1815,Z3211,(R (R Z4899 u78 78) u126 126)⟩,⟨(R u79 Z748 79),Z2030,Z3547,Z6253⟩,⟨(R u117 Z1064 117),(R u111 (R u79 Z2442 79) 111),Z3859,Z7297⟩⟩,⟨⟨(R u65 Z206 65),Z1476,(R u53 Z2818 53),Z4538⟩,⟨(R u4 Z566 4),(R u68 Z1853 68),Z3337,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨(R u65 Z849 65),(R u122 (R u106 Z2176 106) 122),Z3641,(R Z6567 u64 64)⟩,⟨Z1123,(R u111 Z2490 111),Z3885,(R Z7521 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7696 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1176,Z2668,(R Z4178 u124 124)⟩,⟨(R u4 Z345 4),Z1553,Z2902,(R Z4714 u126 126)⟩,⟨(R u46 Z656 46),(R u46 Z1942 46),Z3417,(R (R Z5625 u32 32) u96 96)⟩,⟨(R Z969 u91 91),(R Z2268 u42 42),Z3730,(R Z6916 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7817 u64 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1242 57),(R u53 Z2725 53),(R (R Z4303 u90 90) u124 124)⟩,⟨Z387,(R Z1736 u42 42),(R u57 Z3012 57),(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨(R u46 Z672 46),Z2000,Z3489,(R Z5685 u126 126)⟩,⟨(R u68 Z1008 68),(R u46 Z2364 46),Z3806,Z7072⟩⟩,⟨⟨(R u68 Z168 68),Z1398,(R u53 Z2758 53),(R (R (R Z4458 u32 32) u96 96) u124 124)⟩,⟨(R u79 Z526 79),(R u4 Z1822 4),(R (R Z3235 u47 47) u64 64),(R (R Z5126 u32 32) u96 96)⟩,⟨(R u79 Z752 79),Z2044,Z3583,Z6425⟩,⟨Z1088,(R u111 (R u79 Z2447 79) 111),Z3868,(R Z7387 u64 64)⟩⟩,⟨⟨Z249,(R (R Z1498 u89 89) u125 125),(R u117 Z2833 117),Z4606⟩,⟨(R u68 Z581 68),(R u68 Z1860 68),Z3353,(R Z5493 u91 91)⟩,⟨Z887,(R (R u106 (R Z2184 u105 105) 106) u110 110),Z3647,Z6738⟩,⟨Z1129,(R u57 (R u53 Z2518 53) 57),(R (R Z3988 u78 78) u90 90),(R Z7577 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7596 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1137,(R Z2585 u58 58),(R (R Z4038 u78 78) u124 124)⟩,⟨(R Z280 u78 78),Z1507,(R u117 Z2844 117),(R Z4638 u124 124)⟩,⟨(R u68 Z590 68),(R u53 Z1885 53),Z3375,Z5571⟩,⟨Z917,(R Z2210 u47 47),Z3686,(R Z6792 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7722 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2684,(R Z4230 u114 114)⟩,⟨(R u4 Z353 4),(R u79 Z1593 79),Z2908,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨(R u46 Z661 46),Z1963,Z3425,(R (R Z5631 u32 32) u96 96)⟩,⟨(R u4 Z980 4),(R u46 Z2302 46),Z3763,Z6983⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1305,(R u117 Z2737 117),(R (R Z4346 u91 91) u114 114)⟩,⟨(R u65 Z418 65),Z1782,(R (R Z3074 u58 58) u64 64),(R Z4858 u78 78)⟩,⟨(R u79 Z737 79),Z2010,Z3501,(R (R (R Z5860 u114 114) u124 124) u126 126)⟩,⟨(R u68 Z1016 68),(R u111 (R u79 Z2434 79) 111),Z3830,(R Z7127 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R u53 Z2763 53),Z4482⟩,⟨(R u4 Z554 4),(R u4 Z1833 4),(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z5290 u126 126)⟩,⟨(R Z784 u32 32),Z2066,Z3613,Z6533⟩,⟨Z1105,(R u46 Z2469 46),Z3877,(R Z7452 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z7651 u64 64),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1158,Z2646,(R Z4130 u91 91)⟩,⟨(R u79 Z327 79),Z1517,Z2859,(R Z4666 u126 126)⟩,⟨(R Z620 u15 15),(R u117 Z1907 117),Z3384,(R (R Z5594 u32 32) u96 96)⟩,⟨Z940,Z2224,Z3716,(R Z6828 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7747 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1207 u32 32),Z2699,(R Z4266 u90 90)⟩,⟨(R u68 Z367 68),(R u1 Z1663 1),(R u57 Z2920 57),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨(R u46 Z665 46),Z1973,Z3441,(R (R Z5637 u32 32) u96 96)⟩,⟨(R u4 Z987 4),(R u46 Z2351 46),Z3793,(R Z7015 u64 64)⟩⟩,⟨⟨(R u4 Z156 4),Z1347,(R u117 Z2745 117),(R (R Z4426 u32 32) u96 96)⟩,⟨(R Z462 u42 42),Z1808,(R u57 (R u53 Z3122 53) 57),(R (R Z4895 u78 78) u124 124)⟩,⟨(R u111 (R u79 Z744 79) 111),(R u111 Z2014 111),Z3534,Z6077⟩,⟨(R u117 Z1053 117),(R u111 Z2438 111),Z3841,(R Z7237 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z1447,(R u53 Z2808 53),(R Z4506 u126 126)⟩,⟨(R u4 Z561 4),(R u4 Z1838 4),Z3319,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩,⟨Z811,Z2081,Z3635,Z6549⟩,⟨Z1116,(R u111 Z2487 111),Z3882,(R Z7511 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7677 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1165,(R (R Z2665 u113 113) u123 123),Z4162⟩,⟨(R u4 Z339 4),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R Z2883 u64 64),(R (R Z4686 u114 114) u126 126)⟩,⟨Z653,(R u46 Z1935 46),Z3390,(R (R (R Z5606 u32 32) u96 96) u126 126)⟩,⟨Z966,Z2248,Z3726,(R Z6873 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7768 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1233 u96 96),(R Z2717 u124 124),(R (R Z4291 u90 90) u114 114)⟩,⟨(R u68 Z377 68),Z1712,(R u57 Z3001 57),(R (R (R Z4831 u32 32) u78 78) u96 96)⟩,⟨Z669,Z1977,Z3471,(R (R (R Z5648 u32 32) u96 96) u126 126)⟩,⟨(R u68 Z1002 68),(R u46 Z2358 46),Z3799,Z7053⟩⟩,⟨⟨(R u68 Z165 68),Z1363,(R u53 Z2754 53),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨(R Z514 u15 15),Z1816,(R (R Z3232 u47 47) u64 64),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨(R u111 (R u79 Z749 79) 111),Z2032,Z3550,Z6309⟩,⟨(R u117 Z1065 117),(R u111 (R u79 Z2443 79) 111),Z3860,(R Z7342 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z1495 u89 89) u125 125),(R u53 Z2820 53),(R Z4542 u124 124)⟩,⟨(R u68 Z574 68),(R u68 Z1854 68),Z3341,(R (R (R Z5436 u32 32) u91 91) u96 96)⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 Z2177 106),Z3642,(R Z6730 u64 64)⟩,⟨Z1124,Z2498,(R Z3978 u78 78),(R Z7530 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7698,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1177,Z2671,(R Z4182 u126 126)⟩,⟨(R u4 Z346 4),Z1564,Z2903,(R (R Z4722 u124 124) u126 126)⟩,⟨Z657,(R u46 Z1944 46),Z3418,(R (R (R Z5626 u32 32) u96 96) u114 114)⟩,⟨Z970,(R u106 Z2269 106),Z3732,(R Z6958 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7832 u64 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u57 Z1248 57),(R u53 Z2726 53),(R (R Z4306 u90 90) u126 126)⟩,⟨(R u1 Z389 1),(R Z1738 u42 42),(R u57 Z3013 57),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124)⟩,⟨(R u79 Z732 79),Z2004,Z3491,(R Z5691 u126 126)⟩,⟨(R u68 Z1010 68),(R u46 Z2368 46),Z3808,(R Z7081 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),Z1403,(R u53 Z2759 53),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨(R Z543 u91 91),(R u4 Z1825 4),(R (R Z3259 u123 123) u125 125),(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨Z758,Z2052,Z3586,Z6453⟩,⟨Z1094,(R u111 Z2448 111),Z3873,(R Z7397 u64 64)⟩⟩,⟨⟨Z250,(R (R Z1499 u89 89) u125 125),(R u117 Z2834 117),(R Z4610 u124 124)⟩,⟨(R u68 Z583 68),(R u68 Z1862 68),Z3355,(R (R Z5513 u32 32) u96 96)⟩,⟨Z888,Z2189,Z3649,Z6742⟩,⟨Z1130,(R u57 (R u53 Z2524 53) 57),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7632 u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1146,Z2613,(R (R Z4042 u78 78) u126 126)⟩,⟨Z281,Z1508,(R u117 Z2845 117),(R Z4650 u114 114)⟩,⟨(R u68 Z592 68),(R u117 Z1900 117),Z3376,(R (R Z5587 u32 32) u96 96)⟩,⟨Z922,(R Z2212 u47 47),Z3689,Z6795⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7726 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1186,Z2689,Z4238⟩,⟨(R u68 Z361 68),(R u79 Z1595 79),Z2909,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨(R u46 Z662 46),Z1966,Z3427,(R (R Z5634 u32 32) u96 96)⟩,⟨(R u4 Z982 4),(R Z2321 u47 47),Z3776,(R Z6991 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R Z1310 u58 58),(R u117 Z2740 117),(R (R Z4362 u91 91) u126 126)⟩,⟨(R u65 Z424 65),Z1787,(R (R Z3075 u58 58) u64 64),(R Z4875 u78 78)⟩,⟨(R u111 (R u79 Z738 79) 111),(R u111 Z2011 111),Z3503,(R (R Z5866 u124 124) u126 126)⟩,⟨(R u53 Z1027 53),(R u111 Z2435 111),Z3833,(R Z7136 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z1444 u90 90) u91 91) u124 124),(R u117 Z2782 117),(R Z4490 u114 114)⟩,⟨(R u4 Z555 4),(R u4 Z1834 4),(R (R Z3315 u96 96) u124 124),(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨(R u79 Z791 79),Z2070,Z3620,Z6537⟩,⟨Z1113,Z2472,Z3879,(R Z7478 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7659 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1160,Z2649,(R (R Z4138 u32 32) u96 96)⟩,⟨Z330,Z1518,Z2878,(R Z4678 u114 114)⟩,⟨(R Z621 u15 15),(R u117 Z1911 117),Z3385,(R (R Z5600 u32 32) u96 96)⟩,⟨Z941,(R u111 Z2233 111),Z3718,(R Z6838 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7753 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R Z1208 u32 32),(R (R Z2713 u114 114) u124 124),(R Z4282 u90 90)⟩,⟨(R u68 Z371 68),(R u65 Z1689 65),(R u57 Z2927 57),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨Z666,(R Z1974 u110 110),Z3443,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩,⟨(R u4 Z989 4),(R u46 Z2352 46),Z3794,(R Z7021 u64 64)⟩⟩,⟨⟨(R u4 Z157 4),Z1349,(R u117 Z2751 117),(R (R Z4434 u32 32) u96 96)⟩,⟨(R Z464 u42 42),Z1813,(R u57 (R u53 Z3123 53) 57),(R Z4897 u78 78)⟩,⟨(R u111 (R u79 Z746 79) 111),(R u111 Z2020 111),Z3538,Z6129⟩,⟨(R u117 Z1058 117),(R u111 (R u79 Z2440 79) 111),Z3854,(R Z7247 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z1469,(R u53 Z2809 53),Z4522⟩,⟨(R u4 Z563 4),(R u68 Z1848 68),Z3323,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩,⟨(R u1 Z814 1),Z2082,Z3637,Z6561⟩,⟨Z1118,(R u111 Z2488 111),Z3883,Z7513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7681 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1167,Z2666,(R Z4166 u114 114)⟩,⟨(R u4 Z340 4),(R (R (R Z1550 u78 78) u96 96) u126 126),Z2895,(R Z4698 u124 124)⟩,⟨Z654,Z1937,Z3412,(R (R Z5617 u32 32) u96 96)⟩,⟨(R Z967 u91 91),(R Z2264 u42 42),Z3727,(R Z6883 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7796 u64 64),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1234 u96 96),(R (R Z2718 u114 114) u124 124),(R Z4298 u90 90)⟩,⟨(R u68 Z378 68),(R Z1734 u42 42),(R u57 Z3003 57),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114)⟩,⟨(R u46 Z670 46),Z1984,Z3472,(R (R (R (R Z5650 u32 32) u96 96) u124 124) u126 126)⟩,⟨(R u68 Z1004 68),(R u46 Z2362 46),Z3801,Z7058⟩⟩,⟨⟨(R u68 Z166 68),Z1364,(R u53 Z2755 53),(R (R Z4450 u32 32) u96 96)⟩,⟨(R Z515 u15 15),Z1817,(R Z3233 u64 64),(R (R Z5102 u32 32) u96 96)⟩,⟨(R u111 (R u79 Z750 79) 111),Z2033,Z3566,Z6361⟩,⟨(R u117 Z1067 117),(R u111 (R u79 Z2445 79) 111),Z3861,(R Z7352 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z1496 u89 89) u125 125),(R u53 Z2821 53),(R Z4546 u126 126)⟩,⟨(R u68 Z577 68),(R u68 Z1857 68),Z3351,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126)⟩,⟨Z864,(R u122 (R u106 Z2178 106) 122),Z3644,Z6732⟩,⟨Z1125,(R Z2506 u110 110),(R Z3982 u78 78),Z7540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7699,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1178,Z2677,(R Z4190 u90 90)⟩,⟨(R u4 Z347 4),Z1566,Z2904,(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨Z658,Z1951,Z3420,(R (R Z5628 u32 32) u96 96)⟩,⟨(R u4 Z973 4),(R u106 Z2279 106),Z3739,Z6965⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7842 u64 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1299,(R u53 Z2729 53),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨(R u1 Z392 1),(R Z1761 u114 114),(R u57 Z3015 57),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126)⟩,⟨(R u79 Z733 79),Z2007,Z3495,(R Z5821 u126 126)⟩,⟨(R u68 Z1012 68),(R u46 (R Z2370 u42 42) 46),Z3823,(R Z7094 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),(R Z1415 u32 32),(R u53 Z2760 53),(R (R Z4466 u32 32) u96 96)⟩,⟨Z546,(R u4 Z1827 4),Z3298,(R (R Z5222 u32 32) u96 96)⟩,⟨(R (R Z779 u15 15) u32 32),Z2056,Z3589,(R Z6489 u64 64)⟩,⟨Z1098,Z2454,Z3874,(R Z7433 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),Z1500,(R u117 Z2835 117),(R Z4626 u114 114)⟩,⟨(R u68 Z586 68),(R u68 Z1863 68),Z3359,(R (R Z5514 u32 32) u96 96)⟩,⟨(R Z911 u90 90),Z2193,Z3651,Z6764⟩,⟨Z1132,(R u57 (R u53 Z2525 53) 57),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7580⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15069 ok15069)
