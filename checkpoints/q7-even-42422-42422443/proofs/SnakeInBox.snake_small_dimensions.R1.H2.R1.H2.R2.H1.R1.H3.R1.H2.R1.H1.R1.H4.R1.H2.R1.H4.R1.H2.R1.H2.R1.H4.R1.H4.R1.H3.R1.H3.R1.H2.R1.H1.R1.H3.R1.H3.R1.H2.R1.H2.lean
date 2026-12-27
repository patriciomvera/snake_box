import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s33458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 7674728331454972461094) (lf 90117)) (node (lf 12013887651) (lf 12482723894) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1022425978204897318) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 6493947549655459119124) (lf 614443) (lf 614443))) (node (node (lf 1187973) (lf 954857687928700972) (lf 7969930296323065118788) (lf 1187973)) (node (lf 12550758563) (lf 131955757547606) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1022435876628267088) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419347153) (lf 693636812966674454) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879456911) (lf 786439) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672361) (lf 1144039658134208608) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564368595) (lf 7969786150348663422988) (lf 14564368595) (lf 14564368595)) (node (lf 17248985305) (lf 720660609754202138) (lf 17248985305) (lf 17248985305))) (node (node (lf 14564139161) (lf 125355869110316) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 1022408384944848918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523571287) (lf 7674566188674247294990) (lf 8523571287) (lf 8523571287)) (node (lf 3178773) (lf 7674701306558673305632) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204357) (lf 3424613) (lf 846773493948710960) (lf 1204357)) (node (lf 8412490009117514285188) (lf 12482871354) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 954873085387358340) (lf 1022435874480783408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9224444023323630321834) (lf 6493992585651732906004) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 98965106819124) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 138553766936676) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 7674485122781442850828) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 7231862349700968775702) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 17046741118) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1022413881831981068) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 936825695286984716) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 7010609509406131847194) (lf 2089211) (lf 2089211))) (node (node (lf 10403094669) (lf 116559910174766) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559963) (lf 1022413882771505178) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 6789194530728616263694) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 140748226625568) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3285391) (lf 1153024871048380472) (lf 565253)) (node (lf 1035923583082487942) (lf 9371927876426256826426) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 882808887701962812) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676909) (lf 792714905257377812) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270128132100) (lf 1105974) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1433647) (lf 139646433230924) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 6124994649384040972300) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 7969786155846221561878) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 1080983766262743130) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286613) (lf 1022408384407977998) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691760790363645214744) (lf 666610817155891214) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358887615) (lf 6789140497428692369440) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 846764701211852940) (lf 954862082686631988) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1423171021246464044) (lf 1022418281220735008) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1099008066820260004) (lf 7969840194643703595022) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473719) (lf 7010609514903689986084) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335879) (lf 3391869) (lf 7674728343549600366652) (lf 335879)) (node (lf 11879653541) (lf 13825212494) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 1022431477373730878) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 7969885233938512265236) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190414786694) (lf 13825064967) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524477583) (lf 9371972926716181774420) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 7231844329804901122060) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 7674728322658879438870) (lf 16443416757) (lf 16443416757))) (node (node (lf 5972893719) (lf 1135033558995271782) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 1022413882368851988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126020317460381850) (lf 6051225688587089690638) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 7674638256163890004000) (lf 3383707) (lf 3383707))) (node (node (lf 516123) (lf 98962489573428) (lf 516123) (lf 516123)) (node (lf 69823216705591) (lf 1022420480512458788) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 972855591817641998) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227973) (lf 6936768496512700645414) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 90119) (lf 3227993) (lf 972868785957175334) (lf 90119)) (node (lf 88253503491431971867082756) (lf 14630469686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 124805710676006) (lf 14161600707) (lf 14161600707)) (node (lf 2056429) (lf 693635713455046676) (lf 2056429) (lf 2056429))) (node (node (lf 1253521) (lf 1144008872412823596) (lf 140750642544708) (lf 1253521)) (node (lf 26941055131661) (lf 125358956118106) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 140754334384208) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1153054011731837104) (lf 6789122477532624715798) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14026940557) (lf 15301640199) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 9372081021903331885156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564368581) (lf 828739304229896204) (lf 14564368581) (lf 14564368581)) (node (lf 140753999134936) (lf 747682207518474266) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12550627475) (lf 139649520484396) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 1022420479572934678) (lf 12416622761) (lf 12416622761)) (node (lf 1040475) (lf 6125057700878335901710) (lf 1040475) (lf 1040475)) (node (lf 3293461) (lf 7305793446681575456800) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204359) (lf 3424615) (lf 7969876242132420296752) (lf 1204359)) (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 846777891659677752) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7584194637) (lf 1153011674492731412) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 981883683739484212) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 138554572243056) (lf 103915728511117) (lf 103915728511117)) (node (lf 936862535504150670) (lf 5534689831825006821388) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 6789149499130388987926) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 113258758144078) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1022421578413490188) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 140746884448268) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756268) (lf 855768598575562778) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269901) (lf 125356003328046) (lf 1269901) (lf 1269901)) (node (lf 105015911211163) (lf 1022421579353014298) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 7305703364793423233038) (lf 1892579) (lf 1892579)) (node (lf 3326247) (lf 7969741127546529169444) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3482023) (lf 882806689014251576) (lf 1613957)) (node (lf 3288670247) (lf 14227767372) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 1130512370738184252) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211047) (lf 7969822183543728963604) (lf 7584211047) (lf 7584211047))) (node (node (lf 11611021453) (lf 12483354682) (lf 11611021453) (lf 11611021453)) (node (lf 26941189316623) (lf 963883576398102606) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 7305586270103599759372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566517) (lf 7231952421693516349462) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 126450683084805) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 1022424877082640398) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384981) (lf 6124994650483552600078) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118554302) (lf 738678306798600224) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 270363) (lf 12080218164) (lf 270363) (lf 270363)) (node (lf 12685107381) (lf 1130507970812559392) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 1153025967741452302) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 1153025969217847332) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204817) (lf 3539325) (lf 7969930291925018607676) (lf 204817)) (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1022425980218163268) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 972858890352525332) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 14227767303) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904807) (lf 981902372954128470) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134467) (lf 1153009474932572172) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7969885235038023893014) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 98967589650476) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 1022421578950361108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16913219796) (lf 7305604285601620901902) (lf 16913219796) (lf 16913219796)) (node (lf 3260681) (lf 6936804522011184791584) (lf 3260681) (lf 3260681))) (node (node (lf 516111) (lf 8855364995867386429492) (lf 516111) (lf 516111)) (node (lf 4228309039) (lf 1022435873675477028) (lf 4228309039) (lf 4228309039)) (node (lf 62129454227497) (lf 5903633724897170210836) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162439) (lf 792724800862027814) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 7674674293757002055728) (lf 155659)) (node (lf 95119098552483) (lf 16107044918) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530505183301) (lf 846773493613166640) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056431) (lf 6493974571253223391252) (lf 2056431) (lf 2056431))) (node (node (lf 1646745) (lf 954858787440328750) (lf 140750776762438) (lf 1646745)) (node (lf 33538124849165) (lf 139652607492186) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465223) (lf 5460875833932270125068) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597390000) (lf 7305631311597431685142) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252850316) (lf 15436144742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030849709) (lf 124807724097604) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 1153024868095590412) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753998905528) (lf 7231916395095520575514) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14698373275) (lf 7896161321232462676012) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 1022431474689376278) (lf 34638710399003) (lf 34638710399003)) (node (lf 1040463) (lf 7969732108252646506510) (lf 1040463) (lf 1040463)) (node (lf 3326231) (lf 7674737335355692335136) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3260777) (lf 7969930285327948841008) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 131953878499386) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1022425979412856888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 747678908983590932) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 1026919677798285319) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 1026933971449659468) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071970524325265550) (lf 7231790286609372577804) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023651) (lf 747680008495218710) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1080980467862077524) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 1022435872064864268) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 6051198666989325418510) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347516) (lf 7969930273233320935450) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319061) (lf 95663954690094) (lf 1319061) (lf 1319061)) (node (lf 9224227824150619963546) (lf 1022431474957811738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 1153018271159943182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 7010555471708161441828) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3473779) (lf 972878681561825336) (lf 319495)) (node (lf 3825541157) (lf 15301640268) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1022435875286089788) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 7231970434992514236436) (lf 8523735143) (lf 8523735143))) (node (node (lf 5301985295) (lf 1026922978548154426) (lf 5301985295) (lf 5301985295)) (node (lf 91276186993368266130636814) (lf 9371927887421373104206) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912791167120) (lf 5903651734897633214476) (lf 114912791167120) (lf 114912791167120)) (node (lf 2072821) (lf 7305757412386998288406) (lf 2072821) (lf 2072821))) (node (node (lf 83573018345606) (lf 139646433230853) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716973740197) (lf 124804100063246) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368537) (lf 7010438366023221690382) (lf 14564368537) (lf 14564368537)) (node (lf 17249067249) (lf 7010510433512864399392) (lf 17249067249) (lf 17249067249))) (node (node (lf 4228128783) (lf 119858847760436) (lf 4228128783) (lf 4228128783)) (node (lf 16980091067) (lf 1022435873407041568) (lf 16980091067) (lf 16980091067)) (node (lf 131407143297191) (lf 1153029266276384782) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 7969885242734605287460) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598041) (lf 3441023) (lf 1153040264479834172) (lf 598041)) (node (lf 3959775243) (lf 14227865684) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 140752723673156) (lf 6107537483) (lf 6107537483)) (node (lf 62129722499121) (lf 6051225692985136201750) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288473613) (lf 14362001415) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 1135024762163822678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8043744303020015894674) (lf 1153011673955860492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 972859989864153110) (lf 2023655) (lf 2023655))) (node (node (lf 10805780631) (lf 102266124582956) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 1022435872601735188) (lf 31339772698647) (lf 31339772698647)) (node (lf 794715) (lf 1153006176531857422) (lf 794715) (lf 794715)) (node (lf 3244301) (lf 7969822190140798730272) (lf 3244301) (lf 3244301))) (node (node (lf 10805772432) (lf 8412679166894570913844) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 1022413883576811558) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282160193960214593576) (lf 6936651393026784149524) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3342663) (lf 828753597881057318) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3244383) (lf 7231970450385677025328) (lf 548883)) (node (lf 125906229436579) (lf 1144030862041055286) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 1022424879364341808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859755) (lf 7674566191972782178324) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 12080021509) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 16912449632) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364581849158054887438) (lf 6493893502061884063756) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 1153009475603660822) (lf 958515) (lf 958515))) (node (node (lf 3422724115) (lf 16912449541) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833297) (lf 1022401787203895308) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 1153029266142167052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 1153018271965249562) (lf 1040507) (lf 1040507))) (node (node (lf 10805797013) (lf 11677384750) (lf 10805797013) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 1022405086678351898) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510223393) (lf 7010510423617259749390) (lf 6510223393) (lf 6510223393)) (node (lf 3178789) (lf 936836690403262496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 1153040263674527792) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 102261024456762) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 124806918635576) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 7231916391796985692180) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217707533) (lf 1144013269854748677) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 125351037239372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 1153002877862707212) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056403) (lf 7010555464011580047382) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645083369476) (lf 1035945570965700694) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 1022399588314824718) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 7231790287708884205582) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 1153040262198132762) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684796045) (lf 8855364992568851546158) (lf 12684796045) (lf 12684796045)) (node (lf 33539064504365) (lf 140754333941786) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076771388835266596) (lf 828740403741523982) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 1153018272636338212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3449251) (lf 7674701321951836094524) (lf 1368199)) (node (lf 7046897705) (lf 17046683724) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 140750105632828) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 855765300040679444) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 622599) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524510375) (lf 8855473096552094679118) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422724240) (lf 6125039685380314759180) (lf 131955422724240) (lf 131955422724240)) (node (lf 16980549861) (lf 1153024868766679062) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1144039658604183652) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 1022405086275698708) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388194831515674) (lf 7969669057857863204878) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 6789194540624220913696) (lf 3195139) (lf 3195139))) (node (node (lf 4228079639) (lf 131953475846196) (lf 4228079639) (lf 4228079639)) (node (lf 1135011022429913260) (lf 1022408385884373028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1108012517094375590) (lf 1153030365788028942) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309885) (lf 972867686445547556) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187975) (lf 116557158711303) (lf 1153035866567475262) (lf 1187975)) (node (lf 11611234443) (lf 138552693194836) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 124807858159686) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 6936669408524805292054) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 14630469639) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 1080983764853325914) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610181) (lf 7010555458514021908492) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 6789122479731647971354) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 116559775957036) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 140754333892628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523620431) (lf 6789122473134578204686) (lf 8523620431) (lf 8523620431)) (node (lf 3162383) (lf 7674692299359418548256) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 1026919677798645812) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044462) (lf 1130506871703568422) (lf 139650796044462) (lf 139650796044462)) (node (lf 909411) (lf 7969669061156398088212) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 1153024869840420902) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 7969885243834116915238) (lf 155653)) (node (lf 8338730055520019054755) (lf 622646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 936839988602601510) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133264657432618) (lf 6789095454835348815892) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1253509) (lf 1026915281966759980) (lf 936856481612562500) (lf 1253509)) (node (lf 12550758539) (lf 138552827412566) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 124808529248336) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419347121) (lf 1153006177068728342) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14026940559) (lf 1106016) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672337) (lf 1080990361923141728) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 792710507210866700) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248985273) (lf 1153009475872096282) (lf 17248985273) (lf 17248985273))) (node (node (lf 7969822190145161576596) (lf 126455380754476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511025036863824265240) (lf 1022413882503069718) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 745559) (lf 7969714093854136991758) (lf 745559) (lf 745559)) (node (lf 3195157) (lf 7969849211738563002400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335429) (lf 3457381) (lf 1153024870511509552) (lf 1335429)) (node (lf 8412526037914533249156) (lf 113262180548666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 124806381764656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 954862085975212084) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 139653278580836) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 7969633027961332547596) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 7674584207470803320854) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 17046683655) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 1022418279878557708) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839052823) (lf 1153035863212032012) (lf 5839052823) (lf 5839052823)) (node (lf 2056411) (lf 7674692296060883664922) (lf 2056411) (lf 2056411))) (node (node (lf 12684845205) (lf 117659421818926) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648923) (lf 1022418280818081818) (lf 103916399648923) (lf 103916399648923)) (node (lf 811075) (lf 6936768483318561112078) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 6936723459416915230756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3375473) (lf 7674701319752812838968) (lf 1155205)) (node (lf 1035923583015338118) (lf 1080966172667281466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 1022424880169648188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484269) (lf 1153018271562596372) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797121270329483268) (lf 125353251864630) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 1135032458745249868) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 6493929530858903093260) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 792716004769005590) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957909) (lf 1144034161180262490) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 1022413881966198798) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 1153002877996924942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153061709118619886) (lf 6936714450018637217824) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 2214813719) (lf 1035926877187260468) (lf 2214813719) (lf 2214813719)) (node (lf 11658900734477227950124) (lf 846764697520144416) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1062975421309026468) (lf 1153024868229808142) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178809) (lf 7674692301558441803812) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598023) (lf 3416479) (lf 1153029269363392572) (lf 598023)) (node (lf 12416524453) (lf 125358150811726) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 1022435875420307518) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 7969930269934786052116) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190347636870) (lf 13825531982) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015240155279) (lf 9371981933915436531796) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916739) (lf 7674566187574735667212) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 882787997316579350) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 1144040758250029158) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 1022418280415428628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794261) (lf 6493947546356924235790) (lf 1794261) (lf 1794261)) (node (lf 3178761) (lf 7969786161343779700768) (lf 3178761) (lf 3178761))) (node (node (lf 4228046863) (lf 1080962874132234292) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 1022424878559035428) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243913) (lf 1153040261392826382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260741) (lf 7305703377987562766374) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 6936804530807277813808) (lf 155655)) (node (lf 88255274378863047984037892) (lf 786486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 140752723427366) (lf 14161633475) (lf 14161633475)) (node (lf 1941707) (lf 1153006176934510612) (lf 1941707) (lf 1941707))) (node (node (lf 1384593) (lf 837765197128482862) (lf 7969930297422576746566) (lf 1384593)) (node (lf 33538393350181) (lf 126458467762266) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 124809066119256) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367919390896) (lf 6936696430122569564182) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 124805308178464) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443449557) (lf 1153022669072302092) (lf 16443449557) (lf 16443449557)) (node (lf 140753999134904) (lf 1153012774407028762) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14698111123) (lf 1135001672419475500) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 1022421579084578838) (lf 12416622745) (lf 12416622745)) (node (lf 8523538511) (lf 6493992582353198022670) (lf 8523538511) (lf 8523538511)) (node (lf 3326229) (lf 7674728328156437577760) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3457383) (lf 882802290967740464) (lf 1335431)) (node (lf 56628540153895) (lf 12483035194) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 1022420481854636088) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 6494001592850987663380) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403045515) (lf 98962489376775) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 139654083887216) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781587041621250719886) (lf 5903624713299868942348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 7010510428015306260502) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1026937272199315540) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1022424876948422668) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 5534689832924518449166) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 1153025968546758682) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1548443) (lf 138550143057966) (lf 1548443) (lf 1548443)) (node (lf 102816351084699) (lf 1130507970409906202) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 1153012775078117412) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3359091) (lf 1153030368606601272) (lf 1105927)) (node (lf 3825541159) (lf 14362001484) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 936852083230507068) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 828743702276407316) (lf 8523751535) (lf 8523751535))) (node (node (lf 774698310208405636) (lf 954865384510095418) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060967) (lf 9371909873022863589454) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595529) (lf 7674521151578461880332) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852564565) (lf 7674674279463350894614) (lf 7852564565) (lf 7852564565))) (node (node (lf 3691192343) (lf 131950321729632) (lf 3691192343) (lf 3691192343)) (node (lf 93091568025198314593337380) (lf 1022425976594284558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 6493929531958414721038) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443678910) (lf 1153011675298037792) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214780943) (lf 113261777895476) (lf 2214780943) (lf 2214780943)) (node (lf 139100906021045) (lf 1022424878290599968) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273252903) (lf 7674728318260832927758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 7674728330355460833316) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3359103) (lf 936852083566051388) (lf 335889)) (node (lf 3154485291) (lf 139651802185806) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 1022431477776384068) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 1153040261795479572) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 14228185172) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 9298140915524447191126) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 7231862344203410636812) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7969930271034297679894) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 810742496027377708) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 1022424877485293588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510305367) (lf 7674539167076483022862) (lf 6510305367) (lf 6510305367)) (node (lf 3293449) (lf 7010591498306157215776) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 9298086853637220974644) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 124805576458276) (lf 69823216672815) (lf 69823216672815)) (node (lf 108807456308923179341512744) (lf 6051207677487115059220) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 1153018272770555942) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 828759095439196208) (lf 286731)) (node (lf 125905424130211) (lf 16912449590) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042086981) (lf 1022420481317765168) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958091) (lf 6789122476433113088020) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 95666572099630) (lf 972891875701358672) (lf 1646761)) (node (lf 90671650296583557193433100) (lf 15301640288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 5534662810227242549260) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 7674566193072293806102) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 16107044869) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 1022395190134030348) (lf 132503030849705) (lf 132503030849705)) (node (lf 134704738771093) (lf 1153025967607234572) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753864687800) (lf 7674638252865355120666) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 120409073868947) (lf 1080958476085887020) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 1022435872735952918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12913288357932333449294) (lf 738668411193950222) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 3211553) (lf 7969885240535582031904) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3309929) (lf 936845486496284720) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 138550948364346) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 936849884207251512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501005) (lf 1153012774004375572) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 1026919680147488820) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 1035941170838618188) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1153012774138593302) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 1144030862511161428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 124803965845516) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068054) (lf 6493920524759159963662) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1711436585663037500) (lf 936833391868379162) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12684894349) (lf 927837187193028654) (lf 12684894349) (lf 12684894349)) (node (lf 9224218816401005428890) (lf 1022435873004388378) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 7010591488410552565774) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 7305703376888051138596) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3506547) (lf 140749837238328) (lf 581639)) (node (lf 7046766629) (lf 15435874380) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 103361073143868) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 7674692292762348781588) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 1144016568994218042) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1080977167783559246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080978823360086160) (lf 6493947545257412608012) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007269) (lf 7674692293861860409366) (lf 2007269) (lf 2007269))) (node (node (lf 963853893275631750) (lf 139647037456480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 140752723230734) (lf 101716973740181) (lf 101716973740181)) (node (lf 977398781112287384) (lf 7231799294908138962958) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249050865) (lf 7674593220167616217120) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 12080382004) (lf 270351) (lf 270351)) (node (lf 12685058221) (lf 124805308022816) (lf 12685058221) (lf 12685058221)) (node (lf 135805189808295) (lf 7674737325460087685134) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473723) (lf 7969930278730879074340) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598057) (lf 3473791) (lf 140750105673788) (lf 598057)) (node (lf 11745468587) (lf 125358553464916) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 140754334285892) (lf 13893198019) (lf 13893198019)) (node (lf 62129454063665) (lf 6125012669280108625942) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 14362402902) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1144031961552781398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 747674510937079820) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 1153040261929697302) (lf 2023639) (lf 2023639))) (node (node (lf 12416393367) (lf 7600896322462261133356) (lf 12416393367) (lf 12416393367)) (node (lf 65424767508519) (lf 124804502716436) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272591) (lf 6051252710184853962766) (lf 6510272591) (lf 6510272591)) (node (lf 3260685) (lf 828750299346173984) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 8855401024664405458996) (lf 2617548835) (lf 2617548835)) (node (lf 12819316910) (lf 1022418281623388198) (lf 12819316910) (lf 12819316910)) (node (lf 909421) (lf 7010438369321756573716) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 7010609516003201613862) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 7305757426680649449520) (lf 548899)) (node (lf 99517413531813) (lf 1080989262411497526) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904068) (lf 1022425978875985968) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056395) (lf 7969714097152671875092) (lf 2056395) (lf 2056395))) (node (node (lf 1812045835) (lf 12080685108) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 17046683744) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300615) (lf 6789041407241773760524) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 6125057705276382412822) (lf 974947) (lf 974947))) (node (node (lf 5570207763) (lf 16912523388) (lf 5570207763) (lf 5570207763)) (node (lf 797232803100295312) (lf 1022405085738827788) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 7674737324360576057356) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 7674674281662374150170) (lf 1007707) (lf 1007707))) (node (node (lf 10805797005) (lf 102266258800686) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 1130491477735243802) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287299617) (lf 7305658328797149446158) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 1153035864554209312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3441003) (lf 140749300367408) (lf 106501)) (node (lf 783718705347707014) (lf 1080966172667117626) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393151171) (lf 138001058168888) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980517101) (lf 7305703368091958116372) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652990688889487364) (lf 1144013270459334708) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 126450683084876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 5682272791614206427148) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056371) (lf 7231916392896497319958) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645284720644) (lf 1080981567239487574) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 837768498751226002) (lf 1022401787338113038) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 7305577264003856629774) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 140747823972378) (lf 2089087) (lf 2089087))) (node (node (lf 1220749) (lf 9371900848231422787630) (lf 1220749) (lf 1220749)) (node (lf 68723570860085) (lf 1022407286104293408) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497435301) (lf 1153022669206519822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 6936804524210208047140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3187075) (lf 7969849227131725791292) (lf 1630343)) (node (lf 11342766245) (lf 116562057658446) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 140752723607612) (lf 5973352521) (lf 5973352521)) (node (lf 16175194343) (lf 7674728321559367811092) (lf 16175194343) (lf 16175194343))) (node (node (lf 783705509597364358) (lf 1105996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155307) (lf 9298194954321929224270) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 6493974566855176880140) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 7674701301061115166742) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 1144039658738401380) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 1130491477332590612) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569931) (lf 675618016410648590) (lf 14698569931) (lf 14698569931)) (node (lf 3227907) (lf 6936768493214165762080) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 138550545711156) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 1022413883442593828) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 7969930266636251168782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 1153040262869221412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 810742494416699399) (lf 972881980096708670) (lf 1253511)) (node (lf 11745452195) (lf 139652204838996) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 140752723689542) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363537) (lf 7010456384819777716246) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 82209907429036952849072140) (lf 14630838362) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8781505959233624260750) (lf 1144034160576036954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 7231916387398939181068) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001689) (lf 6936696432321592819738) (lf 17249001689) (lf 17249001689))) (node (node (lf 14563877013) (lf 117659287601196) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 1022401787874983958) (lf 1515577) (lf 1515577)) (node (lf 794703) (lf 6936696425724523053070) (lf 794703) (lf 794703)) (node (lf 3211535) (lf 7969840204539308245024) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1080962874132398132) (lf 12013838499) (lf 12013838499)) (node (lf 17047216302) (lf 1022421580158320678) (lf 17047216302) (lf 17047216302)) (node (lf 909355) (lf 675621314945531924) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 7231979452087373643814) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 936839988938145830) (lf 286725)) (node (lf 1351717) (lf 13825065014) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1022431475763118118) (lf 14161584323) (lf 14161584323)) (node (lf 1958125) (lf 7231817312605183361044) (lf 1958125) (lf 1958125))) (node (node (lf 1384581) (lf 1080958476085460999) (lf 1153035866970128452) (lf 1384581)) (node (lf 6862972516324592599178) (lf 139652339056726) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386436) (lf 140751447810128) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419117745) (lf 6125039690877872898070) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715085) (lf 15301640197) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1144052852273938528) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 1153018271025725452) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443449529) (lf 6493992588950267789338) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 1405154423445192728) (lf 1022418280549646358) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8523571279) (lf 720654012684435470) (lf 8523571279) (lf 8523571279)) (node (lf 3227925) (lf 855771897110446112) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3506533) (lf 1153025970023153712) (lf 1597573)) (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 140752723509296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584194661) (lf 7674584206371291693076) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 954862082686615559) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 138553901154406) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 639588119879991308) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 738672809240461334) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (node (lf 1080961228892078224) (lf 846753702403866636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748119) (lf 972854492306014220) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 1153024869035114522) (lf 2056379) (lf 2056379))) (node (node (lf 1269909) (lf 119858445107246) (lf 1269909) (lf 1269909)) (node (lf 105015911276715) (lf 846761398985261082) (lf 105015911276715) (lf 105015911276715)) (node (lf 811043) (lf 7010555459613533536270) (lf 811043) (lf 811043)) (node (lf 3211559) (lf 7010510435711887654948) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3408241) (lf 855785091249979448) (lf 1220741)) (node (lf 1384489) (lf 1144016568389992506) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 891816086956720188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399366828) (lf 7231952420594004721684) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9731940491) (lf 139647037456438) (lf 9731940491) (lf 9731940491)) (node (lf 26941189349391) (lf 9371900865823608832078) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553310987325458780586000) (lf 6789077436038792790028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566565) (lf 1153018271696814102) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295670933) (lf 125351037239303) (lf 14295670933) (lf 14295670933)) (node (lf 64325255864341) (lf 846754801915494414) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691792317210304249880) (lf 5682272792713718054926) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445881521099734106302) (lf 7231862355198526914592) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214813711) (lf 102266661453876) (lf 2214813711) (lf 2214813711)) (node (lf 1423205656064065580) (lf 1022420480244023328) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1099004218327990436) (lf 7674701296663068655630) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211577) (lf 846766896878944292) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204805) (lf 3441021) (lf 7969885255928744820796) (lf 204805)) (node (lf 12416589993) (lf 126457662455886) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 124807321288766) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 936830093333495828) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 14227767301) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 9372026969911710318676) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 7969714092754625363980) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1153029266813255702) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1144052852877934716) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 846758100450377748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2072795) (lf 7010456380421731205134) (lf 2072795) (lf 2072795)) (node (lf 3211529) (lf 792721502327144480) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 927840485727911988) (lf 188431) (lf 188431)) (node (lf 69823216705583) (lf 1022425978070679588) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 140747018665998) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293509) (lf 7674638259462424887334) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286727) (lf 3293529) (lf 7231952435987167510576) (lf 286727)) (node (lf 88255274414891845003001860) (lf 15301640246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 140754334040102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941675) (lf 6051252713483388846100) (lf 1941675) (lf 1941675))) (node (node (lf 1646737) (lf 11678031918) (lf 936857581124190278) (lf 1646737)) (node (lf 26941055082509) (lf 131956025983066) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 17181728872) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9445818464107209818288) (lf 7010483406417541988374) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 15435874309) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526761) (lf 138001326563388) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564368533) (lf 7010609501709550452748) (lf 14564368533) (lf 14564368533)) (node (lf 1153056760913395896) (lf 6936768489915630878746) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12550627467) (lf 927836087681400876) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 1022424877619511318) (lf 101716906541208) (lf 101716906541208)) (node (lf 712783) (lf 6789140487533087719438) (lf 712783) (lf 712783)) (node (lf 3162391) (lf 882793494874718240) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3178857) (lf 1153029268558086192) (lf 1204363)) (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1022421581366280248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 7010510426915794632724) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 98965106982964) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 139654889193596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656526) (lf 6051198665889813790732) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007219) (lf 7305658333195195957270) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1026937269984591879) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1022425976460066828) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 5682263785514463297550) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756220) (lf 7674728324857902694426) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805747853) (lf 139649654702126) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150620029098) (lf 1022424877887946778) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 7969786151448175050766) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 6789194542823244169252) (lf 3408175) (lf 3408175)))) (node (node (node (lf 122887) (lf 3391859) (lf 936849884542795832) (lf 122887)) (node (lf 7046766631) (lf 14630469708) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1022431477239513148) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 1153022669609173012) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 981886982274367546) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 981897974907617358) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 675616916899020812) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852564533) (lf 828744801788035094) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838921751) (lf 138546787385349) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025196665124454420) (lf 936826794463068174) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 6789077437138304417806) (lf 14564384921) (lf 14564384921)) (node (lf 17249067261) (lf 6494001599448057430048) (lf 17249067261) (lf 17249067261))) (node (node (lf 4228128791) (lf 116560312827956) (lf 4228128791) (lf 4228128791)) (node (lf 12685107373) (lf 1022425977802244128) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 7969876223440722624526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 1153029267752779812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598033) (lf 3383707) (lf 1153035866433257532) (lf 598033)) (node (lf 3959791659) (lf 117661971955796) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1022435875822960708) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 140747421319188) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 14362001413) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 9371927891819419615318) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 7674584201973245181964) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 936831192845123606) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 7600869300864496861228) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 1022425976996937748) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510305359) (lf 7969687072256372719630) (lf 6510305359) (lf 6510305359)) (node (lf 3326217) (lf 7231952427191074488352) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 8412670159695316156468) (lf 6509830161) (lf 6509830161)) (node (lf 8523341879) (lf 140752723410980) (lf 8523341879) (lf 8523341879)) (node (lf 13282128667113555558440) (lf 6493929535256949604372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260743) (lf 7010591501604692099110) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 1153022671488221232) (lf 548875)) (node (lf 99517413499043) (lf 17046683702) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 846773495223779376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958059) (lf 6936696429023057936404) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 1144009971924451374) (lf 1153040265822011472) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 15435874400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465167) (lf 5682236762817187397644) (lf 5436465167) (lf 5436465167)) (node (lf 958563) (lf 7969714098252183502870) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 16107217008) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849681) (lf 1022398488668962828) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 7674728317161321299980) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 7969786158045244817434) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868939) (lf 1144008871808598060) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 124804636934166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288977) (lf 1153011674090078222) (lf 6510288977) (lf 6510288977)) (node (lf 3244321) (lf 891800694129475616) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1153035865627951152) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 139650460008506) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113812943986883) (lf 1022431476971077688) (lf 113812943986883) (lf 113812943986883)) (node (lf 8389500973) (lf 6789194534027151147028) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 1035926879402246196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 1144030862041055308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 7674512144379207122956) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 6789194535126662774806) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 1144030862645379156) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 140752723214348) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 6936642382528994508814) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249050813) (lf 1153035864151556122) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319053) (lf 8412643134799017001006) (lf 1319053) (lf 1319053)) (node (lf 9224227823600260169882) (lf 124804905369626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 7231952417295469838350) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 7674638258362913259556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3539315) (lf 7231979464182001549372) (lf 1171591)) (node (lf 3825606697) (lf 16107044940) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 124807187071036) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 846758100785922068) (lf 8523735119) (lf 8523735119))) (node (node (lf 96216999387275) (lf 622597) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 1144027563506270286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955422773392) (lf 1153006176397639692) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007253) (lf 7969840199041750106134) (lf 2007253) (lf 2007253))) (node (node (lf 117657945956486) (lf 1035953267547095140) (lf 117657945956486) (lf 117657945956486)) (node (lf 103915996995749) (lf 140754333843470) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 7305586271203111387150) (lf 1794139) (lf 1794139)) (node (lf 141304291885296) (lf 747685506053357600) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 516129) (lf 125356405981236) (lf 516129) (lf 516129)) (node (lf 16980091061) (lf 140752723378208) (lf 16980091061) (lf 16980091061)) (node (lf 1108016365720846534) (lf 7969885230639977381902) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3522875) (lf 936838889426518052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 7969930293024530235454) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 126458065109076) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 1022431477910601798) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992464) (lf 6493947550754970746902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288604689) (lf 14630469637) (lf 3288604689) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 8486529212276024311894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 6789194529629104635916) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783975) (lf 140747555536918) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 11543347244) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 137998642249748) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523620439) (lf 6125039686479826386958) (lf 8523620439) (lf 8523620439)) (node (lf 3293453) (lf 1153022670414479392) (lf 3293453) (lf 3293453))) (node (node (lf 3422871587) (lf 8412697181293080428596) (lf 3422871587) (lf 3422871587)) (node (lf 139650796044462) (lf 846767996055027750) (lf 139650796044462) (lf 139650796044462)) (node (lf 893003) (lf 7231799298206673846292) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 7969840207837843128358) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7674692308155511570480) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1144039658134208566) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853827) (lf 1022431476434206768) (lf 117111478853827) (lf 117111478853827)) (node (lf 2056363) (lf 720657311219318804) (lf 2056363) (lf 2056363))) (node (node (lf 2885787659) (lf 12080021511) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 7231763265011608305676) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 6789140491931134230550) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1022407284762116108) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5973401671) (lf 7969885229540465754124) (lf 5973401671) (lf 5973401671)) (node (lf 1007675) (lf 828747000811290650) (lf 1007675) (lf 1007675))) (node (node (lf 12684894363) (lf 11677564974) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559987) (lf 1022407285701640218) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859683) (lf 7674593210272011567118) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 972865487422292000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3457387) (lf 7674692312553558081592) (lf 172037)) (node (lf 8486285992611741450374) (lf 927843784262795322) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 855787289937690684) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177901) (lf 7674638249566820237332) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887797105876965343236) (lf 102263507337270) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 131948912312396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 5903633720499123699724) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 7305703369191469744150) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 1144031962157006934) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1022405085873045518) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 7674512145478718750734) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 6125057710773940551712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1548437) (lf 1080959575597514798) (lf 1548437) (lf 1548437)) (node (lf 68723570860077) (lf 1022408385615937568) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705543946405) (lf 7010609502809062080526) (lf 134705543946405) (lf 134705543946405)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3219847) (lf 855787290273235004) (lf 139271)) (node (lf 11879653543) (lf 117661569302606) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 140754334220348) (lf 7047094345) (lf 7047094345)) (node (lf 17114734831) (lf 882786897804951572) (lf 17114734831) (lf 17114734831))) (node (node (lf 927820697673220230) (lf 13825064965) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524510351) (lf 981901273442500692) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 6789122472035066576908) (lf 6107603027) (lf 6107603027)) (node (lf 16443547861) (lf 1153025968278323222) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214797335) (lf 1080990363332509798) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025317) (lf 1022407285298987028) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569883) (lf 1153003977508569102) (lf 14698569883) (lf 14698569883)) (node (lf 3416479) (lf 7010555469509138186272) (lf 3416479) (lf 3416479))) (node (node (lf 4228079631) (lf 139650057355316) (lf 4228079631) (lf 4228079631)) (node (lf 34638576148527) (lf 1022418281489170468) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 936826794798612494) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 140748495061028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 11543814188) (lf 140750239891518) (lf 1384583)) (node (lf 12550791339) (lf 119861129461846) (lf 12550791339) (lf 12550791339)) (node (lf 981897982089117834) (lf 140754334302278) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419363505) (lf 7231817313704694988822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731956877) (lf 786437) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 8855464095949909688410) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 7305703363693911605260) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001657) (lf 7010483408616565243930) (lf 17249001657) (lf 17249001657))) (node (node (lf 12416458905) (lf 119858310889516) (lf 12416458905) (lf 12416458905)) (node (lf 31339772813353) (lf 1022405086409916438) (lf 31339772813353) (lf 31339772813353)) (node (lf 1040481) (lf 7010483402019495477262) (lf 1040481) (lf 1040481)) (node (lf 3244303) (lf 846764697855688736) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 9371972909123995729972) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1130507971215212582) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 1153003977911222292) (lf 811083) (lf 811083)) (node (lf 3260753) (lf 7674701309857208188966) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 1153035864956862502) (lf 548869)) (node (lf 55528894341157) (lf 14227767350) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1022435873809694758) (lf 13624729795) (lf 13624729795)) (node (lf 1941731) (lf 7674539170375017906196) (lf 1941731) (lf 1941731))) (node (node (lf 1646725) (lf 1144008872278605868) (lf 972885278631592004) (lf 1646725)) (node (lf 1417261) (lf 14630518874) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 140752723771472) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1153054011731837136) (lf 6493974572352735019030) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879456909) (lf 15301910628) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 9371981942711529554020) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916741) (lf 7674674273965792755724) (lf 14295916741) (lf 14295916741)) (node (lf 17248755897) (lf 7674584209669826576410) (lf 17248755897) (lf 17248755897))) (node (node (lf 6107389979) (lf 138550008840236) (lf 6107389979) (lf 6107389979)) (node (lf 1405154423310975000) (lf 846759199962005526) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 745551) (lf 1153009475066789902) (lf 745551) (lf 745551)) (node (lf 3277077) (lf 1153025968949411872) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3408231) (lf 7674728336952530599984) (lf 1138823)) (node (lf 8412526040113757855876) (lf 117660227125306) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276495052932) (lf 140754334122032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389533805) (lf 738671709728833556) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 954862086109429812) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 139653412798566) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656582) (lf 1152999579327774732) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056437) (lf 6494001593950499291158) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 131950455947340) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1022420478901846028) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1153040261258608652) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7674701303260138422298) (lf 2072701) (lf 2072701))) (node (node (lf 12684845197) (lf 11677728814) (lf 12684845197) (lf 12684845197)) (node (lf 105015911276699) (lf 1022420479841370138) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 7231916388498450808846) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 7674593222366639472676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3457393) (lf 7674728341350577111096) (lf 1351813)) (node (lf 2751782949) (lf 13825065036) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1022425979681292348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 7674674278363839266836) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 12483338298) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994343) (lf 8043744299713359953998) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461298454544) (lf 7231799293808627335180) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566549) (lf 7010591492808599076886) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230218758660702340) (lf 125353386082400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 1022420479036063758) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441764553) (lf 5903633721598635327502) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153061709118619838) (lf 7674584212968361459744) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 4228128795) (lf 7600896326860307644468) (lf 4228128795) (lf 4228128795)) (node (lf 103916399665325) (lf 1022421579755667488) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074083391570215076) (lf 7969849201842958352398) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227961) (lf 1153024869706203172) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335877) (lf 3473789) (lf 1153030368875036732) (lf 335877)) (node (lf 828759099802173604) (lf 131955220676686) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399365) (lf 140752723623998) (lf 14027399365) (lf 14027399365)) (node (lf 16040911023) (lf 1153035863748902932) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 14228168788) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 9372081013107238862932) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 720652913172807692) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 7674737329858134196246) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 95669054717996) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1022420479438716948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2072789) (lf 7231817309306648477710) (lf 2072789) (lf 2072789)) (node (lf 3227913) (lf 1153018272367902752) (lf 3227913) (lf 3227913))) (node (node (lf 516119) (lf 8486430114392524308532) (lf 516119) (lf 516119)) (node (lf 8523341883) (lf 1022431475628900388) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227529) (lf 5682272796012252938260) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342661) (lf 7969786164642314584102) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3342681) (lf 7305739412282139934768) (lf 548871)) (node (lf 88255274414894044227608580) (lf 15435874358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1022418282294476848) (lf 1613893) (lf 1613893)) (node (lf 1958115) (lf 6125039689778361270292) (lf 1958115) (lf 1958115))) (node (node (lf 1384601) (lf 11678048302) (lf 1153035867104346182) (lf 1384601)) (node (lf 33538393350157) (lf 138553095848026) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 17181925480) (lf 1695823) (lf 1695823)) (node (lf 1153054011731607728) (lf 7231844335302459260950) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14027202705) (lf 15436128358) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526737) (lf 124807187226684) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704738771141) (lf 7674692288364302270476) (lf 134704738771141) (lf 134704738771141)) (node (lf 135256306548920) (lf 7010555466210603302938) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14698111115) (lf 9298086849239174463532) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 1022425977131155478) (lf 1531963) (lf 1531963)) (node (lf 1040471) (lf 7674584203072756809742) (lf 1040471) (lf 1040471)) (node (lf 3211543) (lf 1153029267484344352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3211625) (lf 7674737344151785357360) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1022424879901212728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 7674593213570546450452) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 1026919680013271092) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 954876376337989708) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416623758) (lf 6493920523659648335884) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056439) (lf 7674593214670058078230) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1080980467727859796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 1022431474018287628) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068102) (lf 5903624714399380570126) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065690684) (lf 1153029267081691162) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684894357) (lf 927837185985052718) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029082) (lf 1022425977399590938) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 792711606722494478) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 6936768495413189017636) (lf 3440943) (lf 3440943)))) (node (node (node (lf 188423) (lf 3424627) (lf 1153035866164822072) (lf 188423)) (node (lf 3288670245) (lf 786508) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 972880880249536572) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 7010609506107596963860) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 102261024309253) (lf 3154255887) (lf 3154255887)) (node (lf 34637770711055) (lf 8855419053356566134862) (lf 34637770711055) (lf 34637770711055)) (node (lf 131955422773448) (lf 1153003977374351372) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852433461) (lf 7010609507207108591638) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 138547525812320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 1022431474152505358) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564368585) (lf 6936651389728249266190) (lf 14564368585) (lf 14564368585)) (node (lf 141304359002353) (lf 6789149504627947126816) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 270359) (lf 117659824472116) (lf 270359) (lf 270359)) (node (lf 139100906021037) (lf 1022431475360464928) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 882783599270068238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 7674737337554715590692) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335897) (lf 3408255) (lf 972880880585080892) (lf 335897)) (node (lf 3959808043) (lf 119860995244116) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 124807723941956) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 5903651740395191353366) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 14362386518) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 1080981565830070358) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 7969732107153134878732) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 1153035863883120662) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 11543167020) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 1022431474555158548) (lf 34638441930775) (lf 34638441930775)) (node (lf 8523620443) (lf 693632414920163342) (lf 8523620443) (lf 8523620443)) (node (lf 3195149) (lf 7674674284960909033504) (lf 3195149) (lf 3195149))) (node (node (lf 1297089471455625232) (lf 9371900851529957670964) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341871) (lf 140754334023716) (lf 8523341871) (lf 8523341871)) (node (lf 13282160193960348811304) (lf 6789077440436839301140) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3293511) (lf 7674674288259443916838) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 7010609521500759752752) (lf 286739)) (node (lf 125905692565667) (lf 113254932774966) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 1130506872374657072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859787) (lf 7231844334202947633172) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 98965106638900) (lf 140751447851088) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 16107044960) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302181903) (lf 5903597691702104670220) (lf 5302181903) (lf 5302181903)) (node (lf 958547) (lf 720658410730946582) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 16107233392) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 1022399588180606988) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295802005) (lf 882782499758440460) (lf 14295802005) (lf 14295802005)) (node (lf 1024123) (lf 792718203792261146) (lf 1024123) (lf 1024123))) (node (node (lf 981886983751221386) (lf 98967723868206) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 140752723296278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288929) (lf 6936723447322287325198) (lf 6510288929) (lf 6510288929)) (node (lf 3277089) (lf 7969930276531855818784) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3359083) (lf 972874283515314224) (lf 1597603)) (node (lf 127005338443943) (lf 927843783054819386) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 1130517868027969592) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 6936768486617095995412) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 1080962875676033076) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1080983764853276748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 666609717644263436) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 6936768487716607623190) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840614172431630340) (lf 117656804655190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 140754333827084) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 7010429358823966933006) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980484285) (lf 972862188887408666) (lf 16980484285) (lf 16980484285))) (node (node (lf 1548449) (lf 8486430111093989425198) (lf 1548449) (lf 1548449)) (node (lf 1548349) (lf 140752723329050) (lf 1548349) (lf 1548349)) (node (lf 107598382910851810972958756) (lf 7674674275065304383502) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260721) (lf 792723701350400036) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7305766440476973973564) (lf 1237127)) (node (lf 7046832169) (lf 16912449612) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 138001326604348) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 1153024868632461332) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198713999) (lf 1089612) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122137102) (lf 8486529207877977800782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080978823360086160) (lf 6051252709085342334988) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007221) (lf 846759200297549846) (lf 2007221) (lf 2007221))) (node (node (lf 117657878806662) (lf 1080989263955099748) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916265447589) (lf 1022401787740766228) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586635) (lf 7674521152677973508110) (lf 6107586635) (lf 6107586635)) (node (lf 3162371) (lf 1153012774809681952) (lf 3162371) (lf 3162371))) (node (node (lf 1812127759) (lf 126455917625396) (lf 1812127759) (lf 1812127759)) (node (lf 16980091053) (lf 140754333990944) (lf 16980091053) (lf 16980091053)) (node (lf 1108016365720846502) (lf 891790798524825614) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244349) (lf 1153035864822644772) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1106053) (lf 1105925) (lf 936853183077679166) (lf 1106053)) (node (lf 12550774955) (lf 131955623329876) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 1022435875957178438) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992432) (lf 6789095455934860443670) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436088337) (lf 14630821978) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 8855464093750886432854) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 46734814781461) (lf 6936768482219049484300) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783959) (lf 6493974574551758274586) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 113261241024556) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 140752723279892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794711) (lf 6493974567954688507918) (lf 794711) (lf 794711)) (node (lf 3326221) (lf 7010609512704666730528) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 8855419039062914973748) (lf 11208532131) (lf 11208532131)) (node (lf 17047216314) (lf 1022420480646676518) (lf 17047216314) (lf 17047216314)) (node (lf 892971) (lf 7674521155976508391444) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 846767996390572070) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 7969840213335401267248) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1135039055815114806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182403) (lf 936845487771353136) (lf 125908377182403) (lf 125908377182403)) (node (lf 1663147) (lf 1153009475469443092) (lf 1663147) (lf 1663147))) (node (node (lf 5033271307) (lf 12080701492) (lf 5033271307) (lf 5033271307)) (node (lf 103915460059301) (lf 131956697071716) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 7305550241306580729868) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 6936714444521079078934) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 17046683653) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1022408384273760268) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401623) (lf 7969930265536739541004) (lf 5973401623) (lf 5973401623)) (node (lf 2072827) (lf 1153022670011826202) (lf 2072827) (lf 2072827))) (node (node (lf 1319067) (lf 113261375242286) (lf 1319067) (lf 1319067)) (node (lf 105016045559979) (lf 1022408385213284378) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 1153012773601722382) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 1153040262600785952) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3506539) (lf 846777891995222072) (lf 303109)) (node (lf 1035920284480454790) (lf 8855364999165921312826) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 1022421581634715708) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484325) (lf 7969786154746709934100) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017446539126980612) (lf 1089590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 138546787385420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 6051207673089068548108) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859763) (lf 7674638250666331865110) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 119855827910746) (lf 14295408787) (lf 14295408787)) (node (lf 33538930286629) (lf 1022407284896333838) (lf 33538930286629) (lf 33538930286629)) (node (lf 103971162662587912732344344) (lf 7969660050658608447502) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358953151) (lf 6493992592248802672672) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1548429) (lf 1144009971320225838) (lf 1548429) (lf 1548429)) (node (lf 68723570810925) (lf 1022413883174158368) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008066820260036) (lf 7674692289463813898254) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424567) (lf 828752498369429540) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204807) (lf 3375485) (lf 1153025970828460092) (lf 204807)) (node (lf 12416524455) (lf 119860592590926) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1022424880303865918) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 1153029266679037972) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 13825515598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 1144030862041153620) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 6936696424625011425292) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 7305793441184017317910) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 1080990363466727526) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025301) (lf 1022408384810631188) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698504347) (lf 5903651735997144842254) (lf 14698504347) (lf 14698504347)) (node (lf 3514795) (lf 7231916398394055458848) (lf 3514795) (lf 3514795))) (node (node (lf 221199) (lf 927840484519936052) (lf 221199) (lf 221199)) (node (lf 4228341815) (lf 846766896543399972) (lf 4228341815) (lf 4228341815)) (node (lf 57731273498697) (lf 1153035863346249742) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195205) (lf 6789194543922755797030) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646727) (lf 11543830572) (lf 891820485338775620) (lf 1646727)) (node (lf 11745452171) (lf 14362083414) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 972891875365814352) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 7674539171474529533974) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715087) (lf 1089632) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 1080989262411497568) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 7674638245168773726220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577667257) (lf 7674566195271317061658) (lf 16577667257) (lf 16577667257))) (node (node (lf 14563942553) (lf 11543511084) (lf 14563942553) (lf 14563942553)) (node (lf 31339772813337) (lf 1022407285433204758) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107619407) (lf 7231844330904412749838) (lf 6107619407) (lf 6107619407)) (node (lf 3408145) (lf 1153024869437767712) (lf 3408145) (lf 3408145))) (node (node (lf 12013854883) (lf 9371981916323250487348) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1022424878693253158) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 5903651739295679725588) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 1153025969352065062) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p33458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46268c48971077625a28c4c3bd077e27123b4c76900e946168c2813521c7201c3c1c85d0f051dbe3b790e30615461622b854498fb20f43b248099012215c639c79503dd315e2a48568989331242b5856d0ade2b2a624cc4915aa15fc5794c498b0216145644ae9959a162c5744bfd95da15cc5684ac78aea15e45634bf982ea05423dfc8590f7d213e42c884f0d452fbe42b88088ef3216c3bc496187ee0bca41ec85d0edd1e6e1b891128e2b05fc353c10b0129155e3cd918f0d6e1abc30886a70d121a1c385918504ca043c2ab883d012a43a402d85d70e2a25822abc557107b011c0248c8f17de16c463945578d8a18b408786a70d5e1c2c8c2859f0aad1c566478c0d0b9631f22abc6110d6e1abc87485d704ca025439187210e2a1c9449288c911f6244432886e317f20c4443f826d077a2304196911f0fa61f444248859107a213c30185570d452fe639089250e4a232444783e507ea23041168bfc8f37463c35b86af0c221c94353879b230a462434486870b7e1c2c2e08265021e012404a90e900b6175c48e88c912222fe41de83bb10fe087444f4bf998ae2fe42e58c48a313463c3089189231a0994344518f8d5e1844353868708d61c228c6d1850f364644550872518ba463418c918ea32346143cd861d0c221c943468aa118ba463408482bb231f28b41de8980a31b241c4858094a317043404a51898d5e1a9c385518781920aea8c2c6af0d4e1c240c0870a8f371a9c357879b0e15460e03a820b2303433c3b24429809210a23b4c769026a21043c351798a8a443e03a910f10151fee3fd87668993116c0b5859b0a8a13244adc8090ff7215c3fd479ba2f21abc30886a70cde1a24343870904ca043c2358181191e256c14382a905462cdc5f7803b04a646042f8882f10ba1e6c10581f3181a241c874518188a6116463e8c7300b6012404a495b84ca0c6c4ad89070c3a1844874809500aa0bea4adc7210e4a0fda3cec8570f3925664ac895b012945e635b86110e4a1a9c8bc86890b820a8c1ec517f820602528bec1bf057145ee0c08094a2f31adc35786d70e160d5c2e0517784da0ef41cb51758cc20bda8b9c4e70812110a852c3cd214944ee390866b227545c63ea87dd102d45be39086f50cc61d121bcc6ed06f145b608581f0a2d706041329169821e02528b3c7dd0fa945963e09163909220aa88fc71d07c2447a435c71d065a0f7c1c9473d8882175234ec86b0f9a1c6439e869d0725458626a885ea2bf44c43104cf9852233e28aec10101b90de60a68378a2b7443c03a51598f2a1f1e42b87c6a2af189c33c47cb90361f2a8aac83d0c05454e32e8742a2a318f423a9142a2671bdc3a148618e4a1b0419b8339226615823aec75d10c1453e25b8678a29b09f4310514b8e4a09f41f8866b0e961ad41da51498e4a09f41f8866b075a1ad43a5481190da20428a3c65f21e1444603a9111070d14d609281568643138c2728038863b0c84045831c8a6314d43598530a28b195c38c86e707d61cf28a1c65f0c41450623b8473007144fe38c8729105244f638c86e30ca21cf22e7c5a10b9d1cce31986c70e6544ee1f88744a273096c2e048378b5216b411e47618ec220dc30151378c06217c4368836a26b11ec899c47900710f3e1e78643056d44c62d585ad007144be43387f590921fd2896c86110c62112895c7190e7944a62d386d90c7e1702893c1ff048520a688d886a8f5f17343d788591051449613782d2a247041c19151218c062054424883ca23f0cb41c9511d9022446e436885e8f6321243d851198476199c11f5117823a051a88ac0590476199c8655113870a01d4888c7c9221f21043b4510d88021112885c04704b607dc111436b8082059c27d813a86c30d84356836aa213016412e82df0475441e3c1885d0f25048e09181210d85019e0358067013602ea882c3310759440e35a86c10a5d44068808f5904b23d92880c25504ae3dca87fd0ff1f3a11747cb50ff88be116c7cc50fd808a05e404a50fb83ee088287cc6d706c943de2d385ab084543d612e825b056d43ce8798f8d08aa3e627c4cf891f2a11347c64f8988a611647c450f388ba11647c550f18e4a09dc3104001802a000427d84149e7b3cf47aa82471e913cf612682531e7943be12482571ea9438602c90e0a1db0b7c1f950eb84ae094c79f50e980b2097c04a50e787e619ac1fb50e584aa0e02871c85d0f65438611f8037088d437e7d086731f3543761548324a1b716a439086f50d8543661ae86d30445435e1c690d58dae0da2869c357071943460d681b306d1433e42e879aa18b016486250cb84b6432a866c17d03e1432e02c81f7047d4326082810b19e9431e16f90c2a18b08fc0118094a187016412e82408fd3216c3f450c18ec2217c39850bf8e3e18fc36c8738a17b02242a9475f8fee180c3af883ea17719b425850b989ce1c8c851856108f2111226ac86d0f99133e267808d09a942de25a846f0911426e84d8560a14f167c3668631214d42d61988368a167169c2df50b188d21c22857c723214542b63648635077e1caa855c86f10c61f3a854c32b0725429e10385b8a14b09dc1d850a388ea139c2b048398e32195c135873d0c0621bc4318838a143100423086d30daa109284fc71b030e0e5a84ec86d10d5426e27684ef00714266044808f0649) (ReplayFast.packedGroup 6 0x21743ef475790b61d5a3d1c85b0f451a8e42a86a29077214c351477f90a21a8a3b6c84b0d45180e41f86028ed720ec30140fb8efe03ea03ac76d00e91d963b580748ec71d9403a475b8ec601d200ec75b00391d663ac801c87271c741c9439b8e3a0e6a1cac71d07290e6638e83988e531c5c394472f8e2e1cba2acc71b0ab116d62cf85b48b6f167c2db45b98b3e16e28dac05b236946ae02a91aaa18b16ac8624bf980ae2fe27d2c7211f49457602a915c8aaf1c7c2ab517380b645ca852c7252149454e3909152a2671c84899512780b2449a88ac25b2229446602c9118a273169c89c5117808a445a886c05b22190f3e13b83ce8a6b015c29a51058e4a441287dc25b21f508ee02c823a847b016411e423f80b208fa121c0590485111e02d8446888b016c222444380b6110a224c05b08911d1e39087468e8b1c843a247498e421d223a1c7210e851d2e390874a848301641204221808e08821dac725076915863918560840716b4101440d8b56103206fc05501bd038e02a80e28bb716a42ed415380ae054a0abc05702ad055602b815481c3015407040db80aa036a06ec05501b9032e02180ca828f01140a3415180ae05422e0c5a70b8117162d385c48bb316a42ec45d78b52175a2eac5a90ba9087e023821e844f011c1134223808e088a112c0470449108e02484228843012421044278092109a212c04908490eb639283ac875f1c941d743b18e4a0ec21d9c725076542b638b90ac8b87169c2e145c78b4e171a39cc71f0e7146fe02a91be8fbb011c3ee51df8c7246528d3c63d234d20de02c8836a1ef012487b50a1809242828eec28f051633c23abc7570039476607c91d8a3b703d407c8f6ea3b3113c3fd51d781b602b48eac0af0c41474e03a81330f061d928e8cf0b1eae07146cf51cf9bca071479d51cd888e16ac20486c2a3971b0c09791c2a393186414182810d86471e27484eb007147167bf906d0b3641c28e1c619238546160b380412309470e30b80b5226147067f0900b06e23ada8dfc103093a46aa8dac407088946b635486b10e1146ae05780dca353015402c82f4a3331b4c2d385c10e16098c86051978de6197c39ec5a90e791c4e389805b0a6142c62d6861904460ae22dfc6d3216216fa89dc6f30daa152438647138de614c4299840908891c4638886a50e254316232846908194306384870b214706041c64ffb8daa141c36144e18daa138436147dd80fa00ac11147d584da0f8488f87d50fba46b23e6c7170f9917362d086530dd617327f6c62d1f931b141378fbb87ca3eea2e6c22d0b993eee32b869d8e2e1a723ddc6ab0a4a1c321a5c7bb06960dec3854fa38d8a18b4395c7170e551f062d491968e63246c38b8049232a155c39891a70f82241c44d887d0c5a1b1445f91bd118e09b41de8fa31f4a24843e6911e9f4b1bbc8cc4fa3865a469c43e83bd04da01248ca89070d8a18b438b83db21811f0639891a7123601248ca8047067a241c43e83bf040e46a439887c1124220ae377913a8f831f043988049232a241c8d3887d040e22fc02383ed1f911f06041833d010a1cc40249195120e469c43e8207071a22fc040802100ee011c043815110561f042d48bdd16fe43141b88bd890571bcc3e7c58f11dd1f06398855712360cf40249195120e469c43e82070042020c03b8151010a0e3445f83bf0102011c04387c1218a1f3c1d090a28f9f3eec74f83711f451eae42487aa8f8319842eb82df22351cc648d87170092465402280470f821aa42d486bf10561f3c483888d118e243c44d862d0d8a0da41b388bf076e0dec1ee832d045a1bac39883770f7e2192415c077010a1f0441b85a90102010c023888d121e1f3c44d91b9078e22fc18d887d045a2fc458f828d17b11f3e3e085a9121e223403b8085106e020c0228047067a22fc1c6822d17e62d7c1a18bd88f8301248ca804500ee008c02380850aae3fb48da873b2356241c44688c71136167c32b826f07ca08ec45f83f5232e1b9c196890f045a3fec7d285b10b9a209c415886310921f3c3e0911f06ee0edc1bd8360a37b0f248dc51bb8cbe1a228dcc045008e46de36b90b4a36b46dc8d5c045008e226c36b91aa9fdb01248ca80770046021411d9197236a46e439d8083067a02141c68077004608ec022804707ea223446388bf121e0f941168feca37346e44834fed9fda38b41a18fa4a37322fc446890f045a01dc04280230476011c8c9887d040e3eaa8dbc9210dde0fcc8cc472d8e2e1cb2854c26f215146d62ab89210dde454a8cbc6f1232d0b4e88d822905fa0b4a88dc65b0d11428e2c485910b1e23dc46f90a311dd1a76395911b0d3946ce8d9905c8ff321243fc51b38b624152860c3930f9b43043e6518589f646128d8c33b0d8546be38e826f07ba0e4a8d6c8752279464e0218047232546ae19883c906d146a61ec8fc6a34f010c023831104e60ae28d2c7b10fa51ebe32986eb045a1ebc16b51a3840e2f828d0c5b11919467e1238c0898fb31f403a519d85ba0b8c1da519b80ea31f4061519384ee464a8ccc65d0e89465e32d85d6a32b169c36985bea3270f3415e51918a9214ba411c8491045463e1f68a008ecf215c3b380748ff7131c3fd8074a30301d48c082089043208442c8864a31b0b7c11e478d90b61e32353c17d0d4d2136431884d0d45)) (q (ReplayFast.packedGroup 6 0x1d6a98dc0ef0076013c08a8768a63301cc037806b101214fa98bc35b028d12be3f88790895312a425753158cc61d2a989c7650f720c1a2f1c051007e07cc2f182310f461e643ad85e704154c4620a87778fb61dda902c46b01260244902530f821e1362948c08f25214c3609a930b8fb61e2a2f1c03f0bc617748c1530984c20af2983c4530ecd4c160498322a60705bc8fe530184a200fc027815f22b54bfe0b381150a42053a97ec5530daa1bc436145038a06143c36152fb8a1210823bfd1630efd4b2607e92c8a5f3025c06952f782561b0a97ac11502694bce0fd8222a5e3096c11d52ef80e201b403982090f421e243ba92ed8266004405d52e780e201b4009801725cd4bae2938152a5d31dc405d52e781764a4c09a52e5822e04d2971c78302694b863d08788a5bf190431082a10b814b7619a8038a5b7026406952d980da01cc1478304a5af028c07e80dc8d371a6c34f92d5a25642ae8558392a5a70984111529da2824a72968c6e1028a0d941b492cf84c60882966c10b21991fee22d859b01ee1fea965d18913b6261c1dc8a32a593028c06552c789ce14ca962c73f07e94b0e83485991ef54b0637083210a314afe41085b2a57b03ac0748f60a57703dc0768d76a573116c22a9028a56f00f4020803f1c454ad617683faa567116c64152b198ee301c2e58c8aa55f1e843b252ad8eca206c2f852ab8146036a84dc46121354aa60f98208a54f0a9411052a5868e2f9c5f48bbb17c6166c8c252a396e60d1c5f552a185c6040418d528389b64a0a94fc17102a94a763328620a537075c6be52998652495294bc34319b927a613e89e8a52b094c8ad51e98d8e47a293ac62f24e94a4e3b98786a5230224191528f88e2122a4c9c9fb15fe081c4c9528d8da21c22945c12502a549be13e926f20f528fe5ea86c2947728fc25a8a3aa513190c39c52878dc21b0a39ec6650df21cf2942c2070d9a16d2941c329109d4a061dd884aa4ff12d452a527d84e60aea93dc0ef018549e60c38398a4ef19ac1f8874aa4eb104c2dc522f843a0da2882c3c9066248bc93a49e9879244124f1c9e3096a27a293ac3c924a549ce19891c9220949060a29240a4e30984191526f83560ed2936c22d06f149ae8a08620a4d31ed4933c7c7070d49968e483b2a43b199490e52638dbe42ca89cc6d3227149861da81ab0759497e3778746a4bb028c01c525b8de2176a92cc6330e55495e10e85c0a2cb45941bb52558b421bac427525386620eba928c6e1028a1462927c28307610b56068865905a949363eb87850265492e0ab8535024e0eba924c4010a31491e1168ffea48b187c15d5243865a0e528afc17502a90ea612f8240832b06540c983a922bd49063708364a47f022426c523d86620d928fbc3cd23ed0ac61588620a47705c40a852398f061d8a91bc21d0c82171a91ac66d0c4148ce13b83aca4630cc4361522f876609f41fd522d90de1d74394522b8c5a1b143945229815a038a913c27722094896140922385060c82910c215056d44e63789138a43f040c26c521d8882129a90dc6c3080b101421052138dea198c3a151398baa176430286672272484c11d521990521caa90bc6670ba948560fd821ea42707dc2e052118656483e1dd920aa41b1004221520b8e5645841ca48018fea2002904c6630dea11942ea520782f20e32902c7090dae0e32901c6c72319480620a87db00e9479631f91e4a3ff02ac06d51fd823a05428fdc12523f305cc0a851f784ee0eca8fac3c9076547ce132838ca3e31d943d3822ea3df0bdc17c827b047d47b63dc8764a0f709f41d64f9d9f3a3bc40e6907aa3d702ac07143098eca1ee418450b98c5e42e288ed11d0e5547a631a872aa3cf104c29d84db0d9613f28f2c6d92165478e055915ca3c302ac06e51d98cd6475e3778742a33b19ac899519b89fa200c412518d8c661ca28bbc66922654556368870aa1bb04940a8430b8eca1ee418550d98c6644fa869c5310a5e13ac0a850b9882616ca858c6ef215319a43a144a98c2612a284dc401088d21b63ab875a86971b341a5486380a6476242ec03b2335216e02a91d690b3169c85848578e46426a2dfc5a70b7d1ebe2d087ae899303dc264485584c64362429c05b21711eee35987ba89c31c8c27048518e4a4672425c71d2151212602c918c8d4f099435348478e3a45da420c1730719000622b8000907f098c8694831820e43721cbc71d072d16ce2cf85b2826700f4099420b807e082a106c03f0419082601f8208882f010420b44158082105220cc041083102fe01d80be818300ec06040bb807602ea05ec03b0179030e01d80c2829f013c0a74137807a04da069c04d01a508c6028823084670144119422f80a208ba09dc03d0275106e020841a841f00fc107423580a208d209cc03d027104d601e8134885f014c217443180a610c2216c053085910ce0298432903f218c40f476d90da1db23f1c8410fc51e7e420879e8ee721043b9481d908220c23dbc8410f6d1ff642087fc8fdb21043f6401d90ae00723f0c8570fc11e1642b87849007207440147f7903a1fda41ac84922a91ffe42488468f7b21643de47e790b21ffa3edc7db0fcd20ce3ed8834901f1f6c40747f18fb61fc240dc81b10651f6640d87d88f73206c3dc47a790361e9a3d0c81b0f411d6642e87588fbf) (q (ReplayFast.packedGroup 6 0x16c44f6541d835206d45cc541b86820594099541988d64c3aa0bcbf7173e045ca0353f3825e44c29f7d3ef18de1154641519fa7e6467c5f55415802e0822a09c3472551460e9f18c5517c22d9c6218bf7189a4fcc9f781630b6201440f980f723051f5e0b5816316e10f163b387d70789504630c85a90b5a503e87a823ea81b4f8c2d485ad18aa304c6158ba716ce310c12b80f504c64f140b1811708b20cf4099878722b6014411f8bf6a81703f495549299252254aa04c04700860af2a03c16327fa493692683c4a80b1f241c3540381de500604d80baa5a7169c2d692d2a7ff03e40758b4ea7fb4ff45b3833f16b94ff61a0834317c14fee5fb834116bd4fe65e08bc506822d629fbc34127914fd6626859b18a14fce129824d17b14fc6020803f17c54fbe22e845918d546060f99180a7db1e143eb53e7a7ce1d8a9f5c0ef01ee2cba9f4c7670ec61dc4976c78325d94f9e3c1813aa7cb145c21353e3807a01045b553e182024f7e1718322a7bb16a462a8c13188e19cc56c53d581ee058c01e87870f12456c3ec845d27a94f363078617094e4f329edc03d23a54f661ad93c4a777320c2cd8c8aa743016c30c85a90b56118c22393a3057a0aec0238263021e4e849dd8094a7af01440268b40a75719cc9d54bf197e2308c1248c0897e3095c1268bf0a7ab0f1462a53d3a7a22f442ca8bcea7a316642cb8c80a79f2dc42cd8b6e90c7124401e85a915b22ef45f8816310c54f362d48b7316de2d845af867316da2b6624885cb15b14f2e073915aa79327344ea841313914f1e2278762a78b169c2d6939a97472e8c5ce834316ad4f0e24f8444a78316c45e553bf80a6013c5c753bd81ea0c2a9ddc17327731ac435e8532a76f16a42d6823ea76b18042ac53b3897a104c63553b1979613ec5e853af8b4e16ac284842490b302040458109021e21629d6c81b0ec94eae1649312a75320f405d53a788ce108a9c9c04527252b9623393a295c3169c2d48ae115ca177457153a597ba16c461753a3821213629d0c181012a099413182b8a73f0424268539d81b244c2564c58f0b222b22494c6b10c1e185c35e805700aa016c29b84b1126e162c494539b84c6088a9ccc24d26352ba639d8c4915d14e5e5e08bbb06862d629c9c11f014a44c299dc10f09ad495e0c7818b00712d5636f92568ba3013c2e88d5c928b443c29f45d196aa2d4c02980511bb2367c4a285d30ba21c24385852726754e460ff833aa70f442c9c090e18c8242ca4a2c0511b3e014c6ec8b5516a6251411f803303fe17449c590e102a5174636a85d0928b014c6ec8093011e25146f18527088e00d40a9494580a2367c12f85390e212296370851910f3137c27281528ba34e1c0298dd90ba242846e845d1a726350c4a280531bb217442938de30a364e1c0288d9f09f621e49cb88a527324e442d7910b1b2a16c46f2539980ae165c2ca8d871bbe05c4086809521d2096c6dd83431b294e5e27d851b0016017c031833d0db604dc3c5880f0a7e165c2ca8d871bbe15a408684d1272b067c8575393a70e1b5c88b494580a637642e885271bc6146c9c380511b3e10e42318461219637946ef8dd11b2a16542d8939109f6350c88b86df12894e46007805f00c614fc20c892d8fc6202a2e8d38700a2367c6f293911bc624b4048809302a600cc08e85d1047d24b69c88de31bca055c9c380531bb200d408e84470ba3350c0298dd900a2367c2e886a50dae4284369937d1ba2365427d85b112594e460298dd900a2367c6f2938702ea054c08e86d721421c143698d431ba236ec8858d95068616c4458538780a2367c0298dd916aa2d4c9c381750a4e11940a98035266e174c223538fa66e05429c6c47509594e2e295852d0d854e1e0298dd9270e14b4384538780a2367c0298dd9270e174c5a98b5527134cdc0ab538780a24e1c6cf50e18122023c8705387a70e05cc388538782a600cc388938584be08fa9c1c11d02de054a88bc16f222d4e060fb821ea6ff0b3c7f0537da216175a9bdc4bd097226ba9bcc6fd0e061b0a9bbc0ff23fd21863608860a6eb187c140828310ad4dce373912aa6e3098c11352878b521be4348c4df250d1a3e34886050d1d4dbe0b88152a6db00cc11d45e384a6178a9b5c17302a94da643387ff0ce94d9e044815090c3158423d8860a6cb139c297536388821be42974c738ece31ca9b0c64105754b7613a827925b921d68b3887522551ece130831a860f095c07880bb0f660c1a9afc0f1060a02ec3d9c83d0f654d7689585fb07254d6e37c85d4a6b3101421084010a5d20564118814a6af1fdc41253558d661c229a9c26d0725488e360932b24460eca9a8c47908454d3e10e8641056d211640f8844a69b05fc9a5c10d03e14d2619a813d06c916ce2ee85b2a68f1acc38753458d920eec39552578c82495a939c72524e54d0e3638728a683133c26c810309614cfe038807307064c9409b533d8686082299dc1730e0a1bfc99cc153266f04a409386c2a66b09ec11c866705e54cce019923aa6634c7c3ad52eb82ea4baa997c4fb022a04da996c33307194cae19b828107654ca6099932787024c963e58788a61711341ff813526161052991c5cb04614c86077803b02c604ec3c3877322b6002405e47a98b9608c421987f10f514c7e3d1822f0582036a98ec03b01e6) (ReplayFast.packedGroup 6 0xd4a11844301ae075c6d148558716091401080332042094c7d7885528bf510ca2ec21f21c2088aa2dc707204551461229455201605cca28838ca8b300a401084672315515e3f484310a360552a2ac2592041514e37f8705266d514681094510252304c60b825304b23ebc80586f106b95146122803320420934a26544f81ba368a115c2450f1a1fa408980330a42053c21985c90456513611f8fe0a897040ca24cda3288f072c0e28eb7024a3c32a22c4f309f6108480c544388021184210544188d2154aa1fc0f3090602f2a1ec09b017950c637b84a4a85f113c2165427a84e05fca178f0d28623adc0eb943ba86e368aa1cc17f286f03fc0f85435836a33daa19c25f071950c6a13817f02a950be0cf9427a84e3d6aa16c17526713e963a88fa4a857119422154298f2607baa13c1c9039e3adc9de8f0ca84b1e1409d530780a64c1aa08c0f12821508e0108029012950860fd833aa82f007c013809486bb0d741a886c2a5db20f4976541182ca09541478341070a4ca43e2801127514c96992813aa81f100c211540d8de61bc4223435f86a2088a1a9c14706a60d7c36154078802426c22193fb8cca175a9fbc16325c9029e05380a90c414f7601e81ef0f261e543c18767001604d29c0c25b27011da601e8768a7b700f40b3845b0ed14f5e1ff85cb085d4f5604c8483017d4ef60ba928aa767010c0828094a76312742508620a74311ac26c539d8fbe1faa252c6690e95128e25184a50c410b7616e82e70c414e6608480a901954a9608b834302650a5e044809109a10a4e14985f7052d49363b287cb070108ce3d38232a31f00dc1115183807e0584027845f2529438e09a90e30a7d42f60928bf898c709441b783809863023485e4c2d848e07cc1064b8b89be152436a8518800f1fb48ad800708592cbe020845722b527b62338517084124a65af85cb16d9207e2da881f104d22b633993bc91432cbc2cd8b308f332a4c2ee8a94878b02ac898436b8c3227b20a1c36b0c861aa41eb87390e9a1d4c30c94090d7e169c2d587270ace109c1e28799057a4b4c45081a506b6050c09e91f704c216a486588ad02a20fdc4948c2d17f62e2c1b88a14916f01e403f84d90b4e16ac213890b11d6236c48193b3122d22b6570860f0c3205441fb88ad2386040404a844b08ca4efc45b879b98ca2ca46168bfb1716096401d80ef02d21e6a456c05500f20bec19148a183d61afc2d486a903820d94383838b219643744508c31226206344564c31831222b61fb88ad16d322dc494ca3507be285245bc3e7231d22b63eb8b6918ca2ca462f8c6317f62e2c22c84fb2731229e51583e11415228603f807909b24f4449447998b4e16ac21383c50c32502435e86bf0d520a1c0d480c9018e06ec15283690f3250444509131025e30c413288409143169c2d5842700fe229c45988b7115a22849d193b298631aa435f83692306058c2d385ab084e015c898811302661e1c3cf919f1862501ca0b92a917c130c66188bdca307169c2d5842727922daa618cc39274a094c1074799854a16a42d6886304ca08fc3cc4863a7fa2f74615834716c51e6692682a527fa4f8c143919f10c62dcc5b58b5f16c62d742d8805103e60994383820b06461f5c3cc90cf05821e8c3b1932301ee2db49d08b6e90c71aa435f83690d62218c9d18091012611ac1c6870e90c74ff40f59183068e2e745ee81170e0e4a921e2c61928121ac430786170d7a1afc2d385ad0d520a1c15d82b70352031c0dd941127c60f149e282230fba1c3c5f8924d0126023c89893a30aa6044c0978527279a129c96b93d7273a218c9fd834127ba3132431c60f0c2e129c5f881eb181e30e461a8c310ce61664431539d82c604cc3c393d522b62ece0748b4e878b4f8c35f86a9067a0d941bd8707281a2fc43eb924d078a2ecc60c8bad17fe03d408b805127b5493622593a327dd2ece3eb93e3078a49345d98b9f174213ec02880f527cd0f165b08b5f01ea01441e2524d822e49321b5c64307ae18641b581b505760dac085864307ae1aa49ce86bf036243341b2539d8c3206d44f6c2bd25a60aea1e1c673179d0dae1eb8bc50c861aa439c874d0ea61864a0485a70b5216b42d582870e4e159c2138bcb008227b43ba883d0fb20dac0d281bb17320af415d8b1b04c24b4c19e835b027a0f0c5e08391178e21245de805104962f4c22c939d0ec6057c5be805727c2470a9cec0e501ce0c8c1718b3c95c31ac4354870e86d727b43b887850b4e16ac21386190d7e1aa45ac836b03520af415d92d3067a0d943838bd12762059c09d49ed8b4e16ac2138bcb0c321afc2d486a9050e4e745ac836b03520af415d8b1b25a6507c19e8365179e432c38393a1099e2ef45e98bd127623e245e6848f02ce04ec1ff85cb0f021fa4217436b96b2169c2d5842717962f1435f86a91732045c1b58bbb06d20d1c5708bc10e0e2f4c9d889ec95c32f141a386190b5216b4143816504a204cc3c3879f2826503c5de436b96b2169c2d5842717962f141b593c527ee2f021b5cb591732045c2d385ab084e2f2c35f86a9067a0d943838bd317a24ec422c816706d64614570878b101e15d42a0539d8c32502414381a503762e6415e82bb16360984969809b283e04f405d8bcf01ca039c98784cf06462cf403f939ca83f120c07980c293db)))) (q (q (ReplayFast.packedGroup 6 0x44b433c43738a621bcc3dd852e85f3118c22242f185f21854178434590ce208c2dc42678b56169c212422b8c4a16ca114c0ff23c107d60ad92f48253456c405854281f71084a218403094d030609480c10a3651a475b808f02a9030681081f5203e51a475b811d1c6e04a40498035288a07d480f80c1203603eca2994691d6e0474a2f8e3683eb030480d94691d6e047471b8129012600d46098c1728ce149c8058443088e503433293370bae428436986d704b640647d785b1068627c207dd4691d6e049c094808f012600d46098c172042117c22c901f2032149c2a9940d0a050306060845320410306a348eb7023a38dc09480c11fc2097c805825b1f5e0d0ca2981251e1a049c0478093045600d46098c17254a1e043c3878b0fd21e7c40780fb085a006c1ff820d203216bc21284f30a82055480f85290a0503ee094808b005a123c24b944e8183519480594471b4604a4045802d00a6037406d82c1091e08a4a2994691d6e047471b803d0456044c019902104ce172c3d48433002607d43f587ef0fd220f43c187a710361d6c11a8373289a04cc19e83450bda16bc0608287044903067ad945328d23adc08e8e370252024c0898035182a304409a84f30842406427b8413109a0304a3680faa8cb511c6d1802d0252022c06d82c101ba123c11582631f5e40840f987a8a89b51a4a268eb6a88f5194a238f5aa8a751a475b811d1c6e304c60b816702ca407ca29900aa8e7037406d848f05821ea2a38c5b113a94bde22193fb088d04b609692f6a8a30264a285469839e3d6ca32c12928b3023ca2ac08b03e1514607380bc85430a843105449892250baa1ac45922b533de020845522b504a6094811f023a3c3475b8cf703863d6aa13c4650129470637f8705024533de0d881298456044c01480211c6e4084a348129203e117c8e0944928a205c467b901d021a516404a901908c613eca13901a99ef4704a2881710252407c71b943509f6406467b8053009a406c6d1846101fe508a67bce37022647040928f0d28a204a480f94692042117c1159449007a456c3c38133067a1d8c41e8033036a33dc04d80bb050e087c7d783431082402aa1ad1c128a205c4a2490210252407c22f94691c6e08ac089802900421da409a8053009a00243c3901b1b461dcc07f809508c24064a1f9434a8a347047ad944d824a07247865449a38204a480f8e37006a513427d901928a23d6c07b9448a8a305c4a2c9454a89b513480d90210252407c22f94691c6e044c28e932ea89b47040928f0d289a07247ad544da38203940b8942308c651528e0d0210252407ca348e3702263adc8e0901909f6147c22f932ea3833adc094901f0a3e51448e090210252407ca348e372036118422f8113006a511499751c19d6e013c8108129203e117ca348e370456044c01a91c125fe1e3c3c68783026a06d467b931d289340742339444a3834704a1a52c18fe201d28e0c0332042513475b8129203e51a471b91c104764b0407980e7203a368ca2c82ed02fa405c1b7900aa583013c960845f007a08ac016875b0fd210cc2479449289d470675b804f204204a480f845f28d238dc01e822b02264704a329459071a407419e80f323a551362e485cb289951260eb819f1e194b0622f822b022600d404680e5288a1da2094c1291eb64b0480d8465039e3adc0ba9423289203f47ad81cf1d6e51be09281c0a8c7040ca31544b8cde133a960c1291eb64b0480e846b28de3adc0ba944b284551be0949451839e3d6a9d9d3b125ad4b06a3490211c6e00f411581291eb603dc983879502523d6c07b94690b3207ba943c7010df64cda094d469204238dc1158029004205fc943901d08ba04a475b804f2582406ca2893b3012a33dc07280ff263a368c3bc849325b6075c1608f0d03c6405c0c483f2a8a311a480c9451007a08ac9838771036a067c67b8f0d013650fa960c1291d6e05fc014802108ca025407f81e51b4504a60bf80351826305c094812728de406c23292c0a8df4084943901d08ba05fca348e370456044c0148021006a014ca36901908d20254072876909e61082a36c053024a3c3422e803d045606d467b946b813603cc63e943ea8d338dc0ad816702ca3adc80f946720154a1e2359286a8cf304c60b9452a8cb05c40be91c0a8c7127c06e546182660afe3c487cb070d0ad615a860d057d515680e945181e650d2a13c0530ed14b0629392fd088d4a1e0bf810d284521560168029004200cc96044af829e12bc218422b84565154805422b848a08ac1c6817d1eb651442e9c1cf1d6d08ae1228033204209347f0823f04a63ebc0148021005a215419084f300de044c6098c17067a0cd40a0835d250e38dc2e9813720361e043c5880f0456509c80f422ba8a23adc039806f0a4208ac2bd853ea8bf044c997c54125c6201a42ac855048a00cc810932f049a3f84378823ea8b707bc9768792a73b10c49ce8418a65f0914810824d1fc208fc88c85d490ab0914019902104a63ebc42a86d30dae088a42ac245006640841268fe1047e1bc41298faf1826305c091945f1c6e09140199021049a3f8411f86f10476094c7d788551826305c19e835d09d604b4786932f28b6407a997d4511d6e01cc0379461011a11842319019203a13ec997878b101e15142cd81f11eb55186a288eb7048a) (ReplayFast.packedGroup 6 0x189c39450fd84ca43f2aa4c43b0819064e19c8193075d551e13688748883139c22090aea76b4ed41cd553184da0ef4a98916107254d8e54d83ed1415110637c844126c6551685e853690270f7c196818710254b561f2865704de4b52aa1c10327411b6e36d83d50e7155062b28a86aa7f074c6de553d8cb211bc3b05523877a548c8f4553b8c2a0aeaa9cc63d057154de2c88a60aa6b063c23d8560aa6718f415d4fbb877a09b431a8fbaaa630ef48f4484b8776212a93cc4d524f127961f1928093c327944f0552f832247daa96c1fb0d8554ae30f847908f6502401c5529aa2644cc1d086132a3927964fd84b713c9549e37b86c2aa4b544c873913290d709b44355523a2c2211aa51d50b294554861aa86c2aa3f06ac2b0551d89ce1582a3fc191215d4d76023804506d11a8e37b874a8d371ad43a545cf845a173a2ffc7190bfe1a8c427916710e24d722ffc5ff0d352b36a3f85910b122b32a3fcafb0b0e2b52425d47f1095546e6e181d31efd4536330914caa3341c483184fb1cad4d163309344aa2f14cc29884e90889545612e831aaa271bdc3a35305811a4c12a88cdc303ca3b6283dc331079241eaa87c17f03e141ee1f8907aaa1b11a4214475f8ebe1ea2a85c049008e171aa51d4a30b81542637b852eaa0f01e401c550582f2051aa81c19104fa47d2a80c05b238e4e2c09754ff81e64fa2a7ed13529f7185c36154f98de61b5c19891c923e944d61999134a9ef408436154f58d8e1c5c26d86e88d3f17fc34f8392a9e7206c2f644178b62105a9a3c6ab268d47d619891f4a9e3104c3d454ef8de21752947c413251d53b635686b50e1d53ae23788348bb7016402d85daa9d3187c15c54e783225212a72c6f726c9170e32085c2a9c7010401d848ca9c3045c09954df807a010427f46e98b421ba28d8c035006e46c2a6ec4b70f514a3e27f928f026202dc0e054db8dfa0d4a41dc4fd100620eaa6cc4e70d8515662ac8601072d534e32694d2a9af19b423a8620a9ab19b425354d3896e19d2a53c8450ce951eea3d94a68fa31f442ac85fd109d1ba6374884ea90f0ccca4348178cc61bd42eb48138e3a204c40b884f22ce17fc1cd54d188d21082890c71d030e11c489054cf9b0a079474b548784ea521aa66c27b0472080aa65c04700860ad2561c6290c4a2b0aa64c12d032d48be36f922ea98f11bc2455121a242529aa62c1a10579530e77b81db1d0d5306132831aa97f085415e54bd9afe079474754bb9d2a07946c154b99af6079474554b7880611f2a06c1cf281952d6a5a8e8903ca35e2a5ac1cf03a63532a59c4fb1ebd3be677c81db1d1152c66f481e51a5d489e1e39226a29f19348a754af839e074c6a554ad839e3ad2a55c3f1076309f41d85375a6ea21841d948158d96104c40a94a789ba529aa54c6f30a65529e2388558902b20542dc442588d21092a52c6f10bad528e10c8038a943100c21051398da644e4a4fd4430b8952760bd8146887f016c21f8038a937184c2b0549982ea054aa4bc4dd0ab152560878324a927102c2785491a2062fe429b548f82020c92a46d37510c20ed2910c2752441522e0b98152815b47ac07180ad0765522631686c50b6944d63608335226a15820cac4750329521e10a8202a90b0cc48fb486b8e564584435547d90be17eca3e42d385a61f029a2c2730c7a18828a3c63d08ea451a40fc6250bba207ca415219a43244aa8b2c6eb045a4594a415281a68a458494054838bba17329a9c32b07724d4a9eec16327b94bf62d492fca53b16a494e52658e4a49920cac7250329520630d9480a45b189c916532f82ce4cba1a9c17906a5001e0298006a653059499452df8b4e4b7a3fdc16b0ff5472639291c8a39b016c8e648758dce21d2496c45112591dde22a877698c70574631531b82ba4c6a34dc5f90d3551de3319482a6e7192c9b952f582ca4bd280cc05720314a960b292a4a7af11649eb540788c2501a9eac0ed27a9504e1239412826b058c09a5323849a4c8a99ec251267951d6083947690ab05d4a3a4141828221521afc26306bd4bee23492faa553091c95448598c0e21621b5c60706d54c5e0bc9316a5b7039c96d52a784c24a9a95ec0ed25794aee07c92ba90930974424483184ca20c2a34c0fd28d1174602685d0a75f11a49d753158dea4c5291bc6df246d4836230920c8aaf18242ab511583ee4452886c461221943ee02390fa90eb0f8443a911ea9071bd42ea5481825a02cc0cb522da45a4dca810c3352041438e0b390e2a4fb0c4493e547fa2ce21a43964fe18dde3f82a3ec4d5072551ee8b88398a8f317cc2fb92d4a2f709948bd547784c20a94192492d82c20ffc2908419125a1502a3ac52902a551b636e85c48eef03cc241841b0eee030aa34c0a325ae19b406d54678cda47faa32c093012208ec0198152a8bf013c0b08766a4c7087c9318220841709342d881f30415514e36985c0a89f024c046866d0cbe0c8a8eac01501a50bbe13f82ef23a9513631e868aa88f01043f08767001e1052a22c10123fd50360e98d4ea5cf4b9c97752f5868604ea978c2eb0c4148c63028615056d462e3798536a2a702cc0588620a0430ccc01c501f83ee4bc280dc10309a140660b8918a9fc31d448a94c178e4a48c260ac333066a4502426d1f721e21eee0c6818922611ea623784848b67)) (q (ReplayFast.packedGroup 6 0x22564628963045a22524f7c5ad0b4e27bc13182210286585c3aa8c8cac2f06e455549ef955606e4b1c8c5518de2facb1596330c32181c3838c8b13de06ecb0b563bac2a2cca4f7cc550d7e1aa41b492a316e613ec4f75639ac5658de39a8754ac6b0994a4a56338ace1d52b18cc8d18e216c45f6562f88262962b16d3c117a558ae2d38c8d18e257ac5f65583ab0626b2443c6190d7e181c1d981a1110d58a69288a7aac4f314462184fb16cd57e6afc8c20abfb186435f95fcac4b2ffc2418b1eab07560c50a562389f629eab10c173284647e2b0fca3507ba2852af3c5a70b5a579ab0ecbe7163a120c5f1561b955a5866abf8a34ac2f2ccc15e961585222622b09c09308452b1685b8ac4ac232c9c62184831899541e58d8bbf051a2eea444c5ad0b560204a834887857a222444387ba96f708841ab82ba96772dec59d81cb173121364ee89210c1e185c35f86072afe0efc51a884d1311583e8c48aacac1b303c5ee828d1645582e3f4842cac13103c28c5607808e186430382bb0436042404a560597b616c460c56038b5216ac293844697b32f642d88bfeac031eec1da42678a22099a8d1c3bf234557fe27d851914f557f63dd83b2a7834f045dd53f5a7ea2f124ffc5a70b5227f42ee89fea2b303d48ac55fb82d631caafccb6109f63062afbc207131157d65f68c25051a2cd2af9c5a9154d56be1c195af255157c60cf83b284cf11a413341b98b4e16a40dc8aa2abdf169c55141b98bba2a9a09fc1a3027e06e48e155ed8ce63092af5c5b1154557a62d385ad0546579e130822087872f4c1e18bbeaafb2f2c5958bad01de058cabe55e5837a1462af1c48f01c10f1609283c4abc311ac26b52738dae4d7493955df821653028bfc46b22fd57767a58ce9051a3d9aaedc9a505fe25f2aecd0351fae0a3469155d78a921c22aeac3590719574637b84e72ba153de23a94f6aba7119423584a6aba3015c02d8536a9231ad4a4855bbab762a5c2bb8191215e2a02addca670af62a5aa7ec5951f01239e47388eb0129509e02d9426a9f7547430986a2a3ab2fbc2a242d780ea1d9c3f8877d23aa10ba168c2d70bf60b42927c0db23fe493aa7bc66909614a162318446a34b0cac36487cca26f1b5c391861708f653da84fc72329f61582372c6d70e46139c37b94fd2a3917fe26d86e50bfd0b5613782d5234a427a855c59f0c5a44dc7d1448d84de56ea243c48d0bea121a34ed203104249d234cc86710464a12349c69d0d261a648554693a2561a4c34e55cf87c24dcaa6cc63b0db551f676c81cb1b8551e605280388d2f1c8ca6c45f38d421a5c2fd85f30f99447ea3c911f28fa1caaae6c6d7008e01141b34bfd98922ff2abac59920e9175e37a866328ee55d42eb401d8f0a007402f8132ab63167cad855cb87e61a8a87ad0f5048145868b08fa2ab7311d4adc55c9877a262293ec63d24f94afe31692bf2455570eae190b8ab8f219490155c58d0e1a2408784d0aa2b0404170951495a315ec56855c187ca5702ae1c821240557061f58a00ab7f197c25355bd8876129a8acc16903de45641c055bb87c60e5a409c3bd10251d7e209875eab7310ec206950d29c956c6209862f2b6156de04695b5812207c2ad9c4db2b6546ce8d98fc0ab6714ec27e55b1896a1d7aad7c79f0f9144be3128413225e480aad6d29122d944be89794dcab571774ab7528f89ba4a3aad4c43d0ba9569e3738812ab4b11d42b055a38c4e4d0aad0d3ad0bdd567e33484a6ab3b129cacdc465088d56660d88518a2d745ac38551878c7a461aa64d1532991565e0858324ab2b4a4c0fa55938156065aac8c6ef0e9a42a2ac7c4672681563613d94d685b3137c2a4853283fb09740fe82d90475562e377874aa303091c8c0558982aa05443799336ab0f11a40248055020245eaa51c167022e528aac2c1070649560e1168aa68dc30f240a286e1247948d613e9234a9135224410922aaafb31f4a0152dd87a6051491b957d245e107c96e5581822a1da2abfc3bb13b94536392914ca9af1c8ca6b52758d9649d285cc6cb21712b0e3138ac2a50b18c4942435f83f60d7a998c051266151ce1269472aafb19041e98145246e087415e922f083e031c810557b82c61da2a5bc0af296d55e623584d090d718d443555778e86439c3a35575a03e527a400c80109150e6e1ef839aaa1718fca85557390ce1fd43d4475f88de1d7a3d4c4b50f5155c632684b90ce955be3248674a2071c8437b86c30a6e440cab6c175271d55ae25c8a5eaad3103c8f247d189ba0f7c3e855678cea122412b935ea35f0cb48d7514f8c52453aab2c31107e9558e18882f4aac30c44a26555f8ac62742aaec4010845556e36e90e0aab312f43148678aaaf0a3c9af526b8cbe49aaa75c63329d5555638e826d0c5620d241cc4711071554e25c84bd1561277e25e89deaaa309cc330831105e5528e91c8136a6c309b49b04813865a0f84a3c872b1026447a9dac27305e94d86325887485330a6415386208eff16843bf85cc8df31be432d84390ba920ee2cf841310750cbe2d2832f0ed9187630e82f6a43309dc9b046df8c721b7ca51511fa8f24862409c85f0bf6135488f47d1865a1c6c0c388130fa24ed2aa7c12702ad1f363e68392a1771c8c23a90af29ae0bac13d90bb0876495a435c3bd10d555360dd82b4aa97) (q (ReplayFast.packedGroup 6 0x234c2ef870f06ce0c24133816927491a665be81d71679178641d8aad0d321784b0b469986fa0edc2d388b9079a1a622f0c929067a19bc35880c50d521c3c364871706520df41db89630b4e16a42d68aa71546247c4918a350bc2177c3168fa3079a219c4328225109a208c3de925517ba2f6c2dc834d06fe13dc1848a7b01ca03d42a881f117751a6655189890d323e8a4b2c54914f5047e02285ad0b5602ac08f803892c3026c9af48d38c1e18642d488d292530e3c45cc33d10760df41ec88870c1e18642d488b911a7432c4b048b98c32181c8be47cd84da1f32443c963135920ee1be8735018a1ac48aa437d92c657cc41d837d187d21364ee95f715450df606286bf0d5221345c4837d26060d921bec37d13b921361be80c518561afc2d385a90b5a1aa4027837102be2fdc11f824305da431c8658245168e304c1b18c5501d622e44fe89ff0bbe0c221bec0c5185621342d485ad06fa221c5fb823f04860bb486390cb011e2d1c6098be110c647f45c481d7174e4e4c593828d117702649af4887818a30ac19e85a70b5a0dc45c4888702a2023c0b7822327f9221e19e80c518561ac42d385ad0d5204749fe822318aa024c2e58c472c061c3a426c05700b224a241dc0c50b4e20ec426802900f61f7445d8863028e159c4b283bf0776221c469484d907621340a1892113ba26241dc95fd146921364268aac907757cc37589251075231632486769077169c55180c50d7e1aa41b295cd0d621c3c29c95fd028a28d453d871d065a1b2c462856514b22a4426e883a918b031435f86a906ca051453d85a7154623141b149ef97022e542e58b8e92c70b042d495830b5216b4160824307f62fea494cb8906e22fda1a2c09101260e3209bd2b10a8a201c3c1813712522dca062c345018a258c0488093071a050c35f85a70b5a16ac1ea92d1084d258e87b80c492b3258c63a495192b22f321a2c0c5275e46b406285a70b560d1449ac46108452226444845f08ba3202444d2b319150d16af9872d2562222422880530eaa1cb41a2919f018a183c35f860713761a2c4b18265126a43dc048856909e6145c86b81b712b205ac2cd80f70a8a254488749bb8b4e16ac9d349639906172c6024959977a172c5e94935818a169c2d58563084d222606285a70b56109c06285a70b56584c06285a70b56108c279834517ca00fc3968c0100a231e422f919f018a1afc0488467071a31d419e851721ae2db40df81ab165a2ebc07994a289eb2224646434584c616b42d3822102860814062840f2bde2ab4197c62d0d8a0d1491540c5865e0314265c357278903162d380c5154504fe22c845f18d9031619780c5099605e4aea40c5818a1cb45ec85a9027e13d42e58aa6827f183c30389ef04ca1a2c344808500fa024c19785a90b561c1c2658447088a0d649dc849f027e445a396c5a90b5a4e12265c4cb0d7a1aa419787070a321cb430b8895aa3e15a2396c735065d17c6290812889f3111463444f598d216c45f244cb865e181c4f7860f0d1257a4343810f04ca1ac490285a7235a0604b188958865f1ac435488950e1203144f786190d7e169c3038753099605e49ec832f071a09940d282b70766583c62195eb17c10cbe26593d9065e225435e9628865f27bc3a98895018a19bc2d385a9126a11644b18b0f17c2314412985b109ea13e45838a1d161217c439686eb105e219442f90cf24aa0cbc194820c92c724d426589ef018a186430389630d0a0adc4c481bb13760a3c1488bda92c7258c0dd89bb8b4e57ac58e49638c32181c05b82bd13120a44b0e8a58926b132c30c860717c6310c0dd82bd2c2a2caa265c895018a1af435f85a70d521464265836914f6589c551893517c62dac1a389dc926b16c45f484fb16b9132e35e88950d5214644f780c50b4e16a42d690cb278a098c19e822109961a14953831127de24d45718a1913762ad41169625180924d64998963126a2daa4b1c28727c624d45ff8c6d18d60144126816729fd24d6b1795ee92672cac59884fb1629132e307860713de1a2c2d685a704c6088430c82bb021202dc44a87532bde4f141c580470d7a1aa428c893309962b7a499c9ef0ea657bc462c205155a1a7452c44cb95ce24d455a862d2456025443384cb0fea2b1244ac9ef0c1e181c383889508d61a1a44ac181018a27bc30786070b5216b42d586a90e0e1a1c344873904ca043c11f9423282e1cc401c942712c6222660585cb18f50316646870718de1af43548c8b112a031404888892baa2312444c895018a02441c68c8b18de27bc499888923020d6caff51818b5216b411f8c090c32181c15b83112b0524ce62a8895018a024435f85a70b5a08845f590d713120a440dd8b32912b1864303826304ca2fac611889518aa0adc1458988912b31bc6458895037a57fa44ac6bd0d525792062cc6f1916115c02089ef0b5216b411f8c0900a203141438889112a558cb03838d2baa0cf41ab8b7317d6059c27d91811266039404a55638b5216b411f8c09112a558cb03c1792bff588c5b95563abfe0e3244ac60f0c3216a402a9563112957fe30386192812183c04a8319289a581c15b48898d7a1aa428c817924a20e32062d5ff02f257541c680450b5a169c11080c5124a0252062cc5517d604f444480c52c7557fe6458c6f0d7a1aa4462d5ff16e5) (ReplayFast.packedGroup 6 0x2cac0da8bca819f1cb40674235833e2eb2067c131007a2ffc0288235171a056c55a859d0ec6033c63580f30f1e2caa067c4f905822ffc11a8b8d02b62ad401e80510b3a1d8c0728607019e17bc59580f101de039c60c8bcb169209940be95df00aa0c8c0a180950d0a1cc2067c2c101ca1fac235846318da31a463785210b96033c21995e3169113e65ff8235171a056c55a803d00a216743b180e5026213e4595878f0ef631aa3c7c6bf0b4e16b407c80f718322f2c13292a7036605f486b477b89f22cac11a859d171a2ffc3d287eb0bde11ac2318c6d18d231bc29093230b96006c21845ef80862ffc11a8b8d02b62ad401e80510f1e16743b181310d621af435f86b70b521aa42f78c6d2772473463492ff06ea317c50c8c1901ea03ac5e58b4900aa028c0cd93f28bdf2ffc11a8b8d02b62ad401e80510f1e16743b1882f0d621afc35b85a90d5231bc3bd851b239a31a42e585ef0cde4e8a3bdc181022a056c0a7837518be28645838c188b3b2e342d485ab08964fbc637845318d222e422244f997fe08d45c6815b156a014401e86b10d7e1adc2d486a90ef613e4048818102fa31b45e580ef0ec611449dc859c8ef703943b193ef0206043450e44f9846a2e340e78ae686fb0994171838d25420fcc8ff9484846b1dec0b9823518be0df45848c1909f22b145958adf16920b8c06d802d02a12b163bd837d16123064587844b04ca05cc1c68bff00a21e9401e85a70b5a4a9c5f181f3048e08c463785cb18d211942318c6d18d6059c562876295bf1dec1be8b0918322c3c225817317fe014401e80e702aa152c636816715bd2c3e27c82652c4113e62d485ab011a04040878107169231ac59592db091e124c27c4b0982e62ffc028803d0c1e18642d485ab05fa092458782f516122ce404680d701fe040c2228bcb18d631a40b193c6967305cc5848bff0492014401e8b391796058c4698762967305cc0f84b0f961e039407880eb16564aac5a44b0f97fe08d462f8173007a183c637813f13fa059c636870702aa44cc1fd437d82e62ffc028803d05820df460c824905922d240a8802d01b6039407f81031796058c9f7876286fb0b0411a8c5f06fa09945ff803d0d62183c3a18fe111a61c1c1918c6f18da03940b389fc86fb0b041fd423582e62ffc1ed823505820df41638b491832040458780c504ca0b041ed94c1071a489cae04b0f84ca3e941914ae38ce631ba11acc7117fe08d460c824902e6014401e8c6f027e2b8c3b18b0981ca2c1e07a8ae783e22f2a571c1670e0e31b211ac3db0d62183c11a874b018908d611a8c7095bf2ad43b1423584ca0f6c0b98bff00a21e9401e85a911a631bc1c68707049a31b40b3876301ca2b1463586852c6a2b7c9138c690b9608d41f08a2e95bf118ca118150958b1afc2d385ad0d5203dc0798bcb16564a9c8684ab5849a31ba50ecb4903962f2a50cca191692040417191ff175a070c8668bca9433072c4ffd2cd179527f6028824d0ec5258e0bf916c924745b41bd86b10d5206be0bf870e800b31c4002815902d245b45e5400598de06bc2d385a9141a283c2ee80050d0a284233bc05117c64fc40f991f0835f19dc1b8930317190016635837b0d7e169c2d686a9035e0cf400280f701e62f2c59592a703660d8a45cc49f03ca2d2233bc37b0d3219dc1b88b8d11a622e45e5837b0d3219dc1b68c5f16d62f8c1a186bf0d520d9c0b293e3049601444cb82e3169203a488848d398de04fe225813f08a62316b018c6891730dec34c867706e22e34426c10b107705c40f846998d7e1aa4af4836525a519de5b5816504962f8c0f98343045e1e8c3e18380835f092c9698be303e608bc3d187c30cee2f2c0d7869916d605941c04699a5a619dc0d88bca8cef31ac07b816917c607cc9f8824b00a208bc3d193ef0eb518b608a91d2835f0cf49698be3068606ba002c24b00a20e0c3e187c90f4608bc00285f3a7de456a0d7c33f16d606bc62145e18366310a2efc1b5165516e60b181328b3b4734634437f84960dc4117437d8b5216b416082cf04862ffa149c9810bba177c185426781d203d45a141b98d32070c0e28b38818b03141ed81b9135a099c50a86190d7e24841ef96011469099e307861900aa016417d41b9942a0fa4062ca1512c626b42f0883b06fa17cc45c89210b522a9c37585a715462ab4362862d0e2e248c49288872bd20bf41db80c50d621afc2ce86a91f46219c43288230f561ffc0dc8aab0d0a0c4418983150e1e467c4c486770bbe099c1b389dd109a1eec1948ba317ba16e45f38b5d0526213c1bf811709ee03cc3b4426782f6099c981942717b24e941b889ee8cef031435f85a70d5230e45f58c09109a0dc41b39303172906e62d48aa7037223122f9c5a9154e1bac2d38aa310762ab4362862d0e2e178417e837d076e167451a832d1f46219c432885f0ffe213c26a85f3072609b44c48311155606e433b48b9818a1ac4354870a910f16a42d6825d047d17864438c650bc20fda443c8870bc317841be83c913b9221e06285e1110e0df44b186b10b4e1aa44ee88d313fa2a8c50c870f117227fa50cc0c50d62169c3548aa32c0a099c38749ff84ce06bc9e049fd818a1afc35488d306cd24a609d805308a648e245cc0f504ae031435886bf0b4e16a435489dd154e2a8c48f89230372))))) (q (q (q (ReplayFast.packedGroup 6 0x1da227cc28b255111fe64695ed190d0d965638ae885971b1495f423580ae04943c7411f88ca580a002c00516d64c0c5c6800516d606c408f8bca827f015492e41318d0a4c3a08fc00516d6070c0e58bad1692015408f40cf8b5216ac9424005800a033c617813104aa094460c869917c5001600280cf185e059409f8b8d022a0b2c5958365026613e411a4365819e30bc2d385ad067a0d0c1a08be318860abc11242cb827e2e3408a804f000a31ac0678c2f02ca04c401e8b110c1e169c30385ad01e608d4099833d06860d045f186992216089460c8bff18de4fbc345828702860dc4339885d14364c4c50f847f05960b0c8554235809e033c6178165007a17cc3c3413f800a31ac0678c2f02ca00f402b813f046a1e1c2f78775169201343b190cf06ca2f8c1a192a502662eb4089801704121e3c59582910bc11e3e2d685ab008651e21b2c00518d617bc09f80cf185e05943ba8b49046a1e1c09886bf0d521e3c19e83650266045c0d58bac8f1f033c0988699183201346178165007a169c2d6910b044a2ffc637828727551dd60028c6b0bde08d43c3813f00ae033c6178165007a169c2d6877518321e3c5f18047078a2eb408b8133067a0d04885822518862ffc6378287055e27f4595883d06111e3e11a87870eea30640028c6b0bde04fc02b80cf185e059401e8343254a04cc5d6800b002e0f143b18043219e2cac14682088eeb015c0678c2f02ca04c434c8be306864a940998bad02261e941e245ef819e30bc07c80f71832248c5e54235800a13e411a459d84ba0a4e1708836846b00f40028c6b027e033c617816522b601445ff80cf185e169c11a910b17c60d0c44e423582621afc2d486a921960d9a09fc44b08b6113c4628c6c800b00145d68117019e30bc09f833d05260594a30413f800a2eb408b80cf185e059409f81330f121f2c14980cf046a30ba184c09b01e202ea09fc005175a033c617829302ca04c401e86b10d7a1afc35b85a70b5216b42d586a906860d045f18c43008e1a6411187dd044a442c1578c19012631bc1438bff165603c402894010ee21d9c983813f18d24f0c8e54005800a067c5e54005800a03bc0748b2b1692010c02a83c50b3900160678c2f0526169c2d68005067a0d0c1a08be31886011c3ee8225055e0a1c59583090176025c89881250b3b073c5c643098ee21dd43dc8308852709646374005819e30bc0ea8c5f0b5216b414987710f6a16742f7884917fe0014160944503a62d222f7c0cf02621afc354836717c630bc0b28c190bde1e3c0d48b2a8f1f00f414680bb25da21ec00992ef0ec517be30c86070572069c15b459d819e04c42d385ad0d3230642ce822522160a1c42c8bff060a0b0416491ff1691167606781310d3230bc0b2803d0d7e1aa41b2859d07024ca43e4800b022a456c4698b8c8b3b0e84023860f0c3216a48658bff06e22e3402b83c505ea0fca149c0cf052630ba184c0cf185e04c434c8c1904aa059401e85a70b5216b42d582252216088c637828717fe024c983830518d20b24222849f16910a4e3e3823582ca0e1a067c0cf046a2f2c0b18309007a31bc60c825701ea167430c85a70c0e16a40d481ab16560aec2f78293130517860d58c428bbf026405d4235833e0c22067c309019e1e0c2d385ad046a2cac02180a5254e069c5f18c43068e066c5e581630266044c08a913100ae2e3211ac235019e20f43c785e1169202642ef80ba8bc3178418480cf0f06015405592cd1796058c0998113022a44c45c687a5810605423c7c0ef13fd1dee17191fe8bc30cf49e28be3068e310c0d583088bbf0a1c2ef43098bc22f2c067883d175a0c24595877b259a30623bdc0f10bde50022f0cbad06122cac11a80cf107a500c14385ef1832177e132810f064a1a146384309975a177c184459d80a216722efc5df18321dec2f08117019e1e0c099833d068e4f145f1477b82fa08d40848043019e433c0b3815b18da2e3423590e920322ffc1318be30366310c14594128bbf08d40218117019e1e0c13285df0266059c0ad8c6d171a11ac80c45df8b5a169c9538be3068e17822cec72d17fd0c265e581c9175908d601e872d17fe014427c859d1832092411a8bcb02c60c2416082c91692502c2ef82350e5a2ffc2ce8c19049201449f7803d165617bcabe45df8b3a30643968bff007a014427c8249046a2f2c0b18c6b06120b245a482c115c647ac24787fb18da1c1c638430998d62b8c9f78308846b167460c80cf09f220f42ef85ef280208d22f7c5a70b5a0a1c14692cf17c5167606790cf0e5a2ffc27c883d0b3a2d243bd8b2b01321e3c5e580bb050e579c2f78be28f1f16745a481d118be28640e28b8d23f62eb23bdc59d16921dec0d38bad036607145e5477b8b5a169c9538be3019e1e0c6218347035206d45d68bcb0b73045c2dc459d819e13e43c180550f1e2f8c3bd8bcb02c6167402180a32262044c0df8c430cef0d1c099459d807a1cb45ff80cf219e13e43c78be3048e4fbc028877b1796058c595859d188619dc14381ab2af919de5f182470202099418d92a1064a0b0462f86771f4a0fb4062478f80aa0994067883d0b4e16b402393c504424a9c19e828716564bb4a00815b175a0f145c6477b819e433c3968bff17c606d459585ef836e310c2cec291282513e663580f301ee) (ReplayFast.packedGroup 6 0x21763d388590c1e185c2584859829203a43d3846327461a145a942f9893e0be23d3c1a9014605243d3915c85f316a42d582f88f4f1e9c0e48bb48f4f16b40a485a7254e028c247849f01ca07242ce80030d62183c30c86bf0b522e7c5ce8baf27ae07cc31885cb0fde1d2c1da8ba9145e1e9c06283e5264518c617180da84cf0ffc2164235802a10520a4c0f50d7a1afc133863100aa028c0219131046a05240d481bb025d08d65c1823503922e82002c0f503dd000e00293af0005214607793f70faf4a4ca1e478f889e456a374c45322b5145e09d80198f0650a2001cae100060064645824d0e5a301a00cc00315c21ba400c41378b4e16b45f892a7233d00660018137049a145c5708005137600643eb8c050b361e3a3ebc72d15c11e9630c85a70c0e16b45ed8b7b27891e3e037806b048a169c2d6872d16be2c7c8cf93c504420cf4143945a826f145c001806f00d609145708005137600642d385ad27762dcc09b93c504420cf4143878f28b62cca3bdc1010ef51e3e57080030dd304dc2d385ad254e1cb45f8451780062b849ec81378e5a467a001c0050b4e16ac9f280030dd231dc09b8019000a26ec64080f719161f5c5b8803d260e214209bc00513764f4400c400395c200144dd80190d7e169c2d685ab0d52000c2cd813701ea4fac60e93e5254e06fc2118369068904de00c80030b362b8400289bb11121ba441b816b0b4e16ac09b803d00ea203c21384f30f1e150209bc019000600144dd85a70b564f949e7400395c200144dd88890dd200642d385ab084e2164001883702d613cc1bd87a522f1000e00289bb11121ba442c85a70b56108c03f84270a2e13cc570801902d601242d481bf0ace57f49ee8b6710ba000c4a688cf12920eec396813690bb20dcafd4859800a26ec00c85a901ee03d40668c1d0b3a256454a48518f2a07bc00c47a5807a00fc01d87a5162920de396842e8f1f146c00c816b000a26ec63a80530a422e440b9928b17621fec3c78b6e8dd31ba400248318226054a3fdc1170ed11ee612b824f04aa2fac9ec8c388f4b2c749ec8b228f1f146c2909383172119de22d84c512b614fa318c0f501de2c822f9c16b02ba2e4a255c521128910be029805118010a4e8c48a988413091441b919e819b03dc5d94019895600140668019167a26ec149820885531d441fb42938b4e16ac9f2420997a62f3c22e8b5904122c6c07982a9052605940b38bc12b0e2f42149c293177616745de81f300a22f4c129803f0092169c2d587630f0610bc5cc85f325c910be2ce8bbd0202015405583c516fa4cc41ba877b178d0aa65e78209163603cc5ac8bd308ba0a4c5dd8253007e0154024860f0c32181c1e1868b2a0e0ae444282a9078a2df42d385ab0be6046a154c88516362d645cc94010ee20aa43b3420996b20824154c167275e2f42104c0550b5616b402480a30072044c5ac8bcf17a60a4c5dd82530d7e10bc07c8bbf0b3a2ef40f9940b05c618c41e28851055204cc3c3879f04120a1c96442a996b22eec19e8347272e2f1441882a90ea60f62318cbc7177616745de81f30226028c07e8b590d7a1afc5be812f06ea069c98f8bc50f0219da217c42f00aa16ac2d68049014600e40898b5917a62f3c22e82931776094c2d3842709e61da2217c5a70b56014c49a8bcc852710bc5e989bb179e11742d385ad0b56098c9e293d904420cf41ab8b59007a4ebc5e8816705264a9c2138423177e13cc230941d01f2095c5e6805329450a4e01e828708ba18643038b1b057603cc97689fd05262ef2066c019019a2f522f7c773101503360028b5301fe56d487b4019800a006406684ab800a169c2d595b708450bde124828f05924d7a08cc631077a3f22066c5a9091e44345e68493023100660028019019a1ba45e640cd800a26ec00281b1036a03343748b6d0c2e183c25582f701da013402485a70b562cb404c842300fe024c2348c7702ce067c0db91c3175e57f4089842709e6159c97285ef0f0e0a1c3bac77301751ba62d385ab12690bde2d385ab126a31d200cc005003204640d889bb1906114c30b842b0c1e033425586190b521ba463082f7110e256460282fb059e26da17bcc611906033430786190b4e181c2d4868b183a0bdc16689b5136e17744dc46e996de185c30780cd09561afc2d485ad0d521ba44248959259a30d434c8be706ce0d0c4f346e9990601340668c1d27fe095c21793af1902059c374811b0ed22e4408991f88dd3169c2d585f389e6109a217d3af15c1046e0ad9580823326ec5e74019800a00642d385ab084d00662f980050966185c215860f019a12ac2d385a90b5a16ac21180930032046456b40198b4e16ac00284b30c2e10ac30780cd095617cc21180930a2e2d642b384f3275e2f4c5e88b0b01da01342d485ad00322b6c08cc23f12a100660b3803d089e1b14915832f10ca094c9ed80750032046c08c87f1085e1ba4a1745f38be6001227fc4db09fd17ce30b842b0c1e033425984ab01da013402486190d7e169c30385ad0b5606d49d7819f036e06c405a83b3084e108c2b3807f0122024c01c81130bde45b415d45ef89e61afc2d385a90b5a088496885ef0be62fa49ed823f233d17ce2f98c5118aa094c9ed45ef962a2d9c5ae82910bde263c1dd89728be70d1c2f7c9c713d60ef44b645e184a6)) (q (ReplayFast.packedGroup 6 0x4fe010813f12350a56010891a827f0f5c43e41198c761b5c03bc7530e71009619f813e80431944414802501060204042808711ce008432586c7245a22fa012c8ff0aea01140248b8b11dd008601084f7125e01140248b8b127616042b18940804301248ef86510e4e21f401084f7004a171c856885f213a45144614025804a0efc44d402584d6195c46b84f70e323e8c855886708e2208c0128481214e22a445140259f46219c3d588d704d618cc14a8207113500861a6888d0e4e235c01091bd0c66195c012888311a209ac1de8692804b13dc39388d7004246f4012887d0d8a167c3198fbb117a158c37383eb10722332012c34d1122220449581191195008603b8021003e009436f4727808a011c3e786d70e4e0f1c85a47278f9e18f427b8727118e012491b88d70c660d344838fc911191c9e36b87270106020402280470092021404383b726ba0d8436087310e0e146447347cf91ae18cc44286510f9e4a0444d47cf8f9e231a442c34d110a0f9444648858c7a0d344149193111520a61f588be9043196ca77469387ca1a4a409c3bd0d25171e45185c7115d13de27b88be8f9f18f48c9465587c221f227bc34d09ee2232328c34d111913de27b91448bff192c1f6922c87c3104c410434d8bfe0d341f088cf234e1f3c4a488bf122a231c48d95cf09ef20a427b45ff910a0f8227bd20311ad0f861a687cf129221f445f895d07c2246c4f386e710250f8643e87cf0102010c02480850db2241c1f088d709ee104c148828b1a3233ec3a9832487c30d3445f8935118e0cb44a483e10f9e257443e95470bfe192c32a88ef0ca224548cb88de92bb1b2c36389070db2246a328c9490ca2192c1a6895d12731d4ca6c434d808e012444d89eb069a241c3b6c6d30b890d3643e8207069a246c27bc7cf0102011c024808711ae104c7e6875311fe136449c8914869b21f4103859f0f9e25241df8fa310ce219442f88230f7a429c45f86cf0e321b9c194876d09ee0d324f5c89b13fe241c4f588d693ff011c02485c293d7469c48a89eb110a246a4f5c59f0f9e1b3c4a48719225e480cae188df10ca1774487873d117e23bc3739282904342b441090a693cf46f4463411b809e046a4e3c6f10e11234e362918c8f9f234c024804517161f3c4a448a98ac622a24a6c4bd26d11b7625e90968b8f011c02486dd0c72171a4a4c94d12912706313872e929b158c4a649b987e249bc35a9276936b076c6a34991890651424c7cf41068e3da24b9cefd25363a324b6c25312b7116498d49499242252446949519e8e3e642d88f8a929325344a888ff010602040f88949010600840a887510102011c02489230e024e842e28049122a235c48384bd08263e2c0e78ee092ab06ac85749518cd644cc4a4494d91fe15c447b494991de15dc47f4939897a3f2a49ac3cb237124ce0b48e4892471bdc96348d3810e020c042808111cd233e1e391b88f9b18d43e648c586561b3c319920e9173104c853489d8c4e44fa36cc6d92a1522161eb82730c86502242ec4612ab921660818463093e134a3d3c03b009a4f2a3bfd33d095f4b8495242f985920c12119c9ad02ef0f9c4cd414981da33da09fc3431ca904be375877e8173033405c812f036a2df2097c0b9037602e40d480b9019a01a4001840f0d7a1afc2d385ad025e04fc0a48b59167a04540758bbf254e221c5dd962d177a06fc5e2834702664b846164149836a02e209fc0430b5a16ac09f40b9819a01a4001840f0d7a186430386a9029203c417c81772772033c1198c1b177e2e0c61085212b3206c40db8b612bf20aec08a930b01722642119c17705f24ee4067814901ce03340728003081e169c2d487a70466221c8668b7d167a2f445e98bbd12a22f341ba8521178e2bd417193c123fe57a49ec81c084671e9c0a480e7019a0394119859d219a2cf2119c7a702ee0be49dc80cf019a01a4036806b01ca000c42c90cd17a22ef44a88bcd07fe148421884af0fde005c11948598f4e033407290cd16f91e9e17c8ae082ef0be40a480f101ce03cc06680e50006103c35e86bf0d522f3c5c88b4f183a32042ce8c05219a30d41b881f102ee14645b7869906ce13ec5f3834313810be617c814901e603343c88bce85f30394a8782f88f2305fc3d346b78006103c2d88bd9274a0dc45bf42f9829203c407380cd167a2efc17c80cd0b3a25445e98bcd00aa2df423580e50006103c35886bd0b4e16a429b852315ea24e49e0917b04c21a640bd917e8293033458d81b102922cb458b80cd163601b407286b10d7a1adca8785328d6f2c5408a8003081e1ac435f86b70b521aa48e6846512662cc428f932e82932c5c0a48b15022a21643c881e516251e46291800307fe033458d806900da03949bb91e1091e10b40f387f116521e44176814f163e0dc48668b2290b3076c58c47a781ca07c20a4c0cd03622c6a066c0ef019a05240e78b16829303bc066814927d62ccc0748b130b3a2c7c17c8b2d0b96216402a83c50f4d216600185a70b52011c4aa85b116391e9e07780cd03922c62066c14901ee03943d380cd014606a45d88631038e31823d3c149110e03a43d3885d10b22d2c001814916a216b42d392a7167e16c4036806b0d621aa45a085cb15c217b4384882f0d0a433cb1a828704152176235885d273d21ee036806b29e5) (q (ReplayFast.packedGroup 6 0x2b143f987bd0692239436d88010d9e22621a4c3b70de60104001803f007a137c89d86c306f60d3c1938349113116de46e90bf120a16dc46a48dd8e9a247a245c32f0aca2462197c4ff11da23f456f8ae3122623541978633120a18e424587f510ce2b9a245c7230082000c01d8487147a122c25988dd08da197c857868b095a0b74a224ae78c66158c9a188e495c7235456287f510ce158cad188e495bf23f42b888f4923f15bc48f45b78b6e4d5c56244ff91fa13fc48c8575123e1bbc3a6857321522372562c03b00822b1227fcadf11ea235427f856311c92b7e2b588fc956b098c1c6480180760104238862910022ad256dc03b007e01047e694751a3116de31285b695af048ca4e4ac7837a32e227fc6c709fe1f9cae3432f807e010419744ff808200f427f481f8d96207a2dbc03f008217742db4ac5897a121a55ac4dd29bd28f601d8041298d287e51083bb13912876131834c9437504c1a3879f0f0e008a1e2c24906e20d04994401f803e0f123ddc01f0f75286600f95fc8dcb007c37249ff803e44da4f5c01f284d279e00f92dc92bb007c935494b803e42ea4a4c01f26e9250600f95009277007ca7c443f803e10fa49ac01f2269065600f8194925f007c80c492b803e3052490c01f2041246e00f9256922b007c912490f803e488a430c01f10c1241e00f929c91ff007c93248f7803e471a477c01f2391239e00f91ca91bf007c8e14715803e1c52353c01f0d4d235e00f91408643007c19048d1803e44c242bc01f10ad233e00f90e88073007c01c4095803e0252255c16109552336147828b19d911f6688828d1f8d02ce059847c91971c84a9348c78d7a1acc35c86ab2711230e3358663047922fe00f846b22d1007601e801c917b139cadc478f80a61e3a457c3e924d90be607582f891530cc4939437d82020df2451c3bb23490b561f182d491371b04a4848918c5e53c23e8c6c70fa11a4e0298692902b1c9491a4149809a05220bbc3ef02ed1d3e31788148047056c0114477822e506a133c44d04cd036623b80d88c63040431841198e9e0462274c4e92a91223636b923c91171b5c60b48858dae4d221b1c6d706c5220e229947291031c5ca75484b8d92212a43ec60b2a5521d630b9480908318a4a6e4023822a04ca00ac483288e1dc405e8009002a008a3c7c0f70f1d134e24184d2907320e47c381e91b0d20e60ea81d31b9120a600f9485078e1b5c0a2818d216a085419047f98de61a423e9c01f032252323e7c1d103c63a4a3d5c24923da0be23bfc05b00ae139c8c5473180f601e40f84729824a4d9c8ff472783e61dfa1b3c6d706cd1c6638186fd266d1b8e07f90cc8dbf1b7c68f84511a351b7e227845b1a391b6614783088d27114c162467987fe113420c4659807603cc3b2465588aa010407b81690ec5194601d80e70eb5171e07780f71a4513de26f86f3232104c6235813089a703bca1e449988aa117483f4415807a00ec65543e58de61b54aeb43dd82ba05a46a6436988ae10521a6c17305a72104167c6d72b110b1601f929485871b5c19a836881b309fc06c80b4827f12f425b8a3c8093007c0244085803e45aa024d17b0e15011e33394a5270244e2022c63928a5010e363911d292d008e020848308aa4802010c6050c2a0af200fc04900420d34011808504760b0c09f8921111a22fc19683dd003e0dec8b28817121d007e161834d111a007c45f8043009201140238361076e45848d7413f827e00841a68921122a0fcc7d242c3827e231a024c01f0dae011c02485c5120d04fe8de801e810f35dc1678f4c803f235c1f2801f11bd020e1a38e5c803f007c3284081892e40ba00fc2d3027e007c25a894a803f0b4c44d8081010e0f94269801f069a037c0418045010a0b0c0688d3d06860e346db42c385a6020404383e509a6007c1a680df008e03446c7413f808618a444d87170d921ca425b86290cb211bc040808705a60f94269813f003e0d3406f8023010a219c42f87f90ffe19e41628499169a10aca9e9477058608f46ce42c5896e18a41a68023010a0b14164953d0476300a1f2c02107ca2482240c62713c90f9633482d3069a020400f808711fe036c2b888f709b24e321e7c6ef09490d2e0e881e31d0d0c7e1a18f3e85a70b4c44d40438086246a169c0431236008416989210092477c48388d700861d44398863d0106020404280870caa239a169c6d50042248404287510dde430214ad353040e13541a5404385a60a541a68081010a1b4403b87390c860c7c446887d122a0bfc16982950086011c1e5d0231a0a0a447dc42d38e9a04fa14ac3d5027e1bbc3a686d1010a4302012c025207e0d1c725413f8042248208cc63b0cba1a22010c651105219440108295122a0d3404080850646195c39d8043008e046443e82ff027e24d446388bf07ea551c67c8fb0827f23fc36c8907122a0d3404080850646011c043889b040e235c26c84bd1f6904663288021052a0d3404080850646195c02180470c86532c1e782b9076e231c1348875117d0086010891b02320edc03b41198ea604fc328865705a6226c08c83cb118e551c45f42d38db2241c09f8047040e3f1c16983d1118d0b4e31d8651027e09ac32b83e526a612043e986e30f620b4c487448186564b521f5c3d100ed04fe09f8021123601de31d86d100ed) (ReplayFast.packedGroup 6 0xbbe0d481af838638220cdc2c107020bb40e68e58829f49040a2836104aa221419e84f31892407c16091150d6a432c2ea80590d821afc35d81451bf64bac928840110ba24842dd82ef014e0e02009c013029e06dc0a28e4b00b213cc9208361207e1ad488a90cb035e06d42ea8ecd1a120a3c0788ba9012e026404d89211b723c7421e8228829f06dc1788013028a0d840cd84f3028a407c16081b505da0e040fa87890f96057c12a814e8703095472a8cb71a820a3c45d419b82be09540a2833d09e6067c0cd82bf857e07d20cdc19b1cb10bc600982f1036e0e02184cccd06123a021c0c4f30dae0514370838102ca0cf409d87870f6e00f412a8361035e407c76b82c105da356c02680eb22b64b640da8ccc87032dcc5ba8c3f1bf50bc612a8c5f028a37ec72c8c651a8206bc0ce81dd1c1106be0b88017910a0542009c2f1002e3fc427981451c960bf46018013208a06bc829422f821a2b7c0f841af8dc20fcc16083f709e6051472581f50f0e1edc39f81b70dae40fc11781af03e108be0728105060a0a3c6844013802640fc0ec819d1e39005e27982f1002e07d43c487cb02be0bf4601814f867a0e1a00bc1451c620bc417e8c03067a30bc72c837102be0cf41c087c30f461e34370814f002e08bc61dc2c107e5053e0af814f0aee282a617cc2f1caa06740cdc1d91c11004e0fa87810f460dd4163822f03b2004c78e819b1a120a3c0788ba8985f057c1b890e50f861e8c163837f00260764704819b2aae32da178c6e1028a30bc7258dfb02e205147188b7516e60bf46328d4105920bc472c815502a2310c1fb42f187b60db41788998985f30bc37082fd18c23b347f88c3b058e0f6c63282f107be266a632c171286d318617e8c0318bf0cf42798c4982ca311e15f813a98871bdc19a869098771b5c61c8c3b208a3b3461fc17107ee05540a886f7266d30be17e8c03067a13cc60c8ecd02e230ec61c82ce98431dc43c2813898330594993813a982f387408d8e96982b19048ca4c0b8cde1d5238fc7210c22182438f868b0ea9301e279944295a315c4568489988aa51aa2dec3ff113114562de851508513016028804d1ae9300e6018c0504ae09247f84c0598063f7c12690129807092c12c82551fd1300612682591e9d2ffe7aa824b1ee52ff612c943497f705d44f54bf795be05421c8d4e107221e243ec83c097d70ce444d4be59cf63bf40e58d6497c70fa44cd4bdd97ba07740e381d91a8d2f764b981c5038635425ecc1c913692f3665d81e5192926d65e681df13692f366af81e51cdd2f2e66c8cab197a337466b815b06e2092c1a195ae977b026c04c8d5e97670a446c54bad897a25d25d4d59501752e8e0b287689743391c7298e25051638f25cecd8f143636fa5cccf2d03ae372a5c9c74d0dde1b440db87390c0a1d0a5c8c4950922376223ec6ef0e150f2e1e591dd08f92e3e33495bc971b119c26c4b838c521fd4ab4848496ff09cc5bdc5a70c821882409c26d10252dc636b95208a8f137c2a3851896db119c9874b6b82ce05ac0b68e1296bf117c0b5859712892d7601e93e896a7110c90684e30a3114862908115265d2d460bf8552969f358c77b81cb1ce92aee0178aba969b07fc11f4b19a39a2c642234b499b023d4c1648f60968f05940b48de8931b12f44c64b4188b6151259fc10101292bb65768cb501e238f2576c0f301f232ba48fcaed123e2bcc2c18afa967b2cf465a80f719552cf607980ef1c312aee016833a8653177455d412f865204ba598c1fb04490a5619583b9052926f64668b30936726f425b89b2931b12dc4c64a43852216c44c04a3b8de60b6251bc13f1476290a09fc13f147212e451b4b399e323cd43398f3a96633f0c1468d0e95db15f42bb857115d92cb60f38e8296571bcc3844b298b32165c84a4b23808200fc01d8cea86ef1b9c1bb4acb8af615dc5654ac98afa2b221b2cc4906c92c6601a803706752c5e049808f0aa50d961b28bfd15f52c562d8845925592c4e17591bf0c412c461998220961f139c4654b0b8582172411683a91b3e47ac07180e11e1600b404480ff02a23d5c0e18eb29613095463949ff88f227fa583c40f00052bd6044838c8ca7330c0e58c988b9f194c2e7441d883a153c28c4ae789ba11c4209927515ce20942ca8ae98fee1212573c413233649d2571c6f32b1215343874adf812248fa56bceef0906333a562c1bf036e33a47c784831f3528f631484bd2add246651e8ac51232158c2b58a90958f477c5514ac589be24645424a3d92322a6a48fca3d14fd246648f89190ac628f62c08a86923f246426f8a7e9233137c2b1856f0aea29f2489c3c9121d0a2e145833f12d1241614694028873099413182b4803b0974b1090c308725192006c00f001a002c004801d25d123d608a941a91db039ca0048e5807603c48ad48dd81e650f246ac74d22ed006e006801b00ea1f6c20c4899a87e120c988480194aa0bfc4ce47f38b4e1b4c36147bd8c82514a39bc03d02c603d43ad46a182f61444a2045b78de21b4c38544ff88c6127c80d408588d60212245c6a107290f1e1e8856886f7029c065421d878e521413b8331245e190410e94c486931bec56b432f921a0cbc48c834912261d4c03b803b007a06fc5634349891623d419789190da21c7c27f88ed11fa16dc39b873511aa)))) (q (q (ReplayFast.packedGroup 6 0x4a02ec66f0026051419e84f3186e070402e846b0a12136407281030e0e47ec5af806d1b073a640f28d8680db00f40b1806d0276095c3c385d122b611648318d191dca367c6e84b5f9c3e073c6fe405d986e19bc2678145067a13cc02e8b5f1bb249445c680e5020636ec20a8e1f1b06533a6ecc6b3215224626ddc0f51b7600f40b1813b0f0e376412b85d122b6117c69390711de6367c6f14dd999f231aa6ddc1d31a852d7e0a28c37038223968fd8012879f3a5c7be8d8519ce03ac6cf406d9dea072c6f2405d828a30dc0e0866f0ac6159c009833d09e61d548fd83cf0e7e31bc5af84152962533c12b8d8300da01744724d8384ae36ec6c18d471b83117c08d4dbb84ae0134472845f19ca3dec74a8d9f851e34de04c8ba898df040c05591ff171a0fc40a0819696bf03d416c8721067a13cc5af803d02c631ac09d878719f2095c37481d31a6e033c6cf8597194637046378d589b3f1b5c09680970012065c8ad833108be11647fd8dcc9a6f165c6ea4cf983a6165c6f04b5f81ea33e412b81d31a56324469f804f00762d7a68dc921007207dc86a4d09a8ee0cbc0e98d2b1a7e013c5afc51f16bd33e66fd8e690a3e165c53f43cf8cde133c2b383cf0ea92396675813b0f0e456c47280eb192d33ae0b3815b1d2906be67581af1a5533ce0ae816b1bf133ae0e581d11be5333e22f84531cc131b66fd81cb1a81311e6fe81cb1a8530de33784cf0dae05145ba89190cd24e8c23194770d82435403f90cb03364b249cc84b08337521c06383208027051436b833d09e619bc0098673033630dc0cf81b5036e490436088bb1c8e3c6c683903d022e308436c4c378ace066c0098673028a1b5c19e84f30cde311c8278c35186e391c7b7816302761e1c3b98c6d035606fc3aa8f1b1a0e1bbc38789050a022dc47de4c6d89e60514723833d1ede058c09d87870ee6476c2b186e1110a40f463681a9032e341c04b8c1898db3dbc78d814f18c3070c7654c478ace066c0098257028a0cf43378c47099e31842478c6d07a606ac6678f751c9a342c78f8163007a16e43c087870ef21dcc374940320960bfc27f92db1b75333e3378adf0dae1d54377870f0a9214249d0808b0206325464594b4992b16b430386bf24c60d9a645c721057d32062d88c7b851a2602636d2410d6a19bc6238145038222140cd85630dc21b5c3c68c6c98eb1b5c38746e980a61ba2638c97f05fe269a637c28f175131b60cb80ab296931ae0b1813b18d3441c002451782c6145a3bac16708be04ec5ae878700121dd2630c0f501e23372617c67305fa348c83686d91671066e279819b02ca0cf409d87890f9630bc0094c5f8e1e13cc58d8c43250e1e32623c1450dae06fc5ba86c12481310e65e8ce1187f116408d4c2f84ae0e1a3e3c1031719066e0cd801304ae19cc0a286d7067a19bc2b38c2f033e06d40db9241110a1ad436088bb1ca632d470386d90ee21e343e38df702be0e1a45dc10d117530be12b86730dae0cf43378e191c3e2d6c5ac87550dde1c3c2a785090a024e849d18e170d86040c6558459066a34bc3c68de902be1e9ca024c19851e02ea5abc2ed203d22ee26c8b8d117507ae22f91108337004c12b833d09e605a462381eb0026066c1ea8673028a1b5c3378b570eaa2b8c377870f0386072c70395431a592d5e0e48e0a95c71b5c3aa86ef0e1e15442a4872115c60afc0e48de695c707245ab42bfa50e054a0f5c1ab0337073c0cd41af839a34da0cdd2410d8205a40f5801304ae19cc0a286d7067a13cc337819b03822dd40a78c471bed066e0b4801304ae0cf42798c47002622140b480f504ae1b840a2833d029e37c42b181a919520a3c1c381970f8a025c9d4414fa4821afc35d88850dae2b8c0ab40138026053c0cd8f730356072478e419b8336057c12a814f00261b840a2833d09e606bc15f8e1c835f09540d581af18320dbc1b881c303963c247948d6f11fb0bb41f942f985da075c6c2419b84aa0cf42798c490026053c12a86e1028a37ec70e816905f206ac70481c71cb2051407a8b730dae0fdc0cd85971cd21404465915e85f3051470e816904aa0cf41aa8e27035638240df8cb7120a499c3b8419b8cde240447e8a4f038a31cc25d8d410896487c732414f8026051419e84f30cde22140a78f731c9603d40b1813b0f061e4c0f7819b039e3b320cdcbf902a2414456f859b2099053e44280130dc2051419e84f304aa053c0cd82f9185e30641b88f5503863c22617c1af1c390be612a8145067a13cc2b181a905f230640fa83710f0e3d547fb8cf30ee603d414780bb012e065a17cc15f009e09543378e311c3a39546178cb706e203d4147803b21ca49343e4844b09821edc73282f909b2040c6a04c2f84aa38c470e837122b1066e0a7801304aa490436086b5110a051436b833d09e619bc0cd81c116ea1c3c2a885090a92054c7588dfb168e3a5c7718eed00a204ec3c1865496eb4e8c57288bb88d614623d5cd5b1d02071474b478d8e1e15442a481528337053c0098255067a13cc3378c49033502c605882f48703440c0ab8e9705e3074c6ad419b910a1b840a28e311bf6387472a805101ea05a40a88bf9012202242b18e69035213640cb8cb71cca02ac01d828f08b61eac6a0414f802609540a28361067a13cc80f814f02be0afc0a28e1d0336) (ReplayFast.packedGroup 6 0x2d3486590d48b731c840a9873f266d0be600c870700250ba677681cd20ed006602e801305fa051419e84f30032239417490df05f20d5c0d58b390b7219cc12b8e671a463bbc84a83cf88be4c6a17cd0df05f219cc12b8e67212a117c5ad42f9a1be34a4736854718d61e1c8e28773051e1b7493d42e991ca159c00c805d0026051419e84f3079e07041ab834f05f243fc3db82e9186e387217cc66f067a13cc07a82f90ce6095c3ce816302761e1c3b989050236117c4448459128a4202482cccb1d46241473f479d84ae03d47038cb51cc637dc712803b08be517c3b8890485f30be42a381630f0e1e2c3b9880f0f3a1f646928f37120a3f623ecc59b16811e767998d21120a3f521e7c66f0026159c3aa88e5003201740a284f303561e7487f83cf0f6f19cc12b8e9319c63864078811a879f1b5c19e84f305d238741e78c171b76015405590ef06a2432c0fb832121b51e7633787550e421b5c19e84f301ea24a433982571646058c3ce813b0f0e1e243db87d916b6117c44484591a3e41a48408eeb21160a3c2838ba900b6100418283c1012e24840e682c1071e1b0c962907496b7058c09d8787007a03d408d915b1da6332c147800c9647073c6fb492981ea24a42a387870ee62c8c5ad84bd0b3641bc6928c21851e030a5adc16318d12c8e849859718d524a607a8e651bf639a465b8cf3009e166c22d803b18e6147c98c48e58ace006402e801305fa051419e866f0d22437c07a88e503822ce41ab85b90ce6095c7338d23212a57640b189288b7334a473685b90f0e1dcc4828fdc9253117c452c00d16b91a460b981450eaa1c848fd81c1069e1bbc2f781530d222c1c5c545ef8dae0504583933685f339947048e69196e389c482816b0b36116c2f785448033017417e81a900322ce40e490de803306a402e8013028a13cc33780190ce60be44528e9321fe38647cb88ed82b607d43c5880f0a3e1502452c33d09e60e4463585971e62070c77543919c0e070c6fb42f98ace1d5439086d702e60be445240198352017400981450dae13cc3378567037e1d54390801902e623b417cc4df0dee49442078003271d0066174833d125200647be90ff1e023a5c6758c17049e43bc1808f490722407c17c8f848033151c174816300322c8c2cd8ef103863cda591cf3303863bb2494ce1d1c12070c6fd48ed8ace22960b98153066a0504207800312891e7601e825701ea058c494471980b2346a174c0f501f23e6202ec05d036e0ba22a3c13b0046059c77843038bce2d72174c547028a19bc009805d05d21c1c1818e1f06ae0bf419e84f32a863e8412b8d871e9633a4aee80eb013202ec3b887850f3a505409c43038cde0ba4235921f09e60c0c19e816302761e1c3b9803d0a8e03d4009805d05d21c1c1ab81ab0a12473c12b85d122b611647978d19120a3f32181c3030cde004c174846b0e0e051490f8c468a8f06fc02e430381ea19bc009805d05d21c1c1ab83d3028a0cf427981bf2a860c0c01e816302761e1c0d58509239e095c2e8915b08b237440e28f2e860747ec2a3850928da397c7148c8119710ba602e830302061c6417481ab13690ba638c944b0606040c0728079011a051402e81bf00260d3c1ab83c907aa0cf427982e9007a058c09d8783035622948e782570ba21d8c22f81cf1de52296279833d02c604ec3c3803d0dae19bc3aa86fd19ca1c8433485191716229412b874b07e6036419094cd239a1ba45ec81d31ad122965ec849b839e3a02174c71928960c0c08180e5011a19bc0a2805d037e004c1a7835707920f4c1ea86d709e631b40d58b230eaa1bf467287210cd21464a368b8b0d7a138c3228d0909364bdc3a5862105d20fca38cc30302060394044866f028a01740df8013069e0d5c1ea833d09e61c6401e8b5b0356229447682570ba23c0c7cf845f294523b67808f4919ce361408b828d184223b25adc719007a0c0c08180e5011219bc0a2805d037e004c1a7835707aa0cf4279816302761e1c3b981ab114a473c12b85d122b6117c6938fdb120a3ce238cc3030112004c02e834f028a33e470f8b5b16b21fe438c815299f30c0c08180e5011219bc0a2805d037e004c1a7835707aa06ac2a38b23114b2294672c9bb12892c8e12b8e0b197239ac71485d1007624140b5845f18f925163aa86fd0e423fea2a3ce09038a3502181c66f028a01740df801306ae0f4c36b833d09e6367c6e0846308ce151c7188b2319d636ec09d8787128a03c4181897b197a147c6724b239c62512c0a28dc108ce1b5c28c89190cd219bc02e83d307aa004c1ab946d0c8a1af435986b9035606fc5918d9f079213cc6f1833d02c604ec3c380f508c6112c67c82570dd2046c8ad804d1aa933e6225833d19f2058c09d878b101e15145ec81d31ad938c6009805d06ae3704233946d028a06fc1e98e311c1a32ac70e8c811c2d38c66e08463028a119c36b85191232512c334866f00ba0f4c1ea801306ae51b432286bd0d661ae46cf83c909e634246f1d3b10e960bac1f94d0981ea31b412b8d089b8319bc26c4dbb99ce03c461b4d9f828a1b5c0b984d908ce05042a38152986f3d2474b8ce7049e0a34973811a928b33ac01e82570dd23e4c6e08e908957013c255803b0a3e25125afc1d31a5512ae6568cb3195200fc036c04f0955017602e810d219a)) (q (ReplayFast.packedGroup 6 0x33e268dcd0b1a46346469482590ca933568798fa11eea33a47c78f9b04b22b160b280148b7b13cc2a4878d158a328c64d89b3035e065c16f8031012e4bdc0e98d3b1a721edc2de4c9b9952072c6484ac58f1a0b042798ac5193602f40e98ddd1b6e372c6ab8ca784b230fa05ec16302761e1c3b98197012e02f4652c4bd0a2d326e62f8d071a36348262fc1d3194a324c72e8c9a958b13cc8798ce50f3a26c44c88f991d2639647b749b183ea04ec5a38e8893231e043c387790ee6382496d479d99ce337412c8c5e8eeb19bc057948f2b0a159c0a281ab0eea1c1c0d581451a861c1c0d58509067a13cc3ce811702721e1c3b9899115891e76781879d02c626c21bfc1f306fd26463ce81c51bbe37442698ca68f3b3cd466a8d7113223cba3bac66f064a0394a4795852132142428084f3192a1e743ba8e3f9c3e39347368e5f1cce32e4705c16915c7096422c80148eeb1424279866f0eaa15246458ca30eea070c5714d6d995a094c65b4ca39c3243cc7098de91956387470b8c4782be38fa3cec66f064a0394a479585063a0cf4279879d188e474416f8838988f174401e8c4702c6473c09d824d0f0e456c22e84592109311e8798ce91eea3e3c7cd816504960052562cce9158a23747cd479d992a19bca479099063a0cf427987550a921bec3908c8b0cd62dc43ce82df0e951e763ce8c471e792f965ee8be503a207346a24c4797b252d40e982591add02be337831d0a12159c0a2807d011638ec1308c47035651b435d86bf066a19146518d6d05ba02bc49580dc9a87387c6a181c51c1535b65fc8d9e994719bc2b38145188e0cd435a8e3b03560994122831d067a13cc3aa8d6d0cd61e74171958a993f324c6518521193d39ae6249013202239ac75a4cfd995e3404661852119f93a567828f171cea460c78a4e81a1ce4bc41f9438386e20e0a735c0f31a5939a6734909708a6423a734c45d089e4242731cdab1b5e34b46a54e6181ce03cc6d54e5d88ba396612c811a9c9307d409d81671d8138fe12c80149c77098413283609c6307d409d81651d69382625b94509c0f1b5c1c4870e9bff32bc6f3cc991a0633fc66180ed1a59378e6f180ef01ee33fa6f1ccdb01e63d826e0cdc11bce378a68fcd1f1b01379e07980ed192d378e67180e71b01370607780f701d232826cfcd9f1b76072c0e18d709b773a0c0e28d5c9b3f3c0c6c381d71d31362e5ec87749adb1b5c3c64d69a0661ba48174d559ece36c40e58ec49a833d847b28e871a5b117408d4d2783ca3a4a68fc7cf1f0134262798d0901ca347c74391011eb23d7408a811b06de4cfa68fc4f3069636846d78d1b84b23122684d417032d178608a845d0bc133e66ef81cb1ddd339601e8d791b02351c6c28165009e008c12c845d247132d60b4815d1bdd26de2e589b698fb015407e8094969f2f645a74c6ba57a4aec6d54c699f323a4c8c18f46879f058c1e7834b027601840398daf1b160b143c3406d80da39021e7c34b1b5e36b464c83cf1a95311e130826506cd01b67158e211c7e32bc6f68e111c76333c123803f01de01b2617cd7703ca3a1a1a5c34b03963ae25d4ce431d8a34145d480991b6130867ae81c51b492d6e6d88f67038a3c62576cce91c3e2ea474c49b39c3237dc0e58d3c81af035c08846679c8e341c6db8d371d950c2612a83090cce057c6fb49b1a84a1dc2494c2550612057c5a3466784aa059418445db8cce176a482cf351f36070c77748e5a2a60c82400c16319d51e76a5a89b517b205a41c393250eeb34b46ff81cb1bcd1b6661b8547897a12dc5304309a4d20c12180c66f26f626cc4d842f9842a0c8202ec0eb1b01006600c898d12e9006633782ff100212dc4cf401385fa051419e84f30026017447280191672241417c86731cce348c08b80f102721e1c3b98c2f28020d5caec42f9867a34a473680f1022e04e43c3877328021b641468fdd06ae41ca00cc8e5003201740098145067a13cc33782f90ce624140db8bad0e0e0c0418481f50f0e1dcc2a390691a3e1b64798454784ae117c08d80e521990c26027825705fa2bb47038e53196a398c36c803b08be058463e430184ae37dc665888901e21dd217cc019002623940a2833d09e619bc49480f9120a159c0db8707175a30842a387870f161dcc4078b5b0612013c0ad811502360be4127830116aa30dc25e879d1682500479b4c3794ae52245284b078dae494458386c286130c2476b828f1999308665b8e551c1237ec73486d902c21dc45f7859516812eb62b387550e421bbc383817d0bde05425adc45b0976349446e8f369647016c23080949253239402e8013028a0cf42798f331cca045c09c87870ee6241469080f10db25004835828d06ae3f52482c1b5003123960cf80188eeb3bac3ba8cca9113332c1478ed2860303e43db811b06022eb44bf47b789761304527479d82b62d0469242f981f20c049ed8d25051e41ba00cc05d05f2006486f82fd0607072459c401980ba0be486f80f50032004c17e8145067a13cc0d4879d0ce6095c7338d2302c604ec3c3879f0f6e0d5c7eb95d9041e003418147b7828a399c0b18d2304ae03d419e906d0a120a3c842800d08b22d723cec33d1a5206ac73690df02c604ec3c3877301ea1e7484b84bd184241ca3ced0df0f3a19cc6358e668f3b437c6358e6c8dbb) (q (ReplayFast.packedGroup 6 0x40b47218d051e3211dc07984830fad0186008800d036e490419986b5110a067c0da85090ace004c0a286d7067a13cc2a4878d00c21e440a780bd050e03240a78e312a1e1e1c3b980af2802507c78840af81fe02bc86440bd8f22053c1b082210b5e02f20a7ce3d2066409c8088ca71d7d02f63c880bd019339046578e351c7237b422e8c46817b19bc19e87910eaa0d840bf8e310f0e1f8c38f950f01fe02bc05e901f058226443ba82591b5d02f60b28e310f121f2c6018386815f340c12c8de680c305fca2a401192c600362848013028a0cf4279800d0e0e004457184f3028a004c057800d0e0e0044721833d1ece058c09d8783007a032403080bd207640d4061cd431fd502f60c0854f119d01867b380f72069004605783d3028a02f40e08e3b0a1200343838181050e140427985490a9e1bfc945879d01aa00440308cb916f2030c5bb835c8187399c7368e5f1c5216c43bb406187a638ec0c0879d0e0e0a1c19e816302761e1c3b980c3029e0cf40b1813b0f0e1dcc37f8707050e018459b8b3506b9030e19e816302761e1c3b983d31c7606043ce8707050e030c0a7cd230bbe377a061c16302761e1c3b98783007a1c1c14380c31a52507c84440c388ba17443b182c50bd233c43bb8fcc817b051405783d31c7619bc284800d0e0e060414386d7067a13cc0d480c9054a448c4f590d5256e0b0c16086b5242e2d342a4854f0092054c3ce804b017a030c7368e671bfa38a471980f702ba178a061ce6902c604ec3c387831b76473c06180f701d22e7480340c3858a27f47d540bd9c3e3d2c7ab8f7f14363a62030d41f017602646e840119b0e33a404c8aec801b14240098145067a13cc00680111c863d9c0b1813b207640d480a902d01ee1e1c12c8cf70a2e12f446c4011801a02bc1e9814506c2086c92086b5110a1b8428485630ace004c36b833d09e6153c2a8878d002219540e040118352032463e809518d602f402580591806004471e8c492021004660185bd1c62058c624878719ee4032006c0af07a605141b0821b24821ad435d88850a1248dc14385670dae0cf4279866f054a004456d8061210a413c7cd90971cce348c0b485c704b2116400693e880c3053c2e380611c9a32e47368e0b1cbd01862e3816302761e1c3b98061194a030a030c16302761e0c68d8d0b00c231220a7cce91c3e03cc66a401189e6153c2a8878d01aa1e740088667029e26cc59fc16902761e1c3b98b3f017602646ee8dcb1aae09644ad4b3f9a4234546538cca829f38646718ce51a6e3a4a008c78d040a13cc0a78011193632d459f8e4b1c8a11743bb85e900292cfe4d884550906005412c8c36936337d40e58d388023058c09d87870ee6317c00680bb0186507c00880990976373c3b482591b691e7602a8b3e829f13cc8798ca313621e743c38773283e3e347478e591ed903560728dc100aa0252057c0d50e0e02bc2848013028a0cf4279814f15c740d47218f6702c604ec3c387e30ee6341411ad03b205a11742418235287d1c7e67a900d08aa120c20d414f83524b245ad40d58dc202bc28485630ace004c0a284f3029e378c304837f02c603540e088850caa341481d9035202a2b8c816465589e6378c304837f2b26378c088865481ab13cc0a280130a1202bc0a78de30c120dfc37085010ace06ac06a437f9c7a39046578e351c1638e206ac4f30c120cf4337816302761e1c3b98b4301aa341459c809b206a50fc81640d580aa13cc19e860902c604ec3c487cb0f021e8c6f186d70eaa1c7c2a4854f0df615446068c95012a322c5b886c328da191406a8c0306fe404475f83831fc903561998b4d0476485c21580d486ff0ccc19e816302761e243e587810f461e0c3c3803d1bc61e3c06a823b06fe3b0c7f4838320250dfe01e845d023627f475340d580aa0b0433580d512421d2c74082ed080e3f8c75e900f06fe3eca606c5510a9213cc1228c0d1836307481990271916116408d8ebe983709142a8854f0a9213cc19e816302761e1c01e878f191216ac2d4844718353226122833d191639aa606ccff1a062c8422e8c8b0236330a5a1c4f30c12378c0888b5b0cab13cc33787550a92153c2a88655048a300c562c0590129195619e816302761e1c3b987830caa1dd4a2887a7097628fe8198459204d1dd65a18c8b1cc5195667a8cff193233ec02686548c13378c7b08f5f21e63d647089101158a336a0a7c013015e06fc0d492c9029e2d3a2decded0293070c70040bd9ec23d7c7ac8e111eb6440477b8d7702ca11dc0a48786815f19bc05e8707015e56140a28775064a523c2de860919721bfc0a2870716f2142428086d71a320d44a368e571cda397c5218e288c131c1c0728509028a0cf4279803d02c604ec3c38783147e182437f85090a02051469d46098dae182435d90b321aa43ec6478c89181a350e22e89fc9a771b5c68c870706a251b40e98dd11b8637945218d94947f039437f8707166e142428081450dae28fc68cd0d52bce1b0a51fc3510ba234646948d2319e2094c67b45bd8cde02f438380af2b0a1dd467486ff0e0e2f5c28485010dae28fc1a8946d1f423dfc7c78a431e9502f633780af2b0a05143ba81c1064a0394046948f063a14242b186d7067a1b8492088850d761ad427985bd1c7e174466a816302761e0c68d80bd217a) (ReplayFast.packedGroup 6 0x91c16c866700c60d5c0e085670eaa1c8437e800d160e13941c584df02a6141c132856309e601cc06981fd063a0c8c03c82a70e8206ba0fec145038213943aa84f320f633cc0cb80970a4226cc3ec880703a620f469c943f1921034e6e090ff195638646978e1b1c3a37a470b809902c2120ca1f80150ee217a43f0841a80e719bc0a2824705b2370433380630ace1d5439086fd001a2c1c272838b09be054c2718265067a13cc039831d06464c1480f8287042a01e497b8321012e034c0b1813b0f0e1dcc05d86df03a6327a069cdc121fe33ac0fe40738cde051412382d91b82199c03183570382159c3aa87210dfa003458384e50716137c0a9850709c61af413285630dae0cf427982c120f619ac20f816302761e043c58779101e01cc02d82a7064a02348e692f716a608e48848719091e025c06983810fb2355c0e68dc48703371c0e68d5880e70cf433582c10e421b5c3378875032e532414c80970c8a16bc03981d31b96355c6ed892d1ba501ce0b1813b0f16203c3c38773007a0e043ec807303a6327ca1f8dcc883f19ac1608dc109be139427187210dae0cf427990ff19d604ec3c087870ef21dcc20f805b054e0c9404692f716a612ac38c848f25f23602153c6bd054e085447244ab8dae4bdc5a98719091e025c0698c97287e35fa20fcceb067a51dc36e81fd980a1c7ca67824d1aea079474240638cde051412382d90ace1d5439086670dfa003458384e50716137c0a9850709c6099436b833d09e6435495b946d07a60f240d5831d064a523ca4a86450582023403c80e503fa362c25581630276018c20f854104a617a47518fd31f9624b47e745419e6607146ee441f8f16203c3c387730fb2258c12990871e6e134c692406382c604ec3c38381083e1e44876806314362cbc0e98b991aa507f68e692f716a608e40fe8906895743fc675813b0caa24ac08d871f05d301346a342d9837e51d486a42478cce159c337875504ca00342b181450d820cd41a7833124a21aec0e095930cde159c333800d04ca1d5436092510d761a441a7814503822db41a88331066a158c2798dc1048e0ba416c8d6d136633cc25587d9100e20f40cb809703a602ec69a82911a610b660a2800d0cce159c337834f06a21b049288b6d04ca1d5435d8691048e0ba46e082d9136512ae69f81cb1bf10b660a2800d0cde199c13285670eaa1b0492886bb06a20ccc37e82d9221206ba16cccf309e60b64290859b0a82116c2558dfa8a8333cc66784ab16bd14860e78df885d3370420a90ff1c1a32ac70a8d2f1c3638746f482910132094ca2f92e8848f19bc33382650ace1d5400686c124a21aec1a7814503820cc419a8563048e0c749828b55084600c40cb42478cde199c13285670eaa003436092510d762db46e0869106a20d3c0a2833d09e60b04174885d28ee1b743ba81630276107c12389331bba072c77642478f16203c3ec87d712c6091c804441f82c604ec01e877707021e442f381d31bb90e063c5880f0f0e1f643c78dd513223472174c66f0ace1d54160866704ca003436092510d762db46e08691069e05141a88333066a1afc37e833d09e616bc5aa841f064a01e4490809707020b6488486dd0b9214840b1813b0f021e2c3bc880f05d201cc56d8a1b0a82146c906848f01a637741298d8e95b71e2c40787d912c6094c7ce496399de26446c842e982c6258c3c88a1b08be0ba250dd07503a2376a4b1c16302761e2c4078787103a1f643db85ed02363bc2290cdc121fe33ac09d8787103a14844958c691f2d24ae495825319ce26446c2492b99ae26446b945218bda305a16cc2d9280d0e066e086d7067a51dc36e87750eee01cc49589330702424c290908c9267094c1268fa69257058c09d878b101e1f643eb81d31bc11f5e129824d1f511dde0b1813b0f16203c3c3803d0eee074c3d2cddd0dd2374a3c8c11b0e3e01346ab47778f3e1f643c79003185a3f423bad0ff1e7a3014675871e8d771afc390958522462d54063829d055a19ac3108403281e01fc49042dd8d7e1aec02a82dd125652da38fc03d27cd07ae12c81ea8ccf0034388800d0ace1b5c33787550dde1c3a32aceff1b02075c749465396d624ca2f1c721059d177e36b82c3025a08143d245c7977e38447b2835d21d635021eece111e9a3d941268d40854b43cc60280af0ec508860b2816302b63a22057cc0117fd003633780af0e0e003423584d90206039498786d7028a140445d8adf16ea004c27985490dfe08840e0928b184e30945d4835d0795088633780af0e0e0034235930f0dae1404009834f184e309436140af8cde003423584d90dae0514009850111764c3c08180af15be152411081ab110a054c6aa42218cde11ac26c8103261e2d6a057c6e108d6136408180e50116133c247930f0dae051428088bb15be2dd428485630ace0cf43aa8549015e0704442928b0192088470882359bda072c6994221807611ac2798e311a121e043c38779027235dc1ee8d4b1b5e36846d3804f17f904e661d92da8193194c66d40af87a606ac64a8c8b169d018666d8cd30023070c661400d80220184383800d033e06d42848013028a0cf42798e431a0a2ce408b81390f0e1dcc3f1823520690186006819f036a06dc2848013028a004403080ae817b37b470081d71a6502be8119035202a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117416287c9070502be07680f71a5d01ce76682531d3901b612882591d4a072c6c9406386820d0c74f40179b6607346a64013848a2b1405740118022005c632800d002e01b433786d7028a04e40318013067a13cc81c8e43206a3d9c07b807280db004400b85670cde31943aa87210022005c00686d70dde17bc03684ff09ee522c387406d8022018c006801300da30743778c750716178a036c011002e018c00685670026051419e84f30cde01b46f18691028202c470881c91c0105062b181ab033502c6058845b02ce04ec3c3878b0ee6203c0fe87d90a8a08e466d40b19ec63c546808ca510a101b600680110e421bbc2f7801700aa03f405180b107160e2404a815309be01b2008c01700c6003400981450dae13cc3378011027240e47218ec5206a116c4764139899e040c5c68dd90a3102f60a08f188023005c00681450dae19bcb19801102062e3428c86c1017a06dc3719240817b1b5c00681450cde005cb19801102062e3428c80550ac6133c35984a518de244c35e849d15be1c842b3870f017a07041e9883f28da191474040118022005c37180b1801a04e2008c5670cde1bbc390801700aa018c00685630026051419e84f3017a378c00881ab0156066c1c485df11a2065c19891b720f602b444587f9128a407c8ff848f09c60f7440b808d088e02c412381cf1bd9091e72481630f0e1e2c3fe880f048e0a9e0e78ebe848f166495c87d9098a120c81440119bc608bc1238e490f0e1e2c3b9880f10020042123c5bd1c2108be7b08f1303863afa008c1fd002250f425e8b411ec6070c76040118022336a0fecf150fb23bda0cdc0ab0dc222140cb40bd80aa05140df80fd01464b2463a838b0712025403684e309ca1c640cd406d828a1b5c583841d1241005e0a286d70cde01b405e8171002e21e445d4017802e01b40cf81b500c600340098145067a13cc0fe9039206a390c6d88f191a0a059c09d899103ba0b041fd902483fb02f400b806d033e06d4031800d0026051419e84f30e4240e481a8e43184a17446d88f191a0a116c0b380f30276264438f82c1048a0774812834d0dc20fca0d7c1af1e1e078c73a40bd802e01b40cf8063002636c478c81d71d89005e03681b70cde58cc05e8171175a005a0d7c1dd03ae3ae205ec06d0cde08bc036819f00c6004c0a280bd0026018c03681b5033e06bc2798145001a04e4035833d1c921e1c3c58773101e07f46d68dab1ac6116c0b38545047312f446e41fd8ee61bbc390819f28a207f428381e51d76120c75f41fd960e0d440ef8e94835f326466181d719a504e63778c7481631b7c67e406b80d639846ff406d827202c4337806d099e123c56f8063001a004c0a286d7067a13cc0d7891924a22dd481c8f67184e390c6128db1171a34140b3813b01161e043bc92db03a20b0481283f905a61b820d7d1771ece36c40e2928b1e3105067b381c31d8902c6337806d15be00340a286d7016214640a084df02a604e2064c34b019104e6031801301a752bc61740c9839e352a058c06d016219bc2b389bb15be178c3aa40b18cde01b45c680e513762b9428384cf091e018c00685630ace004c0a286d7067a13cc3aa87210dde1b0c4458335185e06bc0e094ed06ba065c04b80c90162392411a40b18f021e1c3bc8773017602c409c834a81632ecc6d1406d8dae00340a2806d0a32137c36081410026018c19e84f301620e2c0a981fd21aa091c11c901f0582034ca578f6081a752bc70880d31c9108e663583dd04724ae41538caf1c7238ac6798e41049a0052153ce4902c61e1c3c5880f0fb236b481b8fe71a0209343d3424782a606a45a74239a06238f48198fe508be059c126879083fb02c4006806d02821b5c0a2851909be0e2c0a981af8026018c0d58b4e81631b5c006814500da14643608063002649040d586d70a32137c4638b4e80db004c031800d028a0cf4279806d18d640e47b390351c8601ce2cd851680db018c0398111081e000c283800d0ace051436b866f0eaa1bbc39086c3035e01b437794ed1c0e0e2c59194770db901b6031866f0026159c2b1800d0a0e01cc0d780b1028a103c00186d70eaa1c8437786c318d60cf427994ed1c0e0e2c348835d0b8e04445918c6b09e601b42cc834b1b5501b61e7806c816305140e0840f00061b5c3aa87210dde1b0c19a888b0e820fcc0588196835f103c00185070dae19bc2b387550e421bbc361800d069e53b2069ccdb132235da059cc211e1d01ce20780030cde159c3aa87210dde0034031801318ea0e2c0d482cf169d018e33392cd0cce09940068563028a19bc031807300aa0404a47832307a6279c17082e3290e27a406981c101560c84928866f04ca040419182e705c221742078003291e521c02a82e30dae06bc38486af0532100c05988d7024a1d24298891e835f02ac161819681a70b8402a8563028a0b64156819b05ba4942039c667001a051436b866f00e6034c5b684cf2c6a4c3c28c83d300fe513c35c86c121aa0a9c0e040d380c600340a286d701a6018c00685630dae0f9438486ef0de2426c254836481a74d5428c407380c600340a2866f05b21ad436b870880c7199c132800d0ace051433787550dfa1c841238b0705b2018c1ab81c101a601cc02a948f01560be2069c721099e58d4987866900fe0a9a039c66f028a) (ReplayFast.packedGroup 6 0x33440d18cdf22260e1c1b8833f19b2335c0ff945c852319bc7c686731f164e8408194bc80c7026401d876700c61dc417f80ba846b039407a80f901e24e8467140618a1a0182057c0af147d0186284806d00261c1c2a786d5002213cc337829100c238d48068eb5202608840fa8459009e1e1c08d82c5026e3eb2030c66f0a9e004c03682910a121c1c36a801109e601cc03082cb02d20a2c0a793a1020606ac165823502d2073c7618ebb1a963adc22c804d06821c7a145c4b3015e0dfc08d828b19850b2e7088f5f1d0e30fc7b240618daa1c1c039854f052213cc030814f2742040c5a7429181ca13646f14061896602bc6f1860900c20dfc0b4828a80e704dc039428b8236005475d406d837601b2128cfcb0516418211ecb31044a082e2d686c2826f09149c38c02815f115422e902a80e7094412c8fb680db004c383854f0a1202bc039806d0cde06a49d1839080db13cc337806d026e03d49d18149a08e3b2c826845904ae046a09bd3a3202101b6279866f00da095407a8c49068206fc9d1906b1da630fc83040d59d463f5461f8fca80db13cc0df93a300d901ce05787070a9e19bc03993a31edd01ce05780130e9a1bec383854f0daa1c8400884f30cde14049d183c300e604dc36140af8a12004c37d87070daa004427980af0272082c07b822101aa19cc7669049009e045422a8769048a093c60193871f7d035607b872109e63ad4806823d181e013c08a84550a021da4361824503f65172057c0af01aa052433982ef1bf505266f681a90291035607b84f3037e06a406a87b705220954624811b06823b5a148cf1703863b0a057c4b3002213cc88090f3055e0a4407c81bf015d0abe70886731c390a462598c170ce6350211eceb51f5a404c02785e0841738d43398e4a82733d643398f7280db40cc80e825900d904de8808e931c3204dc0368f78826f069c1578eff07b207641ce8f8081ab03dc339845d04b2046c0368eb6815f3d6c6a08341027101ce8808e1900e63d1a036c3411891006e128807280271bec36a80110cde004c03680af0036143406a86d50df602bc38384f30a1204c47658e47209a411c7de896d1a0d035636a854f0df602bc383850901aa06840988c611e350356a3681bf2746391c81e904d208e3ef41a39470815f1c842848501059d006e03680130e9a154437d854f0a921b54390801109e619bc28685010a1204c4a3692b705b2050400d825d048e4edc3ce80d50d8602bc1058e6520d634841488136841719bc105823d050e04dc4d9423d863a0b7c98a40af84ba07fc46180590e4206ac165829b05560c3c310936d047a235ca3b84070885006e0b4801109e619bc40b80af0036082e12882391ca63b4c687895b20c102be0d580ae828305a40a040af82d20b2c14380af1cca3ccc3939004815f09440578df7167a396c717804f08b24abc10542d9802213cc0df81a9020e091c40b82d91d46070c78342d984a20b6419f82391892399216cced303863c8a00dceed20d63484148801a85970c748a583d8803709448359005067e006a11cc33f041f275c2ee89d482833a8c7128ced1f963f54027811501de116412c8768826f0d0c59f40af84a20d0c97a87870f3e083c95485b1200101ce1a18c4880db004c37d87070a921b5439080110ac61434280850902620b3ca368e191ede3e647a38f8b068616c44f889f90ad627d2031c6510ef24b6a00dc3712b5d004e3a685510df61c1c2a785490daa1c84008850d0a02142416780130036018c122879d00da01cc034825303963632034c1cb1b71018e07b92b709e6018c0348455015e37bc6628221002902be22a80f702ba0054057406381ee4adca36801109e605a40318455002a02bc6548cbf199a0d0c2d888b10e3d02be027811b0eca01d465b8cad10361f6c2d885ed083219e42e483fd088e32ca031d46d00c612ec260845d157e0b2c55c406382d203dc00884f300c637d46638ea106861c7c99084bd1155018e0b480f70236388c0e18e050356018c72881010ef60cfc12382388037004439085010a120b3c28684f30cde06fc0d48107048e006c12281372246508c17c401b820e091c07b801b00d211540578def1d5239dc11080510ff502be08d81c31c0501a672290491a5a3b2200dc107048e4adc0578069003502c602980511d59006e22a816901ee05040f987ab003637ac3fd8e70803716c400d80b083e701440268d488163456c3b287870f424bd4058820c828303dc08d8d8a815f041c3db806300d31e7405192c9061a036a031c16901ee26c408d80631aa6013438f4013a8da12cc27990f3002601a416c8f7304a63d02034c4b321e602bc03482dd05cd02be25990f3182e328c1108c4302360ba2009c1bf020e004c12381411bd2383470a8e0f03e6384c0af8371067e02bc1c180a3263e1f0a0a0c22102810ca61948ab885f3025436194ab00560cea174c0151d1d0b9e66b8f4501e6005216ec0f3098612fc6738ce10b622ae216cc25104b23d22167d2d304c254b4a2e42c3809e0ba2123c05904ba025211cd3010f92318c1c18e2c83374a5c66b4141833605020fec4b321e6117422794071f29066e4c7834106863d0a0a0c03d09e604ec3c181410236305c4fe8e848283004409cc4c313a502c619f8df0815f02bc6f48e131c3a38347078c0502be)) (q (ReplayFast.packedGroup 6 0x6dc2b4807305560a6c191862105be0b8ca6b84791b8207cca15819b05b2141c2ef81a30bd2126a0d1c36f01aa13143b394b517b2362c3b88343179a0bc49ea8d608337370406a84c517960a945de93a880e706dc38383d30e020a1c034807302730b6424d86730267073c0d1407389860abc87984ab01aa131409c834f009e04541a587670f0e1dc4099831f0336507c148402587a6305458b8721004a16e42ad80728bcf05d415f40738b725174019949280d301cc0348fad04a6404a2f0c0e1058516e65b8820a8807004c39084692a1a10843de840300490a661b0869905310e8e4a88f910bc23a4c29189f080bb017435f860f213e0e84ac5405d8e421b0c02e83a32936562a285cf8917822e8c5ac45058b56185c28244478b5616a430b84470a1319a49a0959e88230b1c1668d7485bb177450742b382d24442158c4bd14a50a7e30386190579094614e82ad0c4108863038619057507fe7ad86731ef10526305924482831814a9d40d582820882035c4650891009614f82b0803705d42dc40138e0e152432885e7002605fc390801109e6142c36a854f172607c48b6808b01ca043407f81050036205c9c0850d0a0214240cf92fd28da07fc01280d5174201ac2a2814900d226f41288165130225ac208879081ab199c25d80c100d219cc3db82b31ca90096a55823a8037004c0bf81f1020a03fc08680e500f2022c8b68b930df6153c36a850b0ca2179c390801109e614342808509033e239c90a946d05ba11240128ba100d60524034801b01a90096283813f06de52ac8938c03003200943488799097a171c1df89748d5f0f7c5f145e38cd60bd209fc507027e1abc2f186908d5f46241dc89868d233ebc80583431c6d142e009817f0ca21c84008850b0a0214240da955b06d61bec0f8916d0d86022c97982b48cf3280c25e8a0a847b08f4a1087f28567046c76b42a185660a82333d1890b8d053e30594e880d701ac0a746559da607946df4651836e004a304ca2f0bba28b22f7c99f05fe25da012c0251c4e046c75245e38ce6178a2f3c0130a924a7a2a0c3bb0b8d0b5e2a082af1f322d247b78f911b0217bc00a8f53007a059422985cb05ad15162f385451ca60d0c7e145e18bc2386218fce11063e3d622f7cd81092e3e422f3c54506820cfc71245e3804a3f122f0cf6f06863d1a2efd5531525171e52b84bd1531004e2a4915f002516f60b187fa847316a4431850717ce313461a8239190515167de8e47068e40f22a0c05300a201346cd44c5807a010401d8cb084175174979820a898713142614521839a072c6e24221844237a40af8e128a3314640e381c31d71146678781cd1ce9145e029804f1dcd141e33789e10972277a282c4472b3d01ce034807280c7018c67d44e380a2013c74244c581ea378a261cde301f203c467144c1807a00fc01d8cac897f3d740f38e868977205c9c890da8937072424d44ab9dfe12760ed8e9287032f645a783810ce60b6224cc3711ea9107e254846505b91076b16950713010dd600182b51642304c6118a4317b50dbe227849886db0db48218edb06e23ff21b6c36f1d960db4757436f86de0dd47f743dd86de0dd47a742c397ca0b0a1e7cd271b010e46338813f06020bfc4c6898b13ca25aa1c1c5ab23610e060e98d6e86ff1c8417988170e7e2c621a8c1d91df50b660e482d8869f3a1c3398e968697057c67b93011e890be667b867303a6373a0f9c04f03e50bc66b381cb1cf90bbe0e98d4485d307fc01c42e79aae1f3c76d42dd8cd212b42548473088d0b660e78e7e8163013c05842cb8cd647ba161c97317ba357c0f18e6e855f0abc70c423586da3a1200ac01518d5068e0e48e7480c350c437b931500c105060b18cb480db355c3398d5a80c3443429b405d8e421cfc1ce86c2802b03e402e401380221b5438380130a120184034866f00da08d400a81a280d3095c1278255026e3efa00ac6fb0e0e153c2a486d50cde005403882c308aa116422681412742022c08182cb00d23b32165c2f1002213cc0e58dd703ea364c00d850d18d905062a785490daa0044279904d211a050404581f51faa006c2868e6483eb517401b81f725ed050602d85510a9e13cc04a850d1dda39940fa801b0f1205043e5825b070a0dc480242c3839e3b8c33984531dc23b7c27f81d31aa5018e68b86731a29005633782c3039e00549d084cf0206123c2b182cb05b23534026806302c6143465a42d985ba240416c88f085bb05a402084f322b6018c3e483870a1a34ac3fd83411a8a06ac6a742cb83a6324a00ac2cb002a3b343398eca802b005448088f10ac60b662b588f8802b13cc0b480150082456c3e483870a1a37dc3fd83411cfe06ac76942cb999619cc66642c38cde0b0c0e78ec91dc605a43398ee12742133c081848f1aa6013403142c38cde331c68b86731a2a4e8408181cb1939068e28480610522068c8798f8908b213fca6741a38e0e01b428480610cde08d4009910105221bec36a872103460b2c7448e970ce63a4c9d084cf0206123c1618d4700c614345a342cba20213cc08d82cb02be143470942cb89e6046c027866f002a0b2c9d084cf0206123c031850d1a5d0b2e2868e1883470044148804109e619bc58d8cdd19ce32f43398c43009e057c6718cab22b64e8428287c90116040c3618c9703ae) (q (ReplayFast.packedGroup 6 0x19bc3838b172a1e1c04192801b012201b406a86690ad203ec9c692c90986070426283d9067a04e48808299095501b68a580638cd21c842b48447271a216c03185d70c89018e3348721083e216c06d860b0062574cacd850880473d740ec8ef68037154c03995d28033074c0e78d5a802b00549c18015034a00640098b17186200540bd87070cde57840048325015207c407082ed02723be4a6184ab069e19cc24c86788033004c58b807b186200540bd809524121a84380874d0df619bcaf0874b0c0a19ac85980e103e2082a00ac01b277a00240098c310cde2c5c19295e10e0e1d3400d8019014a543c26187410e021bec03d872101aa47840d58569032215740c7818b296a234436183f3002a018c09f833d033652bc12a83870f8a1f243c181d300da013c01182f91a79066e06a910121e60a441e7413f89760cec5a6827b05e90056a5a80d50cde30c4af084c3162e4834a6885d507062d3419e81f31806005419783870f92456c0e987b70f49006600480131862006c05293bd0031029605280ca80334c5403580132b1619ac58b8707048202c40048c310cde0c94601801b2bc20d2c8f081ab019200641b6838481530024009834b186219bc58b83252bc2066a00dc009002630c43378b17064a57841a5801b03824b24065802d027d006e00480130df61c043a680a9069615a4618866f162e0c94af0807b045e0f6449a909f0d7a006c0d181390955068e009870700121bec380874d01520d2c2b4807b045e0f6449a909f0d7a006c06a833d186206fc3378b17064a57840cd80e105da04e460181a2845f00240098c31069619bc58b83252bc2452c8af80e1033504fea4c819a8153004c380958b0c0a1d342b486130ac213b4a6890b3262a19ac03d87d3001230c43378b17064a1c1caf08721015206dc1ec822f01c2082a054c0a9044e04fc2a28443139108de1ec85451396273c2b989d2845f05d43838c95057d068e2618415034507fe4808c72822351dc40b823705da04444f541fda35615820d6c5d31eb502060408daa8193032425f40a9815243e20d0c1ff1ef902a65888360804b3a5c0ed8f00802b300ca5a80d5055e005416b81fd297200f41a082908013002401280130e4219bc37d87010e9a30c458b93a100f608bc0bd86a1034227ac60a9477035a0b3c3a0829b02f627ac38086fb094e12a43058617015211cc9ef83490246488401c429ba5ae0a6c08e820a859f1d340d087212b16129430792d702460a6a11cc691068e0d047d6422f802619bc61893a10e9a002411c8663102e4c541178569271a0bb4a05422f8cde004c6188b170472205c98a82df28ee2fec9048b510cc64e8438087070012009439092d7285600d42038409045e436c25d83a703350aae33785c7060228dc2408506847300240d48009018e004c03d866f18624e843a687010df61c1c0128721036a15a44a482cf0e8208e423a822f2ba62c64acf42398e42004c0048701018e0094383874d0cde30c49d081b5059e1d041558c15162e4b5c105817502a6006c019888528ba08e2155d50d05564b7a167c0130e9a15a403d866f18624e8458b86fb00120094ac584a50c2619ac96b8857224600dc019923125f6085c0cd817505350ac643193c880f701fc03d85528537054c105422fa1f20d8435f82a0801300240d2800902f6004c618866f162e08bc0f8915f004a0e04ac593df13d6154c235840328ee1a8460a874d041726d45ec849b05b20bc42ef85b1041508be3378025002630c458b83812b1600240bd89eb0aa611ac201807f28ee1a8460a874d0e021c1c390822100360d240d881a5056a432c6018215040a052414394850ad2215c04b83f30582082c117813926be338a105c5df0db21e642ee82b08013004c618866f274200220d1c1fd05210026009866f004a30c458b83812b161d3438086fb0e0e0a1c390834b038215a42ae93bd063e30540d1938d27be47fc15a82c105da082c19e8008853343cc14840099806130c26280d500120a6414d82cf015e0c240e78eca859f1d9c3da8305054d0a6e26190f3055e2d74671429989861edc14c82908013014402780091d4e4d7c66042998b3231ca148c2af069e013c31641a380260c7c01287070df61d341a581c10ad24ef42ae855f031e062c0c881850cde30c458b83812b161c0414391e11b820a442328449102e12ec16f833d03460b04a5a892901a50a4660a866f0702562c1ed874d0e4210342dc829906d60b3c361832705220a6c1d142918cde28dc2838541052116e660a8221056a1b0c105892107e609cc8d4431f804a004c37d874d069607042b4855d03221c04390950d063e53421c2cdc101aa0cbca5a9113070a1edc3e287c90caa26cc3c18d69282223d466544439396276c4e6912f13a90b7e16f8322880712a4acf93df02910e06335832302810dbe3cd8bc6869730c4a87431f96aa0e0a012c0250286004c30b86bd11290aae23494a0854b014c0278e9080c7010401d80628537073c0e98d5685232b0c3378a370a0e177c366920b0b8d00960d5802483474824a3b8817088600dc11d4025837e00920cdc381136901ce23a8568804b1c842f380250e82004c618866b0cd2543c2f04025802630c433793a100261c0437d874b0036100c60a8b170e9a1c1c61882870e4219bc1e98349004a) (ReplayFast.packedGroup 6 0x1624543436d953615c45484355871202521a7ca9914561b1cad38a0a8647152400d83230aca0b9600d82e486470cbc5558a970af2299a172caab048303ec2c48af881f715bc5464015808a1b4c8ef80152435006e07d8735003501ee5e98bb503862e5200dc01b00f60b94af48c870006103c35885a70d52152c03e81372c62177a052c8a7153501ee07d8735003603ec37986d10a9601ec03ec055014901ee337801b01f60f5c2a586f30da201f484c81ab00f501f6085807d2b2d03ee2a481ab0646152407d407b848201ea07dc01b0cde15a427380fb0e021d5437b95d100ba152c2a6833f13fe184c1ec958b027e0fca07dc2e50ad2139c00d953522ba06ac03180fa867f139ca8f42e58cde506400d42db85b60b94310430d8de602120ecc6270b66270208fc1df1af9006e00d86bd0c2e047c39a85491129047e00d81b7023e06ac5db8bd503862e5a08fc01b08fe19bc235860f0c2e047c9a041af835e0762181c3ff089a10c2180c8d729a90bbe3f48430857b0c044da81cf05dd0a4687d83d32215090629482bd271d006e0db866f00360c3429386f3060615249d084cf020609041489155065f25542b4401b860606ac00d430d835602ac181c1b706061c8419781ab0e021534ac4830c822315342a5885302220fca197c7350a9206aca258323a15e15a2155c2ab173607845e443038e6a302a03dc07b1b05006e181801a863f1bdc390956c861b04e40998025033b0674339849c86135034a5c430582c6194a180c18517b10be62be8aca85eb06a485742f18c4e55c2174c473171d0b7e0b18cf285b3119c21042d7aba21b9200fc055003d0b3e23984e8859718bc94742bf8066250215ecbd703922ee20eccda51a9607646b142ab839207545d5420b841641e2148c70505210a66566857d15a108ce11981772c3d0a462a695888483184430d84b0826f185c30784ac80d304dc0344237a94e16d2113c5ab0b52185c307959c833b3bdc78086731dfd04fe187830d0129003602d93fb087a0ba2004c0092162003205eccd103b632f2055c0ab1e06076c74c40ad820647fa055c1c9027d0036004866f001a05ec05e80ab23b202b48ec93050aa502b63778513015902ae00480bd001a19bc8eb860f0e4206f428686150c0a476418e82bd0156470498b40aba3ae1bbc0de81a50c2a02ac38540bd8cde133c00680090362069405e400da2be003207dc2cf1e6902b62a780fa80f7074c0e78d5c801b0024858800d25ae01ec0d48d9e81571ab41d9957680f706d400640198032533a012c49b004901ae75f81e51b550036377807b0dae00248eb860f0e42089c12095770c2a0cc41d9812d236e222c1c48605001a0a440359263006e0644278406b848200248eb86050e421bbc307800d00f60a4436b82272aee185419883b323b242c405691b7040a08dc909806b0cde0aec982933b033a02ac8eb8605232a4764858921317220aac15f8299039e2b5a15fcce909063e3a155cab1142e26bc557881f15650a4623484052a1a0d74a294241801201ec113888d057d08de390942c844f002403d91d907920fcc92f407b801201ec33791d9001a4c149488552833b042c191831d033a4c2203dc2cb0012475c302824105ae0024165800d23ae185430281ab057600248ec90b123d6475c30287210dde183c1559195277a184c3378b17099e15a4113818f03221574148807b0e0a08da16bc19f0597002400682cb0da2475c30986ab0ac215a2167c1df1bbd0b2e0068b172146002423e42aba332543209fc1cf1d050036006800923ae04fc92f93bd0ace476485891eb0dde1b5430787210a021b0c1d3866f099e0aac6ef81e51ddd04fe00687210012475c30786ef0daa1404361813f0382497c1ce82bf8dde55da09fc0090dde1b5409f41338266530a157d47d1efd08be1178690854f248486a429b9996072c65042999ba2072c77242918722355203dcb1700f61c2c0968291030200e4862855285231c2c361818126590a2e045838c84831b440d58738847345bc165422f847238d419f8e20837306e459d420b8ce641f20ffc24b1fed01b60368e7f1ad6078c793406d83fe01b46ab41ff83ba075c76d41a38da24a2205ed3830179066e4bf83bf13a504fea87808b218103ee083912300fb01f402440bd80362ce40e18905017a19cc77a40af9a0a34a43398d22815733e47cd40a582020122036c1d91b89018e2a38a470972293a00dd0df1ecd00561aa92148013004c3a6800902f60054334801a801319bc004846b002630c426c400980da4ef40c280150cd20024390866f00261d34618801b2a1e1c1c048815921321bec380958b07b6018c0d580a9015647fc17682eb102e141409681970aba11d40d480a50a1203ec261832706fe131419e813f098a300c05781a303fe082c1178a83130e066c509422fa406219411781cf111108be4c194f512f5082e5018a5712ea2884363886a83ff1edc2e386c72a96217c26a820b097a07fa105c975108e28820d1ca71149229b44bc8a07097a066e0a68888815f131405782a7051652b42e386790d8e0e1caa587c910ca456c3df805106f223c209fcc03055e068414c8e931ec23dbc7a981150789018e93b806281534e3443a84ac814b1c8436190db0a0901b6337801318624e848af801318621d3400a86690012)))) (q (q (ReplayFast.packedGroup 6 0x1d96029804d16950e1e00180410eca1f2c1c38c0f2c1a0c2a3c7cbbb178a2c6c5218bd28eef2f440b08b7c8eeb01440278b8089b301fc03c84d88a3358c4afa89808a2f145c5e0815f16f9145e0ae8169170909ee13d831a854b014c0278517054a166c77440238a32008c74343518eea1ddc1a88e8a8f133dac1b88f508f0300bc013802d04f225723bcc6ad21c20d7a3bbc1cd038e39e23bacf771d9e070c790444d889a115c63b4769a6da054210fd12923ca087c01b84208ebf3b3c0eb8f208d73006c00442cd859a1ae23a4c24d0dd107fe12c81fe8a6714cc39f86c111fd19de2418676859b0b1c16646cd9fe6405c1648dbc8b6b1b3496142df85be16d239fc6a50d5614ca37dc5951ec516d640085b502c237a2372c4550dca424c22c908088ab116c22a4305860a2dac37d8f708e4f12542488da88df705940b48e1a88ab115422e90868ddb1bb481b824920111bb612682571fcd1b9622b845f210515362a6854b01291b86027804d1a9d08d611a8e88859b0b346cb46438286190a36fc25f22311b7611288628b6716cc0318a968db3116c2a146cd8b2e16547bc45078a0e278235dcb8b221a13da321c2770c8605040a486208d734dfc6d146a393ee15ac4f945078a0e278a350c08b15e91a460c08552896b2adc25a8ace8cf30bfc0ec4667abb62a32331c6390d0d148e28e85231da908de31282368223015402d81108cbb18cc4ba465585fe268a329c59f0ebd10de332843729dd147e832851f1da1156636386c91399122e24585588ca3011429b87108c3741c428f8ed88bd31bb4196884e8bcf31c454b45e1a2ce21a44e0457f8afe2b4a2efc60b0c261a1a2ebc6ab0d661c2a27ec4fd202d082e10590248ba73bec0ed8e8a8b73126477e81e71cdd0bde04c82f68b6b0b7c4008e1a8b67018c93f8a668a8f3bfca008ce28a8b1aa435e96090005150612a8257207d14e6049808f09d10a2e1a28adf0516136229bc263043d144e35f95e721a914263428b8c8a0b2a0c51383bb139d10262048a7889371414594849a8a0b2ca47cf44fda3663f0463d8d0c89e3119c20244e9919e4bda25fc10d219912ee2539467095112ae0b081671be5127630686150d15126e2ca8f9a8933076c0f08e8c89031bf4381847d82e64ce2239d4db02424de2224c6850ea9111e5648af30b1a2b52213c429084e024c8c744438cda2dfa04fc4532115027604f809d106907ae0b681ea881b119c231840c887b2a4c5388413149d107e42e958e882b25e44c0841312e910264bc83bd1449101e10b804486ab0e2c1aa43c7a9da0d8a1e2c25725590c5633d8314877f094c58a437984ea00e21b6c72322a10cbe94891f2862b1a04084837a861b27441df897c85cb2a6451583bb13a50b560819578832f19ec0cb42a38c7a450a146c60b0c261a32120c343051a25aa0cbc6810c41044632f84b081f7000c22c844d18f100a61f1884a802b00a42b28014809329dc54f841314a9005601480150c1e181c39a804901f603141b6837881f7152c46a95c4814b15f40624049802a183c00d824122660312014c0150c2e0cfc62b4015805215941728fe100920f342a480fb14e2152407d802905ca3f8437984e70092222c2a581110e46005454c807d92fe274c52783e1152500560228261002901262a5854d022203ec172854900fa0124538407d876e0c441518317112601144a788c912a63fb44a3404981f600a437983d90dae1a5c1938049145625fc0529530805300a41e880fb0a9229c407d89030222152c2a682e5062e3f8407d8a870a7203ec1728589076e2bec582899509ba1b1c8f488650fce13f420791df1602104c560404981f62a62014c0fb0de60b947f0811105fa152c19786d10ea601f40db81ab005201241868315032e0f142544197876e0de45228afb15aa0b544df402980ae01540138029032e0af2197c0fb0a920cbc538434f80aa016c254432f85ca03ec7f083b7069e2a6a172c01b152e03ee17283d101f50b961e38549065e03ec0c882e50de6152c3bf833f10c2182c30986970e0257121e3c0fb0a920f1a1e2c52705790e1646b84ac863f1d3441542e581f60b9400d95ba85cb03ec1e680fb02221bcc1729277063903ee07d8fe101f60c7c3a6811107ae476418e431f81f604442a686f30a96101cae8833f078a184c09f95ca81f703ec1eb80fb0aca15f407d8549076e0f5453d831f131227745488a5904da0cac0c3947a863f15c452040fb8afa03ec1c2896486270c4c18a8094862f0c5c18c809481f710242b2831f003603ea204c549003629dc1db801b15521b1c18f8a312b4e28421e2c4e7078a0f62191cf870b3241e218fc01b155504461918fe10222006c54b41118646044432e8751226504460888323080e1bcc27395290e02017208cc5710af62b3a088c1110aca0c8c08881190646044400d88d5151a161c533411188120c8c2a486f309ce3f84197833f099e184c89986a30e020c7c0d581bf036e044429b440986463f84203c01b080715c454643c593fe0cfa191c3230a9229c41b6c3230afa2592191c36d0aca0c8c2a48a9b065e54da191c57d070a0c8a1d1c60b0c261a2a1c2c549076e2ab4363832f14b229ac31984b50e56219c3fa8891070a1ea21c8c56f14e10e162078ac6870315f42c48adc86db0db41bfc57d06f3) (ReplayFast.packedGroup 6 0x2e2cacd80fb0d521c1c02e86bf21f201a4279801f08d6169c2d681bd044a088c3ee825b050e088421793a30cde1d440628365018e00e408993f90006010406684f92af60c2c5b04365939e158c2c089d0837b000c2078093028a1aa4383805d0d7e089c28690f900d216a42d58b8b2b3613cc00f86190c0e218c15b83290ea203140de85630ade2742194c0930e0e017443180fb08d6000c02093a12a864e8c072876505260acc27c871f16c5089e049801f08d6051402e8227034a0ca403b88b72a864e8c46f811d03710ca635f8145003e089c0d286b10d7a1ed2113c0930e0e017400186bf0b4e16b487c822702861b749e442278d7e024c35886bd0d5215a411387c3213d089e2b493a1099e1edc8578c30803f024c0a2805d0e0e000c020840f0c1e169c30385ad0f361a2c9f7801f0286029428681a5009206ec1e18137044e089487d833d17e2146415988e91212104c46c42278d7e169c1b18375222e1f14466867300f504de00185a7082902960a180030d7e169c2d690f9044a218c2b393c8803f024c35886bd0d7e1aa400f850d034a1eaa00fc093028a000c20793ef0f36017438380410d7e169c2d485ad0b561aa487c8069044e13cc5c5959b003e089411187dd04b60a1c110842f018e00e4089850b2af613e45b08b73115a2dba00fc003081e024c0a286a90e0e017435f90f900d24fbc303860f0d161e6c30c85a710c60adc05292c903820a4c1ba801f09f24efc38f838716e619cc5b740a5826e1d94052850709f21c7c5b7422780ba1afc04981450e0e43e435886bd0b4e16b42d586a90ad20ca43ee82268653024c0a2805d0e0e000c35f82b1a1f2169c15842b98ad201743bf8290828b051435886a90e164f640dd844c837b169c4e98a991526468c4bf414581261ac4354870b028a11ac303860f0d12017430c93a303790a462d685ab0ad2246c0e041458d621aa4385860700ba18640a281bd8576098c226414581261ac4354847f0c1e181c346805d0e721af435f85ad0b5606f42a481450ad2089e48d909e837b024c35886a90e16000c20793ef0f3616a42d5959b106e06f4279822721962fc40d4843c844f06f423f860f0c0e1a3402e86190b4e0adc96481370ac6089c20e8af70ad62bf2113caef0afe2be20dec47f0c1e181c34682b8828b000c2d38931124e104c4ab41198012012202ec1bd0b5216ac049805d002a566c235860f0c2e04640a287512681051604986170d7a547c00a891e82331ac435481450e1501760a280930d62183c30b86bd0b5216b42d586a90e160054acd805d0d320a440048751035606fc2b082270e96212408c83288573000c2d38048814b1afc1b380a48523024c00a86170d7a06ac2b0822706c901762d485ab01261ac435481450e160054acd87350006103c9f7860f0c2e1af42d386070d161e6c0d58545001201741488bf1085e158411393cd0ad213cc15c8bb1173e2ebc56c8bb48573000c20781170b7a142a02ec6b10d5205143858545012600540048607037e183c34587350d7a186435f836705720f64265805d044e04622a2c6070c1e1a2c35886a9028a58dc3854519986a303c3398c3889f3058c0b48b628997000c20785a7157a264cb0e414583560512226c6190c0e0ae4001840f0b4e146220ec00323422fb20a2c09309961c1c35885a90b561aa40a2846b0e5a0054348919f2b3613cc41b80fb037e10740428057017210f621e8bd4883b467c001840f0c32169c30387a50572107421ecb770b7a2eda0a2c09309961c1c2d485ab002a566c41b81bf0e5a467c0a243298006103c2d385a9157a2c0c57f961d12b216c42418b32828b000c0208bd5190e2ddc5db8b3502c62262049c09315c104f63b2859d085d033e00185a7279102965e793970a0d024e04981a5065246b4067874d0149033e0678093028a06ec9ec81bd053e46b42d3843d06ea1f1430c86bf07664b2a067c093028a06f40dd93d9053e46b42d3843d06ea1f143dc87a50b5216b419e813d270a4c0c2f98003008216b42d593b90eea033c2268763037220f486780550072025c60c8b1d09f22c7a194c093028a06ec9ec80030c321afc2d387bb07660a7c8d6843d06ea1f1419484c9945625fc1de8a98887b09943429494828b024c0d2854501264f6400185a7028a1e840de93f5053e0a4c9dd8a430f3d051600185a7028a0ca62b3843c828b024c9ec8545037a0514149c29f0006169c3c741458a8a024c0de93d9053e000c2d38293028a10f2149c6190d7e0ecc001840f0b4e16a4149877718a258446268c5509e60ca426447bb837a024a3cfcbe90b362f9a2a2c1bb0127024c3cf81a90a8a000c35f85a70b5246b43de81430e6a1d4c131963521aa0dd426c87bb0f8a01249e492a30c120ee420a47c58006169c5938be1190231523dec79f012615143de87c38c2e16b42d585691236044403f807909a11ef62a287b78b5a16ac2b484d91235024e3db81430f7a098c3cf807703824e8c0498adf0d7e435a3dec7b70d621aa439a87088f6f151435886bd0d7e1ed635487aba13e15a23d2c0cd177e03c458d479fa7a61e7a3d0c8a11635098e001840f0c0e16b413192628f3f151400185a708791e6e0668bcf01f22efa3c8c23318cd113622680028eef186435f83b3222e4b2c5e28ba703862e222f9c5f30eed)) (q (ReplayFast.packedGroup 6 0x2e0058f670186141c76281db1e31141e005819f1ecd12560ba870506cd0dce28193a282f305e455a4347a5c61faa0f5c6f30e1a42841b940c38186067c78c40c382e2319441d934b206a12540d88e43184e51641a6901502ca36c40828d0501ca00f408b81eb25b60b040db902328361e0c81d8769018507ae0d88e43184e51641a6901502ca1df43c2834703d5125624a8db088ef1494180437ba3aa1e521a3cc2729c211dc1a3901506f63ee20f5c1b72045002e00581cf1d89002e28481c91e32069409291f9202a40e42cb85070a1606ac811800b03523412005ce43007a40e407781ef0f261e0ca0d800b03d5142e721850b202907ae0f5903a8a170d040d590228a1305d40e490dd1e31141e0ae81631d8a4c0c7214503a81646fc1ae92c8800718f40014189867206248fb44f985962fe227ad1f929d912162079443090a11b4270c4b10f8e129a26fc6f306d5134e2b28a4c89971bcc36a84df052112d6ab584b48823232448e83bd10fd0de613c8378810f104404344a38c6a197224cd5c9146912067c381cf1db904de20287f281f704dc07d447f8776274223ec8d72b7a00e223cc5a125321daa239d5cf141107d60fa949e8087061c363832b07761cac021885f0c0249e2226c64f0cf104be2ee812e887b1bcc47b834e84270114328871104260d1410f442f8a46147a001c0030f011076001847c882b000c24043e980065632128c00304a1065e001819686db000c1b642a380060a8a1e1c00326f10efe0018472862b000c18a42db80060b6a1dcc00326710a8600182a08737000c740438780062c4a1c2c003161d0dee0018a1c86eb000c1bd434980060d221a6c00306990b4e00182d286e3000c40a436f8006232a1b5c0030d2d0d9e001958886cb000c4a543638006453215fc003057d0d76001934486a7000c8a3434f8006222a053c003014d04b6001812c8653000c251431780064eca189c003250d0c3e001835c8603000c1a942ef80064e2a165c003266d0aee00185028573000c27042b180063fea091c00302450a7e00190f08527000c310429180061b0a131c0030e4a1b5489d8a3b02e6562212dc3e91429092e531821d12ed09063348384806300c401b847910ad089e01e9312844b11d4a6a422387da4dca110c1d11d8d08266d98d9906e235420dec6390d1506e638c9486833b0c74a42832e8303037415e417ba976074c0e78d58829b009415e93e1026604e40ce40a5814a3f020a2c65512f5050e2e981c9039e39e207dc0fb0b72073c73d413da25a534a09bc1d50b71047e08f81e103aa07a46af411f826e047c77e41378392074c6b2413187da266208cc34f060103ee0e48498819f043c28440cd865a0e6a03dc54b00f5031636582ca81731b543c640a5807e0efa049c6cb15cd003635a800c810b18d4409407b8e7e2caa024c2ef0eb5007e1de87cc8007000c398801e8007007c001934d15c2007c25f80038092286400f807b02fe45b400f81b50362186435f85a70c0e16b415d808521f2089400180a52595021630c860705761c1c13181bc80f701ec57040038d7e43e41b58003081e304c5b38be1164e58441208c2a80f7007c0be916d003e06d402481b10c321afc30382bb04c6435402ec6a1219901260db801f803e021402e804900b2031402d80fb0006010402580570172145c3b1878300f601540a6407b80b6016402b86bf0b4e16a434c836710c6225c45988b50d6e27bc61c8c5511ea2dca024c093019a05ec042801f00ba1afc28681a5037601241b1888504c2579c46f88bf020215344f59383027a01ea062c0c504b209345f940c59872092c604407b81260514001840f27de007c2ce81430c32017435f83b300f6007c04281450ea20c44ab28181018901ee00185a702321d52024c0cd0126017400f80850376186435f81a5076614340018041081e169c2d492d3222e0dac14980b90a2e221c8cf8775026201dca0c93ef00f61d9c3b881b9019e012409b83b90c1104c606680930a1a445c00f814503760694098801f010a221c3ba92d3233e145c05c805d05260dac30c86bf0766000c020840f27de1d9c3b892cb0373000c6268b2709a62e9a066c145003e03340988092819b021402e80a501260514001840f27de021400f805d037213cc5c5854f0aa228642b185a90b56566c09e869910c61afc1b38221062e0c4c9658bc516ce082406684f90e3d08863aa80090d4627ea0dcc01f0d7e017400180850d320ac20c0c17706dd05360d281b8828b1ac4354870b010b0214049805d0e0e4f640dd829f0379021600f85ad0b524e14132809303021c1c001840f0d621aa40a2846b021e0214b1089eb04462e2c460891111e605344f74145812616b40a2805d003e144c35887070d52181c39c85a70d7e435495382210446089c187807914320fccabb8790844f024c383860f0c0e1a1c2d485ad270a007c132818113d60d5400884f512bd088e02e86070d52024c3838739003e169c2d686bf028a4354953822105721a42110c05d012601fc2a78290828b007c0a28092837b000c2d38c5b191a2cd45218bec828b06048f940698bc60fca00fc093028a01743838003081e1afc2d385a90b5a16ac354801f044e13cc2868b8b21f2566c03481bd028601dc1128328837b024c0a285a90b56000c20782270a1a) (q (ReplayFast.packedGroup 6 0x2e940d88b6502b62e1c0b38c4f022e019402f806f02b216942d185a7164a04142d4882d0f461d5c0508b450b1616745fa45a998a601c403785a10b3e17b22d3cba503622d94629811700ca017c038806f0b4a168c2d0859f01361d6441785ec8b3b16942d082310582036c0168bf88b1703fc12f933313d64a7c9c286df26b5160653f858f153515160ad803d009e11442f841df8a8a077c0ed8d508a8b35940f28e7a84df09bc9af44e5869e0fda09ec629027a480a003c0f70922001a062c20711721d3c41281850fee200c06243a589ca0ce4148438187020f4403b8a768703068c1c0439194de0e4453d4381870229ec4bc866f0e9a0c7c18e8545134108d61d28234842f085c3a691d8842f28cc51591d90ea2160451382170af6288a10bc6f70b1628c43358721042e110451790af097a18cc279920310ce062c3fa87ff090a28f416786090b0a1b4c27094210b89162e2b88a288b0b139ca9a80268b0315dc515457f84ea52fa2b9c6652b51153e08881c086ff159414c41a386fe068c2a781a307af0dfc2b88a9a83470f5c0d1456f8b3e104c57486028aa3048c09681c086ff15941bf454f8aca2a422a6c56514bd068e3a681a28a97048c0a3453382e24d2a1c9c32d072508de0919504804f009c11b4379804e0de223ec02708f910f6013843c8063009c0184241804e0902291c0270a99148601385328a3f009c87e4355804e0d5209fc027027d0a9e01382a689b3009c41444d7804e1f4a208c02713fd0d96013836487db009c4a443dd804e21f21bbc02712750c860138934832b009c0ca430b804e246a17ec02711510bee0138914850b009c4874279804e218211ac02711dd05de01387148223009c3534095804e235a042c027064101fe01388568073009c01c4079804e025202dc5992061016602c83dd0f11016611a8e8c80af165caba405584f23d82025c1cf1af900ae31295aa804f009c481854b0aca153a013c91d0a3e00ac013889f12221b2446d88c10a960fb486c402b80f2016c03f8821050a199426b40278222009c015854b0a3e01e402c805500fe0f6c0bb82fb0a4619b426b402b8056191c01381110a96147c259891d1192230404286e710fe44ac439886f0ffe1d7402582fd0cfe455c48b404b87a6015a015c0270222152c48e88c1050a2444015913d07a621bc3ae804b00af4d3c48588d311b5012e2a5828512221cec28f805900aa112402583f705f5012e460805907ea491c4474027918204442a5873b004e09cc1fa8177050e185402c804b00aa015c3738877111e232432b9145065a21cc43882850f62458c3df89110b9a08b42e784531ffe44946cc8eab06ee1d54075825702be19bc185428580b6016492d4027804e2304088854b0057104443f88c90faa2442013c027005604442908284822304442a5833123ee47d413e84d90ac6247443f888f11d618d49a1885f213a4514460454f8ade23ea088c11109b3152c2c4857d127d044628f807900fe157c268811109b1152e492854f0ea2152a2a7c51f00f201fc49290b109a1152e26c851e8a8b0bfc005452380b2015433082fa8a3f015402d84a911c6147c291857b127e57442c689368a4715b4481451f8a46147c2a2856d12a5151629185850a3d148e28f85230a8a15e44a145458efe15e42b9893c8a47147c4a9893f0efe162c49b45218de2176a28fc05500b612a44714519833e569228bc6332ae64d0a289c6eb0b9d1416377874d2519138627387230de61fca20fd4bd03a6073c6a942f59f0e072479542e9a136138213cc5990df508de36b89210521083e13683bd0bc20e4a041c2e504f2083c28b92cb0a262aa44ed85c705d214142b18a790cd211d439190af286211040d2808308860fca041caa50c921b3c52b8aa1083e17742098083046d0ba628b8475041e144c55485c7123a276c96583b70e4609e42b1866914f24e343678505215e50c490e82e905ea062c3bd8aa506f20ad43248b7b040a2a842ee82368a0b15dc2824517841e15ec53445139fc209e62be961a84570ba421d80ad29ed085e2b18a24841f083c1dd82172c3208ac7f08a308457287c10783bb042e5864313866f259609e451186690ac62894901886710ca1fd43ff87e705ca12f4242822b0882305428291e7145908ae517822b147909e631382172c32083c36483bb25960edc172918d10ce1fd43ff90b71082534c8a780b7081e0bf415a814104561bd460a937c84573054304420f93b627141158fe1138a276c107822baafe085e2be82e4841f142c4e8856313b2276c31392cb139a4d0c43387f5041e272c50f912f108227542078c14841f276c4ec862705ca27349a188670fea085c28589d10e46227c96584750cd2287c25e8485041e2dec13c885712360b3c2bb89ce841f189c9a188650fce2754ae191e7041e1cf44e7421793b2142c4e8872313b64b2c13a8513139e287c28b8559139a463443388230fea085c4e584750cd211045bd89d713aa4f241154217a25e21044ea840f042e170a28bc50b2abd144e965827505ca276428589d113b6158c31387230ab227349a1857310ca272c3f384750cd256cc5bd93c88a1715c417242e79a3e14841734509820a07c2036c5b300d9141e91d929f0dee0b2a27cc4f90a52457a23bc263123d054e092923a818704740a9885508ed) (ReplayFast.packedGroup 6 0x3c940038534809301247bf400798ba01c400390670a5a14ac02f804d09e6546488b811d0dae0c04386404d80023dfc02680011efe01c4838859702d6146c02f9063000e419c0298d1101de19dc03a906c80bf001c833840108c201c48388421013641b422d80011efe03dc279859700bd026e003906700eb00047bf84ff03a6370a003c0011efe01c4838816b0b2e146c029842b08a2150c40287e904ce10b483183fd000e41b423384f70841001e28d805300e241c422880011efe05ac2cb8543100a1fa4219880b0ffa03dc00384c70bca41ca024c0ef00923442038c0011efe072485e8f2480a7014c0008f7f039214d47924053891e00047bf805320e2165ca8d81c90b223c948f5919d1535014e247852720ce124424b906d05aa370a000c1b100a614cc94f800f20e2395c0b3851b20da116c2ca8543100e1e0c41e880b022e5384871833d036a13cca8c8d1103d61bcc079800128020f2c9ac84270b7616fa037c49f20cd014e9a6915f0a4e419c8368491089e014c29285290a3631745fc84f9260600d40938e57109a002c07c806f20c6099c3f8803d0e0a1504820816500e901be15d87f30849019e27994432a31017e7bf816b06f607ba026c1c903523c92024cc5d01ee03d4074906d2046370c964829d055a0c5a00ed04104b241ca000d0730fc641b468880f3022200047e38049003a41c472b91831db204748fc40019a2241b40888265009a0194000404d8ee641b468880f30222017c23490630906013202fd06704ca017c72b806586b6481a02fd07120da3444079803b02ce1ba43a48ff903ee442482f800f0ee6344403381dd050e54546e1404da87a003e0cf8f2480031f8c3b980f31cae112c232846120e2418ca8c81670906000420d8369017e16bc0078287165e43ec1268ff8803b1f8c07981110896042c129804920e2059c8c187a7058a1a4c76c8dc300a2419c7fc82e100390126225846508d2419c83183ff0906105a01fc16d08be09649d68104800b00fc5e18049000a076c5c34049833e2e92020c6f30aa500fe00281cf170d00160b1803f02a62e9408b80051882017c2d0929f0a3601043f58303188a149c62784fb261a057a020c03f02a62e9408b8005188201042d285a30fbe057c6278527188a014c04d403f978600fc62790bd03922e9201fc03f26062d940028c4100be115c27d80c30fbe1f6c403878b0a7e4fdc28d8535174900fe01f8597189d00fe5868bf906263162002c0651896001401f8599178500fe629929f000a4c0c5b2803d007e30440328c4b01f2095c0378595189d00160328c4b007e30442d0859f000a2074629825708ba19cc2f5400598a6202c002929f0a364c0c5b2803d007e30440328c4b01f2017c12b845d00de150c6274005807e304402f8bc300921e5c002404980ca312c2d187ed0092457c28d852728923112024c7ed26062d945e1803d00ca312c01f8c1100be168c2d08c4f08b601346228049086230a428d936a809b01946258c4f08b6207402693030142146c9b58071185102866278b65174a045c60390e2809b0194625815323f642f429a8bc31852313c28d859b08b60134406881b00e304146294065961a0194627846717f213e401a850f08410196233803f1822017c05b8bc301ea0194038930316ca02840b98c2904aa0124622944309e6165c9ee845f18a5012612a80f500a61144024915b1612146c3c3853b02ae044c09a40498b461684228804881434c0c03c90dd02120702038c03d00762d94592816f021201e2032c245011e022c05b8bc308ce00fc60885a50b4643740a8815526062e940168113024e146c5b28065007a30a44678c5317ea117c02880710e6e2d140508756816f119c01f8c1100be16942d18171125e054c0868245174a4a7c91d93030a3600b4089812716ca00f40328c29119e314c5fa845f00a201c45a280eb014221b2038c5a528c6220c6224065848a314c5b2802d0a36119c58685a30b42117c082882d105e1fa4867843102ba31145ef8515057d00fe01f80cf18b1013602f8542807f019401f804d0a362f0c6258c4f0b36116c07b8c4f1786017c4048542809b01945e1804d168a055c09281c5174901360268b2500ca2f0c0518631187a055c09281c7174901369c1806502ae02dca37403f80ca2f0c0b48c29189611a4629817501ee017c2d285a304b2117401f8bdf04c201e43ce8107168a2c94026803b263a026403788310ead00fe12c803f00de4ef49c18ba516ca12bc0ae406582d230a40768c4f08d205dc0388c5303fe09845ef915f007e16842cf806500de21ec3f740ed821605c40b48c291896017c2d285a108b60664123807917ea0914130805118a62f7c082803f105a20cc40d80750f4619640768231164a2d1416092aa8333116c0b885a30b4211846298c45020a515c4164169961a05cc13282d282c74c0c5b2415f88ae030a0aec5a50b3e0d0c10641058b42167c12c845f0bd9030e2d1859f09f6106204dc759013606d4592407184ba05da037c527188a014c02f806508a64b02032c5a30b42146c2938c4508a610c202fc05f178605745c3816316ca04740b48c2902d6313c0388159161a168c2d0859f2706030c975851b09e61444622939d1881017e02f8153170e056c0cc8b6480bf017c614816502be2d949818b8680bf))))) (q (q (q (ReplayFast.packedGroup 6 0x5b414983450ea21bf4381870709be4d94100816f02ee029ca318127053e0c52093cb6906760fdc6de812b024e1d7a0b7c05f02de020a0bbc4bf04021a84090816f89a20eac85741218676048409581c082db0d1423a86a109a1047e17a81d503c23c0a084c05f0ea903f602f811f01f64c0c0e0940b076205b41558b6901fa1d5417a40fd821203f4a3480a30196140ca26416d823e03ec98181c128d2562a079c40b09de03ca073c05f153102ee02f8a8e81330264073876f017505a602f840882cb017c24c8aac82c7017c541415d82e60d9a02fc05f02c605740b4416382c61d340b2416382ee05920aec15d0aca159c538857114dd05760b7815d0c761d4c36d856500be27420aec16f0aca2a340b781992a8205b40d1856502c6199c53e8a4d145212f438e826d02ba06d452f95b108de070c5448a91170621cc239415d897a159446a8a91038a21cc3fa873d1516052454491e5081e121c147815c838b159446a84731521058e0b781992a8205b42b2816309a629f451488d51522192caac8843213a11ca0b1c16f033255042b281b502c629320dac5650c9a297a0b1c4cf0aca068c0e2831d0a9a017c51489d104da0f540da837f02c61d3485f41c58aca297c2b281c504da28a20e2c565096a0dfc0e1c46f0c56159410b874d00be1c742b789d102c618fc36d419982de0fac0cc8164836b18dc25b8c1f0ca506660d1831f0aca1d340a3416f8ae205ba0bbc6db0c0a475a0b7c16d14fe016c46a858714c1016e2c48a9a80ab01542cb805a82db05b42b28583150d05b62b2805f02da15ac4e8416d8ad6146c2b28939151a15d454880090a0905ae08b8a3882d3068c4b4416785f2111a083c55b08210416083810481b311d406c415f87da04be1fb80fa812754bc0c8827880ef1bc42b9405f8ace05943a686ef0da2068c03b805f025e058c2b28747012625f2097c57102bd03162b6897680bf057c0b281a3018a017c2b6959112ed03160b285650e9a031400581a314520c7c1f58666818b068c2b28a29063e0fac18e405f80ee057c0b2874d018a484c5298a7500be2a72062c71b00ee05940628a4914a2288436784dd063e0fac4ce8a55025e280a062c71b0aaa01dc0af8165172618dc238816707a20c7c1c080c513521b3c26e8a0d04d60fac54f864f08f1059e516805f144901de0af857102ca1d3485f8565067a01dc54686b90a09057e0b2874d0dde068c19e897f149e29c431b8565150e059c549807702be42fc54b8a9507a216843248a2b04da44820b3c565150e059452781a312fe2e4c10380c50e9e0f440c38a2a82cb0f5c0b2954082bf18fc0af9443232905962b2815a82c71594544415f8bb24e048944077834601dc3a991df0ace084c00a8b1708d2087a0aed3611411003600685d482b715c42be8a9082a716042bb857d150905262ee90b9108a00aa00bc0171d1235e40f18f6a828f0c74333800a826f00cc016812d00fd02063938080826b0f8c50041318cd649c4010411d81fe08a40fe411b83ce075474c4117842e266a089c01113a1043616686cc821707440e38d62802f005c0e582208213502c18892c8820f0fbc12d4105826226b207bc1cf197503661f480d900fd017e103805e81eb184430e40f388f600e2077c27923ed03b608787b281d7013c01e862c81d3077c0f381e903c23512067c137085102fe7008f1509f63c42037c1b500dd02de0be8ab480df01bc050c19107d901be13b806f2a6601943aa84770ad1021637890ca80cb1bbc0a082b5243209dc05080b70766067c13b82b5243205040a4806f2a66028405b83b3032202fc21c80652292407c3a194a50e061c941a68707010a15a410a84f309960ac414586a1068a473425d91ff01a61b9426185b3019e030c08d88ed0dd9033e6ab8ccb1d5e0bdc76940c3a962074c0e78d2a817f050415a921900de028405b827707661c940c885690daa0a44280870e810b1c940c8818d0ad2021436a8290816f0e9c19c833125e60d7c047945929da0704286814681431a6c919405780ae53f47c1409b8bae1582049c3db0529022e38e85e880f31c8c2c24075845642ba038c7210a0d01be392864280cf022c29c405f8c5e024a029c7250749012615a84fc803b1c041a4400f82a60ebc19c923a800f05440aa84eb024e0dba000c0070092067c00080711db1001e02f800f009a41c42ca906d000e112c228806f2035001e0269071001e165483681030b2e3dfc000861b1db2001c72b815b007a013c02984f32a32119c16c801d2036510c1fe875b091e582c8334053809a41c4007859520da46fc2cb8f7f0002186c76c8067091e127c25090670a6201d4219842d04ce17241fe906305d24e9c0ed863900a63c9203ac0011db2001c72b811502b60d1a033c0011db208a4038401d88ce091400e817d00f1003e026907100ce419c0038e5700023b640078f7f03863c9415781cd20be1dec00580750a89003e007806720ce013483880071cae000476c854503ae00743718dc280cf026c003804d00ce013483880011db2001c72b811521c6117c839409b809a000430d40758492093c7fc8b571f8d01c60ed8f24809b000476c804d2872017e000951080a7000476c8c5d04524ddc250838703ce417a026c1cf1efd001e0d88f7f034a3c9400081c31db100060008f7f0392) (ReplayFast.packedGroup 6 0xaf401283f7073623f401d837d0ea2019c02781330b5e03c412b814306b20d5c16f949f0b8a1f1c0a6809f2559003602486fd020e01a41c4838b0e461c0c3838185035615740c7819106ce0f0c1878027258e0c9c0368751001a049c184948f035a179c160866b02d6562c1ed839b072a188c0339167293e21a4217872f01b900360d5855d0352064402486fd0e46063c013806d0ea201a40d2870707161c0c1b392c70786041c09b80830e82009c1c58367001a16d4184840d02060d52006c33307160d9c013830f02d2028c267840d001a0d54174810302f6030c27d841e81470e2c1b383890146523c256817b0b66165c1e740a387e60e2c1b3833d0146035c08c843506a9028e02a85b3119a028c1cd80670b8a103c4ba810d0a2e25da051c05509860b7c0bd80c300320f3c29e8257114a0a6a041c7510e4601241c5870306ce01a437e958b094a19ac26780e301060b9a036c7070dfa1c8c024838b0e060d9c963810700d204241fb8b6900da015c2068355099a059a036c127014500be0178033037101a637e8049020e02c438186fd00920e2c01b8723005e009c01983670aba06c48b686e3097e06dc99582a70e3207e403681df00d20fda058c0490716142437184bf036e067c1f680b1016b0fcc03f827f016902c6036872300920e2c381836703bd020e058810880db1c8c024838b0e060d9c37e83db24a62da43a884a500d9017e02f808280e7017c039412b80be142a093c05f0991048e02f84488243017c172411580be171a088c05f1541043602f898681f3017c52b40f780be26aa079c05f15d5037e02f8aa481bb017c57840cb80be29a2060c05f155902f602f8aa8816f017c2b4406780be191202ec05f14f1012602e80490e461bf438180b707420e741cf803107860ae41b583cd0ab6030405e805f0dfa1c0c3a8866905160d14149959f080a191403381f4817b1c0c39180b702ba030405e805d00920e8415e839d0786156c37e836b073e58dc95a87c1032e56fc1a291cc81831c8c02e8049016e0e741d0870302ba02f415e86fd06d6059c93b86a101c102f60db8048816f135c02e40b1894a16ca053c24d04a636240e58e9a814b15ec2bb8a5c809f014402784e3039239ca050c0bd039203da02ec05f0e061bf439187070092158c11b83d9050e1a841a280a701421b0427384ef082a0de40528ab528660e348f984e900ba108495b80b1048a0c2c0db81bf01f604cc16f9539004a0fcc14582c10dca130c9898763027219cc41e8546814b02842ae805f02fa056404787230142139c20a87030dfa029c02483450e0e158c11b83d9050e03ec1fb83f30ea20b0414582bd004a1014372814d05da4f8497b80b10266089412b92d7098a130c98940a180921a8439183c3157602840be8173035656940c040a180be01241ec87030dfa0d142b18723078602843bc86a106ce50cc8f9951f0c2611d40a791ab276a06cc0d383f305850286053842080bb2ad4a1982028093017c38186fd0e460284041804909ce157420e805d0285012638186fd01421c1c05280490d421c8c1e190cd00be54d4053828b068a1a843918083016e04b42af91fb2722248c18492f70976037205bc15d0285029e39184ed0705029602f80490ea9028e7bb81cf1d9d027e22e845f013d0126024819107da012635080a70ea21c8c37e87030e0e0124091812d0596028c86685508147017c04183450d421c8c051867d0d0604441ba956506a1028e02f802d0066020c1a286a10cde0e8c06080a307ea08cc82c905d20b63b3c727845b01f2095c255804f007a4ab42d7939b2366158c21440a38e460d7406540498d42029c0528661009200bc05195610195028e1548049014a1984090872301461a0c05b855f0525028e93e8661014e06f499a82f326e2097c5a680a2816f0d14350851f0a9d028e39183c30406097ca19920702fa15740e0404980be0484052866101060d143a887230dfa0cec1e182b9019e13b407991df00720a4c9cd868307ee45d40518b690091029602f812101060d1405387510cde1c8c37e87030e0e0fd4119905920ba416c22d8115202e03e412b80b706760f0c1b584ed083a3b3c027816101be51340de84230a6e029482a40df8cde197c32d86df22e63fcc82b85cb121a568205bd05d20b20d143508037005e02dc093865f0cb6037c1d484451b7a3fcc0869057092626da093c1bd0196108c9b88048816f00bc82e901704ae416407c905b08b60d14350866f050e18f4a26836d056e084432d80df016e05e486596210dc20b7c727810d044d045602f875107ea020c383823320b6029c82c8121068a1a8439191f30cfa1a0c28f8111298205cc1498e4f1eee3b3c1ee81150b36101c9a8918520a9048635080a7093a0994093812104ea09ea093c05f014e12748f98173068a044404187510e461bf4381812d024e0fd41a841278c3e183416d835082430994350872306760f0c2768379007209fc18d40a780be1a040b68751014e020c1b183fb09ad029e0538751097e1c0c37e8723083a1a0433d816d05260d140938b6907ee3b3c09083c30aba03f2090c3f716d21c8c100833b024204ac1b98f2103ae36f2093c0a70ea212fc38186fd0e461074340867b02da0a4c1b1828305020fec0c9803909da0f0c1d58350814f1a8434087230cf6)) (q (ReplayFast.packedGroup 6 0xfb42b88577061a03ca00dd4590dde1c9400980090d721c0400e934d003650e40bf823500d601fc02784b92be20cdc19c9215048208bc4e5400f80fa001c04f82c1009a003c09980d307420644056940b00ca06b40278055002602da007c00705821c940269303001e502c394802d03820e7435c84cb0046015c42c805500d229c2011c02d0996008c02bd4e5016d008e85082ee801f1bbc392800f0daa014c0ae80b8801f4c0c00386ef0e4a0134011839d0d720e8402b808100aa003c53882ef214201a605f81c900d23d8a040c0810a56133cad280b681032b7c8694057858205540ab8091011e00d4019823b25ee2b7c007c4a9001d008e05083ed016d003e02a808114c1001e00780070192015c8fd8191016e049437780b8800f003c16086ef000e008c010c4a523d5001e0169431004203843568089000d00b60aa8157011200b2007c2c1001e03fc0db924e801f067c0d781b7001d027e026801100da02da03fceb7035a0794a1d407da16201f403f8a610b1a29fa03fc07d2162029203ed25f0dde1d0c30290b107b60134131807f01b6037405e822d0152144ca41842b17d6027c0688a632332138410e807c813f0134168809f0f5903762bd8a0481b7484c2bd8a64817b0bfc13186ef0e86181485880a9290602f4068824b2332298a05ed0b116161c2c2bd86d314c502a6413809f8eba15ec06595a314b501fe92f86ef0e861854302921321620f6c160804d14c22a5450580d1045a027c3d785e7079a01fc87a84cf00c6367204fc79928a6466410c80a923e901f6160831d009a051c00585870bdd01be02f809e804b079c012406180fa039a026c04d0ae22a5a026ca8d0ac6013453b405987e20f34333404d80b228c40268a81017a2a5c2b8857d0af62a345558a67215e50c40c283db2a462614a1883db215e061437b84f3017a295446289d900f22d5445e4059952e56ec201404d8aee2a5a021c18700860eec19585f70bea0e648b89496807b0f3403740198dee1d2c335943101fa47ac06d40178dee50c43a5807f01b6544c02687070dee50c43a5807f262a03f406e8019002e028409040198cd6185430280fd262a489c5aa90f5217a006401e86af00b2074c104403d941a0b745084017aa26013438386f728621d2c03f8721262a03f406e866b0c2a181400e80e3075a43d485e86c103e6005c061801901b2018412c803d232a107c22c80e500b2283450885dd138503960f682b281c750c402f857b0ae2297a026c6f70e9603f433581a902824a4498290dd0099036e06d8f7703d235ea03fd2d700fd03760d286ba80ff01fc080814081b70754a9f40d9861252d41a080c281af0b8ca0540cf9d560b246a840af8af6267a04cc587150d013698a94310dee545a020c6af026a2662016c02d01b500ee86e90bd15be126a00dc70702fe45b434780d70a1207c4a2c943901ca033c36b800b0ba2006c16089e901ea08e400a804d16d213e483c907d1a263b7422e825700760a3c1058a1102964c4a00dc17f22da1c1c06781f10a12035c00d9513002a05fc8b694390a120134082800b20fa344c6e48257051e026200dc00b011a006c008820b015e0134020828f05fa2da43578745028225ba06bc70701ae06dc02640d78e0e033c37f80d72aee0edc1a7819f06ee0a141a540d787ee067c88240cf8d42543a05ac1092a3e0002059c11b090102c60cf94fa80db064403640a9831a10f2053c319230d028e26c80b680df56b403740a1832202da04fc12b13a1025e4a6918c8107081434e407f82620502034d4b31c21015e059810b1dee02cc08581dd1aed013e0cd80e6804300848f583b48097177451e912d11a50126387800d0e1100c650f80f8804b0794025402184fa48a2006c00d00d201241c487230dfa1c0c38380250ea2041c09b94e707a600c420e80210d82157407d8741009e015c1ad82a10381015e1e9954d21a9013e391874127c2094405a90ed290d008638186fd00921c8c383802500d2003408381370ac600c420e83d329ce0a1c1c5833d07860c3c1df85612a6a0ccc0d4802700420ad4ac591090ef60fcc09f844b081a3704027817b0b2e16541e7404f83e6130416f8a7102f6030c00c84fb083e510c027812916ba03ac28e8cc8809f029c79e403189be13d449140258e0e012400680690e461bf43818107026e009426f84f5258d0096a7381090e46041c1ae823307f60f4c20e8025061e15840d48021056a048ca2280a900ae111a012c55d01f500362b180490dfa01a43918703001a0c841b5841d00da00943a8812e804b00c40df804906ae003403686fd020e15843818109004a13c426785c5094a027c1f940258092042401881bf06ae0d64006806d009e1c0c37e872306420dac20e810700d20e24383802500ce03ec1cd82bc804b130416f85af0b82527c2e28605054a033cac5808d08960c942618055004a05341e240318092003403687030dfa1c8c190836b083a00c4083806907120e2c04181c106b603ec05082bd004a050c0af83f3073623f4175837d0ea20b04101813300ce01fc14785c5012e27b40a68306813f133c03380d881074b2415e406d87920fb2027c7030dfa0124391800d06420dac20e8069024e013c0df8142809f012409387030dfa1c8c006832106d61074083806907120e2c38380fb0142) (q (ReplayFast.packedGroup 6 0x274137403b8ac600ac39d80210076123c25b944b190a010c2bc8a70808712dc237802d0c96189c901912f10ce1fd43ff8881108212248a78289081e15f45498c1512fd00ee2b1804314e2296c01d857514d900ee39d8021215e51fc9ca83f7007602ca021c73b005600b4363920310be4274021805100aa11045b4889d0121015650295cf14450146a3f82231409013602f807280871cec0a940378b6e1a44384402d81ce00b42be80c0805b1cec00380c101ce00b42bb8162805b00b4021800f006e0fcc857818b0882158c27386f70e4200ac1b2805d01be01f40a4843b2886044403c86d30c8208f43b6404381ce15c405d4037a86200b6065857b01cd00ae01580f880270f4c009402b809a28840158975005a2924363886b140500b65278571005900ae0158055149900ae01585631406013451089c900a229240218a4d149e1b2431383df0aee4844525818509ce56942bd8a4680571b5c5aa802b0d8200dc52c8055149a0e145258577149d00ae52880510022292401b8a5900aa293439086d70dde0a441998335140600ac5298a4f0aee51dc525843f031e0b5a02ac571149d00ae028803714b2013451086eb0fa2293400795a3225a00aa028c037007a2962026c03714b2001c01e40378afa293a016c5631499004e139801b00260adc10d9221009a148c016823f07ee0152016c6d700ae00b41aa870f010a0f1a017c037005d00c6033809a801f003c35580a2801f027c03184b30cd24e34ad2800f0d4a12943bd803108ea547c28c95a5007a001c259805f0342073c29a8ed70ce606b2018c4b300c600f40038669271a158cad281a90a321a94252877b098642a423a959f28860694262951f091e1cec2aa851b0e024b1c8fd8087060a1154601805f0b6a164c40c8bef0ece1b640288ff4801f018c01e84b30cd24e342b195a50352062c23a951f2a6a567c39180a50d6a12943bd803108fa07ec10082b50652527c007403180c6027c05286b5215212cc334938d2b4a12943bd83db064e00f40038563034a061423a951f0a32002429a8031001a060c02f807f0ce204545158559241500c601e8009000e12cc25e80310b69029639186ef0521027e377803d00c612cc2b186d7014611d4a9a959f28861c8c01382cf013d028e01e86b309ce027e004804881330614908406380c600f204ac021000102465538223141d01be1dd806e811303a407d80ff219a543c9a380892952247a047c08f1e56076c76e408f83c22cb47954089ab4a0472012c089004a35440e98e8c811b017c0004089804a07540f48d46810f0bb43944081896202b4253407d89ce55149b240078cde001a01dc66f007501ce33780b4809b029c0264071a3760132035c66f0909000e001804c80d3198c02640678bbe0132032c28d00990166151804c808b011402640578df2013202ad5510099014e1ae804c809f0d4c026403d9fc2013201ad1df009900ce88d804c805b1f0402640238aae0132010c66f0211007632f804c803718f402640178c720132009c3110099003e337806680171a3c0264007801e002c00389a50ae2269a007c3f1001d002e4dc8191001603bc18e400b8016064407780071372259c00389b9134e03dc4ce800b00da265c0c8856304f226841f08577135213844d1400b937202dc00d8017009a002c00980110042008c0db801c804704cc06981ab015a008c02a804e80431bbc36a805323f202e200dc0b7079a062413b8065007a06a406381bb28160a141d9932b057a1ab4aa7889b00722fe492440178036199a007c9b9000e1bbc3a589a70cd202ba003c2c1000e0c7400781910dde005c051834e802f0b04003831d001e5114ad69291031205441e68287065e0c241c781a50142035406c80c309e60f049f6813a801f001c1609291063a06240a8807d2b5a0f3402686ef0e4a52148fb90a5033a0af435680d7038253b4009854a800f003c160803d009a001c17f801712fa0b0400dc5710bcd005e00b800f036e0fb200bc19f001f013400382ff00fa0b0437780170e82003c00d80210bce00b4019857112fa065403384e10aee25ea019c72507da0ecc05b86d505f60a42016c3a1009a1ae416085e70dde00b4ad286ab009100b62b8805880430f3413b801b00ca06a41d9401b801e001c00b807d0e820b0419b83a7073a0ce404a802100ca502c00d402180fa1d0419b8339012a0e9c36095a5073a013417f82c112fa006ca0581c12606013405b85831476051200dc2bd17ee12b2007c04d000e005c03e82ff058200841d3839d07da00b400d83390e4a0194a0582bd001e13d2016c09914c10086026800705fe005c0168021003647dc0d48064805b25fc530952f0131008602682ff074200848fb897e80430e8402682ff23ee006e2bd8976802f135c37784a5009a001c17f82c10042006c1e68017249500862f380c512f9006e160801b00664c54121401b8036001c010802c80670cdc1409260805b006c0038025019d008604381cd03a20b1c6a4401b85821bbc01080fa801f1c0427c400780fa0b0439280070e82003ca2c801b253e48ec038883b18ca14cc01a803309d60c4c36a808d0476542440b844500e612b200dc00f036e013403e809f000e003c160803d0036007600e80239d6e01fc0f281db0112368c8ff8f0c803b1bbc027819f0a42) (ReplayFast.packedGroup 5 0x640078007145500662b88005800a2a1c007802d000a002408986c90022001c514847f005600a4504918d10be135443387ff0fea12f431383df10d60e4c92185fb0c02556404b80490911003e0078005003200441c840198032003c53d86d5000a2a442c18a850a9200845954019805a001400c86c90b12274200cc02d000a17fc2c48a08801f13cc004c0b7000b00ec0218005000e064454d8a6b215e15dc5424005808600ec2b1802b005a00140108a9b14d629ecad1847510ca1f9c0048aa700962a8c2bb8a8509ce0cfc026809516aa0592004ca7b1536110421b86f1150a479c55186d3006d00160218563000a296c23a8669144a29c4391802b005a562c1ed8009088242bc53a818b009629cc2708327041e25e42218b7b00ea0de2004c563000a29c42bb8a6c800b010c0158563000a017c00c802d14460ef44bb944b0c4e4d0c1db800f00123214a9280548013010c530944b005a189c9a1800f007e297400480550a7631fa01fc00d00560b5c5aa81a514c6020c1b04019805a189c9a188670fea1b5c007866900d61bbc858800d00320b3c03c40198dde0172002c02b005a1ccc43387ff0fea003c02185630c4e001451581171446193c22686690cea25c40358c150aee18242208a26800b1bbc015802d0e66217c26a88670ffe1fd40078005289642a4252800d07b6015a002c0430dde00ac0168627001e1ccc43387f529c6217c26a87ff003217f42fc8c850d3e001424481d90cea00341ed86b901e230cc2528c7f11c200fa00cc0430dde00ac016873300a20f6c252805509ce53ec05880190abe547a028c0430dde00ac016873310be135443387ff0fea003c02890a9001a015e02b81852b4a42bc355805d80121c3a02bc627108e0e5c24685fb0c0209c4ab381d880a300b4399885f09aa003c02a8051030a490c502405590ca00b43638a5d09b6022c5024051805a1ccc42f84d510ce1ffc3fa862705ae54744e5846d118a228c9409353091217ec0ec86750093095c4b040438076158c015848f2896014425b846f0c9a00b4313912f2686219c3fa87ff108212248a7840f0086001c0108aa3190a22041448c151311010e028802d027a189c9a188670ffe453c12b87f51082103c25b846f091244bc2bd8a9b152628ac37786d3182a010c02481270d720012028c46f0c9a00b4313871714e229ec0038a2500a2025c17886950d8a1564421876114e609b45aa897880a32894016862700aa219c3ff8051229d01568c688d30e5e15645398b5502d1014612b84b708de00b431387f51082122422c80430b3e16842d1841929e61f92021c46f0c9a189c38b95551102)))) (q (q (ReplayFast.packedGroup 4 0x67c426817100ca00a405b80210ac100a636a8366804f0054008849b004e02dc2a4915e804f0054008849b000a008c0ba849521ba00c200ac027005211ac9a68015273e00b498190bd038100b6014846b2036009c00a8549269a1bcc15e80250612003c05b80a109ce139402f4029804e00b403d8028805b0a5c01386f3000a008c1b386ab0a5e118c268810f0de6001435586d70daa14bc016860b006646d2016c0b7067e1584050808c80531cfc4e38712804f003c0b340218e461aac35984e70771007e00783f6803b003c5354013801e26b2008c021001e4d8c00780e70026274c3648a9b0022158c538801f003a024c2518061008e44fc54a401f801e2a6c3738a0a803b003c00989d314560cac09080e70d92447c54d4013801e0044a818a2b0dae2a6c073800507ce158c53886c70032137c0098327003e25fa008c00f153600442c78a7e8023003c54d80210e46001427380270de610442c88a61003a42bc008843b0101009e0078a9b134e0fbc07389d3004e212c5154027801e008454d947f2a6d0086543800f00b500660078152802315740c78026801f001401e4009800a00f448f4007800a011400b801d00e203b40344005805a00ac0078007001200440028019004201bc4e981870d92496442f881109aa122c1ef8a0a8043) (ReplayFast.packedGroup 3 0x4e548578839015a0c8a003c0090ac6004400b857d000a51fc027802b000e00ba00bc0110afa00140048563002211d41b8801728fe00bc0154009816e0f94004402f802a009c319934310ca1f9c01491e70041006e00283d3003615fc0dd802e801f003c0b2403d801e2da201dc00f02b500de0078aa68067003c50a4031801e0fe2016c00f146900a60078a84804f003c0604025801e2772011c00f131100860078aa2802b003c53d400b801e002c0cf81b70042022414c800f07da0fda005c00f004200540028023004a02248f1800a8047008c2b18021003e02840554023804202dc51d8008804300540028023004e)) (q (ReplayFast.packedGroup 2 0x4c01c80cd00ee061401b90af115e00a2004c01d000e00ac0028027002218cc8c688670fea158c3d48015081e104c01a8020800f009c3638563002900060058007003e002400090af2b4a023c08f84ef26dd00060028007001211d4391801700a600440d580010afa003a00bc0070012004402080310032) (q (ReplayFast.packedGroup 1 0x262001c0110aee00a2000c005001211d4000800d0e46009c036802d00564634432885f0f7e1354019832d10d6008c001805907a6014c00d8269110a) (ReplayFast.packedGroup 0 0x442be80110076001c01580270c6600040128009000651fc857802d007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33458 : (runProg 6 (evenMask 217) (s33458,get4 s33458 0) p33458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,Z7606,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6422,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),Z7056,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z164 68),Z4150,Z7803,(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,⟨Z2899,(R Z7186 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1195,(R Z5842 u112 112),Z1195,Z1195⟩,⟨(R u110 Z2163 110),Z6824,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u124 Z3090 124),(R Z7305 u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5121 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),Z6182,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2413 47),Z6940,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3412,Z7455,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7650 u116 116),(R u65 Z21 65)⟩,⟨Z913,(R (R (R Z5509 u32 32) u96 96) u102 102),Z913,Z913⟩,⟨(R Z1760 u102 102),Z6474,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u117 Z2752 117),Z7083,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4268 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1108,(R (R Z5641 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2013,Z6725,Z2013,Z2013⟩,⟨(R u57 Z2928 57),Z7207,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4466 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),Z5982,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2198,(R Z6872 u116 116),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7353,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5237 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1476,Z6246,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6971,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R (R Z7488 u64 64) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R Z7696 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),Z5565,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1808,Z6537,Z1808,Z1808⟩,⟨(R u117 Z2786 117),(R Z7116 u116 116),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1129,(R (R Z5692 u102 102) u112 112),Z1129,Z1129⟩,⟨Z2047,Z6751,Z2047,Z2047⟩,⟨(R u121 Z2944 121),Z7233,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z476,Z4634,Z476,Z476⟩,⟨Z1300,Z6050,Z1300,Z1300⟩,⟨(R Z2266 u60 60),(R Z6899 u116 116),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3246,Z7400,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z699 78),(R Z5317 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6306,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2608 u116 116),Z6996,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3577,Z7522,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3874,Z7742,(R u4 Z146 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z6578,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2836 117),Z7153,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4427 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1161,Z5778,Z1161,Z1161⟩,⟨(R u121 Z2115 121),Z6785,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2982 121),Z7266,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4704,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,Z6122,Z1335,Z1335⟩,⟨(R Z2347 u111 111),Z6918,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3341,Z7428,Z3341,Z3341⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z5356 u102 102) u112 112),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1566,Z6362,Z1566,Z1566⟩,⟨Z2670,(R Z7029 u116 116),Z2670,Z2670⟩,⟨Z3635,Z7568,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R Z7625 u116 116),(R u1 Z8 1)⟩,⟨Z885,(R (R (R Z5435 u32 32) u91 91) u96 96),Z885,Z885⟩,⟨(R u65 Z1700 65),(R Z6442 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2739 117),(R Z7066 u116 116),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z168 68),Z4188,(R (R Z7817 u64 64) u116 116),(R u68 Z168 68)⟩,⟨Z1079,(R (R Z5626 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z1948 u46 46),(R Z6672 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2907 u116 116),Z7191,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4447 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),Z5862,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u110 Z2173 110),(R Z6837 u116 116),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7330 u116 116),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5126 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1435 124),Z6194,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6946,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3418,Z7461,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,Z7662,(R u65 Z25 65)⟩,⟨Z917,(R (R Z5513 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1764 u102 102),Z6493,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2756 53),(R Z7094 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4282,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R (R Z5648 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2025 u111 111),Z6731,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),Z7216,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4528 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5994,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R (R Z6883 u64 64) u116 116),Z2225,Z2225⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7368 u116 116),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5241 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1487,Z6258,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6975,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3506,Z7496,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R Z7710 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5588 u32 32) u96 96) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,Z6544,Z1816,Z1816⟩,⟨(R u53 Z2807 53),Z7123,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4372 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1135,(R Z5718 u112 112),Z1135,Z1135⟩,⟨Z2056,Z6757,Z2056,Z2056⟩,⟨(R u57 Z2953 57),Z7240,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4653 u112 112),Z493,Z493⟩,⟨Z1309,Z6070,Z1309,Z1309⟩,⟨(R u124 Z2271 124),Z6904,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3261 u111 111),(R Z7409 u116 116),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u78 Z1532 78),Z6316,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2613,(R Z7008 u64 64),Z2613,Z2613⟩,⟨Z3585,(R Z7538 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,Z7754,(R u4 Z152 4)⟩,⟨Z1023,(R (R Z5606 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z6602,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2846 117),(R Z7165 u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4431 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1166,(R Z5789 u112 112),Z1166,Z1166⟩,⟨(R u121 Z2123 121),(R Z6792 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z7273,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5075 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,Z6134,Z1339,Z1339⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6925,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨Z3355,Z7434,Z3355,Z3355⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5369,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u15 Z1570 15),Z6382,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2679,Z7038,Z2679,Z2679⟩,⟨Z3642,(R Z7576 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7637,(R u1 Z12 1)⟩,⟨Z891,(R (R (R Z5439 u32 32) u91 91) u96 96),Z891,Z891⟩,⟨Z1724,Z6453,Z1724,Z1724⟩,⟨(R u117 Z2743 117),Z7070,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4214,(R (R Z7832 u64 64) u116 116),(R u68 Z172 68)⟩,⟨Z1093,(R (R Z5631 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u47 Z1982 47),Z6713,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2911 u116 116),Z7195,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z384,(R (R Z4452 u32 32) u96 96),Z384,Z384⟩,⟨Z1212,Z5923,Z1212,Z1212⟩,⟨Z2177,(R Z6847 u64 64),Z2177,Z2177⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7335,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z5148,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1450,Z6210,Z1450,Z1450⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6954,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3430,Z7468,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,Z7673,(R u65 Z30 65)⟩,⟨Z940,(R (R Z5517 u32 32) u96 96),Z940,Z940⟩,⟨Z1789,Z6506,Z1789,Z1789⟩,⟨(R u53 Z2760 53),(R Z7105 u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4291,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1120,(R Z5657 u102 102),Z1120,Z1120⟩,⟨(R Z2029 u111 111),Z6740,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2936 121),(R Z7225 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4576,Z440,Z440⟩,⟨(R u121 Z1268 121),Z6010,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u111 111),Z6887,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3183 u46 46),Z7383,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5251 u102 102) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1497,Z6270,Z1497,Z1497⟩,⟨Z2576,(R Z6981 u64 64),Z2576,Z2576⟩,⟨Z3540,Z7503,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R Z7725 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z6550,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),Z7129,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4398,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1150,Z5731,Z1150,Z1150⟩,⟨(R (R Z2078 u102 102) u112 112),Z6764,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7250,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4669 u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1316,(R Z6094 u116 116),Z1316,Z1316⟩,⟨(R u124 Z2284 124),Z6908,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3295 124),Z7414,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5344 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1536 78),Z6330,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2658,(R Z7015 u64 64),Z2658,Z2658⟩,⟨Z3593,Z7547,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,(R Z7762 u64 64),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R Z6626 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2875,Z7174,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4435 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,(R Z5800 u112 112),Z1176,Z1176⟩,⟨Z2131,(R Z6805 u64 64),Z2131,Z2131⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7285 u116 116),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5102 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,Z6150,Z1349,Z1349⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6931 u64 64),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3375,Z7439,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5384,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1594,Z6402,Z1594,Z1594⟩,⟨(R Z2692 u60 60),Z7043,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3651,(R Z7586 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,Z7644,(R u1 Z16 1)⟩,⟨Z899,(R Z5472 u91 91),Z899,Z899⟩,⟨Z1736,Z6462,Z1736,Z1736⟩,⟨(R u117 Z2748 117),Z7076,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4261 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1103,Z1103⟩,⟨Z2000,Z6719,Z2000,Z2000⟩,⟨(R u57 Z2918 57),(R Z7201 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4461 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1224,Z5966,Z1224,Z1224⟩,⟨Z2186,(R Z6862 u64 64),Z2186,Z2186⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1472,Z6234,Z1472,Z1472⟩,⟨(R u47 Z2463 47),Z6962,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3488,(R Z7477 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7681 u64 64),(R u65 Z34 65)⟩,⟨Z956,(R (R Z5525 u102 102) u112 112),Z956,Z956⟩,⟨Z1799,(R Z6526 u116 116),Z1799,Z1799⟩,⟨(R u117 Z2780 117),Z7110,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z244,Z4309,Z244,Z244⟩,⟨Z1125,(R (R Z5687 u102 102) u112 112),Z1125,Z1125⟩,⟨Z2038,(R Z6747 u64 64),Z2038,Z2038⟩,⟨(R u121 Z2940 121),Z7229,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z465 u14 14),Z4602,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1280 121),Z6034,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,⟨Z3206,(R Z7391 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z695 78),Z5264,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1505,(R Z6292 u64 64),Z1505,Z1505⟩,⟨Z2585,(R Z6990 u116 116),Z2585,Z2585⟩,⟨Z3550,(R Z7511 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,Z7735,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),(R Z6565 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),(R Z7143 u116 116),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z323,(R (R (R Z4423 u32 32) u96 96) u102 102),Z323,Z323⟩,⟨Z1156,Z5743,Z1156,Z1156⟩,⟨(R (R Z2082 u102 102) u112 112),Z6780,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u121 Z2977 121),(R Z7256 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,Z4690,Z546,Z546⟩,⟨Z1326,Z6110,Z1326,Z1326⟩,⟨(R Z2320 u46 46),Z6912,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,Z7423,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5348 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1548 u96 96),Z6350,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2663 u116 116),(R Z7021 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3603,(R Z7559 u116 116),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3935,(R Z7786 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R (R Z5615 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),(R Z6646 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),Z7178,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4439 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1180,(R Z5819 u112 112),Z1180,Z1180⟩,⟨Z2150,Z6820,Z2150,Z2150⟩,⟨(R u121 Z3039 121),Z7296,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5117 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,(R Z6168 u64 64),Z1367,Z1367⟩,⟨(R u47 Z2409 47),Z6935,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3382,Z7447,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z5397 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6412,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2726 53),Z7048,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,(R Z7596 u64 64),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z7613,(R u1 Z5 1)⟩,⟨Z859,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z859,Z859⟩,⟨(R u65 Z1692 65),Z6425,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2736 53),Z7057,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z165 68),Z4166,(R Z7806 u116 116),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R Z6666 u116 116),Z1937,Z1937⟩,⟨Z2900,(R Z7187 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1198,(R Z5843 u112 112),Z1198,Z1198⟩,⟨Z2164,(R Z6827 u116 116),Z2164,Z2164⟩,⟨(R u124 Z3091 124),(R Z7306 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z595,(R (R Z5122 u32 32) u96 96),Z595,Z595⟩,⟨(R Z1418 u60 60),Z6186,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6941,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3413,Z7456,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7651 u64 64),(R u65 Z22 65)⟩,⟨Z914,(R (R Z5510 u32 32) u96 96),Z914,Z914⟩,⟨(R Z1761 u102 102),(R Z6486 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2753,Z7087,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),Z4274,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R (R Z5642 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2016,Z6726,Z2016,Z2016⟩,⟨(R u57 Z2929 57),Z7209,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4467 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),Z5986,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u47 Z2207 47),(R Z6873 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7356,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5238 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1479,Z6250,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6972,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,Z7491,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,Z7699,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),(R Z5568 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1813,Z6538,Z1813,Z1813⟩,⟨(R u117 Z2788 117),(R Z7117 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4346 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1130,(R Z5696 u102 102),Z1130,Z1130⟩,⟨Z2050,Z6752,Z2050,Z2050⟩,⟨(R u121 Z2945 121),(R Z7236 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4648,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1302,Z6054,Z1302,Z1302⟩,⟨(R Z2267 u60 60),(R Z6900 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3258 u111 111),Z7401,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u15 Z706 15),(R Z5322 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1525 u14 14),Z6309,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2609 u116 116),(R Z7000 u64 64),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3581,Z7525,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3875,(R Z7747 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R (R Z5602 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z6582,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),Z7158,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4428 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1163,Z5782,Z1163,Z1163⟩,⟨(R u121 Z2117 121),Z6787,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),(R Z7270 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4708,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,Z6126,Z1336,Z1336⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6920,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3351,Z7429,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z722 15),(R Z5359 u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),Z6370,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2672,(R Z7030 u64 64),Z2672,Z2672⟩,⟨Z3637,Z7571,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,Z7633,(R u1 Z9 1)⟩,⟨Z887,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z6446 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2740 117),(R Z7067 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z169 68),Z4198,Z7818,(R u68 Z169 68)⟩,⟨Z1087,(R (R Z5627 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1949 u46 46),(R Z6682 u116 116),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2908 u116 116),Z7192,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4448 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),Z5895,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u110 Z2174 110),(R Z6838 u64 64),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7331 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u78 Z632 78),(R Z5136 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 Z1436 124),Z6198,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u47 Z2418 47),Z6947,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3420,Z7462,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R Z7665 u116 116),(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z5514 u32 32) u96 96) u112 112),Z926,Z926⟩,⟨Z1765,Z6494,Z1765,Z1765⟩,⟨(R u53 Z2757 53),Z7095,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4287 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,(R (R Z5649 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2026,Z6733,Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z7218,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4566,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6884,Z2230,Z2230⟩,⟨(R Z3180 u64 64),(R Z7369 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5245 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1490,Z6260,Z1490,Z1490⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,(R Z7500 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R Z7717 u64 64),Z88⟩,⟨(R u4 Z978 4),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z6545,Z1818,Z1818⟩,⟨(R u53 Z2808 53),(R Z7126 u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4382,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1136,Z5724,Z1136,Z1136⟩,⟨Z2062,Z6758,Z2062,Z2062⟩,⟨(R u57 Z2954 57),Z7242,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4658 u112 112),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1310,Z6074,Z1310,Z1310⟩,⟨(R u124 Z2276 124),Z6905,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3263 u111 111),(R Z7410 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5341 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1533,Z6318,Z1533,Z1533⟩,⟨Z2623,Z7010,Z2623,Z2623⟩,⟨Z3586,Z7540,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R Z7757 u116 116),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R Z5607 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z6606,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R Z7166 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4432 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1169,Z5794,Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6798,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z7278,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5076 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,Z6138,Z1340,Z1340⟩,⟨(R u47 Z2402 47),Z6926,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3357,Z7435,Z3357,Z3357⟩⟩,⟨⟨Z758,Z5371,Z758,Z758⟩,⟨Z1571,(R Z6394 u116 116),Z1571,Z1571⟩,⟨Z2689,Z7039,Z2689,Z2689⟩,⟨Z3644,(R Z7577 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R Z7641 u116 116),(R u1 Z13 1)⟩,⟨Z894,(R (R (R Z5441 u32 32) u91 91) u96 96),Z894,Z894⟩,⟨Z1729,Z6454,Z1729,Z1729⟩,⟨(R u117 Z2744 117),Z7071,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4228 u112 112),(R Z7835 u116 116),(R u68 Z173 68)⟩,⟨Z1097,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1097,Z1097⟩,⟨Z1984,Z6714,Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z7196,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R (R Z4453 u32 32) u96 96),Z387,Z387⟩,⟨Z1215,Z5954,Z1215,Z1215⟩,⟨Z2178,(R Z6855 u64 64),Z2178,Z2178⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7337,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z644,(R Z5174 u112 112),Z644,Z644⟩,⟨Z1469,Z6214,Z1469,Z1469⟩,⟨(R u47 Z2422 47),(R Z6957 u116 116),(R u47 Z2422 47),(R u47 Z2422 47)⟩,⟨Z3470,Z7469,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7676 u116 116),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5519 u32 32) u96 96),Z941,Z941⟩,⟨Z1790,Z6509,Z1790,Z1790⟩,⟨(R u53 Z2761 53),(R Z7106 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4292,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,(R Z5658 u102 102),Z1121,Z1121⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨(R u121 Z2937 121),(R Z7226 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4586,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R Z6022 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u111 111),Z6889,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7386 u116 116),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z5261 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1498,Z6274,Z1498,Z1498⟩,⟨Z2581,Z6983,Z2581,Z2581⟩,⟨Z3546,Z7505,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R (R Z7732 u64 64) u116 116),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z6561 u116 116),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),Z7131,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,Z4420,Z304,Z304⟩,⟨Z1151,(R Z5734 u112 112),Z1151,Z1151⟩,⟨(R Z2079 u102 102),Z6767,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7251,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4672 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1317,(R Z6098 u64 64),Z1317,Z1317⟩,⟨(R Z2290 u112 112),Z6909,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u124 Z3301 124),Z7417,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u78 Z1543 78),(R Z6342 u116 116),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2659,Z7016,Z2659,Z2659⟩,⟨Z3594,Z7552,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R (R Z7768 u64 64) u116 116),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R (R Z5611 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),(R Z6628 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2878,Z7175,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4436 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,(R Z5801 u112 112),Z1177,Z1177⟩,⟨Z2136,(R Z6816 u116 116),Z2136,Z2136⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7286 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),Z5104,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1350,(R Z6162 u116 116),Z1350,Z1350⟩,⟨(R u47 Z2406 47),Z6932,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3376,(R Z7442 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),Z5386,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6406,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2721 53),Z7044,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,Z7588,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,Z7645,(R u1 Z17 1)⟩,⟨Z901,(R Z5495 u91 91),Z901,Z901⟩,⟨Z1738,Z6466,Z1738,Z1738⟩,⟨(R u117 Z2749 117),Z7077,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4262 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1104,Z1104⟩,⟨Z2004,Z6720,Z2004,Z2004⟩,⟨(R u57 Z2920 57),Z7202,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4462 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u96 96),Z5970,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z6863,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7347,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5222 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,Z6236,Z1473,Z1473⟩,⟨Z2472,Z6964,Z2472,Z2472⟩,⟨Z3489,(R Z7478 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,(R (R Z7687 u64 64) u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),(R Z5528 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1802,(R Z6528 u116 116),Z1802,Z1802⟩,⟨(R u117 Z2781 117),Z7111,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4312,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1126,(R (R Z5688 u102 102) u112 112),Z1126,Z1126⟩,⟨Z2042,Z6748,Z2042,Z2042⟩,⟨(R u121 Z2941 121),Z7230,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4606,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1282 u91 91),Z6038,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,Z6894,Z2243,Z2243⟩,⟨Z3211,(R (R Z7397 u64 64) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z5276,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1507,Z6294,Z1507,Z1507⟩,⟨Z2605,(R Z6991 u64 64),Z2605,Z2605⟩,⟨Z3563,Z7512,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,Z7736,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5598 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),(R Z6566 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2833 117),Z7146,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1157,Z5745,Z1157,Z1157⟩,⟨(R u57 Z2086 57),Z6781,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),Z7259,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4692,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1328,Z6112,Z1328,Z1328⟩,⟨(R u110 Z2326 110),(R Z6915 u116 116),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3321,Z7424,Z3321,Z3321⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5350 u32 32) u96 96),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1553,Z6354,Z1553,Z1553⟩,⟨Z2665,Z7022,Z2665,Z2665⟩,⟨Z3613,(R Z7560 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4127,(R Z7789 u116 116),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R (R Z5616 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),(R Z6650 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2893,Z7179,Z2893,Z2893⟩⟩,⟨⟨Z358,(R (R Z4440 u32 32) u96 96),Z358,Z358⟩,⟨Z1181,(R Z5822 u112 112),Z1181,Z1181⟩,⟨Z2151,Z6821,Z2151,Z2151⟩,⟨(R u124 Z3084 124),Z7297,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5118 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z6170,Z1394,Z1394⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6936,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3384,Z7448,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R Z5399 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6414,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7051 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,Z7597,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R Z7621 u116 116),(R u1 Z6 1)⟩,⟨Z864,(R (R (R Z5432 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨(R u65 Z1694 65),Z6426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2737 117),Z7060,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z166 68),Z4175,(R Z7807 u64 64),(R u68 Z166 68)⟩,⟨Z1070,(R (R Z5624 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1945 u46 46),(R Z6669 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2905,Z7189,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4445 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R Z5852 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2166,(R Z6828 u64 64),Z2166,Z2166⟩,⟨(R u124 Z3094 124),Z7308,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z599,(R (R Z5123 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1419 u32 32) u60 60),Z6190,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u47 Z2415 47),(R Z6944 u116 116),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3415,(R Z7459 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7659 u64 64),(R u65 Z23 65)⟩,⟨Z915,(R (R Z5511 u32 32) u96 96),Z915,Z915⟩,⟨Z1762,(R Z6490 u64 64),Z1762,Z1762⟩,⟨(R u53 Z2754 53),Z7089,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4275,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,(R (R Z5645 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2022,(R Z6729 u116 116),Z2022,Z2022⟩,⟨(R u121 Z2930 121),(R Z7213 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4468 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1234 u96 96),Z5989,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2219,(R Z6876 u116 116),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5239 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1484,Z6253,Z1484,Z1484⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6973,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3500,Z7492,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R Z7703 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z5571 u112 112),Z970,Z970⟩,⟨Z1814,Z6541,Z1814,Z1814⟩,⟨(R Z2805 u102 102),Z7120,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4368 u91 91),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1132,Z5716,Z1132,Z1132⟩,⟨Z2052,Z6753,Z2052,Z2052⟩,⟨(R u57 Z2951 57),(R Z7237 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4651 u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1304,Z6061,Z1304,Z1304⟩,⟨(R Z2268 u60 60),Z6901,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3259,Z7403,Z3259,Z3259⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5327 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6310,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2610 u116 116),Z7003,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3582,(R Z7529 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3876,Z7749,(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z6594 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2844 117),(R Z7161 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,(R (R Z4429 u32 32) u96 96),Z334,Z334⟩,⟨Z1164,Z5785,Z1164,Z1164⟩,⟨(R u121 Z2119 121),Z6788,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),(R Z7271 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4732,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,Z6129,Z1337,Z1337⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6923,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3352,(R Z7432 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5366 u112 112),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1568,Z6374,Z1568,Z1568⟩,⟨Z2673,(R (R Z7036 u64 64) u116 116),Z2673,Z2673⟩,⟨Z3639,Z7572,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3730,Z7635,(R u1 Z10 1)⟩,⟨Z888,(R (R (R Z5437 u32 32) u91 91) u96 96),Z888,Z888⟩,⟨Z1706,(R Z6448 u64 64),Z1706,Z1706⟩,⟨(R u117 Z2741 117),Z7068,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4202 u32 32) u96 96),(R Z7821 u116 116),(R u68 Z170 68)⟩,⟨Z1088,(R (R Z5628 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1950 u46 46),(R (R Z6710 u64 64) u116 116),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2909,Z7193,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4449 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1209,Z5914,Z1209,Z1209⟩,⟨(R u110 Z2175 110),Z6839,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u124 Z3101 124),Z7333,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z5141 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6202,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6948,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3422,(R Z7466 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R Z7666 u64 64),(R u65 Z28 65)⟩,⟨Z935,(R (R Z5515 u32 32) u96 96),Z935,Z935⟩,⟨Z1787,Z6498,Z1787,Z1787⟩,⟨(R u53 Z2758 53),Z7098,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4288 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,(R (R Z5652 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z2027 u111 111),Z6734,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2934 121),Z7220,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z6885,Z2235,Z2235⟩,⟨(R (R Z3181 u46 46) u64 64),Z7371,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5246 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1495,Z6262,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6977,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,Z7501,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R Z7721 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z6546,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),(R Z7127 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z281,Z4390,Z281,Z281⟩,⟨Z1137,(R Z5725 u112 112),Z1137,Z1137⟩,⟨Z2066,(R Z6762 u116 116),Z2066,Z2066⟩,⟨(R u57 Z2955 57),(R Z7246 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4665 u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1313,Z6077,Z1313,Z1313⟩,⟨(R u124 Z2278 124),Z6906,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3291 124),Z7411,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5342 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u78 Z1534 78),Z6322,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2635,Z7011,Z2635,Z2635⟩,⟨Z3589,(R Z7545 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R Z7758 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R Z5608 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6610,Z1871,Z1871⟩,⟨(R u117 Z2848 117),(R (R Z7172 u64 64) u116 116),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4433 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,Z5795,Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),(R Z7281 u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),Z5077,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,Z6142,Z1346,Z1346⟩,⟨(R u47 Z2403 47),Z6927,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3359,Z7436,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),Z5376,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1572 15),(R Z6398 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2690 u60 60),Z7041,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3647,Z7579,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7642 u64 64),(R u1 Z14 1)⟩,⟨Z895,(R (R (R Z5442 u32 32) u91 91) u96 96),Z895,Z895⟩,⟨Z1734,Z6455,Z1734,Z1734⟩,⟨(R u117 Z2745 117),Z7072,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4252,(R Z7836 u64 64),(R u68 Z174 68)⟩,⟨Z1101,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1101,Z1101⟩,⟨(R u47 Z1986 47),Z6715,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2916 57),Z7197,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4454 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1218,Z5958,Z1218,Z1218⟩,⟨(R u110 Z2179 110),Z6857,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3105,Z7338,Z3105,Z3105⟩⟩,⟨⟨Z645,(R Z5177 u112 112),Z645,Z645⟩,⟨Z1470,(R Z6226 u116 116),Z1470,Z1470⟩,⟨(R u47 Z2459 47),(R Z6958 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3471,(R Z7472 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R Z7677 u64 64),(R u65 Z32 65)⟩,⟨Z942,(R (R Z5520 u32 32) u96 96),Z942,Z942⟩,⟨Z1792,Z6510,Z1792,Z1792⟩,⟨(R u53 Z2762 53),Z7107,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z225,Z4296,Z225,Z225⟩,⟨Z1123,(R Z5671 u102 102),Z1123,Z1123⟩,⟨Z2032,Z6742,Z2032,Z2032⟩,⟨(R u121 Z2938 121),Z7227,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4588,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),(R Z6026 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),Z6891,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u110 Z3200 110),(R Z7387 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z5262,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1499,(R Z6286 u116 116),Z1499,Z1499⟩,⟨Z2582,Z6984,Z2582,Z2582⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,Z7733,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R Z6562 u116 116),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z7135 u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z310,(R (R (R Z4421 u32 32) u96 96) u102 102),Z310,Z310⟩,⟨Z1153,(R Z5737 u112 112),Z1153,Z1153⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6778 u64 64),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7252,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4674,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1319,(R Z6100 u64 64),Z1319,Z1319⟩,⟨Z2295,Z6910,Z2295,Z2295⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7421 u116 116),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R (R Z5346 u32 32) u96 96),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u78 Z1545 78),(R Z6346 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2660 u116 116),Z7017,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3596,(R Z7555 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,Z7782,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R Z5612 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z6630,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2880 u64 64),Z7176,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4437 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1178,Z5802,Z1178,Z1178⟩,⟨Z2138,Z6818,Z2138,Z2138⟩,⟨(R u121 Z3036 121),(R (R Z7292 u64 64) u116 116),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,(R Z6164 u116 116),Z1358,Z1358⟩,⟨(R u47 Z2407 47),Z6933,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3378,(R Z7443 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z825 1),Z5391,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6409,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2724 53),Z7045,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,Z7592,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7646,(R u1 Z18 1)⟩,⟨Z908,(R Z5498 u91 91),Z908,Z908⟩,⟨Z1740,Z6470,Z1740,Z1740⟩,⟨(R u117 Z2750 117),(R Z7080 u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4263 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1105,(R (R Z5638 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2007,Z6723,Z2007,Z2007⟩,⟨(R u57 Z2922 57),Z7204,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4464 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),Z5974,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u47 Z2194 47),Z6864,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7351 u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1474,Z6238,Z1474,Z1474⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,⟨Z3491,(R Z7481 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,Z7691,(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,(R Z5535 u112 112),Z966,Z966⟩,⟨Z1803,Z6533,Z1803,Z1803⟩,⟨(R u117 Z2783 117),Z7112,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4314 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1127,(R (R Z5689 u102 102) u112 112),Z1127,Z1127⟩,⟨Z2044,Z6749,Z2044,Z2044⟩,⟨(R u121 Z2942 121),Z7231,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4620,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,⟨Z2253,Z6895,Z2253,Z2253⟩,⟨(R Z3233 u64 64),Z7398,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5294 u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1509,Z6298,Z1509,Z1509⟩,⟨Z2606,Z6992,Z2606,Z2606⟩,⟨Z3566,Z7516,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,(R Z7739 u116 116),(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),(R Z6568 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2834 117),(R Z7150 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4425 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1158,(R Z5761 u112 112),Z1158,Z1158⟩,⟨(R u57 Z2089 57),Z6782,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2980 121),(R Z7264 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4694,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1329,Z6114,Z1329,Z1329⟩,⟨(R u110 Z2328 110),(R Z6916 u64 64),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3331,Z7425,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5351 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1564,Z6358,Z1564,Z1564⟩,⟨Z2667,(R Z7025 u116 116),Z2667,Z2667⟩,⟨Z3620,(R (R Z7566 u64 64) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4138 u32 32) u96 96),(R (R Z7796 u64 64) u116 116),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1919 u102 102),(R Z6652 u64 64),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2894,Z7180,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5824,Z1182,Z1182⟩,⟨(R Z2157 u46 46),Z6822,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3085 124),Z7298,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5119 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1396,Z6174,Z1396,Z1396⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6937,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3385,(R Z7451 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),Z5407,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,⟨(R u53 Z2731 53),(R Z7052 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3692,Z7599,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R Z7622 u64 64),(R u1 Z7 1)⟩,⟨Z882,(R (R (R Z5433 u32 32) u91 91) u96 96),Z882,Z882⟩,⟨(R u65 Z1698 65),Z6430,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2738 117),Z7062,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z167 68),Z4186,(R Z7810 u116 116),(R u68 Z167 68)⟩,⟨Z1076,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1076,Z1076⟩,⟨(R Z1946 u46 46),(R Z6670 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2906 u116 116),Z7190,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4446 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1205,Z5856,Z1205,Z1205⟩,⟨(R u110 Z2167 110),Z6833,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u124 Z3097 124),Z7314,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5125 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6193,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z6945 u64 64),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3417,(R Z7460 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,Z7661,(R u65 Z24 65)⟩,⟨Z916,(R (R Z5512 u32 32) u96 96),Z916,Z916⟩,⟨(R Z1763 u102 102),(R Z6492 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2755 53),(R Z7093 u116 116),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4276,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z5646 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z2024 u111 111),(R Z6730 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2931 121),Z7215,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4500 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5990,Z1235,Z1235⟩,⟨Z2224,(R Z6877 u64 64),Z2224,Z2224⟩,⟨Z3158,Z7364,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1485,Z6254,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6974,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7495,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,Z7706,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z6542,Z1815,Z1815⟩,⟨Z2806,Z7122,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4370 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1134,Z5717,Z1134,Z1134⟩,⟨Z2055,Z6756,Z2055,Z2055⟩,⟨(R u57 Z2952 57),Z7239,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z490,(R Z4652 u112 112),Z490,Z490⟩,⟨Z1305,Z6062,Z1305,Z1305⟩,⟨Z2270,Z6902,Z2270,Z2270⟩,⟨(R Z3260 u111 111),Z7405,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u15 Z708 15),Z5329,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1531,Z6314,Z1531,Z1531⟩,⟨Z2611,Z7004,Z2611,Z2611⟩,⟨Z3583,(R Z7530 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3877,(R Z7753 u64 64),(R u4 Z150 4)⟩,⟨(R Z1018 u116 116),(R (R Z5604 u32 32) u96 96),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1857 68),(R Z6598 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2845 117),(R Z7162 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4430 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,Z5788,Z1165,Z1165⟩,⟨(R u121 Z2121 121),(R Z6791 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),Z7272,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5060 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,Z6130,Z1338,Z1338⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6924,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3353,(R Z7433 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5368,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u15 Z1569 15),Z6378,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2678,Z7037,Z2678,Z2678⟩,⟨Z3641,Z7573,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,Z7636,(R u1 Z11 1)⟩,⟨Z890,(R (R (R Z5438 u32 32) u91 91) u96 96),Z890,Z890⟩,⟨Z1712,Z6450,Z1712,Z1712⟩,⟨(R u117 Z2742 117),Z7069,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4204 u32 32) u96 96),(R Z7822 u64 64),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5630 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1977,(R (R Z6712 u64 64) u116 116),Z1977,Z1977⟩,⟨(R Z2910 u116 116),Z7194,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4450 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1211,Z5915,Z1211,Z1211⟩,⟨Z2176,Z6842,Z2176,Z2176⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7334,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 Z634 78),Z5146,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1447,Z6206,Z1447,Z1447⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6953,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3424,(R Z7467 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,Z7667,(R u65 Z29 65)⟩,⟨Z938,(R (R Z5516 u32 32) u96 96),Z938,Z938⟩,⟨Z1788,Z6502,Z1788,Z1788⟩,⟨(R u53 Z2759 53),Z7101,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4290,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,(R Z5653 u102 102),Z1119,Z1119⟩,⟨(R Z2028 u111 111),Z6736,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2935 121),Z7221,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,Z4574,Z436,Z436⟩,⟨(R u57 Z1250 57),Z6006,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2236 u111 111),Z6886,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7376 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5247 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1496,Z6266,Z1496,Z1496⟩,⟨Z2560,(R Z6980 u116 116),Z2560,Z2560⟩,⟨Z3539,Z7502,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R Z7722 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z6549,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),Z7128,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4393 u112 112),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1146,Z5728,Z1146,Z1146⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6763 u64 64),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u57 Z2956 57),Z7248,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z517,(R Z4668 u112 112),Z517,Z517⟩,⟨Z1315,Z6078,Z1315,Z1315⟩,⟨(R u124 Z2282 124),Z6907,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3292,Z7412,Z3292,Z3292⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R Z5343 u32 32) u96 96),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1535,Z6326,Z1535,Z1535⟩,⟨Z2639,(R Z7014 u116 116),Z2639,Z2639⟩,⟨Z3591,Z7546,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3882,(R Z7761 u116 116),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R Z5609 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z6622 u116 116),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,Z7173,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4434 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,(R Z5798 u112 112),Z1174,Z1174⟩,⟨(R u121 Z2128 121),Z6801,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7282 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,Z6146,Z1347,Z1347⟩,⟨(R u47 Z2404 47),(R Z6930 u116 116),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3373,Z7438,Z3373,Z3373⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5381,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1573 15),(R Z6400 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2691 u60 60),Z7042,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3649,Z7582,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7643,(R u1 Z15 1)⟩,⟨Z897,(R (R Z5443 u91 91) u102 102),Z897,Z897⟩,⟨Z1735,Z6456,Z1735,Z1735⟩,⟨(R u117 Z2747 117),Z7074,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,(R Z4256 u91 91),(R (R Z7842 u64 64) u116 116),Z175⟩,⟨Z1102,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1102,Z1102⟩,⟨(R u47 Z1995 47),Z6716,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2917 57),(R Z7200 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4456 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1221,Z5962,Z1221,Z1221⟩,⟨(R u110 Z2180 110),(R Z6861 u116 116),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7341 u116 116),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5195 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1471,(R Z6230 u64 64),Z1471,Z1471⟩,⟨(R u47 Z2461 47),Z6961,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3472,Z7474,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7680 u116 116),(R u65 Z33 65)⟩,⟨Z950,(R Z5521 u102 102),Z950,Z950⟩,⟨Z1797,Z6512,Z1797,Z1797⟩,⟨(R u53 Z2763 53),Z7108,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,Z4300,Z228,Z228⟩,⟨Z1124,(R Z5683 u102 102),Z1124,Z1124⟩,⟨Z2033,(R Z6746 u116 116),Z2033,Z2033⟩,⟨(R u121 Z2939 121),Z7228,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z464,(R Z4596 u112 112),Z464,Z464⟩,⟨(R u121 Z1279 121),(R Z6028 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u111 111),Z6892,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u110 Z3204 110),(R Z7390 u116 116),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5263,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1500,(R Z6290 u64 64),Z1500,Z1500⟩,⟨Z2583,Z6986,Z2583,Z2583⟩,⟨Z3548,(R Z7510 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,Z7734,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),(R Z6564 u116 116),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),(R Z7136 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z317,(R (R (R Z4422 u32 32) u96 96) u102 102),Z317,Z317⟩,⟨Z1154,Z5738,Z1154,Z1154⟩,⟨(R Z2081 u112 112),Z6779,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7255 u116 116),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4680,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1325,Z6106,Z1325,Z1325⟩,⟨(R u47 Z2306 47),Z6911,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3317,(R Z7422 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5347 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u78 Z1546 78),(R Z6348 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2661 u116 116),(R Z7020 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3601,(R Z7556 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3922 u32 32) u96 96),(R Z7785 u116 116),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),(R (R Z5613 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),Z6634,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2881 u64 64),Z7177,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4438 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1179,Z5803,Z1179,Z1179⟩,⟨Z2145,Z6819,Z2145,Z2145⟩,⟨(R u121 Z3037 121),Z7295,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5116 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,(R Z6166 u64 64),Z1363,Z1363⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6934,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3380,Z7444,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),Z5393,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6410,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2725 53),Z7047,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,(R Z7595 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7647,(R u65 Z20 65)⟩,⟨Z911,(R Z5504 u91 91),Z911,Z911⟩,⟨Z1746,Z6471,Z1746,Z1746⟩,⟨(R u117 Z2751 117),(R Z7081 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4264 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1107,(R (R Z5639 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2010,Z6724,Z2010,Z2010⟩,⟨(R u57 Z2927 57),Z7205,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4465 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,Z5978,Z1231,Z1231⟩,⟨(R u47 Z2196 47),Z6869,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5236 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1475,Z6242,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R Z7482 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,(R Z7695 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),Z5538,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1805,Z6534,Z1805,Z1805⟩,⟨(R u117 Z2784 117),Z7113,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z251,(R (R (R Z4318 u32 32) u91 91) u96 96),Z251,Z251⟩,⟨Z1128,(R (R Z5691 u102 102) u112 112),Z1128,Z1128⟩,⟨Z2046,Z6750,Z2046,Z2046⟩,⟨(R u121 Z2943 121),Z7232,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4624 u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1299,Z6046,Z1299,Z1299⟩,⟨Z2264,Z6896,Z2264,Z2264⟩,⟨Z3244,Z7399,Z3244,Z3244⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5297 u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1518,Z6302,Z1518,Z1518⟩,⟨(R Z2607 u116 116),Z6995,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3575,(R Z7520 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3873,(R Z7740 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z6570,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2835 117),(R Z7151 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z330,(R (R Z4426 u32 32) u96 96),Z330,Z330⟩,⟨Z1160,(R Z5773 u112 112),Z1160,Z1160⟩,⟨(R u121 Z2112 121),Z6783,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2981 121),Z7265,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4696,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1330,Z6118,Z1330,Z1330⟩,⟨(R u110 Z2330 110),Z6917,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3337,Z7426,Z3337,Z3337⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5352 u102 102),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u15 Z1565 15),Z6361,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2669,(R Z7026 u64 64),Z2669,Z2669⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4140 u32 32) u96 96),(R Z7801 u116 116),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,Z6653,Z1928,Z1928⟩,⟨Z2895,Z7182,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,(R Z5839 u112 112),Z1186,Z1186⟩,⟨(R Z2161 u46 46),Z6823,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3088 124),Z7301,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1397,Z6178,Z1397,Z1397⟩,⟨(R u47 Z2412 47),Z6938,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3393,(R Z7452 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z851 65),Z5411,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z6418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),Z7053,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,(R Z7604 u64 64),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33458 ok33458)
