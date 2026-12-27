import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31875 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3318163) (lf 8560009907512451268628) (lf 155659)) (node (lf 720663361889681550) (lf 981886979388424220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228309023) (lf 981886979388424244) (lf 4228309023) (lf 4228309023)) (node (lf 57731273498697) (lf 1044959917650018318) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403029131) (lf 16644087836) (lf 120956346138646) (lf 10403029131)) (node (lf 15637749927) (lf 837756396002246686) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 981884780365381686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958063) (lf 1022425978070679588) (lf 1958063) (lf 1958063))) (node (node (lf 10403094675) (lf 981886982274367546) (lf 7305793448880598712356) (lf 10403094675)) (node (lf 105015240155279) (lf 1008901985585709100) (lf 105015240155279) (lf 105015240155279)) (node (lf 1843407) (lf 138555109621818) (lf 1843407) (lf 1843407)) (node (lf 1121531563521933496) (lf 7231763265011608305676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50029859676187) (lf 138553901228134) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 1135032461966475308) (lf 1515577) (lf 1515577)) (node (lf 1558296054712582170) (lf 125359358771284) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3211559) (lf 118756651761676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3539307) (lf 8117360107336654782484) (lf 1335443)) (node (lf 11208532131) (lf 981897974504865820) (lf 11208532131) (lf 11208532131)) (node (lf 516129) (lf 123159127375924) (lf 516129) (lf 516129)) (node (lf 893027) (lf 1044959918052671508) (lf 893027) (lf 893027))) (node (node (lf 81000834017453136196747268) (lf 94566925893676) (lf 8117396139432208695322) (lf 81000834017453136196747268)) (node (lf 11611234443) (lf 7527109338470707314718) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 138553498976310) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1022421580829409328) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 123158993625164) (lf 104465416306736) (lf 83418980732527781374738436)) (node (lf 11879702697) (lf 8043600165833586163756) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 1008923977966075980) (lf 14430134467) (lf 14430134467)) (node (lf 974911) (lf 5682272791614206427148) (lf 974911) (lf 974911))) (node (node (lf 8043618172539877081226) (lf 138549068546076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11584834533905444192282) (lf 837765193840148526) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103322218715) (lf 138553499238486) (lf 139103322218715) (lf 139103322218715)) (node (lf 3506485) (lf 8117243010447808053262) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3408255) (lf 7969849205141493235732) (lf 581639)) (node (lf 774711505958748292) (lf 136353803845660) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 138552827101236) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 1022413882771505178) (lf 2056431) (lf 2056431))) (node (node (lf 96217938927759) (lf 981880385204600878) (lf 90170691190816) (lf 96217938927759)) (node (lf 90673421238059478307602444) (lf 1008919576832491550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458639373) (lf 8043708259921224646714) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056371) (lf 1022421581634715708) (lf 2056371) (lf 2056371))) (node (node (lf 100615985488019) (lf 126450682986503) (lf 8117540271112959230008) (lf 100615985488019)) (node (lf 29140480991253) (lf 1135019267826745388) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788998) (lf 1026933971449708622) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293449) (lf 7231844329804901122060) (lf 3293449) (lf 3293449))) (node (node (lf 51131384602653) (lf 837765192095219740) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124085) (lf 1117005968963125294) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 1035953273654001764) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 8117360104038119899150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 102263507337244) (lf 6936696430122569564182) (lf 1646727)) (node (lf 127005338427555) (lf 16913465372) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 8043618185729653817398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941677) (lf 1022420480244023328) (lf 1941677) (lf 1941677))) (node (node (lf 9731956877) (lf 125353251864628) (lf 8117423164328507850784) (lf 9731956877)) (node (lf 8707709976289488486540) (lf 1117012564959248414) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1117010367815008314) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974903) (lf 1022435875822960708) (lf 974903) (lf 974903))) (node (node (lf 3825475609) (lf 138553095921754) (lf 108864402407486) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 8043744281021662281772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205720621080) (lf 138553499172942) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3391773) (lf 8117360102938608271372) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 15032811548) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 1026943872020545582) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 1022421578413490188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391829) (lf 6789095454835348815892) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 7010501419716539875348) (lf 548883)) (node (lf 855771350710796430) (lf 138550947823644) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 136351924568116) (lf 105015911243935) (lf 105015911243935)) (node (lf 16712016103) (lf 1022407285298987028) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476787339) (lf 774706006386376734) (lf 7010483408616565243930) (lf 11476787339)) (node (lf 12416589993) (lf 981871586225586206) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 136351656345654) (lf 7047028805) (lf 7047028805)) (node (lf 1958121) (lf 1022418281623388198) (lf 1958121) (lf 1958121))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 8117360117232259432486) (lf 12013723795)) (node (lf 105015105872015) (lf 927836086473228332) (lf 105015105872015) (lf 105015105872015)) (node (lf 1843405) (lf 8412643151291691417676) (lf 1843405) (lf 1843405)) (node (lf 1121530463204868280) (lf 5903624713299868942348) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 102815008776339) (lf 774706000279355420) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614297241) (lf 963865983540690990) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 1035953265466703956) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375405) (lf 5903624714399380570126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3391859) (lf 7231952420594004721684) (lf 1089541)) (node (lf 12013887651) (lf 138552290164764) (lf 12013887651) (lf 12013887651)) (node (lf 499761) (lf 117653516222516) (lf 499761) (lf 499761)) (node (lf 909387) (lf 1022408384944848918) (lf 909387) (lf 909387))) (node (node (lf 774698310208405636) (lf 94563637493767) (lf 103364428267546) (lf 774698310208405636)) (node (lf 12550758563) (lf 1008908581716049950) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1135033562149208118) (lf 6107553867) (lf 6107553867)) (node (lf 13651122103079349665842) (lf 15235153968) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83572884127876) (lf 138552156397644) (lf 118759067680816) (lf 83572884127876)) (node (lf 797232803100295312) (lf 1135007173198659628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 981902380672499858) (lf 1135024767532449868) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3227907) (lf 6493947545257412608012) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521691) (lf 837764092583575580) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399648939) (lf 1116994973846683694) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553499295962) (lf 1117019165787209814) (lf 138553499295962) (lf 138553499295962)) (node (lf 3424567) (lf 7231817309306648477710) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3539327) (lf 8117450179329202356244) (lf 1630343)) (node (lf 1026915284316102788) (lf 1035947767908483100) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1613893) (lf 136354072313908) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 1022421579353014298) (lf 1859755) (lf 1859755))) (node (node (lf 6420178585566483398790) (lf 136351119876142) (lf 7010555469509138186272) (lf 6420178585566483398790)) (node (lf 95119232770189) (lf 123155906199582) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 1135020368277913658) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224480056518695862450) (lf 1022438074309378108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6715326495144419672198) (lf 981902375437156438) (lf 8117423179721670639676) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 1008919577772015660) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1008923978100293710) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 8560009903114404757516) (lf 3162383) (lf 3162383))) (node (node (lf 51131384569869) (lf 123156979630108) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 123156979941422) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 138553901973606) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 8117414147233648443406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646725) (lf 8926167068) (lf 87970996813846) (lf 1646725)) (node (lf 8486285992611741450374) (lf 8043555122140730982430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 7600977392753112088630) (lf 1630279) (lf 1630279)) (node (lf 16980484301) (lf 1022425977802244128) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 918834388467810358) (lf 8560280130087163756576) (lf 10805715085)) (node (lf 26941189349415) (lf 136354475524126) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920480632667160590) (lf 8486484160886587736122) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16712130791) (lf 1022438074980466758) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780631) (lf 126458870669414) (lf 127556100358206) (lf 10805780631)) (node (lf 105015777091735) (lf 1135024765384966188) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 138555109785678) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522845) (lf 7010591487311040937996) (lf 3522845) (lf 3522845))) (node (node (lf 10551816850933027127318) (lf 16911859740) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 516155) (lf 1117018063591211054) (lf 516155) (lf 516155)) (node (lf 108203214782563847118798918) (lf 15234859020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 7969687075554907602964) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 90169885884436) (lf 1335429)) (node (lf 123705863954585) (lf 981896874993221660) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015844126878) (lf 963882476215304244) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638241481) (lf 846758100450377748) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 918821194462494750) (lf 87971265249306) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 136350045470750) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 1117010367546572854) (lf 14564270279) (lf 14564270279)) (node (lf 15906709681) (lf 1022424878693253158) (lf 15906709681) (lf 15906709681))) (node (node (lf 7748434236364146507923) (lf 138550948438074) (lf 120957419880486) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 123156845461548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008919579920498832) (lf 963882476215369804) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 139104664527037) (lf 6936642381429482881036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120409073901723) (lf 918821190502694940) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116994424628641944) (lf 138550142468142) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9224362949183415074970) (lf 16913465428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522861) (lf 8117234003248553295886) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3539315) (lf 7010609506107596963860) (lf 565253)) (node (lf 55528894308389) (lf 125351037141020) (lf 55528894308389) (lf 55528894308389)) (node (lf 466977) (lf 126450682986548) (lf 466977) (lf 466977)) (node (lf 614443) (lf 1022425977131155478) (lf 614443) (lf 614443))) (node (node (lf 918828891648401540) (lf 1035922481221517356) (lf 118757591285786) (lf 918828891648401540)) (node (lf 24741897609229) (lf 7600977379558972555294) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 7896125300132025040954) (lf 13758980235) (lf 13758980235)) (node (lf 2007251) (lf 1130506872911527992) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 123159127842894) (lf 103366441533496) (lf 47832447049751)) (node (lf 3959873587) (lf 1116994973712465964) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 1135026966555738188) (lf 51132995510293) (lf 51132995510293)) (node (lf 3482023) (lf 7969687071156861091852) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025421) (lf 981879282806915100) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911211163) (lf 7896125293534955274286) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305049) (lf 1035951074228093018) (lf 15101305049) (lf 15101305049)) (node (lf 3391803) (lf 6936696425724523053070) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 94566925828124) (lf 118757188632596) (lf 598033)) (node (lf 88858040197222780681601030) (lf 126458870415388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 16644833332) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224444023323630321834) (lf 1130524463084568602) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574514024582) (lf 138550143148078) (lf 7010591498306157215776) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 138549068988446) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980237) (lf 1026922976333430842) (lf 13758980237) (lf 13758980237)) (node (lf 7852433461) (lf 1022424880303865918) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551422750854) (lf 136353804247126) (lf 108864268189756) (lf 7896026205551422750854)) (node (lf 93091568025196665124454420) (lf 1135020367338389548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068054) (lf 1135024767666667598) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277077) (lf 7010501415318493364236) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 138550142418972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 1008923975952810030) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076773038304280644) (lf 138555109965924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375437) (lf 118756785979406) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384601) (lf 119855693643804) (lf 7969822184643240591382) (lf 1384601)) (node (lf 7046766631) (lf 1116987276191432734) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151171) (lf 1008918478931460150) (lf 118211393151171) (lf 118211393151171)) (node (lf 909415) (lf 15235022880) (lf 909415) (lf 909415))) (node (node (lf 1319057) (lf 138550680002614) (lf 7231916400593078714404) (lf 1319057)) (node (lf 34637770711055) (lf 1135032461026951198) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165199) (lf 1035951072080609338) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 1044959922616074328) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 16644833287) (lf 120959567364166) (lf 12416393365)) (node (lf 105015642841239) (lf 1117012565898772524) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570696) (lf 1035945568885194836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178785) (lf 7010609501709550452748) (lf 3178785) (lf 3178785))) (node (node (lf 105014166282395) (lf 123157516566556) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228243487) (lf 981884780365135924) (lf 4228243487) (lf 4228243487)) (node (lf 128108608413863) (lf 1022405085873045518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227993) (lf 6493974571253223391252) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597575) (lf 3359083) (lf 6789194534027151147028) (lf 1597575)) (node (lf 123156108132496) (lf 136353132675100) (lf 123156108132496) (lf 123156108132496)) (node (lf 4228325409) (lf 136353132675124) (lf 4228325409) (lf 4228325409)) (node (lf 16712016073) (lf 1022425976996937748) (lf 16712016073) (lf 16712016073))) (node (node (lf 42334217805837) (lf 1035914784774340638) (lf 7010555466210603302938) (lf 42334217805837)) (node (lf 3154468875) (lf 819741999237611550) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 1117012566569861174) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 1044959919260631078) (lf 958563) (lf 958563))) (node (node (lf 46731190542357) (lf 112159246417996) (lf 101166881374256) (lf 46731190542357)) (node (lf 1450033) (lf 138550008250412) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 1035940071327039564) (lf 5704933443) (lf 5704933443)) (node (lf 1139548161054703804) (lf 7969660049559096819724) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 981871590588432522) (lf 123155905757212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11584834534455804051498) (lf 1008906383766503470) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 51133398294557) (lf 1117012568717344854) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522863) (lf 6124994650483552600078) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1613957) (lf 3219847) (lf 103364025614356) (lf 1613957)) (node (lf 88255274414894044227608580) (lf 981902372551442460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5570601027) (lf 123159664312372) (lf 5570601027) (lf 5570601027)) (node (lf 2056429) (lf 1044959918186889238) (lf 2056429) (lf 2056429))) (node (node (lf 43433863667727) (lf 95666437521454) (lf 6936714450018637217824) (lf 43433863667727)) (node (lf 90671650296583557193433100) (lf 1008918477320847390) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504387) (lf 1117004870256787514) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 1022435875017654328) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 119855693643860) (lf 7969876246530466807864) (lf 118207768879251)) (node (lf 12550824099) (lf 7896125292435443646508) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 138555109769292) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3178761) (lf 6493974566855176880140) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 136350984929308) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 927837186387722286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709823844512) (lf 1117018066544001114) (lf 123709823844512) (lf 123709823844512)) (node (lf 3522875) (lf 87970459942926) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1106053) (lf 8925904924) (lf 7010456384819777716246) (lf 1106053)) (node (lf 100616656707747) (lf 136354743484444) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926681079912863791333380) (lf 138553900974132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315497005) (lf 1022408385615937568) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 119855693643828) (lf 7231970441589584003104) (lf 3288473615)) (node (lf 130304812884133) (lf 1135024764445442078) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611405) (lf 8043744288718243676218) (lf 15906611405) (lf 15906611405)) (node (lf 138555110105316) (lf 15235268670) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3825410071) (lf 123159933149274) (lf 7305793463174249873470) (lf 3825410071)) (node (lf 34638441930775) (lf 1026915279752036396) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 1135026966689955918) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 6789194529629104635916) (lf 3277079) (lf 3277079))) (node (node (lf 34636831121435) (lf 113254932578332) (lf 34636831121435) (lf 34636831121435)) (node (lf 138551150198956) (lf 1008926174976098350) (lf 138551150198956) (lf 138551150198956)) (node (lf 130307497435301) (lf 1022405085738827788) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440975) (lf 6789077440436839301140) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006739467) (lf 125353251864604) (lf 7231979443291280621590) (lf 1006739467)) (node (lf 7046832169) (lf 8043564129339985739806) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 1008919578443104310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909359) (lf 1022418281489170468) (lf 909359) (lf 909359))) (node (node (lf 1812111379) (lf 927843786880041018) (lf 7010609514903689986084) (lf 1812111379)) (node (lf 105015240155307) (lf 783720896652492844) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071970524325265550) (lf 1117018064396517434) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641238745) (lf 5460875833932270125068) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139161) (lf 1035953267547095140) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 136354475638828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454455960) (lf 1026940568519524436) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227941) (lf 8117423153333391573004) (lf 3227941) (lf 3227941))) (node (node (lf 87421577519247) (lf 918836583665713180) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576082975) (lf 136351656099892) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 1022435872199081998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 7231844334202947633172) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286731) (lf 3514795) (lf 6125057704176870785044) (lf 286731)) (node (lf 855771900802187414) (lf 123157785034780) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228243487) (lf 123157785034804) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498665) (lf 1022399588717477908) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 16644104220) (lf 6493974574551758274586) (lf 11476770955)) (node (lf 11879653541) (lf 918821190502875166) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 123157516812342) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 1022435873675477028) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 981886982408585274) (lf 8560172045895129923620) (lf 12013707411)) (node (lf 131404458762415) (lf 8412499018511429255212) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101190289) (lf 927853679062138956) (lf 15101190289) (lf 15101190289)) (node (lf 1121531563521802424) (lf 8117206980551277395980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738724379) (lf 138553901244518) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655861) (lf 1117019162968637484) (lf 3825655861) (lf 3825655861)) (node (lf 12765561280206010400794) (lf 126458870415444) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227943) (lf 8560262104693537964044) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3285391) (lf 96766955749396) (lf 1597587)) (node (lf 11476967587) (lf 123159127375900) (lf 11476967587) (lf 11476967587)) (node (lf 4094107697) (lf 1026933971449659444) (lf 4094107697) (lf 4094107697)) (node (lf 893003) (lf 1022401787874983958) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 819749699107340332) (lf 101165404979226) (lf 81000834017453136398098436)) (node (lf 11745452195) (lf 7600896314765679738910) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 8486529194683838267446) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 1022424879364341808) (lf 811091) (lf 811091))) (node (node (lf 83418980840614172431630340) (lf 1026932874152804428) (lf 8117450194722365145136) (lf 83418980840614172431630340)) (node (lf 11879702673) (lf 1008906383632285740) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 8412679180088710447180) (lf 14430134419) (lf 14430134419)) (node (lf 210014640652350) (lf 5903633720499123699724) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888236565) (lf 783720896249823260) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559987) (lf 7896044228741662457902) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103053766861) (lf 8486529212276024311894) (lf 139103053766861) (lf 139103053766861)) (node (lf 3522869) (lf 82472901722126) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1171591) (lf 3441023) (lf 8117423157731438084116) (lf 1171591)) (node (lf 8412490009117514285188) (lf 138552827101212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 123159932780596) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 1022418280818081818) (lf 1958091) (lf 1958091))) (node (node (lf 96217938911371) (lf 123156980342830) (lf 6936723457217891975200) (lf 96217938911371)) (node (lf 103915728511147) (lf 1135020366398865438) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285601153092) (lf 1008919578711539770) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1859795) (lf 1022424880169648188) (lf 1859795) (lf 1859795))) (node (node (lf 118208171532435) (lf 16644087892) (lf 118759604551736) (lf 118208171532435)) (node (lf 33538930286629) (lf 927836086876094508) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713690646) (lf 136353266958414) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3178765) (lf 7969714092754625363980) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 918829986595848220) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124077) (lf 1135020367472607278) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 136354744500324) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 96766553096206) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 112159112134684) (lf 7010483406417541988374) (lf 1187973)) (node (lf 127005875298467) (lf 774706000816341022) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026930679425286276) (lf 1008908583326662710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 1130506871300915232) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 16644087860) (lf 104464342564896) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 1135026963468730398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1135024766324490298) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 15235317828) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 138553095938138) (lf 8117540274411494113342) (lf 5972959257)) (node (lf 105015777091763) (lf 8412679162496524402732) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 8486529207877977800782) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440925) (lf 96766418878476) (lf 3440925) (lf 3440925))) (node (node (lf 34636696870935) (lf 125351036878876) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 1035951071275302958) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 1022424876948422668) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 6936669407425293664276) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 927853678659469340) (lf 1318945) (lf 1318945)) (node (lf 105015642808479) (lf 138550947823668) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638257833) (lf 1022408384810631188) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 783713205641134110) (lf 7231844337501482516506) (lf 13624270987)) (node (lf 15637815465) (lf 123155905937438) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 138550679601206) (lf 7047159881) (lf 7047159881)) (node (lf 16040927409) (lf 1022420480646676518) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161207443) (lf 1026922978682372154) (lf 7010591501604692099110) (lf 14161207443)) (node (lf 131404458745999) (lf 94563637559340) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679505) (lf 8486430127586663841868) (lf 1679505) (lf 1679505)) (node (lf 2072827) (lf 6051198665889813790732) (lf 2072827) (lf 2072827))) (node (node (lf 120407194820755) (lf 86864908501020) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717040758936) (lf 981880382318608430) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126020867820241098) (lf 136354743484500) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3391789) (lf 6051198666989325418510) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3424627) (lf 7969822183543728963604) (lf 106501)) (node (lf 8338730055520019054755) (lf 117653516222492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 499745) (lf 119852807913524) (lf 499745) (lf 499745)) (node (lf 909355) (lf 1022418280549646358) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 981879285692973100) (lf 104463939911706) (lf 918813498284261508)) (node (lf 12550758539) (lf 8412553054010376405022) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 138555109589046) (lf 13893214411) (lf 13893214411)) (node (lf 2023669) (lf 16845766704) (lf 2023669) (lf 2023669))) (node (node (lf 10000416900) (lf 138552156414028) (lf 120958090969136) (lf 10000416900)) (node (lf 1466419) (lf 837764094328520748) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 8412697194487219961932) (lf 51133264076869) (lf 51133264076869)) (node (lf 3260675) (lf 6789095450437302304780) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 918828887084204060) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 1135009372356165678) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520908) (lf 1135033564296691798) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3473719) (lf 8117261024846317568014) (lf 3473719) (lf 3473719)))) (node (node (node (lf 139271) (lf 125353251864583) (lf 8560172037099036901396) (lf 139271)) (node (lf 1368103) (lf 136354072313884) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 138553095569460) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056395) (lf 1022424877887946778) (lf 2056395) (lf 2056395))) (node (node (lf 7600770206283894702214) (lf 138550142418949) (lf 8117360113933724549152) (lf 7600770206283894702214)) (node (lf 103915460059277) (lf 1026907583170641950) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285601103884) (lf 963872580610719802) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007157) (lf 1130524465366270012) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 123159664697430) (lf 104466221613116) (lf 7895918115861830975622)) (node (lf 64324987297813) (lf 8412643133699505373228) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 8412679181188222074958) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 6125057699778824273932) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 1026916379263352860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 136351119474734) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971941) (lf 16913465568) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260743) (lf 103363622961166) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253521) (lf 5637373959) (lf 8117315072439892623382) (lf 1253521)) (node (lf 8486322021408760414342) (lf 1008900885134540830) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 918834385179476022) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 1022435873407041568) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 963870384741597238) (lf 6789149506826970382372) (lf 11879456909)) (node (lf 34637904994343) (lf 138553498779678) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198023) (lf 1117012566838296634) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 15235334214) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 126458870685798) (lf 8560181070686570725444) (lf 12416393367)) (node (lf 135802505339063) (lf 1008926174841880620) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043033) (lf 981902372551442516) (lf 136903762043033) (lf 136903762043033)) (node (lf 3408159) (lf 8117396131735627300876) (lf 3408159) (lf 3408159))) (node (node (lf 10551816850933027127310) (lf 918834384642424860) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228309039) (lf 1135033561612337198) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798886) (lf 16845471756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 8117261028144852451348) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 8560027921910960783380) (lf 1597573)) (node (lf 123705863954577) (lf 123158993141788) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015575691422) (lf 981896874993221684) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638241449) (lf 1022420479438716948) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 86870478979102) (lf 8117306067439661121562) (lf 1155085)) (node (lf 3959791659) (lf 138549068726302) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 1135024766056054838) (lf 15638012103) (lf 15638012103)) (node (lf 1941681) (lf 1022425978204897318) (lf 1941681) (lf 1941681))) (node (node (lf 29139004465171) (lf 138550948454458) (lf 6936804530807277813808) (lf 29139004465171)) (node (lf 8781505959783715651726) (lf 1026915279751774252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 981896874993287244) (lf 1728595) (lf 1728595)) (node (lf 139104664395965) (lf 7010429357724455305228) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120409073868947) (lf 86867055984668) (lf 120409073868947) (lf 120409073868947)) (node (lf 136351858360472) (lf 6863008546213539004462) (lf 136351858360472) (lf 136351858360472)) (node (lf 1126020317460381850) (lf 1008926177660452950) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359023) (lf 81373390077966) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155205) (lf 3252619) (lf 7231970434992514236436) (lf 1155205)) (node (lf 55528894341157) (lf 126450682986524) (lf 55528894341157) (lf 55528894341157)) (node (lf 401441) (lf 16643686452) (lf 401441) (lf 401441)) (node (lf 13355938164704931299370) (lf 1022435872735952918) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1171471) (lf 136350985658412) (lf 120956614574106) (lf 1171471)) (node (lf 26941055082509) (lf 918821191039942686) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 8043699252721969889338) (lf 13893198019) (lf 13893198019)) (node (lf 2007219) (lf 1022421581366280248) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 138552290615374) (lf 7231979461982978293816) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 1135009372221947948) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 136354475901004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3514795) (lf 8117261023746805940236) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 123156845395996) (lf 51129237069837) (lf 51129237069837)) (node (lf 102816351084699) (lf 8043699246124900122670) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961569) (lf 136354476015706) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440955) (lf 7010483402019495477262) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335897) (lf 94567060045852) (lf 120956211920916) (lf 335897)) (node (lf 88859811084653856798556166) (lf 16644833308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042054213) (lf 16913268788) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 15234973722) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 102263507337268) (lf 8117396142730743578656) (lf 1187857)) (node (lf 130304812916909) (lf 8043744273325080887326) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849541) (lf 1035930175722389562) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980582645) (lf 1022425979815510078) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 138552827486294) (lf 8117540273311982485564) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 963864884029325356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 1008926177123582030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326229) (lf 7231862344203410636812) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 100059182432284) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 8486466139891008454702) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280612) (lf 138555109982310) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440973) (lf 120955809267726) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646745) (lf 119855827861532) (lf 101165136543766) (lf 1646745)) (node (lf 3288670245) (lf 1135001674700914718) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 1117004869988352054) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 16845635616) (lf 7449927759) (lf 7449927759))) (node (node (lf 1450129) (lf 138550680018998) (lf 6936804524210208047140) (lf 1450129)) (node (lf 91277957943850287122169894) (lf 1117019162029113374) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714383) (lf 136354475753530) (lf 16040714383) (lf 16040714383)) (node (lf 16577650871) (lf 15235514460) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877013) (lf 16644833415) (lf 120960775323736) (lf 14563877013)) (node (lf 105015642742935) (lf 1135026964408254508) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 136353803845716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211553) (lf 8117414146134136815628) (lf 3211553) (lf 3211553))) (node (node (lf 88521357582479) (lf 1026920777309929500) (lf 88521357582479) (lf 88521357582479)) (node (lf 516143) (lf 123157516566580) (lf 516143) (lf 516143)) (node (lf 131407143297191) (lf 1022418280012775438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 6789122476433113088020) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204363) (lf 3391851) (lf 6936768486617095995412) (lf 1204363)) (node (lf 1008894837821472912) (lf 138552155930652) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 516153) (lf 138552155930676) (lf 516153) (lf 516153)) (node (lf 16712016041) (lf 1022435872601735188) (lf 16712016041) (lf 16712016041))) (node (node (lf 80999653353768227677749252) (lf 138549069389854) (lf 8117360110635189665818) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1008906382692761630) (lf 11745468587) (lf 11745468587)) (node (lf 1777865) (lf 1135026965079343158) (lf 1777865) (lf 1777865)) (node (lf 958547) (lf 1022418282294476848) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 963882479503720524) (lf 8117414165925346115632) (lf 46732801155093)) (node (lf 3288719405) (lf 7527091331768779194412) (lf 3288719405) (lf 3288719405)) (node (lf 5704933395) (lf 136353132740684) (lf 5704933395) (lf 5704933395)) (node (lf 1139548161054572732) (lf 8117234002149041668108) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 981886983952621714) (lf 1026907583170199580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11584834534455804051482) (lf 1116992774823395374) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 51133398229021) (lf 1135026967226826838) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375413) (lf 6936651389728249266190) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3416479) (lf 8560136008302017871892) (lf 122887)) (node (lf 95119098552483) (lf 123159664312348) (lf 95119098552483) (lf 95119098552483)) (node (lf 13356277955) (lf 1026938369496236084) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 1022405086678351898) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 837765197128482862) (lf 7010501426313609642016) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651620) (lf 8486421095098641645598) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 1135019268766269498) (lf 14698504331) (lf 14698504331)) (node (lf 2023603) (lf 1022438074040942648) (lf 2023603) (lf 2023603))) (node (node (lf 100615985504407) (lf 15033475156) (lf 8117450199120411656248) (lf 100615985504407)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400518164) (lf 963883575726997582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211529) (lf 6789122472035066576908) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 138550008184860) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224218816401005428890) (lf 7896134300734210031662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 1117019166055645274) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 6493992582353198022670) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 9060122652) (lf 7231817313704694988822) (lf 1187975)) (node (lf 100617059377319) (lf 138553766739996) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 16913465396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941733) (lf 1022413883174158368) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 119855827861556) (lf 8117414157129253093408) (lf 2214731789)) (node (lf 130304812884109) (lf 1008926173902356510) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 1008923976758116410) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 16845881406) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 1026940570734198874) (lf 7969876249829001691198) (lf 5972893719)) (node (lf 31339772698647) (lf 1035922479140995116) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 1026943874168029262) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 6936768482219049484300) (lf 3293463) (lf 3293463))) (node (node (lf 18144022421519) (lf 5637570588) (lf 18144022421519) (lf 18144022421519)) (node (lf 16912982202) (lf 8412697177994545545262) (lf 16912982202) (lf 16912982202)) (node (lf 9003074085041039229124) (lf 1022407284762116108) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457359) (lf 82473304375316) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1812045835) (lf 125353386082332) (lf 8117423158830949711894) (lf 1812045835)) (node (lf 11342766245) (lf 1008901984646184990) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1117005969499996214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 1022420480512458788) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 102263507550266) (lf 103365099356196) (lf 5570207763)) (node (lf 97318524510351) (lf 7600842279266732589100) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101190349) (lf 1135032462905999418) (lf 15101190349) (lf 15101190349)) (node (lf 136905641107641) (lf 5682236762817187397644) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576596) (lf 136354743754852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 138553498894380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1035947767908483156) (lf 1794139) (lf 1794139)) (node (lf 3260709) (lf 104463000387596) (lf 3260709) (lf 3260709))) (node (node (lf 105014032031895) (lf 927843783054671900) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341807) (lf 138550679355444) (lf 4228341807) (lf 4228341807)) (node (lf 9076843046387410583718) (lf 1022438071222370318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473755) (lf 7969714097152671875092) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548875) (lf 3375461) (lf 6789140490831622602772) (lf 548875)) (node (lf 855771900802187406) (lf 1035930175722176540) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 105015911309487) (lf 1026922976333217844) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638257893) (lf 1022401787740766228) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624254603) (lf 16912523292) (lf 6789122479731647971354) (lf 13624254603)) (node (lf 12416524453) (lf 927828389891833886) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 1026920777310175286) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 15235055652) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 123157785649210) (lf 8560262117887677497380) (lf 14161191059)) (node (lf 131403519221903) (lf 1116988376642601004) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695889) (lf 7896134317226884448332) (lf 1695889) (lf 1695889)) (node (lf 9187586568371679461560) (lf 78074720927756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 50031738740763) (lf 16913465477) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639465) (lf 138555109507116) (lf 3825639465) (lf 3825639465)) (node (lf 1558295504352788506) (lf 16644833364) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 120955675049996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3482023) (lf 6936804515414115024916) (lf 1597603)) (node (lf 12013838499) (lf 1035941170838618140) (lf 12013838499) (lf 12013838499)) (node (lf 4094107681) (lf 136353266909236) (lf 4094107681) (lf 4094107681)) (node (lf 892971) (lf 1022405086409916438) (lf 892971) (lf 892971))) (node (node (lf 112711552835723) (lf 918828890909671468) (lf 7010609509406131847194) (lf 112711552835723)) (node (lf 12550791339) (lf 837756397747126302) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1135032462637563958) (lf 6107537483) (lf 6107537483)) (node (lf 811059) (lf 1022435874480783408) (lf 811059) (lf 811059))) (node (node (lf 83418980840616371656237060) (lf 1035940073407561804) (lf 107763951239216) (lf 83418980840616371656237060)) (node (lf 11879686313) (lf 8412535047308448284716) (lf 11879686313) (lf 11879686313)) (node (lf 14698569923) (lf 8486466156383682871372) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 82472767504396) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 94561490010140) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 8043618181331607306286) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103322218701) (lf 1117018066275565654) (lf 139103322218701) (lf 139103322218701)) (node (lf 3359031) (lf 5903651735997144842254) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3473791) (lf 104463537258516) (lf 1237127)) (node (lf 1026913085091496068) (lf 123159932780572) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14161633475) (lf 1026940568519524404) (lf 14161633475) (lf 14161633475)) (node (lf 1958059) (lf 1022420479841370138) (lf 1958059) (lf 1958059))) (node (node (lf 113810124955787) (lf 123156980359214) (lf 6789194540624220913696) (lf 113810124955787)) (node (lf 97318390292621) (lf 963857187447930910) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052438445024641036) (lf 8412643141396086767674) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1859763) (lf 1130512370738184252) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 16912523348) (lf 120958627840056) (lf 118209782145171)) (node (lf 33538930286613) (lf 7896134299634698403884) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419007622332438) (lf 138552290213966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195149) (lf 8117288045344570212364) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 95663149137948) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124061) (lf 963865983540953134) (lf 4094124061) (lf 4094124061)) (node (lf 1859779) (lf 138553767755876) (lf 1859779) (lf 1859779)) (node (lf 3342661) (lf 101164599672846) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253509) (lf 112159246352412) (lf 7231844335302459260950) (lf 1253509)) (node (lf 127005875364007) (lf 6862963501421172195358) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 1116994974383554614) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676941) (lf 1022421579755667488) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 16912523316) (lf 8117450185926272122912) (lf 11879456911)) (node (lf 8707709976289488437388) (lf 1026943870946803742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504262753983479878) (lf 1008926175781404730) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7986798647) (lf 1044959921273897028) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 125359359041636) (lf 118760007204926) (lf 5973155865)) (node (lf 101717107957911) (lf 8486466138791496826924) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 1117018065738694734) (lf 136904298930391) (lf 136904298930391)) (node (lf 3473693) (lf 8560081960708442816524) (lf 3473693) (lf 3473693))) (node (node (lf 34636696870927) (lf 126450682724380) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 136354475655214) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 1022435872064864268) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7010456383720266088468) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 7305649324896429572116) (lf 1138821)) (node (lf 2214846493) (lf 112155823800348) (lf 2214846493) (lf 2214846493)) (node (lf 105015844192430) (lf 927853678659469364) (lf 105015844192430) (lf 105015844192430)) (node (lf 136904835915977) (lf 1022413882368851988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 86870478716958) (lf 7969714100451206758426) (lf 11476885643)) (node (lf 15637881001) (lf 1026907583170379806) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1008923976489680950) (lf 13490512069) (lf 13490512069)) (node (lf 1958065) (lf 1130506871703568422) (lf 1958065) (lf 1958065))) (node (node (lf 12013756563) (lf 136351925182522) (lf 8117423167627042734118) (lf 12013756563)) (node (lf 7010555477762724118670) (lf 963864884029063212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1843401) (lf 1117005970976391244) (lf 1843401) (lf 1843401)) (node (lf 2056411) (lf 6493920523659648335884) (lf 2056411) (lf 2056411))) (node (node (lf 102815008776331) (lf 819741997224149020) (lf 102815008776331) (lf 102815008776331)) (node (lf 136351858475176) (lf 123156979679278) (lf 136351858475176) (lf 136351858475176)) (node (lf 1126020867820241050) (lf 138553766740052) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3440941) (lf 6493920524759159963662) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3473779) (lf 8117396136133673811988) (lf 172037)) (node (lf 1351717) (lf 119852807913500) (lf 1351717) (lf 1351717)) (node (lf 3825606689) (lf 15033073716) (lf 3825606689) (lf 3825606689)) (node (lf 811083) (lf 1022420479572934678) (lf 811083) (lf 811083))) (node (node (lf 7527046280383705464964) (lf 123156846125100) (lf 8117450182627737239578) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 1116994972772941854) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 7600977394952135344186) (lf 13758980291) (lf 13758980291)) (node (lf 2056437) (lf 846777891659677752) (lf 2056437) (lf 2056437))) (node (node (lf 10201768068) (lf 963883578881130574) (lf 7010609525898806263864) (lf 10201768068)) (node (lf 3691421747) (lf 8043618180232095678508) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 8486484170782192386124) (lf 51133264076821) (lf 51133264076821)) (node (lf 3416479) (lf 6936669403027247153164) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 94563637493788) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399583387) (lf 7600977388355065577518) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944780) (lf 138555109851222) (lf 138553297944780) (lf 138553297944780)) (node (lf 3522871) (lf 84671925010446) (lf 3522871) (lf 3522871)))) (node (node (node (lf 204817) (lf 16912523271) (lf 108861583835156) (lf 204817)) (node (lf 56628003266595) (lf 138553095569436) (lf 56628003266595) (lf 56628003266595)) (node (lf 55531042021443) (lf 125359358771252) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056363) (lf 1022435873004388378) (lf 2056363) (lf 2056363))) (node (node (lf 7600842263877932630150) (lf 138550143131694) (lf 96767761055776) (lf 7600842263877932630150)) (node (lf 103915728511141) (lf 1035914782559600670) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980293) (lf 981886979388637242) (lf 13758980293) (lf 13758980293)) (node (lf 7852564565) (lf 15235252284) (lf 7852564565) (lf 7852564565))) (node (node (lf 7896026202252887867526) (lf 123159664713814) (lf 7969876248729490063420) (lf 7896026202252887867526)) (node (lf 93091568025198314593337380) (lf 8486430109994477797420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270019068102) (lf 8486466157483194499150) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178773) (lf 6493992581253686394892) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280076) (lf 1035923578652311580) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 138550142730286) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 1117019166726733924) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 8117423154432903200782) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384593) (lf 9060384796) (lf 96767089967126) (lf 1384593)) (node (lf 2751782949) (lf 8412490003615593103390) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 7896125297933001785398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 1022438072430329888) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 1026920779524898870) (lf 7231871364596804927524) (lf 1187981)) (node (lf 26941189316623) (lf 8486529181489698734110) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197967) (lf 1135026965347778618) (lf 13893197967) (lf 13893197967)) (node (lf 16712130743) (lf 1022438076188426328) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563877015) (lf 16644833285) (lf 8560262135479863541828) (lf 14563877015)) (node (lf 101717107859607) (lf 8412697176895033917484) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 123159664312404) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490079) (lf 101164465455116) (lf 3490079) (lf 3490079))) (node (node (lf 88521357615255) (lf 100061195714588) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228309023) (lf 138555109523502) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563297027211302) (lf 1044959917515800588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178841) (lf 84672327663636) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 6494001592850987663380) (lf 1138823)) (node (lf 88521290481808) (lf 1026932871938015260) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228358177) (lf 123158993141812) (lf 4228358177) (lf 4228358177)) (node (lf 136904835899593) (lf 1022421578950361108) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143932939) (lf 981871589245796382) (lf 6789194537325686030362) (lf 42333143932939)) (node (lf 3020251147) (lf 6863008537417445982238) (lf 3020251147) (lf 3020251147)) (node (lf 1646789) (lf 1008926175512969270) (lf 1646789) (lf 1646789)) (node (lf 1908913) (lf 1022435873809694758) (lf 1908913) (lf 1908913))) (node (node (lf 46732801122323) (lf 927853682350473292) (lf 7010591507102250238000) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 1035922479140732972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 123158993207372) (lf 5839167571) (lf 5839167571)) (node (lf 139104127525053) (lf 7231790286609372577804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120409073868939) (lf 963857187447488540) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 7527091332868290822190) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 8412697199984778100822) (lf 1810525) (lf 1810525)) (node (lf 3408175) (lf 5682272792713718054926) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1220741) (lf 3449251) (lf 7969840197942238478356) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 16643686428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806195463340117327904) (lf 16912121908) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1958125) (lf 1022438071759241238) (lf 1958125) (lf 1958125))) (node (node (lf 43433863553039) (lf 138550008913964) (lf 6493992592248802672672) (lf 43433863553039)) (node (lf 33538393350157) (lf 7896125284738862252062) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698537163) (lf 1008918479199895610) (lf 14698537163) (lf 14698537163)) (node (lf 2056439) (lf 1022424879901212728) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 138552290631758) (lf 8117423177522647384120) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 7600977387255553949740) (lf 12282388643) (lf 12282388643)) (node (lf 102762089264516544363790356) (lf 138553499156556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3547567) (lf 84671790792716) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569883) (lf 1026915279751708700) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029098) (lf 1117004869451481134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304993) (lf 138553499271258) (lf 15101304993) (lf 15101304993)) (node (lf 3473723) (lf 7231844330904412749838) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598057) (lf 95666437472284) (lf 5903651740395191353366) (lf 598057)) (node (lf 88859811120682653817520134) (lf 16913268764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 136354743484468) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 16845586458) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 112159112134708) (lf 101165807632416) (lf 1140973581)) (node (lf 130304007577741) (lf 1008923974879068190) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 136351924781114) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712114405) (lf 1022435875420307518) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910037) (lf 138552827502678) (lf 118759872987196) (lf 1677910037)) (node (lf 1499191) (lf 981879282807242796) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 8412697195586731589710) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162391) (lf 8117306059743079727116) (lf 3162391) (lf 3162391))) (node (node (lf 18144022454295) (lf 102258474123292) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 1117010367009701934) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 1022398488668962828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 5682272796012252938260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646761) (lf 15033475100) (lf 7010609507207108591638) (lf 1646761)) (node (lf 3825541157) (lf 6862972508620426952734) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1135019268497834038) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927727) (lf 1044959918857977888) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 918836587491065914) (lf 7010591500505180471332) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 1135033560538595358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 138553499009082) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775456473) (lf 16846127196) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416458905) (lf 16913268869) (lf 127558113624156) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 1026943871886327852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570648) (lf 138552827101268) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244321) (lf 103363488743436) (lf 3244321) (lf 3244321))) (node (node (lf 105014166282391) (lf 136351656099868) (lf 105014166282391) (lf 105014166282391)) (node (lf 516127) (lf 1026920777309929524) (lf 516127) (lf 516127)) (node (lf 135805189808295) (lf 1022424877082640398) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 6936696429023057936404) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3457387) (lf 7010555462912068419604) (lf 1335435)) (node (lf 123156108083344) (lf 113255335444508) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228259873) (lf 963883575726948404) (lf 4228259873) (lf 4228259873)) (node (lf 9150634525732254580904) (lf 1022438071625023508) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000833945388945089052676) (lf 138549069406238) (lf 96767358402586) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 1116992773749653534) (lf 11611234467) (lf 11611234467)) (node (lf 1908937) (lf 1026943872557416502) (lf 1908937) (lf 1908937)) (node (lf 974947) (lf 1130504673351368752) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 981896877879017548) (lf 7969849220534656024624) (lf 46732801187861)) (node (lf 97318524526737) (lf 7600878308063751618604) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 138552155996236) (lf 6107619411) (lf 6107619411)) (node (lf 1139548160517701820) (lf 81373255860236) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 981886983952621706) (lf 1035914782559158300) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11584834534455803985946) (lf 1135007173332877358) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 51132995575837) (lf 1035951073959657558) (lf 51132995575837) (lf 51132995575837)) (node (lf 3424565) (lf 7010438366023221690382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3359103) (lf 7231979442191768993812) (lf 188423)) (node (lf 125905424130211) (lf 1026938369496236060) (lf 125905424130211) (lf 125905424130211)) (node (lf 13624713411) (lf 1035945568885194804) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 1130491477735243802) (lf 1941675) (lf 1941675))) (node (node (lf 81605370651179753903570950) (lf 918829990421299246) (lf 7231862355198526914592) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651596) (lf 1117004868377739294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 927843783457488954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 15235219512) (lf 2056419) (lf 2056419))) (node (node (lf 118208171548823) (lf 15033491540) (lf 8560172056890246201400) (lf 118208171548823)) (node (lf 837769598262853778) (lf 8412634126500250615852) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 6936696424625011425292) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 95661001654300) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227823600260169882) (lf 8043708253324154880046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 1135033564565127258) (lf 827491) (lf 827491)) (node (lf 3473729) (lf 7010501416418004992014) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253511) (lf 100064484048924) (lf 8117261029244364079126) (lf 1253511)) (node (lf 127005875314855) (lf 136354877718556) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311491) (lf 837769591886659638) (lf 125907840311491) (lf 125907840311491)) (node (lf 2072813) (lf 1022418281220735008) (lf 2072813) (lf 2072813))) (node (node (lf 3288473613) (lf 15033475124) (lf 103364830920736) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 8412697169198452523038) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480269) (lf 8412679170193105797178) (lf 15906480269) (lf 15906480269)) (node (lf 974951) (lf 1044959920871243838) (lf 974951) (lf 974951))) (node (node (lf 2214797333) (lf 1026940570868416602) (lf 8117450202418946539582) (lf 2214797333)) (node (lf 34638307581975) (lf 136350985257004) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 1035951073422786638) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326231) (lf 7010555458514021908492) (lf 3326231) (lf 3326231))) (node (node (lf 34636831121431) (lf 117653515960348) (lf 34636831121431) (lf 34636831121431)) (node (lf 138551150198956) (lf 1117012566032990254) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074085041039229092) (lf 1022413881831981068) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490127) (lf 5903651739295679725588) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033271307) (lf 126452763508764) (lf 104463671476246) (lf 5033271307)) (node (lf 11879653543) (lf 8486285987109820284958) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1135020368009478198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958119) (lf 1022421580024102948) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 102263641767994) (lf 7231979450987862016036) (lf 1812127763)) (node (lf 105015240155303) (lf 783720898799976492) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695949) (lf 1117019163908161594) (lf 1695949) (lf 1695949)) (node (lf 136904835801273) (lf 5903597691702104670220) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 138553767010404) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 8486529189186280128556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558296054712647754) (lf 136354072313940) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3309861) (lf 8117450174931155845132) (lf 3309861) (lf 3309861))) (node (node (lf 105014032031887) (lf 102260219002908) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 927843783054671924) (lf 4228341791) (lf 4228341791)) (node (lf 9076870067985174806694) (lf 15234875406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 8117288049742616723476) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 6936714443421567451156) (lf 286739)) (node (lf 855771900802154638) (lf 136351924568092) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 105015911309471) (lf 1035930175722176564) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904835916005) (lf 1022405086275698708) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403045515) (lf 16912539676) (lf 6936696432321592819738) (lf 10403045515)) (node (lf 15637749925) (lf 86867056164894) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1035927976699134006) (lf 5973286981) (lf 5973286981)) (node (lf 16040714415) (lf 1044959919126413348) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403111059) (lf 123157785665594) (lf 120957285662756) (lf 10403111059)) (node (lf 105015105904783) (lf 837764092583641132) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679561) (lf 8043708269816829296716) (lf 1679561) (lf 1679561)) (node (lf 1121531562716496056) (lf 5682263784414951669772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 50031738707979) (lf 16913465479) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614297257) (lf 918829986595897390) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 16913268820) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309863) (lf 5682263785514463297550) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7010591491709087449108) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 136353266909212) (lf 11476983971) (lf 11476983971)) (node (lf 499769) (lf 138552290164788) (lf 499769) (lf 499769)) (node (lf 909411) (lf 1022407285433204758) (lf 909411) (lf 909411))) (node (node (lf 112711552868493) (lf 94566926155820) (lf 8117414153830718210074) (lf 112711552868493)) (node (lf 11745452171) (lf 8043618172535514284062) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 1117019163639726134) (lf 5167996939) (lf 5167996939)) (node (lf 679987) (lf 1022438073504071728) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 136353133142092) (lf 8117540266714912718896) (lf 83572884127876)) (node (lf 11879686289) (lf 1116992774689177644) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1117010369022967884) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 5903651734897633214476) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477275) (lf 819749693805658140) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559963) (lf 1008908582789791790) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160135155916) (lf 1135032464785047638) (lf 123160135155916) (lf 123160135155916)) (node (lf 3408183) (lf 7010456380421731205134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3506559) (lf 8560145015501272629268) (lf 1368199)) (node (lf 1026915284114751620) (lf 1026940568519524380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8338874188302428700867) (lf 1035947767908483124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 1130506870898262042) (lf 1859787) (lf 1859787))) (node (node (lf 113811198828687) (lf 1026916381478387758) (lf 6936768493214165762080) (lf 113811198828687)) (node (lf 103915460059301) (lf 981871586225848350) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285601153036) (lf 1117005969768431674) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1728691) (lf 1022435875286089788) (lf 1728691) (lf 1728691))) (node (node (lf 118209782210711) (lf 16912539732) (lf 8560280143281303289912) (lf 118209782210711)) (node (lf 31339638464533) (lf 8043708252224643252268) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 8043744299713359953998) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 87970325725196) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 981880382318559260) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 981880382318870574) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 136354878718054) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 7010609502809062080526) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384581) (lf 113258757996572) (lf 8117288050842128351254) (lf 1384581)) (node (lf 6715398561535624495238) (lf 774706002963824670) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878649892996) (lf 1135009372893036598) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676909) (lf 1022424878290599968) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187983) (lf 16912539700) (lf 120957017227296) (lf 1187983)) (node (lf 1433647) (lf 1035951070201561118) (lf 1433647) (lf 1433647)) (node (lf 1504262753983479822) (lf 8412697184591615311930) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7986667575) (lf 1022435875957178438) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 125359359058020) (lf 120959030493246) (lf 10268893333)) (node (lf 105015777091751) (lf 1117010366875484204) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 1135033563759820878) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490077) (lf 6936804511016068513804) (lf 3490077) (lf 3490077))) (node (node (lf 34636696838159) (lf 16643424284) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 138553498910766) (lf 4228341791) (lf 4228341791)) (node (lf 57731273252903) (lf 1022438071088152588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 7231817312605183361044) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 7969732111551181389844) (lf 1204357)) (node (lf 10625473221738958618640) (lf 963882476215304220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015844192414) (lf 112155823800372) (lf 105015844192414) (lf 105015844192414)) (node (lf 16712016101) (lf 1022418280415428628) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624369291) (lf 837756401169678366) (lf 8117288053041151606810) (lf 13624369291)) (node (lf 1400875) (lf 1035914782559338526) (lf 1400875) (lf 1400875)) (node (lf 1646791) (lf 8486466144289054965814) (lf 1646791) (lf 1646791)) (node (lf 1941737) (lf 1022421580158320678) (lf 1941737) (lf 1941737))) (node (node (lf 14161240211) (lf 136351925198906) (lf 104464745218086) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 981879282806980652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843345) (lf 1135020369485873228) (lf 1843345) (lf 1843345)) (node (lf 2056379) (lf 6789068428839538032652) (lf 2056379) (lf 2056379))) (node (node (lf 120407194820747) (lf 837756396002066460) (lf 120407194820747) (lf 120407194820747)) (node (lf 136351858475160) (lf 136351119212590) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126020867820175514) (lf 138553900974164) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3457325) (lf 6936642382528994508814) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3506547) (lf 101165002326036) (lf 303109)) (node (lf 55528894275619) (lf 15033073692) (lf 55528894275619) (lf 55528894275619)) (node (lf 466993) (lf 125351037141044) (lf 466993) (lf 466993)) (node (lf 811051) (lf 1022424877619511318) (lf 811051) (lf 811051))) (node (node (lf 918828891447050372) (lf 1026915281966759980) (lf 8117540254620284813338) (lf 918828891447050372)) (node (lf 1417261) (lf 1135009371282423838) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 918836584202731578) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 1022420481854636088) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 123159127826510) (lf 8117414170323392626744) (lf 1237015)) (node (lf 3959857203) (lf 8412553061706957799468) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1117012568046256204) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7010456379322219577356) (lf 3449251) (lf 3449251))) (node (node (lf 51129237069845) (lf 963864884028997660) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911276699) (lf 918829987132964910) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553499295948) (lf 1026943874973335642) (lf 138553499295948) (lf 138553499295948)) (node (lf 3359035) (lf 6051252710184853962766) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 86870478536732) (lf 8117540251321749930004) (lf 335889)) (node (lf 56628540203047) (lf 125359358771228) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 126458870415412) (lf 46734412161093) (lf 46734412161093)) (node (lf 1663147) (lf 1022438072027676698) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574581174406) (lf 138550142418951) (lf 6936804522011184791584) (lf 7600842271574581174406)) (node (lf 97318390243469) (lf 136350045732894) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738507) (lf 123157785247802) (lf 14832738507) (lf 14832738507)) (node (lf 7852564533) (lf 1130531062436134972) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551489900678) (lf 1035945571099918422) (lf 8117450201319434911804) (lf 7896026205551489900678)) (node (lf 93091568025198314593337364) (lf 1117005968828907564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972895731106496662) (lf 1117010369157185614) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195157) (lf 6936714439023520940044) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 136351119163420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 8043744282121173909550) (lf 4094074909) (lf 4094074909)) (node (lf 59930162274341) (lf 1135033565236215908) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 104463134605326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646737) (lf 117656804573212) (lf 7010591492808599076886) (lf 1646737)) (node (lf 3288670247) (lf 8486276979910565527582) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 8043699250522946633782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 1130524463487221792) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 136351656747062) (lf 6789194542823244169252) (lf 11879587985)) (node (lf 34637904994319) (lf 1117018062517469214) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 1026943872825851962) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 15235481688) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 16644833413) (lf 120959433146436) (lf 10805780629)) (node (lf 105015642841255) (lf 8486484153190006341676) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 1026938369496236116) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522847) (lf 8560117989505461846028) (lf 3522847) (lf 3522847))) (node (node (lf 88521357615247) (lf 981884780365135900) (lf 88521357615247) (lf 88521357615247)) (node (lf 516151) (lf 100061195714612) (lf 516151) (lf 516151)) (node (lf 131407277777095) (lf 1022399588314824718) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211609) (lf 6051252713483388846100) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 7231871355800711905300) (lf 1204359)) (node (lf 123156108132504) (lf 1035940071326973980) (lf 123156108132504) (lf 123156108132504)) (node (lf 4228325425) (lf 1035940071326974004) (lf 4228325425) (lf 4228325425)) (node (lf 136904835899561) (lf 1022424877485293588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143965709) (lf 123155906617374) (lf 6936768489915630878746) (lf 42333143965709)) (node (lf 3959808043) (lf 7527091324072197799966) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 8412697182392592056374) (lf 14564270277) (lf 14564270277)) (node (lf 130857723297968) (lf 15235072038) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 29139004497941) (lf 112159112200268) (lf 8117396151526836600880) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 136350984994860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 1026932871938080844) (lf 6107603027) (lf 6107603027)) (node (lf 1139548161054703836) (lf 7305577262904345001996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 837756402512576650) (lf 981871586225405980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 32439015923739) (lf 819750795330633774) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294605) (lf 8486484176279750525014) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457327) (lf 5903633721598635327502) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3187075) (lf 8117414150532183326740) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 16912121884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 981902372551442484) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 15234940950) (lf 1941731) (lf 1941731))) (node (node (lf 43433863536651) (lf 138550008930348) (lf 6789140497428692369440) (lf 43433863536651)) (node (lf 59926403915789) (lf 8043699237328807100446) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 8486421110491804434490) (lf 13893197963) (lf 13893197963)) (node (lf 2023651) (lf 1022425979412856888) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 117656804573268) (lf 104465953177656) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 918828887621337132) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1135033563625603148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3383707) (lf 6051252709085342334988) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 1035922479140667420) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 1135019267960963118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272225) (lf 8486529214475047567450) (lf 15101272225) (lf 15101272225)) (node (lf 3506491) (lf 8117288046444081840142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869320014184452) (lf 95666571690012) (lf 6936669408524805292054) (lf 79791760605869320014184452)) (node (lf 96218610196643) (lf 1035953265466703900) (lf 96218610196643) (lf 96218610196643)) (node (lf 97926090784102505085681668) (lf 138553766740020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 1022407286104293408) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 8926167092) (lf 7010609512704666730528) (lf 2214731791)) (node (lf 103915460010125) (lf 8486466131094915432478) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738501) (lf 138550948036666) (lf 14832738501) (lf 14832738501)) (node (lf 16980549861) (lf 12751495230) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797335) (lf 123159933132890) (lf 120958896275516) (lf 2214797335)) (node (lf 34638441930791) (lf 123156845723692) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108003719927611542) (lf 1117012568180473934) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227927) (lf 90169349013516) (lf 3227927) (lf 3227927))) (node (node (lf 18144022454287) (lf 112155286732828) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685099180) (lf 1135024765519183918) (lf 12685099180) (lf 12685099180)) (node (lf 134705812644005) (lf 1022401787203895308) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490125) (lf 5903633724897170210836) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7379454317793767374980) (lf 15033491484) (lf 103364159832086) (lf 7379454317793767374980)) (node (lf 7046766629) (lf 7527055295275178770462) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 8043708257722201391158) (lf 127008023109831) (lf 127008023109831)) (node (lf 909391) (lf 1022408385884373028) (lf 909391) (lf 909391))) (node (node (lf 1543675923) (lf 918836587625283642) (lf 8560118002699601379364) (lf 1543675923)) (node (lf 97318524510375) (lf 138555109392414) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 8486529196882861523002) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775325369) (lf 15571116136) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942553) (lf 16913268871) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 1035951071141085228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117012018962432152) (lf 123159932780628) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3277089) (lf 7305766414088694906892) (lf 3277089) (lf 3277089))) (node (node (lf 105014166282383) (lf 138550679355420) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341815) (lf 1035927976698888244) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394310) (lf 1022425976594284558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 7010483405318030360596) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597579) (lf 3506539) (lf 7231916391796985692180) (lf 1597579)) (node (lf 2617548835) (lf 963883575726948380) (lf 2617548835) (lf 2617548835)) (node (lf 516145) (lf 981897974504865844) (lf 516145) (lf 516145)) (node (lf 909421) (lf 15234924564) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 783720902088310828) (lf 6936804518712649908250) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 1135007172259135518) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 136354475720758) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 1130506872374657072) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 123158993608780) (lf 8117423173124600873008) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 819749695819005996) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 8043744298613848326220) (lf 14698602707) (lf 14698602707)) (node (lf 9335178535360133824700) (lf 8559955859918876213260) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 981886983751221386) (lf 136350045290524) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11584825526706189451290) (lf 7600896323561772761134) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890977997) (lf 136354475982934) (lf 123709890977997) (lf 123709890977997)) (node (lf 3473717) (lf 7231799294908138962958) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3383707) (lf 7305766418486741418004) (lf 319495)) (node (lf 125905692598437) (lf 1035945568885194780) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 136353803845684) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 1022408385213284378) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723237347941498886) (lf 95666437783598) (lf 8117306070738196004896) (lf 81605370723237347941498886)) (node (lf 90673421238057828838834188) (lf 1135019266887221278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 7896134307331279798330) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 1044959920468590648) (lf 2056403) (lf 2056403))) (node (node (lf 118209782161559) (lf 125353251864660) (lf 108863999754296) (lf 118209782161559)) (node (lf 31339638579237) (lf 8486421102795223040044) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 123159127425102) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 7010483400919983849484) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521677) (lf 819750793317302300) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 1008919577906233390) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 138555109883994) (lf 843875) (lf 843875)) (node (lf 3522881) (lf 8117315068041846112270) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384583) (lf 100064618266652) (lf 84672461881366) (lf 1384583)) (node (lf 100617059360931) (lf 138553900974108) (lf 100617059360931) (lf 100617059360931)) (node (lf 918844288368394372) (lf 7896044233139708969014) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941709) (lf 1130504672277626912) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 15033491508) (lf 8560136014899087638560) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 8486484145493424947230) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 8486466146488078221370) (lf 130306960629901) (lf 130306960629901)) (node (lf 974935) (lf 1022425980218163268) (lf 974935) (lf 974935))) (node (node (lf 5972893717) (lf 136354072666202) (lf 107764890763326) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 138550008512556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549287205854838808) (lf 136354475917390) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3375389) (lf 7231916387398939181068) (lf 3375389) (lf 3375389))) (node (node (lf 34636831121423) (lf 119852807651356) (lf 34636831121423) (lf 34636831121423)) (node (lf 16912982188) (lf 1135026964542472238) (lf 16912982188) (lf 16912982188)) (node (lf 8707908163813707907236) (lf 1022420478901846028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375445) (lf 6493947549655459119124) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9597722763) (lf 126452897726492) (lf 118757322850326) (lf 9597722763)) (node (lf 12416524455) (lf 1135002774212558878) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 963870381587464246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958095) (lf 1022424878559035428) (lf 1958095) (lf 1958095))) (node (node (lf 10134659219) (lf 963872583899070522) (lf 104464611000356) (lf 10134659219)) (node (lf 97318524477583) (lf 8043564137036567134252) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695945) (lf 1135033562417643578) (lf 1695945) (lf 1695945)) (node (lf 1121531563521933528) (lf 6936615359831718608908) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 32437673631771) (lf 138553767026788) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 1117018063456993324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558296054712647706) (lf 138553095569492) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3326245) (lf 8117540246923703418892) (lf 3326245) (lf 3326245))) (node (node (lf 105014031999119) (lf 963872580610506780) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 102260219002932) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 16845488142) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 87970862596116) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p31875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc4be897f00ed4a3e948860f251d4a4635a86ad0dfe05e4380528fa5161ad438786ad19f64a440ba817918ae1bfc34a83c1251d4a4635a86ad0e0615bc6e2528f9d3e10cc731495d92ba256c03b528d92ca259c03b528b8e1e0f6a944c5610e7f015c39f87f2a50f010c18b477990661de2942c0e700ed4a0e03b850f1b894a060bc80768ffb1b7c28e857f0ffa200c3db8847073a49fe3158722833b1afc35a927e8337067400d819aa4ff15942a8527d863e49ee3408312a4f30e749398584a4ef0dfc1bb810702d6052a93ac33b067212c2939c7b90f821ffa938c0ef043549be41a87eaa4db197462d526b893649a60bc828924c303cc03b51cf8306166c8e7525d8f821ee292cc7ab246f209440a520f8c66483c3da523386360bd2910c4770bed482e1f1920aa3071c3c8c152158b7e48528fac265062146ce07280caa357191c3618590a31b11ac2f45183876a1acc38c517d8cba1c623fac28907251f4604c845509911cc638787310776460c19c833b24651cde39f80568e631c3c32782a9055645f2337cc5b23663124628866f0b2a169492c89e7183230cc3fa84a50e6e1f4440287312392315432a84550992026458b829f0cd646aa398cc51236631243378c330a2e169460c84a513ce16541ea8b1701321964902466fa366312493083d513ce2c5c61985990cde44ac20f842f0636459c8a2918d171d19be38791b3189249841ea865d0e2e279c6198599162e1b5c62a86570b7a145c35986af11c61a3491b8b8f054a488419183210ca215fc85991f50492128404787fb1f0a441c92e8731056219bc933c81d0c6548de38783f30cf20a448b383a50ca2128491b5265880e0852930c70f24c1497e33084b5248d497658b89e711c63064057925ca367497c4f38191152246cc2578589183249941d383f522ce16746195265a366497c2c4863b0e1e1c7462d52638b421c6c358858aa367497c0c88a911866498c1fa8c5b13ce314438785a122ce162c2ce86b123663062931d25f18a21c3c1d38c5b0b42498632e871ca4bf497c62d522f8e1e1b1c19c833b245e164a92fcc510e1e238c2d0858f0b1a18ec25d84af0d62306438f8c3307aa279c58b80af0b3a497604c8f84a4b70ccc90d52598b4a30646199257894a488a337c70f0cde19dc33c8c25171e12ac92ac2a50ca1494e2588650a4a320fc3fa524f88ee0862926c67f23d1492e0838150a41b1c3c199920c8aeb1c3c1998407076d15c62b880730ae91e663878798a4931bcc0a3837e8aab19841ef425784ae0c5a2a7c5550d72153a923c67f0ca1491625b84b3004d490e2df85eca483170c34184770dde17f291fc28104f6177291ec5c30b8e09a291bd2370c65206639b88190c6548ee31982f3103620ec3ca523984fa0bf41945237903e15f4399c7330ff948860be870f077a10249108a90a46b20ec3fb5233897648ba918c08f032648be25c8026896312c425680268e5b1cb43fb522d80460662915c08f088a043c0135229a432210a913c5c50b8e009a3eac8250fa9468e2d291a2a44b19b48f452238a2e165c2be52218302279a90fc5c10dae198c2ee521d818e0a942048312a4371bcc0a383788f3306441c747358e6a1e62211c42306bd486641a8812a42f0a5c179521588d617b2909c29107e60c6c391920105e5484631987fb241f209440e520d880e0ed2905c3310731482628a8540a40f147c37981470aad48162be9203898e1fd441f87d08f2f20943cb52018f2e2094422473f90461cfa8ffc03704f60884122436986d20e2a8fec0ef043902a601982d1015147ee3a791f990721dca8fbc51f0b19041608281030d9147d634080b10152197c04282a70ca104b601a812c84331bc410c51f3806a05c403b51f18b8617cc32851ef8442090a8f6c2870c3947ae0248441095611e28f4c70f053e19428f3c4ab0ca14796023827f00ed049e0808171024d478e14d866d23c312bc32851df82ea08528eec049092601da8edc101024d47668ea80ab0cda0b728ebc3a7032d475601980a88f8f09ec3e351d382ea086a3e3c047044209aa3d8c8370f8d1dae3d8883b0ed547461fc80b903d5473e1cf91cd8d4e160a8e5c23307a61cba8e4c70b0cc61b5c38c51c78dc2100439151c5893a01da8e1c7370f5e209c1cc862f0d51470641588350f6546fe07f812aa3331c348cc472f8b3a115436680990b7a1754403872f0fa71e343e982bf0c6213228dec06b0ae546ee34384f8a373062c0c78026a317147c386918b0b2612e423d51b7907e1eba396c72d108145ee8bd8592a36b11c401342bf8cb20afa8c7c5bd0d9e195c8c751b38cd21c5a8d8c1470aa146be3fa851708aa1cdc3ef8532a35b080c1808200a35716f422a86cd09921754049822d05c546a62e085daa34f1bcc36451a587d246428d1c6690e3946861fe817f0796467e149839c8f7f1cd43df519d892e1bfa0f4c13103d1466e386851f233312d42c551978e1a462a8cac841232720ec3d842bf81320afa8c8c32f0731463e11985d4a31b10141c6518b896a0e3e28f8592871b0e3c038838ca3130ccc19c826aa30f10ec24686d508c520f641f883ca30b1ccc42351838b221b1c1dd518187a245fe04c81cca2fb16448bdc5250a4e009a10cc5c30d0a09942fe4217842e01ac10c5179888212028bbc46b09c9) (ReplayFast.packedGroup 6 0x1f439e894480fb16f478f807d0b96173c31945cb8b7a00d401c904b0b9618ca3a1c0791e3e1cf608e8884817f20544c085ed11ca251401c86bd12fa00d401b86030462404c881852f220a1bec1c290f68143028405f41158d020a9420283168143251401c86bd12fa028487e81148e5313f4066444d80c6019c1944115806600dc01c90bd01b63d4a050c5ed11ca251401c86bd12fa2134019802908c208cc11788b502361cf41a3811d022a0d243a18455089a14bc2e6800b0e5220cc3a380a11ede1bec7c147439e6e1a3479b831f00c600cc006805900721d0c06d89751e021404066474380c6003402c803921b23ed416180cd09da194239ec03500723c7c06d8fbc823700cc01c80d701aa3d042e68f48817f1cf401c86bd12fa17b440a874912a623944a280bf1136046c466824d8d021a5c18f88b5079a1d0c442411b902a2604472894500721af44be884d00520b9c7dd8f8b0236045402b87390e7620dc41c87250e8a093408e809a849b00cc014803700723d4c7a5844d049a002a7c5c063006a003402c80371f16400c27880cc9f770b9c031800d00b200dc03382af06360ca434b8fbb0cfe033244dc8f111ca08cc45a8f37063e2334442811d113502fe39e80390d7a25f42f688150e9226044728945109a01640098069207623343408697063e22d411983cd0e86027405f84e308f6411c87ec455244624a2823c037007243b488185e7220140ee39e88151302254c47888e5128a00e435e897d006a0164009803700d2221408e889b2016400c22a847b200313f4494489b910a239401a8039079e0fcc7d7889b041a3ef67fc85cd20013ebe01a80391f7a173481e8faf20653ef6823903b1f5f101c1ed4f37806600dc34b864505bd3c7e01a803300723c7c2e68f148e9326044728945006a0164009803900d2180422992b720960d1c89e86fb22da12144ba916b0a0211ea39ec815130223944a280390d7a25f40198059002200dc033826905ce1a0434b82fd05fe0c7c45a83cd04664adc3a187490e7a035c06a8f368e7b23944a280390d7a25f4426809d0e791d267d784211f791d0e01a8037023a0f7c803473d80721af44be884d006e02ec1fa897521fa142422a8928813b00d40198029006e00e43a58749106620dc39e874300ae046c785900b08aa027295bc037007218042299102902b20544a988f10bda1aac959867d0bee1ac402c801300d211e44ba85650e0e0db42a849538bda1aac03280590026019c034835512ea254c4c0867d0bee140423c838b0aca1c1a4a9c06700ca0d5437288e5065a251436586ab00721af44be85bd0ce20e2c1f787070aca254c28a882b8d5220ac41a92b590861c8a959c67d0bf1482614882f28bdb17b449988158a0225d23f5c6eb0aca1bfa2f6c9750cee00e435e897d0b7a4ad433e86811302233436e83f30e4621144218825106a20543f585ed0dfe159495992088bdb1bb495b88f1049e17b295ac9750cee142449484a3256a13943ec87dd106a200c3f5884724121bfc36d86ed0e460fbc47852098ab215944a989450dbe482295ac469256e1bfc2fb856525694ade37486eb256b2604959c46b12a540363768700a00700d401b9013201a179c80146bd8b821af24a3c28f053e24441fd8723065e210440ed1930731204e40988350fb11af636a860f0bb5118632686bd128e118401b80330d2a0b7c40e92238a1225d240ec6090b7a1c3438789290caa25844888981116a129414986710c66207441287fb24462512958c82510114abe0b6837aa55b1c3c1808410a55719c42f452a990661cf402b52a782d601da17ec2fd04d14a9609e8550a5473a3472f87028eab20dc3aa52958ade01da72fc1751cbd20a641d88290d514a4610792910ead4a3e75581210fde3ac641c874e9d57121c2b046ad80ae026c320cecf0e7511864a3861b0d7a3ac438686b50d5a4a3c320870308c24a5403b81771d554a866da8d350b2e361a94fc16d029147e68fc8744a53b067c100529b88fa13e2949c56f11cf143c03b46418c824a3c4a3861b1d62193447383e125264a6c1c4807701ce0c4c38783e907e62eaa94dc70f25054a4e1f086c10d6a1c3c022804712260dfc1fb88f293070cbc1988bfa8f5320d43d448e7928e4a3c304861b0d7a3ac44c1929311cd2c661e783d11631260e947929491cf1bf42de870d0d7e1ad4387807723ba01144b189131306154c33886dd12aa147439188e710860cbc94cc6cf252f20d441586a8a52b03c4755529382ea3aaa3f8c8330fe14a4641987749d5739cc2198eaaa51f1a544a3528387d20fbc6334ecf90721d12762c14706f53a360bb8e5f81de01da4a3c6bd1d621c3435a86410d5a1a5c37f870125220a240798e5f00ee11864b189770032172428485b1125611844bf89469cbf1ab435a86ff0e1a00e44b089750a1216c4494894512ff11542cb916e8d7b3ac435e86b50c821ab4945928f12fe183c34b85db0e020a24079803900ee479432086bd0d6a17e4024870f1306244c72f83c111cd397e7678e8d0bce3b124bfceb10c82397c4bf82890c361a5a758c6b50d5a3a7e30c849b0dfd25fe947897d12fe4a0a74ec0f100ed397e947928b0d6a1ab4380861b0c32397c758842f08623a7c9498e629cbf4a3c35686b50e02186c30c84290856109c74e8e5f2527)) (q (ReplayFast.packedGroup 6 0x41960bb821ca09715b494a4f499e92286c68e85991a61411e0d181b71e6540ee0b6816b0e05404e35d86b320071bfc3808179071540062b5854e9f7b0e1c03b4fbb9f7606ec0df8f1c9f77414c0db8f849f6b1bb430d83870e013ebe8608fff068e43527c5cf3f1fee07148704f83808a011c1bf4f6f9f6a41940f0908a9ea7167422a8f409ea3423c83381e11f6d3d2e00a801703313d267a4859d0b3635fa7a4ca370b2e29327a0d049215a06ac7be4f3795d6083452a4f1f8dda0e2409d83789e0320f44024e018dd615324c0c5bf0cea1b9412785ea92a71ac42a38702928f16f4402879b0ba60d342ff83810e0124ce2e1880691e31e7c3c7c8250f1d226e0d58e3a909b11ac775481ba1063fc40d58f38902b0a5c9054809852e4642403c6090dd24aca3edc2c30ca11ebe28084bc8f271e34125831905e51e36304874f8cfa1a5a3a2c035006600dc3a247498a3a15fa3a1c8250fb51b2e1f983e911751ab63018f3d0356421a301c1a3036e3cb214cc68d0ca101f6297928e80b3016401c86bd12fa01f422982988b9f08cc3a14299916a00dc4728233079a0f7c73d407d80b201f42ff80390d7a25f446688e5053222d4172c2330b9d0a663248033006e046e34a82de813b00d40198e151bc206dc732405980721af44be805908a61a0403e86091302118404e88e5116a195c2ff85bd0d9e1d0c1e685d311e2201440486ad107e209418c87af101e1e7c36e86710bd6092c08d830f051e0a948d2891082371014488842f065e0d3204ec60300b3019c02c807d0c12004413488cd013a26042ff80390d7a25f4031803708c20fcc47282990b9e22d408d86ed05ca1b2c48883c107b643e208dc8e500ca00dc033811a85cb00e435e897d00fa17fc46688e50b9e0b9445a46418b6647f214cc07d0c12260446683f311ca019c02c801104d20194320829911e20e2c127838322150a6601c86bd12fa01f4304898108c223344728233116a190433a806700b20044134809d00c600cc01b86ed0d96244414c83c105be1b744a346cb86660a7c1bf83bd06ee07b48ef4641919a0fcc03e8609130219d42ff80390d7a25f42de88e50c8223c4372824f0bd64964126464180721af44be88e5046622d404e82e5806600dc320829907b60b92320c06500c6499204ec0390d7a25f404e8453116a01f42ff86410d9623c43a188e48e8b402485d81b71ea11d0e32b85bd0d9e0f3419683830ba61cf61a68729901220943cf46cb8c820274229868100fa00e435e897d00c6003402c801308c21ab418c86cb06660a9420283bd0ca20c4c2768975019614240c884bc8d9722d401b891107860f6421990b88d5b22d432b85ff0b7a239436783cd0ba6201c41a878d05760a3c1498911066610141ef83b48c830274301c453116a00e435e80bd12f918068ad91590a7e41e22f6c2930786482a229c033006e0c7c14d82de813b0274472411b91e20e2c127838321d5027601c86bd12fa01f42ff88cd0236173c45a86cf07e600dc14c809d070210bc22945cf8d9e16f432b831b05220f342e982bb0b97201c41a878c813b00cc01b82df05ca027414f83bf0f5e244441f832f0f360d32229d0b5086243ba14cc69500f90a5618d9208849b0cb41c1835e823700e435e897d11ca08cc45a807d006600dc34a82df05ca0a7c1ed40bfa3821aa2051c83f0f250276019803705be0b94147829f077e24441cc832f11c901f6032806300fa1abc35b86ff013a16dc10e409d80fa1abc35b87010b86260401c86bd12fa21340328035006600a401b8067013a3a1c72b8ddb1c1239fc301860101b605740db80570e7620e43a78421014639f409080f706d2389a04ec07d0c7e1a5c01c86bd12fa027418f88b5017b08cc47240a380721af487e897c813b02fc4a285c31302019c02c801104d202f442680a3013902fe0318067055e0ca205ec603016f09b474c40a3823600d40198029016e114c22a85cd1bda39d4710815d036e028a05bc035006600a401c8de31cce385c772807902ba06dc30086ac8143190402b409d8b862604031800d00b2027422a85cd12521ca4700409d80ce01642e1801104d2018c00680391bea3b9474880cd0bce13c476f407d80721af44be894511ca254c03e80a1049a027205ac2fb06020ef204ec0390d7a25f44a28953102a02fc03e80a111ca0a54466809d006600dc01c80d5016a173a04ec06700b200441348981002601a404e845512521cf480184fd08f502760338059002209a44668981256e213403180350066004c01b803900d2402c8768f53208e0474176807908f643c404e84e3065202dc05e4295902a26040338059002209a401c86bd12fa25144a9807d01420a6447240a380ae190405140a191e2239411988b51e6e0c7c46683f3014102de79b831f119a019403181d30172086c2808932814323940328063110a085408e83cf1f5d01f605b807d017e02842f688e5128a1b2c01c86bd12fa16f4340869706320c7c45a8657079a0a5415d878d106a201c87e85d4816f01f405f80a1128a00e435e897d006600dc46685cb016e01e42e7c9331ea6115480045cb902a26040338059002209a403e88e5128a0a6639e8f8a80fb02fc05080390d7a25f440a898111ca251411988b51e6e0c6418f88cd0cea0fcc14c874305ea1e5441d881b11ca) (ReplayFast.packedGroup 6 0x12bc94753078b3616022fdc6e90bf54c16364843f887e117a981c6d1252d45fe106917ea60317fc37f52fb803a0cf22fdc6070bf548fe08e81ca8bf717dc2fd86350d0a48fc97d8266a5ff089412052fd81ce0c4a97dc2210bb94be621d8478a5ef1694967460d8ada183437f52f5a4e618aa979c28104cd185633186d70e2d176e30a85da90570ff4197882aa5a3198c96852f188aa484a977c08701914bb63699267093e1c0a975c10702d60522974c1790af14b9e14f83baa5cb0a241c552e386260c54151826aa5c3150493787f8a5bf05c409452dd854a0ed296dc3fd0f7218aa96cc233128d4b5e04380d0a5ab0414094517b8caa45ea909c5972426495a969c841246a495a968c6d723514b3e3348716a59b021c06552cb8c761c5a964c107032d203e3718845108648dc937880f0a8217fc2ac8706a58f1f9c40552c58cd2168c38b52c3896a16842c552c181ce033a95fc7430ff54aae3348718a52712942be528f8b3e162a93bc2830491499e3698700a4c7145c919c4a90af9484e29991d98f8a1fe28e7c023029146c60838148a31b153c2a685230291462e2ff85d0a30b147c2c5517b88aa1742885c297074142f607280cea11702cc919472b8e4a1caa4a3c6cf128d41e602192be863b0c7494750478b82442a72fc05d20f1254e00a908a907f1434949483b894a473a41ccf8324ed20de386917a906b00cc8ec45db8b82176a419c6e3231920c63869262905f19e4909482d8092462a397c6590e5d209e2df9184904b1bcc8d848238d72254a410c1bb208d02d638780b48c0706e4301480f8b7e4aaa17ec04705f9200e1448e5e86d305ac1b442578546095a400c285071517462de85d0823f00b408f45e98b7e17a211ac02f046908de017823688b300c422c44578062115a22dc03108b5027e015809e813700ac04d4137807a04da09ac03d026904ce01e8132824700b409140bb807602ea129c03f04a5095601f825484a300fc1284125805a049211cc02f04710486016812088db0104236446f808211ba2f5c5bf0bd51e2e41d878a8ec320ec3b047e190761f823a0c83f0e811f2e41f880e8f4b20fc3d2400b9046002a3c2c8230f091dee411877a8f83208c3e5478390661e0a3abc8330ead1eb63e087ac8f471f043d147918f821e423b7c7c10edd1da63e087688fcf200c3f347d790061f5a3b6c8030ed91d9e40187668fc72094933479d906a1e723e2c8350fc51eee3dd87c48f9f1eec3e7478790021e1a3bec8010ef91c9e41c87268f8720e43e14725906e1c92354c8310d51207e41786a88fef20b43544741904e1aa2319c8210c651cee40f863280af1d0402b47398e76015a395c73900ad002e395800a8e4f1c9c00547b9a17a1ee2315c3fd030a0e6c353839d0c621a843158723108220ec3fb85848ba716f42e945d58b7a17528e5c659239549660249258a4cb012493252238086488a94fc045253d46ce02191b2a567170c95944618e16118293ec29b24f945f6385917c815303ac054523f8b8248fa90ec6872439492e022924aa3471c2c8d1438f8e1a0e3a8fbc70d23ed47be13d91ee824f00d409351db806a476a133c04704cd09a6023826884d7011c135447d809211f2240c049090111ee024847a88f3012423c447f809211fa8bcc04922f1090e01b8242a313011c8c4458f8e1a163a2c6c70d0b190ef638783bc8b271c342c9458b8e1a162a2c8c70d0b211c6e385871a815f00cc05740ab806602aa115c5c70455111e2e28446825700d409540cd80860332068c04301a117f62e185fca37f00d48df414b808a052a0a6c045029905460228150829f01140a740cf8086033a064c0430191032e02180ca815b00cc05640b1806602c2094c0350251052602281488bbb17042ee45e18b8217822fdc5c30bf517e62e185f88bef170c2fb4241806e0902124c0370491091601b8244848f00dc123445f8072117a232c03908c9118e01c846288cf00e423343b58e1e0ed21dbc70f076d0ee638783b887771c3c1dd45df8b82177a2f1c5c10bc51c7e385871e8e3b1c2c38e47198e161c6238bc70b0e2d4a5602192948d7b196c35e44538cc2114a8d5c70d235548f6023923ca30f00e48c347258e4a002a95fc0c901124af60458650a57711f42e284430d914ae632482ab05521b2495bc5210a46009a048c649012101f60af803100f902463238091244d4abe95790cf085e431a957c4310866444a94dc445097a006c29451858ce217aa3eec67709ce1c8c8c287dca52b039c2769222a51f0a6c07380ed06221f1c16f526589d64966220847aa4931abc35b86fea447022c06552218086011c18848078b86099440352098daa17042ee8701050a400a8e0c6d50c1e1bfa8d2c3b10ca10aee32b8233057546461998407249145b6375867f0b86182491047098e1245ae024854ea2b319d489ec6dd0e45442e2e38649048a0b7a882c5bd0b7e373a881c431219543f6217843321a943de36e86df1b553ef61c48fbca1df45d488385cd22dd43b63768389255e1c1a875c6e10cf20fcc127824d21831eb485ec7c110921c8a2edc6d5233a176a85dc6eb0aa21ac43815079827a15ac83c50b5a1ca173485f508b803e12dc94d47098dd6153c3848550a0f31bac2a78551091e1c26221847a8e0f1c1c35587089ef33de482181b721c1))) (q (q (ReplayFast.packedGroup 6 0x241c48286c51c920fcc1f78ba718c63c7c061863f0c9249f418f80c1061e1a5c24e91e481871adc36283790282489c061927c9c930f54483890514061adc357866b1bc2499c9768eb30c3610c42178e6525463a826f0d4211cca10cc75082d11bc206940db8e49024e3852a10d421278550a618f8696a84f241c4828a030c7e1abc0e9820d07ea085c7328411081e0c7c7da86970c32396c82380ed1f7a10bc72e5425851a0e2aa11c1010102489aa10c06d01de03a4823541f8d5e1c5aa0ec7ff24ba0e6aa0bc5c31b8e19c436e83d519e60fa462883bf0c7e19aca0b85ff0d2e0c7c5f287b91011505e2e18dc70ce21b741ea8cf307d231441df863f0c9217042e28ef7283a11a4a0b84930bd2187423d8811064a464c40484f106222f92a0ec5c31b8e19aca0e8d5f283e21346cf541f8d6e1b0c2ab854d093e05b42bc541d8c7e191c32485c10b86141427c8695093a13f430e828705be01fc055541b8dae1c7aa0bc281282d506633391a8a82f124c30e454b8876118a2a4c5490a961b222fac5f10bea1bfaa0ac2210481504e07591d4a8230ce415483b4a5e717f497985f6a81f178c14391a8a81b19b4171540b82e6476aa04c0e325dd0a663498298a80f01140218208a80b06444e793fea8074ff41dd5401895e167c2c753ff83224ff41de49cf8d8e273a9fec64f05520aac41b53fb81de41929fcc45527d14fde1428248a7eb24cc3c6827d137d4fce3699354a7e327444e453e38dda0de24e8c62113a14d1e11993ee906716fc419522f8da645f2909c1e71f61462e0b4814a939f164c25d922e939b147c2a649cb88ee1bbc2a649c78dda27024e2c7990322193c1de49c381020ee24e0c70f268d188631086d3139d26fe0798328937b0ccc1da46218c42273a4d1c8190f111fde3f187f68c434bdc4e189c50c42112422a86bd1395188697b89c327ce16844e384a5138a145c2ca93e3137e188432c86551346272c9aa89bd138215f4909832f0e66156440f86db238126fe9f385a1138e16544e292f71386129428b93e30afa484c3fd87330ab24ac4423918b0db61ba437689cd137e19c41f78722a3174f8c8e086ff2316272a9f7d39b065a1aa29f6c43f08be10ec2a653eba5621fea9f4c5d109861f5c405519d88ce12648ce53e78cba1c5a9f2c28704914f8e4e286d113794f861c085590e054f7e1498398a7bb088413341e9880207a29edc6bb07754f660bb821b81e2086a9ebc61b00b201da9eac6f90dea1b2209cc021003604e49c653d38216042436453bf80fe03848ea80ab274a03242558687277d1d4e342830e89070ce415483ba88af120c21b81210ea6115a9e8c16f02514f3e2f38252a3cf118c22f866523cd4f362f784f708f5015606d802b007a03dc39c8eb100a9049634786890ca101560db812080a703e40d1812080131f0c758805500a6048409280090462116a3e7c4930be2197c8f3847a8ebb1f3c3ae53cb8a5e10dc22b53c9868e14bc61753c780ea01cc1c553c58266001c12853c382ea08729e0c49308fd4efe336933a8ea71eec3a953bd81d241929ddc6f10d0a09942fc53b989a21374328437d84ea00bc01e81590e6d0dd61be86bb06e94ede27880cca76b043436453b3844a09129d8c5d704894ebe000809aa75b020405553ab811a06629d4c4db01554e9e868842f21914e9603f80e101954e8e36286b706f54e8604180ed01554e7e25a8592a36b4adc9c6854d028646d29cec28304894e6e196838306994e663768376a72f1034063840ea72b147c2a853938a521b229c8c0bf10114e3e0b883929dcf00b4018802f20151df67738e950bce3bc202bc77d00ad4e3695b8550a7171b1c2a842cf859e090a8e8c3c1079a0f3c4d4476b8602039419443f987f20a5c8e8876b073915162348544a70b0a7c9c29354a34f1c3c19991a6a71305cc0965387853e0ee29c2c6b307754e0e04c81d0a70302e477e536186664d829bfc33b07754df607480b0a6f7038c06753798d06098c2fe5377810206629bac0e101614dce20193718cf21c8a7d9c1e11f654dbe1e7879d26db1b441c1832d26d704741a7536981723eca098c3ed02614d9e196931ea66b195499a5365865e0f041cd5363878a18aa9b0c405054a0ef29afc4a509914d7608e8538a6b749443af534f821e14a400f8198826304c4373934ea6b31b4c37f5357a5720ed29aac66b07aa1c629a9c26506fd4d46083814aa69f0e0c1968360a69b0fc414882f4a6970efc1168352a69319ac38c534786661b22980c55926014d161e4862aa6871a0c37784770bed174e11986cf0ba54d0631883a0a67f1a84391533d8da61c0a189c29b06254cee14d8650a67308cc1a653378a2e15fa99ac4550ba94cce254867b09d14cc61d586c8a65f491432847e18fc22102996d2b9077517ee36a85fa8c5b18b42be532b80fe009a994c671263e210c8e347fd83061ff2993c677238d4c96098846b0a89059e0b38148a647093c17953218dc21fe43999297108e189c8e3531f8b7e1b9494b42f5817219ec17a531da4e616023d1c33107351aa63d186a8872305d41c851718a7e45c298dc17f07354c6686e90e321224c5e1d3819a85b30b64328531582d205228cfc3c3233d4c4e1d3840ea6230a7c1da530f87760a94209530d81120342985c08323a94c260ba8076a51f) (ReplayFast.packedGroup 6 0x376c2978eab01b61fbc0db8ecf275e01f207dc1a301f201f2029c00b055e03ea005c5c10b8a1194168815d13024eb421c852f1d561fbc7588053001503ee0ae828d0bfe3a842e085c508ca03ec2978de301b606dc2108ed106d2511c9768e4b033607f40e98df5041e01e442d877281f7165407d42318fc61ed41cf40fb82ba50fc75085c10b8a11947738ee1146227f443589db141a28b41a582310caa03ec6f185d10842201476891b706d24d949768e2e81f712940ae84871d5601f43f980f901f61cdc2c180db2405116e39f8eaa887310cc751400b88663902004c6b70d5e1bfca1f8ea10b8217142328ee70b86395c7358e671c0e121c297815f0ac21fbc3f987c3087200242dd894119a634646bd8c310896060c118822f0226002c71d8737012a034c22d4009890e057c29785610fe61fbc03e886d10d221ac00480f501f2489c39b8e3b0102021c6ec80d51be116ee2e085c508ca399c2438ea11c0e057c29785610fde1f0c75887f3287e395c1468ee7077e16ec71d81ab01f2376409182d10462396c20f8e6506d2389401e873701a60364055807f1be116ee2ca817d0b8217142328e671cae17fc32485bb10221d840e68093023516ee33886dd02be121c2f585e9007e09b49e5873701a6025c22dd3ad1bb110e62e085c508ca399c2ca85bb0b8628c46c48d171af230bc668845b094a060c1a583410872160c3fc86dd252d015675f809d1d4217042e286af25ee1194a28943f2882015472b8e6b1cea399c70385cd0a5e362a02acebf28a65104335809d1d4217042e286af25ee1194a1f863f0b86171c28094170d2e11ec1c982d1063e054c0b5826900aa38847048e171c32382c2e685e71b99015635b86c30a9a01546f68ee1836e37a26f6c5c10b8628d46f68e831dc21df42e68a569bdb170ca23852f289a3a4429f85e71b5101567788e871c723b946f68e99090e14bc1368054a8ab01b40358392a8a701cc03a8392a8a319ac357944b0139513e2978e1ea89b38642978ede9d7f19ac357809d1d7e512e2da8716a89305a40fa8214a88f380c2978e2ea88b05bc096526b8736072c3b387b69d7f3afc34a8e9a9d7f1704357809d25ee1714335846524d61adc31f85c30b8e3afc38085010d2e14341668325063e11ec4a982691d6e37342f38e88a8870404095542d81aa1cda976c1a5285949aea2192ed013a0f5435b85c10b8e1714357866b0e2e4bdc38085a108ca49ac096812b00e2040412284310b82395c7338e3b0b9a33e452c81831b7149ae2e085c508ca3a6c21882cd1cae399c93585cd18a9510e97684311ce950b606d807b03aa47e604d91f9041d4bb6976809d0b82170c357866b0e2e50b430e828b1d3550b635786b70b621c0a976c6b725da126424f8073285a04b42188e0724d6508c6195421892a5082a20c5c10b860a3430e8073072550fe2e085c7272d50f68db879aa877006c05554398b9a399aa1bc157026950d60559433803604a2a18c6b70d861542a17c39f0c62160aa16c5c10b8e0a1c122542ba3b214daa11ce670a5e39aaa10c5c10b8a118a4c0c06300da0c9c0769046903b0cc41f18981052e2074408485b9d9e026a42bc85910b601da42ac85510ae01daa0bc325051a1a5a95dc35b1c494a8e01a94229d6b3a1c71083471d7d3a860b8812c9cf321048c9839a813b0274a0b4de19bc2379c0db8e1c9bc306ec0df8dd492a739e42e68eb4818739b475d842d1d4d027633580c312a602746f082d107d23a8421784331d6650847324de192d6254c061866b254621346f052a3813a01b419390469bc34a8c0618953013a192433592bb1bc243b41f48e6508623aca876c17900ee0a248764de1813a1adc2e185c70d5e4924381828d1f7a09a41f48de11d1e29444e4824f13e137861f48de0a5771adc357942120ca1c0a04ec06300ca087404e52a392a619ac18f863f0c92170416f91ff061d027643a83e9013943b614282de9d3f03b42884953909a254c4b5c6b70d5e3a7a4a6c18f0316489a426c6b70c7e191c36185c3008a010c024896b0aae13e44a6884d1261254e357866b0e2e0f5435b863f0c9217042e185c721da104420792a30e064aec122831f08a60b7c26d80ed0a2202ac03b807f0ad6254a951c5c10b8e0d9c1c38245063e18fc32482df062200cc0708fbca1db17042e392a321da4e5e1428244a1db43b495186af0cd61c5c1ea864905be00cca109396a84f10cc706539780661adc31f86af09b603b42888fbd01561a5c9cb9425010240ec10050eda5460f8406186af077e1adc36285c30b8e0a2417e8695200643b420580f3284d0d3636785cd0699509e1c085c11f7a4a3446e887511861b3c19788090f661e741a7811d12754a8e357866b0e2e0f5435b86490b82171c93392bb048a4a8c019811aa5771abc35b870324ce01b414590651d3549ae72e8e57068e381a74dce9b1cba10bc72d4e9b886210cc74d40c38d5e19ac38b83d50d6e1c2c4828907284e2aa4061926b24ce4bb430d92a38d5e1adc381863f0b864a8c82384db01da144403b80ab0ad603144a952a38d6e170c2e386af05fa0c7c193840d00ee40ec9d1526b920e241435b863f0d5e4a8c37f926b0d2d4a8e48386b70d861b142e186af0c321bf414683690aa2336c95d8e499dd63bbc29f8e3681870f5433594271552)) (q (ReplayFast.packedGroup 6 0x52d63708c88a96716342c785270976009aa58c263045552be29284b90b1552b6330829f05b952aea4c8482a9530a5c33a8230a94f0f3418d829105750afe32a85bd04660a441e988190f120afaa52c68105360c7c330830f23fe0b72a51c5652943147c412549f853e26f23c9c7931265527614d86610ca1493633084b5249907ae33c80b903d61c8aa4dc51f251d526600e8021033120c638e863b1061473633c829707f61f8c3da87fb239a0e827a7c09907a63d3a4e1c0af0106270a8c1c66b053e460aa4acc2b094a303aa3fc5b70e0d239e28688e6a6370cbc1e4931aa7bf0cbc1e393dea7af18649eb532d8e1e4cb29abc70f26ad21ae0ae886aa5731c3c95c5205894a481226bc66509ad3ac603591da81fb03f4758413980ca04e2978c6cd25e1411e31b9046a84f0cc4a4a4e9d808a3a7226ec4db09b911b6244846c8583056c16052ed8972509a0abc15725d91fbe07287eea82f1984a0b473f87021cfa9e7c271279d1836374860ca7bb124ca3f44ef892613ba9d8c28727614f3624993cc906719cc419538587aa4e129bcc6f126f10b3e14182ce904f1b7441342fd84fa0bf26edc07f1bb54be613d93dc8a9705bc8ed40e1891a152a02ac0e100a9499624692f88c73123c93244618c7211828f7c03723dd525e34380c7062d525614983f7073152460ed8fc48c4b06dc81244d3945e134c31283c5199e361c9f98d848c4b28bc269861f0ca618946c28d8727e61b4c667871907d230b4197839924ba2124a488d150caa360430792bd059a1e3489e8d82a923194c38b8595258a52446bb54939d7e17da8acc39507ad134e3298b570cb2345432b8d811b0e1b5c30a84d71b0628bc9628d7723920efc2ca85c10e16524466794931a7e45645e48681054a194426986bd1b09135e30284d7235145661f9831b1b0e196468a86571b021b5c9628d77185a18542ca86230c4a43ac36e9159190620bc422884104961e5c91a82f50afa2b2428e91911ad9524e5ab865909fa3452a48c6230c4a0fa40c1931d0739523e3998580a91b1cb4391548b8de217f224fc49f0af14a061449280a9130a0c120548790521e9c1af548581da02c22bbc49b0aed50f61e0943ca90707e4966548184e2173410f8234a57b1b542ee494181ca03344a092bca8ff17c423d547d8aca153aa3dc0eb279551e607292eea8ef03b4a3ac509275951ce078821ca8e303b426d93aca8d316dca34546f8c6a191416e546d887a117aa35c6eb0aad51a60789064a8cf039c066485b8516216a2f7c08f011a1942277c5ef09de11eaa32c17325a9518e33f84ab28c3197c328543d865e13dca1e834e906f20dc0c980269d3b05a474e545f81ca41e2a2ec4a30985516e36992f6a8b31ac435c8702a8af153c37588230a9951462e285c30d861adc2a6944d891e11ea18ac16f04290c3618a86450619506e34e86328edf198ca0d41e98ede07a2807d00f0a56402a3b7c76f1092471a26ec70d09ba02048d58dec8edb0ccc96e41eb8eda07aaa23c0e325991db63b68846a84f007c0118525032e1642a0cc6b306f150561e4839aa7ff03a49e5c08123a94ed636393fea75f1ae49d4c6b10dfd4e7652a85991b0d1cde39b87f30abd37d623c8df508f94d4608793b4a40701c4036821ca3f701c40368214a3f3087c12851c5a77202aa8dec017001e05cc24d80769dcf124403b47778e6e1ddc1074d17a74a4a5468b4ee581da4ea23aec1791c5d04de09b875d08dd3b46120941904893b0607480aa9d7f10ec246845e9d63055c0ea929102693a1e14680769cff09fc1c54e678c7613e2732c1ed26a13936307865b0d2d392e9e9814a86d701fc07080aa86c70dac1b186c89c830a1c8ee4e2f851a0e4a70dc08110693866007801700ed0cf6112833c9c2b003400a80769c170a3430e4df58d0617e26f6c083010a19426f2c27b282911b621b85e708d9378e0fe92ee9bbf05b49a84ddb81c247526c5c03301d201da6c4c4ed1a2f13cc32844f787820f9440444f589ea13dc328445785f60c1432840f981f206bc2988456858314fc09a40ad81da134404280ac85730ae431282c084ab1e1c12a4cd1820e4a7a618c01f019930be03791bc846f09b410f823693030a3414285dc9283022417d80cc90d7083c8fd812090b703cc8e247ef85fe09a400e80cc8c07180c78381a71e211f0e36b8244801319ac35780090e3115862b081bd034e375a39fc23908323b022f5c2dd05c603ac0554239884a105475940b7847202dc74345bb81c201fc06445619c8a06946ef4439806e00cc171434b8b82171c9ce423984ee09c473b405780ae08e208dc11b0372069c702411b9c26068c722400b8016377c0db8e12801706e4005409d802a016c055405580fe0332005c1bd1ba90026004809d0d5e19ac2d887168013514475f943f013a0f5435b86af0cd60abc38b92f70b423a8402a86ff051a00244c0800b1c36058c08d8e05087237540d292ed0696380c0ec83691c2910e6168942682371adc35786ff0c924eb408d40539c3214fc701400b930205740058053036e068c6f293ad1c99014e14682af00a639342198ea505a23794976834b1c6607641b48ed48697036c03d91f880a7066c9d681d31bca036c10784210ee63b5476781fd013601e46fc400b82ba17042e28465287e0abc00580531cfe) (ReplayFast.packedGroup 6 0x57ee08e87412bf54ca628a9328ac03147c2c9960123ed127e09e849eac070dac16f5601895e16baaf3c65b2bcd57fe24e8510abfb543442155fb8f360d3aa7bc29329ed56e625795b8a9ef128ca7b55f98322273c4e242b78d4a0ac615882b70fc557de2f7819eabeb020476055f3a56e154a73cc67702fe0ff473c8722abe3147c8d355ef8bde065aaf6d2970ff215f28ecc53723b215f2af5c65d0e3957a60598316a40346dc40242f585ea48049b955e78c0a1a5aaf2c0c7040d578e33082de88bb1b1ca9084b90b25111e22e8446abc3198417052438ce2490aaefc76d282209a2aeec4af23091fbe13e87ee89331264ac08076a95316fca5455dba3fe0c42a90c3352a41576606b820eabaf115487255d5832247daae9c3ef07d2318aae8c55709224962991c29106364c8aae7c6b30e35573669a859d14a9572e4f083cd1365572641e8788ab8f02647b855c587de27c2ae1c3ef07e62e62a49cb7b07a229529a6c31b269946a633e91a8a47716fc33a824f247546a630294932351529620594a4ab8356b467a55bf878a33d2adec191107518b691a862cab4712bcad15595a3265652addc6f1256556be33c95aeab73168c8c251e38e1a1a048f155b7840e031cad455b58e5a48caad9c3f3174d56c61038203010e0332929c0470e1e197c3409361054a097c0c4957524a556be33b8bbeab5b0f0462952558d024952a4ec68129394e769ce8db4ab57124c2a755a98aa2153c290847aab4f015410055a584fa0ca2ad1c5a3258a5686358858aab3f06540c99226ab3b1b5c2f1559987825662acdc80917cd56661e289e0aacb55941de5597875a1942acad5631051564e9399336a1c33f3483d81db21c1564624a8466ab1f1154a95558d88aa33baac5c3d5293d544e2f79512ab13070c79352f388ea4bcaac3c3d5262156163c887fea67719ac004933aab07117c2f154dd8a2e5372ac0c039006e178a978c51725e14ba6a2992e8aaff12ec057557da366097c918557b854a1a0418f922108a61c342029361061e06540c9825f244e48c4a4e5579828a148c08853bb8c0a4eeaabbc681082555d635b8333080e53040c68f830312489aab9c6f3257155c6148831b057955be6f680aeaadb08340e6556b8c8e1b22ab4c4072809559e2458736a8030644a005565853e0f7aab1c62f0d4a0e629cac5650dd64e52ab0c3df0771557ea9d911688b3173422c555d8daa503aaadc6b10b21555eaab90e0aab306ac7a25557874e436aa2ec45528b955560c894c0aaa7121c39b5551854a10241dc45f78dd217daaa7c6b30d761c12aa6c1e11fa5552e0c19508aa3f46dc92885170306547aaa4c047009217f23c2c64f05bd094612887850eb1542628b9508aa8f05f49b0553baa76447aaa2c20d0302072a216c417085a4382a74c18529d154362df950c883310640e5543b80d650eaaa1c105025552de19a94b6aa8312d42c7553fa6a2065aa9ec40b26a554ee20c90caaa730f9414b839ca33f0f1414982bd078a02648cf841d039954de1e283e5052e54c2a9ac7c50a71207e29987e7103d54ce2df86730fc554c60c195172a5f49cc1ce552d8a3e1b22a95c59726bd54a62b3817aaa4f1bbc31c5525828e080aa91c02508ba503aa90c337004d547e2c1951d8c620e72a8dc687096a1942a8cc081033d545e0c19138a85f49448db942eaa2b07c410a5513a6a2067aa88d13926b6073aa87c1a321415376a6e9138aa1b1b8c94b54dd8ff21ffc94b925d0c5e0e8289dc49708bd44e62cb94dca05344e4814913aaa17145c2cc95098952160aa83c01f0046065aa82caaf078629ca8f0c65f23c1540e3d4824c8bab165c2ea55018dde4acaa7fd45523bd53f63d08767039d0af604c8659057953ee038806b065153e681b8f73036e436aa7bc6590fc553d61448328a9e7070c0e290daa9e310f425e5139a27614b42989138884b1094a77d07729db076c7e5502ba9224352814d0290a5640aaa75c24b04995246a489072a25306b48425125a25644a42959124a9d3145ca73c4a90b09539662d83831955538e9fe89cf077553862c6858f0d8e193c1dd50418a624102a6fc5bf0dca093ca4345d58d9a11542ea94dd8a2e5362a6dd0a121a606947b554d9894a160aa6bcded01554c3e0dc81bd1e1d17ae2f5808105c517569f585d4a45b03ac0585083a9ae53640dd90828edb10143b645e1a81e126422f45dd803e48b2246d30f076d10ee36a86070bf617742f0848d0876199422f511d80de01cc10a5083a9b206bc8414f8ba23e4074296911c9ef33de47c581bb037e3c4aa6ccfdf03523fc2a6bd0cb2042068c84d54d5a05a42840d58f6a88eb012423a8026a9a709fc13454d181da4f2aa67c0ef04291d4e1328752a6a71bc49a9513ba28240b4297913aa99b0b841b58312a99701140218206888b111429454c98282009aa63c0e7259946ce18791b3062d531619c94990779479e25991e68933503c03a8499048217721f8c3f107d60fb453f43f1953e0fc45ce54c3a7fa273c1de540f8bc6503c120512786664d8428f81950a4a20e412f8026a247449c810852f224553061998407077952fe18f921c90770a9420483bc8c67129431987e324ba1fec41d54bd810202baa5dc35f05e61e5c3d554b982d6052a62ec3e907de3172a01c191280552de151825f0455)))) (q (q (q (ReplayFast.packedGroup 6 0x4cd217bc087259109de32d860f1c9a47042ed92690e01099e24e8e86841f166c107415d99e233fc13b8cd302ba337c1338ce90a3a33f4369945b0e2e32dc2ca9257140a1fe43e282f705f6047460342fb8a721b4460342f78892115435e8cf684ef197467f426799e233fcad185a1196e52bc30a8a0519ee334c11ac465044f167422a916e841f196404c920482bb33f467885650dd605748e08cf682bb33fc6698c0719e219740ae86d319f9057636692f70e2e32dc2ca85a108aa2814674811d24ae145ca9a87f882af0a8ca8d4153865a1b444144135803a00840cf40fb84fa089c17b826680fb1d5c3c193c480f31b249a88587033d00a62198421085610c48909137229601e4079820b2996074c2ad82890d261a5409a9165005205c40b58153208900a610594cb03a600a427f849522be01f48228127237e080a03ec16300fa14bc07d80f71d5642ac83e87f129061dd4aec8fce805345a4245816300ee47cc01c8037005200cc822915f0bbe43fc7bd852f0b9a212c13b80db08b504d634a91690d260a2424d928123e600e401b8029006641148af85df21fe3dec0ae85cd0912212c13b80db0eed01e62108433224210ac8a58431226e0a2411a855b1d42411403c807300d605ac0bc907d22ca03dc03e915f02ae53ec1b2868101ee057417d820f026a1dc427e87551d7e0b048b042fb9db63b640ed81d51f9e42ac96682fb23ce115a1b2c65f0cb6119a0abc421086244dc21991210856452c144823500f205ac83e82af05a23dec0ab90ab05a6156c750904501ee05e403580731db63b641b2831f134209b40ed8fce86cb459403e915f041659dc1ea8a530336541c36992c508bd08d606d8d1705a23dea03cc42108664484218913705120e4c1c5842b229601e41ef83d70cba3b6414486ed0da6271c38b89bf1db63b649b093510b0e0664047925480f310c4210913708664484144838b07261bb4215914b0ab63a84822815d1db63b6415782d105a63dec11a83d50da61c5c03c8fcf063e09b6072945f0cfe033a03ccedb1db201e404d8ecf0ee6083c0ed81d720fa42ac1b2819b0b0e1b2211ac42108664484215914b059a43fc1688f7b05860abc218913705120e2c1c986ed0ab63a84822815d005a3b6c76c83db063e0ccc1de94791f9e00ec03c809b0e8e3b3c3bc8773041e076c83e836d020e052c887886b043e09b48b282350e7212142e4848722c203848af4d179db63b6406980db01ae0ca47bd8fcf05f61a4c68b4149829e052437593d2a5531974948c6d30e2d21ae37d85470d91156e2ad8ea12089156e0d181b721563dec182c2d128f5054e83e81530416074c1039291018e0c1417f82fb221e156c4358135036e376c7bd486b9db63b6406d8f7b27724dd209ac0f7041e21ac3b8852f0eaa457c09a82c10a7a49948b0455b81ee00f401682d1059a3dec87f80db036e09b4107886b0ee21dd43aa92a90ab604d2948c20b040e074c83e80f702a601ac76d8ed92b620ca433082d1058613d47bd916101b606dc94882c0acef45942dc85a50b421c4c38a819b293217749d691830bc2118c7bd915f036e01f2091c751024559d605780b1297a48b49be801b00d604a484156739e7607147f947d3813219643e955278a3e4e248df94430aa2153ca938592ace30f3c9b5566f815e52f415583baacdb006cb35c06b025159a632f883b0d8a49d492a56678a3a48cab32c07304394d7e2cd935eac071a0414d831f2c05589e340829b063e589c1705603ac060c42ab8c4a50fc5505e1929416a4ab1c3c92a552387a255c222cc48908b153ce0db94f28ccb1994a9154c585525312a8dc70d2a35478638691e08273017409c55758dbe58ba99ac6cd2669490e36e9242a6771c2c99d54b18c9255d28bdc6cd22f50cd619a94b08ba7195c2e9518387aa460a9cbc225272d1cf632b85d304661cf2b31c65f0d2d59865eb8beb08d62f0ab2fd5b101ca081aa2ec65528b93eee7dd90e71ffe07147a3560b8662582c40a565d893614421cfc7f90ffe4a5c92e862f073d596e60d859d13d15966521859d1a51595e6cd8599148556063319580acab01ac28851bb818e46eab29c297073158c63779630aca30c7caf3564f896a1a1ab26c3c50782276ab25c3c50782277ab1ac3c52c6959261e283c113d14d068c992352681591e2ff94298cc21a04a1456458b5e5502302c6051acd4cbe33f932ea82b060ca0a5341a6821612b21c5bd0caa590633c82970fc51a1e3858686ac7f103410252d3a5a61c8aadad5b52c5d58f6022813d11cd533614d94ccabb74a54aed48318b4220c2b1dc29b0d020c7c1875639a4ba21243db87330a3a1c8c3148584ac6f1a04188563583061e8ab19c5a1185953662cd94d8ac6311dc2ab554b8b32552a965c58d0b1e1ac4965562f8cee1c8ab11c6792c4558b614d8310ac5758940bc85b8ac5318ec3218696ac4f0dac18856258aee16e2b11c6771785207e2de8455103d5886363822aac3f1bbc2a8561d81723f3ab0dc29f06511a1e343933aac3346dc404561783062b6ab0ad5a10e2d0d3e08e83c9069d583e00b960eac2704240a856118cc21a5aaf3c67d2bcd583e02e8128ac1b0a248f9546f823a414aa13c3cb284d505e142946f282d582e12787b30f520d7ab04c5170a2a364ab03c6d709ae1852b02c021032d) (ReplayFast.packedGroup 6 0x327c9278be50cf24b6c24f8ae889971a7c0518cf314a60bcc3998183229a15fa262c6dd0b7e028c6798a5303060fa4628832f26ca1ecc6c284b78a2e4c0a24fc47726f21a0c24f92b7096e031427c445b87d21b7c28e83c503061614b1c951c839f294c1798733014633cc0c1914d0e91020e17987d70e66028c6798973012600cc25f8a530b3a545c22d8db3089211543868dc30b82073c2d786d70cc647242f184c505ae131c05784a3003a006c041932f1abd073e17987d70126294c2ce845b08aa370c0e7876f1b95073e17987d70126294c2ce845b08aa370c2248733014633cca8b8db30ece12fc1df84c5098e12842518d5f0996199c16b8c510bc604743588775039d132ea5e9540898b194c32c8dcb16f21b5c16b85e288b7132c31184c486c34b1425785a32ab50bd61f3931a85e7028c6798a53078a372c17986610f421edc628832f09ee2f94340933b2852127417a8dc30c2a1b5c2678d850da204742d38351097208b4ac142f58f6e028c6798dcb05e6314427b8be5065e294c00487a10d9e0bd48f18d851b660d3c20d941485eb0bcc62887b7014633cc27b8be5285217fc4058d3322f63612179c7b716f2028c67983e927be31420c9c287048502b619c82a90779028e0c980ad26c2327c0518c5107060e342048f6919fe2de44b9896f14a659a4699948508b502b60518f6919fe2de45f2829106360bd433c82f3080e327c3708dcb14a6314419683832976093c6e380ad086a1ef43c794a7057a370cb038d32815b2f9467e80a305e6101c64f8dcb19fe2de4628865d074a19e41488f6907061b8418d832d2976093c6e385c30e1e19f4328838d06c2135c0568f5889af33f45f280a305e6101c64f8dcb14a61c3c0c98cff16f20c6c370838d18a20e0c32e867905223da419694bb049e371c2e1867d06c219940d194fb09ae04b47874665a12a3cac26bcded01510d8605182f3080e327c5f28c510706294c67f8b79071a0c6c0c981b7034a42547f094fb02590bce67f8b7917ca0c6c05181931ed2294c179838d28aa5304a7a93c30556426486491d5034a3d72179cc5117ca0bd467f8b790636028c0c98f6905e61eac3de884509ae367c92d8c9f065a0e0c3708361086a04bc105820289af2f9436f8cf085e7372c6288a5317ca19e417a8cff16f20c6c14880a303263da44b9896f0f1e1e5ca5382bd05e6370c699824b0dae185426b86651b8e093c64f94c106ea0aac15494c899fb2f9405181930aea327c24182f519fe2de418d8c51071a0e0c8898dcb2912472487982331b850bd667f8b79079a3142051cc511b9633fc5bc80a3193e0e341c182f5042e2ba40c98f690cba294c106908521a239740c08413074a36cc340925523c212ec69980af01323cea17ac0a3032612346e586b322f9028e5748a53041a085c0c980a31b66060484842b9894a443a051c19301461b0c323859281472ba4529820d19fe2de41e8821703264d845f2831b05223da415c867905ea478469982bd0f124854051908b19f9485632e8dca99fb47845298cff0e1e1944abf8cfc85eb19f433f8dc71abe1b7417a4cfd99fe2de4387865123c212d46998d5f01324e0215cc19312e625bc9fe419398a20ae46d98a5319fe2de41e98193074e06445748d852886047467e52078f3a0d4a0c9c2b91b66294c4b7897303260654913819115d23da467f8b790e1e085c10683d121ae0eb46e5865d240e12bca319255298e357c9b48be4a40f0ae46d9819115d2294c10682171ed233fc5bc8d33297a026479f51e7895a121283acfc721ae076c83a443d8cb6504492a92dd087a1acca07516589fa169a8b0c291063648ea8a6c5991b090ae615c8a52a06b494441e85810afe18a434f8722857305f415c84a9094a357c27e8d328573372c628865d19fe2de41e88f69057234cc6c286d10a2e04742cc85850ff21ffc399879d0ed2211c0e5843109fa4dac6af86a12c5d0ae61e886590b360264887858108661fec3ea878f09920ae4224822d046656746e14f6999fe2de44b783f317ca40d47b4833326c205f452983f515d256f4a588db318a20f7c210865d24aa12848878d3324a63614a218115023a07bc7ff510f8b3616049ad9180a21719cc90a503587e62f943b68f6987de327a76dc09904663d52767c4a90b013a1e368811d06a1345e095944326fd33fe67f83d51b9533fe5298c510e1e361408e8d170d661aec362954319fd345e6288a531b0a047414f83bb288633fe5298c51053e0f3c67e8ae9241a327c1c68383204933f60e9820d042e3fd2678c67907e61c8a674c70d2a59337e11693348f731a9c34f83fb0f72442a669c3fd0e4532de2cc946e980f080c0438206973f40d4298914c891302e4244926297371a5c0798510940b1ac435585672549272e07282ff2b4926fe0f79446892352849038491105921ae1069180909719dc33c8b9e9053128cb2147f183364eb414f82e08f072e6c1fb8ba88eef03ac9d6477582fa16423b9d27329d11dc628b84550b2e14e23abc6b10d56155a3aac67709461f8c3da8845267e0e62261c4a50b2e195422a92570ff61f5426140bf866202fc90547398d0247822e4c4af0b25127e9a189cb093e58c22adc6910ca112263fd87432665121632f925488b702647b4436da91a1d221b2c11d0132544217dd25727d6)) (q (ReplayFast.packedGroup 6 0x381a65bcebd086239c25bbc1ed04292c0635b86af0e05271673b85cd1d2125860b48214921f18fc31b869685fb1adc36285c30b8e0de417e93a2914350e472b478b8c4616b224cce0d0a5e3a8a121c5c10b8e0b34141824288ef15949ac44758c7a191434b4263880e12648c8925b04fe051c379839304c605e40ba878b040e13c42a742ab85560634a60426388ee1bcc19984071f06496c8c8814702f211d40c6818904c51e2e03981792b5115e624d88e70af1175624d928488eb101c92d817102f211dc8c8827f0de60ccc7c18147077a2284abc82ab04c71bcc13184752be5126623b9191080e496c13f8333138a3c7c2ea958b025a12643c54795a086458c297915c8933126452a8db518a616a465b478b8baa101cac5847706663c7c92d91911b0e09fc24c45d5880e464492d827f1b0a0a542ca865d12c10a5623b83330de6101c7c18d850da655cca58870f2322496c13f8f1f093227141258de5025a469ca608521031a148c013825f04c64aa42d39463121e05f428985d5077e0e0469995af1b661b4414a93f117c22f645df8b01023a542c1198d5e852b0fcc14a878b1446356c5a4811d046640223c5c3f32b6a40d436e87891b82529c5bb429596d636bc14a94a70f161e526d9cc21171a313c62183f31b3f1b74ada4d8587be175623b86f30666101c7c1925b028e15d490693570baa1ac437d85529a6746443798333080e3e0c23b94b10da6469c291957329820634290802704c6097c92d8f1f04fe092c24c8b571b062f2436e882e92eb459469f496192ea25843b64975a7ea577c4b0d29107bd243e307921e914320ec05682688e8b55941db45f5804a098c23d45d58312063423b9191080e496c13f83ad055211d4aef4499828e1bcca3e8565104a1ac429086ff23ba140c9ee4477a322101c92d827f121e258423b817d00ca018c0349191080e496c13f86f306663e0c2fa888510ae21a4ac586d30932214443c88750466195ca2d85d510c517d6203925b0de60ccc7c1919104fe11dc0be88a10eda25840a3874526a601a42b295b70416209436185130d62004ca3e847b09f611a412589752b1617d432e871724aa165425085830ff61ffc91b876924864604492497588a60f7a3a2c063278625d446e958b0da612644b288ad046634cc3a24d5fa40e1fe2699c035006e108449d811d1fdd25860329191080e496c13f86f306663e0c4e2887112c2562c45588d907261b4c24c895b12ae24e4a2d91cb1239126603280630022198c24c48a1880e496c8c8827f1142243e03283929143101c0a380112322496c13f826900c61bcc8b686092b624f0c2b293a9104911de03180112322101c92d827f0666051c41d826904064f0c1018063001a082406684770b6e153a2fac8a1114e00d42038851079e04742fa876d20620fcc44f45f5921e469c45988510666101c4e288ab02fa144c8c8824b028e1bcc1ef88ad28b651f437f88a50bea17fca6c88b10ff633ce91b8826921f101c92d9191028e1704a5891ef115e00e401a88b311422144453811d1c2e38242e68e210dfa50c2485c6190c3601da47cc6ab0d6225c247bc90f1226241c0248019008601842ac856528b633cc47e88ff11ee117c47c8cff1206495c97887fb121648dc96885ff0c0e20cc0ae4cff8b424aa267ec5b127cd33ce36985b10e2e18d47334c9f8da64b3a5f2c47d23752de6a5791b9296517de30485f695d349f405984e694a700dc72049738dc20fbc1264971808a01242ab496f8a3e1bac3114817823a3e220f5c40303d5204605580b10cc237b20b3c0ff02cd1eb60248ee6884719ec19883e30dce093c3328811102e464c39a87ad102a108c90b496d8cd61c7a3dec32f28291eae12595e88f4351549e14767a29e40dc29791528e6f21048c9872587d24f7a2ebc599079e0474aa2455f894a4c1a28dc32d0da20e0ca4345198dbe58e226bc5170da257ea253c6d12ce10cd619a85d70bf1124608e904887430ddc0fd837a86a312a4b3392bf09d10bce0db8f7084eb075c7e741cf8a3a58e49a083a1108249fa051c51d29cd020e26b8dcb039e36cc04192c5039e36cc04184af1b96168cad040839b96294c17987e70fae028c679897112da34cc628832f0792020c1cc87b50f664ac43ce8d850b3a1b4408e834f06a209d424886d71b86195422a822f22f614e429d848b0a2a146428d81650abe1cdc3f680970e4a129c2644491814633cc628832f1b0a1b4452983c901060e643d9879d023a0d44116834f1a6616746e5865d039e36cc17987e70ece0e0c64f8431039605fc57484910a7214ec28a85592942367a248c44908aa1eaa041cd851b961e840518cf3052e2f940e78db3051e1974004951b1abe0c7c3408a5318a20f241978d330da2047404182df045a0d443cf879b256220f48db93352aea0bd49b28dc31b3e2ba40be86972bce1274248831d863a14423d5c5e31b851e865298d3316f202640518cf307960a4c17987671b0a167462893df023a1ed40e8878f08660af223ec48f08f91dd636f87228edf17fc41946658dc6442a311c70d2ad6164a26bc0a307d233ca265c4a32c862112262c6e52c15127e9ef91952ae9073e0518cf314a6060c1e283e9039e367c4b9896f098a371c3778c5126ca1ecc92e87a91092132cb178d5f08ee1a0c2fe824b049a) (ReplayFast.packedGroup 6 0xb7414288e7126e12642148e0c81bf034c9e140c980a2034c06493c281af3a9c06c8dfa8193001c284948480ff0b441ef40539dc6513c7774051809639c2027c0330b8e17148a940079bd2001c06e8ea8800f01fca18847d0192012c0698ee3089217042e1869500a6001c1aa8edf278638947358e751d0239a429f8da3287e2282003c053019237a406a804b01a6001c04d93c31be1001e029869500fe50c423e80c900960134028804f01a63b8c06b93c31cd639647408e69086e14fc23781370f9a001c12a40d780a61a5403f943108fa03246f480d50096034c35b86c50b8638946f78e431c0a0dfc7248c8e80a701fc0648de901aa012c02982fd0d6e1a543578705286211f47248c9080a70bf476f8695286211f4741805301ea035c12180df06b6109c74540df884e38b206bc6b70d5e1c142e085c301b638e472180d71b99036e35b86af0e0a037c06d40f585fa3b7c6f98f5903ee49c206fcee3089217041ad8e931d32271429f8da480a70bf476f869502de50c41a5847d0152014c77185c11c6638e47018e271c56035c9e440538d5e1adc38280db00a639246b940539dc61704733852f1c42014c2e68da481b73ae41ad8e9481533b8c35786b70e0a17042e180a91cce037c3be80db1de102a62e085c3190a321c5f780a91d69037e771852f00a6324206dc5cd194501fe06980c920ca01fa06bcee3089217344e2895306b6389a03fc49b1bd2037406a804b01a63b8c22485c10b8637c472d804300fe1a5404d8e591d02035c94080371c2e25e206bce250d6e170c3578e5d05fa1c041ad8ca68193012c06485b71ce1032635b86c30aa237a406e80d500963b8c23e850901b6035c71285b51c92032471a40db9dc6170c7358df91d4a16d434a809b1c923bb43be84c11a49035e06e80d5009601340288ee30b82170c06b8df11cb639a434a809b086e14fc740846f1a4a368c3d884550fda157206bcee30b6a392477980c9898214ac68840b58b6e50c423e404b8096036c6f4404b81ae37f4025807f89e203fa025c63701be012c18286af28e21c7c02192a3006601fc91380f501361a542e385c1059e02d42718ef71de6387c0268ee30b8214c40dd81210e9a1ec46c68ee3089239dc23689c4816b037c03f80d3019a0c7ca3d40a99dc6112473b85e71389012e021803300fe489c06f809b0d2a171c2e082cf0096034c36281330192033417380b504a603fc08d80a91d09046e07a8ee30c8e1b0c2e18e231c4e38a47188e431dca087c21b93cf02ba16440c3878081ff170c2e2944c8153094c03f80df006603fc0548e1f00fe3b8c2e680430066489c07a809b023e0d247578ecc815302a408d411f809a047c3a8877b046e3a5a129c2c101bd03260998043006601fc91380f501be1a542e385c1059e138c27880c8830f3b8c01885c10b86087c2e68727030e36da064c6c50d5e1adc361862301be026c02580d31dc600c432485c10b863a5c7428e531c6e3bac77b821f019210dc2e685e708da2bb46db87c903fe1c9c1de818719ed03260e981d901920c0476c413382660754729413381be01fc0218033244e026c0698253019a138c2788e970d861b14097811101ea037c02680d3082a50dc0998e4906b646f41448ebc882b037c3ac87c11dd63b8c23682c18d2a3bda129c0df00fe010c01992270d861b1409781110602094c07a80df0136010c02680d3286e04cc29e847d082a0d741ad8ed31d660b0414481710baa3b5220ac0f51d1e3a4c1ac82c11d123a5414491bc84a7037c18082e700fe02a4021809b0b8e1704167804f0eb61e1c73d82531d1e105474542538b8e17041678033009e034c1ae835b1cfa3acc10f82890d2a05c412980771dba123c2f38ed29cf71e1c73d84151cfa47e47474e7b9d1647e473d425184a204ca06fc0df1d5148f626d836a9bc703946f143678c7e19242e185c704fe09a413591e506ce03cc97e523b9c9e068c70e4e459c8a06a40d38ec881ff011407f4e459c9e07047225217808200fc749416182c23ae27acce891eb23aca90ac05d043948361198e849dc75084771520781e20852900ceed0a7e38d28f7c5150a71478e0748314a3a703a40bb8214a377343c2cd8d589ccb05a473251a79c0e39b40e28dd8a3231adc3619165808a01242a9515380864caa8a7c4db0b5d03fe07f9226a29b05bca395113a8664752887c4db2909442e31b941ea1e715442ab849b08f511f62e185c508f9026e13e82ff247901ee03d80dd013525860788960a1a319549f450c98dfe1fd26f1c3011bc542660ba9514a12b038c8ef508b82ea533a7c1c50101053abe03f80a88e7f0fbc5c9423984721cfc7574f698086011c18b4f5986ba38aa773c63701e24f5a76fc5c30b8e09f41354e579cae011c76f4e839d06397276fc63f0c9210249438e578d8a395a763c0e306293b0e1d383da928f46dc4a3464182ee1902751c28104d53a462d987029c8738a471c85e71c6138fe71f8e2306b6390a741d2bb1cb13a067348e590bce39d273bcedf0b9a3a02733ce830a5e382272bce1310753906a118e069c2f228473a4e13831206349134e0d9d8e3b0c2978e12893312647524e0583ee474a6e3c5d324024f7a6e1c6950e0136ce70a91d49137226c6c2c1b7034a38126afc63f0c6e1a5ca208e9a9a670a04134489b9136))) (q (q (ReplayFast.packedGroup 6 0x20c4bd83f3079e1424493894308aa16748e5811d1166412481983d50b42179c48640bd817a238a2f3c2972a62257a05ec0bd11aa142446e40bd817a1d3402c80130cba4a442f3889f115a4fd433c85a11162229c45586338dba4b4a2f3c059245e0efc32e92910bce19542de801327e622e446e885911a619e42d082970c6623622f3c0590242238205ec74d00b2048415785c9017a23822e4c01300b21b4c32e929127ea16542e4891f12d2164427e86dd1276255c09b892e8b93165402c92f70e4e140448b89250a2e367c48a40bd80b2004c032806300ce01a491783bf017a172418d88550e5e22fa2e4c013055e11340198037007243c42f38f4c817b016432e92910e9a172405e474d80260fcc45c45c98026016418d88c30b4222fc26188c0817b004c45c8059245e0194031806700d2215c148867900b2197432b85bd00260abc226870b0066003400880392a4602643c48f5f1eba377440c85cd09423d943448651074a0ab202cc013006600dc466898500b2172432f8661125222d4226831b110a026405e8f4c8e8f166493147278b4a168448e4705894a026432c82910b7a0afc39d88d70fae563a248c4550921187e0c191cc8bef00d401988e110f224fc491811d01323c322f3c455013221a2275c6d30e31114e08e8ffc86cb16240cf42fb8cfa18243c686e9126617dc16186ff23e216c42758295899e2e6a129c67d0bed04de28b95b4823f20f43cd411b854a10143a940138236004c2e4845300b2197c1298929116a22148e588e48027094c08d806500c600d401b81210da6004c2c8945b0cd2255c4b292910e32145c22984fd0d9a16541df88ad125e087443a92330ff21e7446e8233023a3fbc21883528027046c369825308a6197494887190b2a0bec48f85a1123a145c00988e90dc20fbcada81368027218c45281211246046c3698253006a003c0068013006e1bb446a83d70466047408f8e09052a14a44e042fb82361b4c32e8719077e4a442ca84530242094c0328063001e0034009806700d20bec2f385a107ae4d8408f817d052a14a44e38ee308aa22bc470887906ca25722f3c4530242179c12942fb8236197494884530242094c17d85a10bcf21d44b288ad2396237217dc11b0cba4a4417d85e70b4e046c37586d300ca159423b94250e05179e08d865d2522165412988eb1296252437083ef0a2e56d4280892c85f7114c090825305f622ac4ad88712396236217dc6df02361974948859508a6048412984a524ae1fec3ea82fb10ba228c47683418cb21f4217dc25324ae1fe43ce87fb0faa12941f792d30c3e0bec261834085f7046c369865d0e320efc94885950242094c17d88e126da21e217dc2530d9a1f4417d42539276094c49f811b11ae114c4538233128a00cc01b945b122e21a404c8f5684a7094c08d45c980721af44be4341823600e435e8340886f1ba430486fe8683114c457411b806600dc1a08437130a250c49388b30b220a6ca06811b12be0efc440890d0a2e238c2cc818307d2154e197835a886f26142e4806700ca238c1c98233006a00dc4a183cd0aa6179c4868881023a401421b841b080a40222f3c2af22b102fe37080be8b2319a401980390b211726090897a8b2312bc2d184e08aa7250c01a80370b22401a1a0c9851286154c2e442fb80ca018c033806910f221c442b85bd08aa145c92b859705f61fe43e29297068214e22e4c12112f6238c4af86cd08aa145c92b85970ff21f1429c8591823a22022a9c55d0aa61674440455d8b42020a2a9c121006a00e44bd888108aa412408e88e289c714bc8b744dd854a4d84199924f04ca1bc4a4b8838869b0d348c744c18b7a4a62237c2331e9d11b67fd8f430356423222cc1e120d110e685b8349219d10de471838311dd10568448fb320c50d6ea0e857e86ab3ff4aac908e869714bc7a142cfa16a43a2160cf111fea06947f1425592120484488411b87aa046a129c0390d7908de2de88190f120aea10fc47b0aad061e37981470aa256a4363953c826f140448a413388aa463a090c6d72b01047e0cc936082370a6c335843881f3196c2f140df808e011436386b906fd027e02380430c9e190c18b400581ba0acca40877f0ef21eec3a38459000a027a06dc189067620ea06bc0e7091e13c4618847a81930bfc27a87ef0be6250205ac02b007650b2054c70b2515014650386d31411013632a93f8809716bc2e485a8800f0144025804d1c4a001c05484db26fa00242d740a9809a38d402886370d5e1c5c08d40518096013471280510c6e1abca2540518096013471286470d8616d4284858b1e9238d2026c0510192013405a85b71c923b8c35786c30d6e1c0c2a985c11ae6369422a85091a4d013600380df290a136c6ed804d01ae034c8ea863f09ba18dc35787172739013600380df290a136c25f80d323aa006c9e580c900a2013477185c10b8e0b3c34a82fd1dbe4194a1893d108fa02a406d8e3f1d6e3aec07c8e0e81bf0144069906501bd046e32386c30b164e7206fd43108fa037c771800900a203d49ce8eed1dd248046b6852f229a387207ac6c30c8e162a06fc009229e001a064cea100a2001c06480df0b6e02d4724800902ea00cc06991df01ea0f6ca58838d284a492207ac0330d6e1abc07a8695219103d677184490d861adc2a986490c6e) (ReplayFast.packedGroup 6 0x4d5419f8a6f01762b7c57390350fd6239c40285ff0ba623b2137c8990666165457a86d325220cfc3348adf0b362aea128c4a7023a106205dcbf7151e098c61e407d8bce4c0497840038cce4af2000c26f00fa1d2c05d800100060942153c3c510290506341948b08e6031c2058317054e0a8c4598027028254f248ac3fb26e12446252859b0af9054e0a98840921b1ba430386d50e01242e0c1839c92131b4c304878d2a92499c37f8905893605e4034439d908e1edc1cd86a70739150637482530c1211a437f85590a81240637486090f1a201c474900291f71b8465442fb8a0e0bea47ac67122790e761ad839d0d4249fa3efc7df0f361b4408e834f27c214da477caf304c636a2476cda304c62bb2475d52f2a11182e385867d0cba194212ec25d0c1656ea17dc70b0cba4a4491786d305f64fd2474c28b04fa4aca473c6eb0aca4702472c081032d238e1f795b491c3165495447d38f8a1f4a46ec65926bd23661f7957491af0844109807691ab0e0438342e187fe0b82469c6eb13990d9e3b0884081430fcc28e86df2b6901ee06e826f014201ea006c00d06cd175600685d4919b003472b48c9801a384a2bcc00d0af1231e006890a8f5b00343d648c3801a530a460c00d16f109de0068276917f0034b3448bd801a4cba45dc00d2c7922e600692f2916b0034a7148b3801a5482458c00d237122be00695f888bb003422e48ad801a55a2455c00d2961229e0069126914b0034a0248a3801a500a450c00d11cd227e0068e9c906f003441b4885801a4a02440c00d276921f600693fc90b7003442d4879801a253243ac00d21d921c600689ce90d300348da4863801a4cb2430c00d2719217600692b690b3003495c4855801a411a048c00d01212146006922a907f00347de4839801a412a40fc00d1d19200e00688029033003441f4813801a49d2398c00d0e611fde00692448fdf003491844b1801a12c23f6c00d23c91fa600691dc804f00340134077801a01da3ebc70f0e1a066a3e8c67906d91f365d8831b16711f2635d87028f73017410a42e1849e1ee2150c2e105420a7c0cb47838f060ffc1fd8c648f83023c25e46c1801a1b0419d8339053e4cba3ddc5650dd64e544e681fb091e20b23dcc665245255d23d8c7c30e311e26006849b24c116462c892f88193026c06441cf8dbe073a1b6c6df06d91e1e33096028f031984b13477f8cf21ee23bdc67719a51dc63668770869f1b441a744dd880a13723bcc5c523cd0cde19b95788eb707bca04475982e205cc38347518d9a207a3a7c59b2a211cf6367873c8e9b100cb0e434f865e0d3a39dc6d126d51cbe32d91a8885b10b4a9d43e387c658d2393c9c12a7d0dde1bf8377021652e2382c00d032a190c25a957c8d970034acf91aa8d37075c7d0461f8dde55222fbc049008a147ca3545e983be07747d145e7a4ae4fac8bd45c9863e376a2c8c7c70c1250a46f240fb8cbe094c49985c308c21e3428380fb23d60a622a9c60b0e9d14ee94a80cf01961444044868128c1099e00682668a6b521405582d51bd913162f4881309c9113600686b90dfe51641469308867f0034acf8ce8862b03c418a42eb85de0bb488642e99f823efc1758fcc84ab007c011819e8243039c9db40a58cda0a8405282de817b14ec34d853480cf00340334069801a03cc033c85b25021c02032c65b0c1e4af2031c00d008a4a9a02ccf8d202a0bc480e40399e42076c77d4037a7be08cc4a3403587c61312019c1b703463ca2009c7170cd60f5a008c6cf2671003e1278664801b016400985e70022003c019800d1186516c45e40338022179c02c812112ca516c491400f8022179c02c893b28b6245a006c0bd0d9e01642f3801107e617249f9806500c600d4007800d006621d448f821d120a04742c8943d12ae067c21881831fb900ce05e80590bce1b4c00883f30b9219ac38c83bf252216549f9945b0e4e218c47a85170306154a008c011127602f402c812112ca1b3c0328063043a21d400988c30bce00d401c8455239604744568ff927e610c4a1e8904802301642f386d3017a0484009806500c6019c034801107e61b2c4638855117e4d548e5889e802301642f3865d252216842ca922f077e02f4090801300ca018c03380690022231c42a88bf11821b3c8e5811d113e1dc49f987df2a3e22ea008c0590bce197494885a10da602f40908013006a00cc007800d00720044438895b12720474367845523963c5481e88ab27e6067c480840d1fce50f437681a507023a447fc40118cf2179c02c865d2522165409084a5002224fc43485bd0caa1c1445393f30c3e23ea008c4a50cf201642f3865d2522168491783bf097e1b4c05e8013006a004401c80670da200dc9aa844d27ea09a412a811d0bee115419f901705d2407a2fbc013089a016409088af063617da19fc4a50b7a19543b887e70e75095633c80bd00b20484428887905220c6c11bc657046d00de28b80bd0da2129433c85e700b248bc1df865d25221b4c090870b001e003403483d7033e0bec01b887910fa21842de86550dba0a5c19787f6806f0044033801304d2145c36884a50cf200d4019803700720474a9b825502ba16f432a84550ee21b747f38f152016405c3f287df0fd206943f187410f7e0ba419f84348bcf02f402c8121002600d401c88c91102)) (q (ReplayFast.packedGroup 6 0x3ce40e18ff0990b06dc0dc8f5a986330c46428f73034a429a6c6c1b503923c9a618c1a7038230c2651d2230b252e065c08d8d037e06ec7864033994600cc0d28f0c97272e4c7c84d8d9ec206dc8104d85a9da415a67bc9bb079a27a2669c2f1221132a60d6908e994f018402e8572892f125ca3647db92e641722c3c5870b51107620e91348d5b0b4c3ed460390423fac0d28f1a8583180c16086ad2b123f72651c0331fbd323e79581b71fc1226e44d8dd91b0a37540d18dd6990b06fc0d48f2c85170a2c4af4c31837a3cca5fbcf450362423a5f7ce6d1cc206d471d42eb85d60ba25c0d0cb17023fc25e9d351074e57da162c2c505aa194216ccbef05b22f4c78481c91ff92fbe5f781bd0372070478d4befa9f206ec0df8f1097a7071ca798f4485b33cf4a798ff4858f0b1c16c4b95870631ea5c9c1b703763c0a5c0c1c51e712a561f783e915291e1631d87848ba31b3c2e89619100910e621c8fef1fe60d0c7fa4b79805a00c40158f14965f07748224415965e105201ec03d16f12cb67d481db20b5105620a8b2d1f4a079c82a4b7f83aa07748554b7d87461b22110ced1004a08846fa4b79807e00ec7cc427d808e09f403b443988720d141a390b8884b1094a48495f8086257a597cb2d165e077c0ee8f9496eb11645ba442988524aba5bacf871fba076c7ea415582aa41c25b6c1db1fb52d96083814c96c719ac76082de96b33d1c84881b121b90d261a2834921e92d2e5a58a9707fe29da5a5c40308022e52301c2c1037a180a59ec025281d26967d8908703c241821e1d1d113aa0f0c4d246ad835a06c478442c18d5a0b02597d0592112076c7d34b2d965a07940ec81e31f2d2cb620a81d703aa3e7222ccb2508b207547d14b25a12211647dc4b13951608344f04b03886210cc80c42ef985e4192000c2ef06ba00020fbc1f726f52bce48093f495db1474970966684ef1b5413b4ad78da24d72484c6e912112a3e258922494fb0f548d14a758b7229be0ba80f104cd29b6ae888608bab010c2ea4223844609024f1c2c305a613d24e7d3d3231527160bb85728bc711541ce445983ae1162112c5c10bc6557401082252725172e224955c857708cc15d85cb2669270698d91950ee9073e0c181ce936b168496549a98a2a1b9c992498594a24bdc50b497d8d9a1b444f1497b9fca42240db8f2e92f311543944973825e3d440ea81db1f5525be0d481a320a525a637086dd0dbe323a4a6c32f129925960d581a51fed257e072807692bb25744cc9617155125764ae8a03030233924aec17f030a29124adc95b1f0a3c740d78f3492b7256c85981c51fd9256e0d581b320a5255e36e92da92a716842dc494f8b32252a4a6c32d18c50a06023828100ed252e1978517030650bc3ef490b83060f24a47890a878f1b348d79138806f0f1c01b4949a6a21b2497d819e928f1b4c38d8945a556169a4a1c51d0a2e2d4a3eec1c3037a3ffa396c0b90fb91a0e396962e85e70bcc79f90d703863fda179c2f303721a0a1a6c3c7069924fe7ba9039036e437249dc4550ff61fe43ea87c52a56070c3b8472980221ca48c7493994ca2cb40c089a8926f1bacad586fe925f18f431a8f68925b29d42008b9292530e04933435f84961b841af49278a3a0d6a492c65725b1248e0c18ece91ab17fc46a434d865e371c9ef85ff0f6a1ecc38392b10f3a0e041a643998d9e0cbc32a917b08aa20149f491b70c620e6248fc4551ff11cae08b872a923b276c04c8b0a922f385470c819e9017417c0ed8fac80eb01d403885728b9b457c8b485cd21fd1f9e33b87232aea23d43708c8e817b202c3f380bc91df30041968c6091db0c1c94a86509167231c3834899a1f244b41a39030902b16240cc42f385e640c2114c2290ca10e765bf8b81073a2dd23c8c32f07820e621ced22f073a2cbc4da8b13077e4aa432e86d328b6168459e8b6d16b21fdc536879116c61b7c92b87f90e661e74423936d19e22c9458188ab01b6495422289c68f232d6495485a116da0e74597879113690e7640a8b6d16ea516c59e8b59073a26d240ad2a90b422dd21cec59903060f141f491390e660e723c8c5990a2e1e441df8b130fee29b41318b2507de1b84196838326da56d426b879b169616fc3d28b7d12e6092c92047f78b321fda3c8c59916261e44592826314da1fde1fa85d7030240d43af4791879e0474370832d0706135c7088ea11d591d2e035838a8e4304040cc4705a0720d1c87d46839fee06f4789466983863cea313c11d2855137604c811d0b3a3c6a132c685054a1014132936109ba46cc04383168bcf2f94205864f0fee097ca4b414184ca0502164c0ed0592129e6f691c488e718a431395ec883318ec32184d51bda3b02137c2a526c2101404f870481771b7c36e88ef04de098c4558407129e36ac369958b138e28fc5b288811b2e02ec9b08bd30cf21064692945b1b3902ee36e86df11de09bc1318dab147e101c4a788ab0da6271c4408d972b162d941e886e102fa3674a2d8d25017602646b8811d0e9d09be36e8af50dba09bc9b08a7d0dbe2b5c44c88ef06661b6c369886307aa267453784a708e62b7a253c6d3066625ba239c6790dba106455d945b15cd106614884a52a4619643c8941a84df1b744ce86dd15ea1b6c36e86df11de2b5c137817d11321c8419986e10da6) (q (ReplayFast.packedGroup 6 0x49cc2bf477391ee3884661435b8d421b741ad815c8a6f1e34554889715ce0fa436e95b51c422b021cbc67112ad0c4e6da856b0ad20efc2ac83131cf64a841cb431395d633d43b9862a817b02f438783130a3e06443cc85f710e2399a189c0bd04c615ac1898d872552169c27e8d3f0cba1e3495485a707aa24f42698d7719062d5c6c18e5709521a047168bc8862702f4131856b0dd60efc2ac83130cba4aa41ea85a70f1a14cc27e85371aba31e46a98d5b18422d242df86dd0a2e1b349a345378cba14cc95485950a6e256464a8a4518862dac6d78e570c961a043cf892317b114de28b92630ff21f143ce851b193a27c45f98b230d9a14da28dc6e111c50c4e05e831304c632846b08db50dc20fbc8b6921d0a2e37245f385bf049e146c6294313817a098c33b8313194236d469a86e107de4b4a189c0bd0626098c6da939d24c61ccc4238ca11b920fbc47a49238f1e529a299c60f24110cf610383a704010c4e32f878c817b15ac375856907b61b4c9c485332b7233a42fb8e69067a02f469f86eb0da633a4195870b2b720cf432e878d25520efc66784d31b06345425183d71246186c9d98751071e52740be94a9179102f6adc832b0ad617dc73492a90b2a1bac2b483bf0ab202f41f4894b07ae248c2ff86fd0c364ecc3a8838f02fa0e6c3da92b122f6293c626811d0625252e2ac85690dd656e42fb856b1cd24aa42ca832b017a0fa41df8a1307ae248c60a86fd0c3604749d98751071e05f4189cb0324d502f69548595140632d41e38cef07ae248c60185ff023a02f48bd40c18d02030418949238cba499c23a93971d3e0b7a3a8c4bb1dca1e12299c3db0cba1e3495485950a66333c6bb8d8307d225d436e962f108248d44918a2e8a670f6c95485950dd61b4c2b583bf0a66169c27e8a231aa6330c4a58c208a6719743c692a90b2a1b4c37583bf0b4e12fc29983e90fca29144ac8e570d022f647128751188524a61c0943c8fcb145c93195b50ffe1a8436e925d0736060c4c245338cba1e34954859519ca057428b86dd2b6a0fcc5d3853307ad1d4608e86d1125250f2299c681099e4cea1e3d58d19690e5e69a8cf512ee35848b68dc90b7e19c436e83971b8a39dc2828076872f145c36684550caa0f1c3a88533072e55c43f24e7b89fa358273bc00307b139d61f296529cd31974710c67f0a0a231c34b433d8dd6019435e833d1c41399e9ea9628915f17dc4574e5ba6ca49ac3d9879d08621cea72cc331065e2fc272bd6631c4b142c4634e0fa32a24524c1c32f1cf123ee4c183fb2ca6497442488f511f624524c0c4610daa196c70789811c4914de08e82330a6e1a9c7434e55803a5812729c32d0e75383e03286d50d7a4bfc98249498d0a544a301c207040a532c2a381471c1e25222fcc0430c05087e2fc821e9c8f05dc93842f985f20c0c3284e43a8d2081a71fd0e72102076c7e94091808a050c0ff8090867b050c0a3833c9bbb46241eb4b2586720f5a405c4331bb9117625d845c88b311644058b249bff39cc72a81d71bfd0d6e0c2835a9c7358042d44e378fae4d440cc8197075633a2719c085071d38c608393768d831b1436043778d8e0dda1a0c59d06812426a7790dc9043082c410445982fa11621e3c597078d0d9604783648ebb1974484464b879e4db2305c6fd0eb910663258418895b170c3054447895a111a469c56511a5185e142824088ef1bac23b40038c2e000a21ec5c10879229e20288a6898b19cc2624e2d87d6458245cc6ef117124b620183fd125938ae709819a9bcf06a40d28de68293271c0a4481b9bda206a714cc9f0b2e284a713c30f00a9389636a86170e01388e143822a9c4310fc75f85569c3b0a041874df58e160f546fa819e9c271c3c9984e119e4607147eb4e0f8e1e0eac46486c886b33bf40e28f8886af0d641ab906a9037206c8ea4687957e167456845bba1ba439c0e38ffe89574e942dd836b1bb612ac3434df39c1e37cc0d481bf1e6937ce84881b31e8d37366e68df3212207048594df3834e06d48734dcda1ba42a40d49156995338446548dcd1ffa069c7f54dcd9b9a06d47ee4ca99c2237cc0dc8ca89c2338447fa8dcd206d38466f990db0346429a4b7ce1112de42440d78ffe92df25bc0dd8fec9c2342cc82981a321cd383e7c290b3034a439a706ce0d034e07047284e0d9d9606a47234e09a8f60b621aac3551042382479381c51fb938260d981af1e11000e11f80029c0b3e4478181ab1f5537c60d78df09baf375c8734e0381ce4bba6fec17f030233b201cc1bf007137ee5148d450b323562647d3ad040110a62148c8e9bd323b483c401380260f6a1adc51706b5323e6f492ae8bb3323c0d281a31e1d088e11185d90ca137e619c80269beb00249a84df3838e37340d79086903719b41658650806700cc40d482190420d540d481bf1e0d37c60e281c71e592c1e336829d05bd0f0e1e1964923a20f445834def8da64d226f4c42b084e4312669c6d30e352fde6188bf721b52cb6075806682231aec088497381560b6c6f647db9ede2cb40eb81d51f3d1a6e168922c8c07039403343558c060d52175c7db12e61a6c7a842e985d60ba4669911e9bbb108421891149baf42cc0ea90809bab07740ef8f9a9b9b06ec0e081a91fc5371e83381e71f6d32166e38c851e1a06f480d4dc7a18e) (ReplayFast.packedGroup 6 0x88e233822300c909d637687030d660dea0adc15b02be05947ec41d994da076413a4a6da156077c7d6437194da2dfc82f410982120dc40a84a6d83b2075483e49c783ae07547cd498196da3e4a0edcfcf20fa076c87149759ac232845f382e11b91257e420957486eb047461c42ff85fe0dd23b3c95f0ecd23be72c88ee81a7034c6e390e092cf3cf40d99086868b0d141a1900e92bf2e7c295852d2065255e820915a8a6b03cc29a494b81da252ca4245358a6a0b144a5d30b277124c684881e320d116ee2dd81b920a524968ed8e0890b7216c383471f81da4eb229dcd45179a35d464582e11b1d03d607a853b0d5e18dc38f8923a73a3bca07ac0f50a7523ae28e96091ad923a636f86e1191922be36989c68e6306443984817865e0f04aca4641954a2aac22a8aa08a7757ac29d463f955e0f04549453b8a76190439881910c7e1e8e52a86cb879e314a320ccf50c8256b48ab464199ea190436542a385461ce2365cda10d9635846c384fd2b991b2e5bd83e9093e314a320ccf50a761904460829d0a8e57046d08d6107d229548a5957521ba21040d491932a721e8c5f3840b19411906ae0863f9e6e437230fc8c70dfd141e285850700ed175603996548a8f1c3492f453ba73a439c215915689f308b403244899f72079c834442d8cc2491a20ecb931f6d0ea61d48fff1e8e06ac84843a987523fb40d28f1c875306dc0d18f34829310b40a490d2872f039c29d436fab36314a19fc1790fe90686840954d21650526216841d2abd03f614d94290d023872069c0d303ba076c7e640d3a0f6077c7d040c3965e3f6a05ec67f09f1019e37580bd0d8625c40334069927a259c22a892080cf02f403380690012191c36186c50d5e1bac1eb833f0b2502463238879071d01a603380bd221615a405e863f0d5e15ac37585a700d2395a033c0bd0d861bac4b88569017a15ac37581a100ce466c365836f0c7e18dc0a48b9b0dfa3b9c74d406780ce4e740d080bd042e3cdc7364067a73a06842b480bd0c921b14357856b0dd614f406193fb06de019c5968e6d11920ef406980911c9e38d46f380fc81874e7431f86370d2e51a437e80c286271bf474d41a18b5e02f42b4856b0dd6052635780690c7e18dc34b850b27ad02f62b586eb0ad202f40a4870d0a3e06843698ce90cba4aa42ea85f90c820c4c59283d72be2384c1d1833b07524b948cb88af0e024a7c34584150ca2225c25d8a6c862717dc0f541a1829202f42b5856903420c4c72383df064a0c7c92681eb12be23149c48877112e24f446f89310172083440b43138ad215ac05e83dd12ee07aa0d0c149017a15ac2b483970322465c30f4149817a15ac37585690ab206842a386d327f612240a492a90bf216542d384fd0626238c564431391c60c4c56d48e388b20fd498b87738052438a244c0bd0a8e06849fd86eb0da615ac2b485f90911151e05e85471c8e16a49ce8f3721cd151e6c389770a8e36d2319c3ef1731151e0d085690ad602f462986d103d6098c65086e116f6145c37583bf0a8e19fc8b68277220a4d1c6e245478342098c65083ef0dc2145c6b0939d2b69068605e856b0ad2151c72381a103d60f5a2a3c0bd0ad615a49fd83d7064a0c9c0f5895f1c323854022929c834301140218015002e225c0d0845889131c3c19e84890a8e2df2313c1eb07bd187e28f870f0ad257543cc85f710e218ec32193d50529180e28b91d882931c3c2b585470291175e7e981d7216517562b586eb11d219f430f878889131c3c3014453830623aa1ecc321064601da1cbc5f706df0f640f5c325064e01da08dd0fd223210c486640bd8dd615a41df80bd023607ac1b7865d25521b4c9628ce908a61e341958ac9145e34fc6c183f50dba23d473c883d199e0f54b198b57130224946c0436f9b0e07ae08d851f0e1a02f42b586eb0ad207ac32e86d3258a33a410b845306de0f5470981490746260424495af072e4b0420a439795822ae44cc8a7b151629ac15f8ae486df1bac05e811b03d619743698ce906561e342b583bf06de12242ea83f5072e08345018a511392594c8ca88f48bab0efc05e81eb0236197437586d319d20cac2b5836f09122aa44cc8a7b07d2594c1cb87b308621e741a78b12857f128c15f44898f1a1a0434b861b0baa49f46ee830c88a71c3433f91970bde38da1b7c6eb0da633a4962840f08220dbc7da868107ae39349d98786872f02f410b90e283d702f40f58d3518a616bc10b93891e6e29542ce845283d7046c05e84af09fa0f6c242938915d6085c6b08c531e6e29545f3811d01724b047c4411b817a15ac08d8d872552169c27e8d770cba1e3449e8ac9145e360c69f8e570302083436e868103d62f2208dc0bd02364aa49c485a7042e122456d8a45188608341cb448989fa19743c692a90b2a1564189848918421fdc511448987ea145c91995b50ffe1b743b48a510bae313a189c51715822a2c4cc92330da2189a08dcdb5017a2bac1fa811b1ac245b427e8dc91a6a19c4319411b817a0c4c575939d07ea145c28d95b519421b746e4811b04a62f9c2348488872f04747ff435b88921af2189c0bd077e0c4c6c3865d0f1a333c6bb8ac9072e360a189c0bd0ad60efc189865d255216541ad8adb0336085c4ae8a450a6f0834848435b8f1a145c29b83f506b656d43b981850c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32843258d86878f064438788cd01b61024a4e80ad078d18b60c8924d0d864e7a2a2cdb502fa16142548e7a825f04bc2a245d1919a0a9439c45198e4612de42188410c5a12da25cd4d306fd0f1e25d84b9078d142e20388ab115e037c44043c7813e009a1b7c48b25110c760c89407114902fe14a836f017e336c36f8083063a4aa42d18ce50da610dc0ae85bf245e0efc667890718060f1c631894d0706135a1e3c6ed0e060e24285861e863b333c04186d32552165428a86df180610dc0ae85bf0da20c743768c63129a1aa4325431d996a1bfc8e085ff19de0f1c8bd92c715ad02fe05f836f052a020c36992a9245e16542d38437077e12fc1f4831d1ada364c3f284fd1a910c761f480830da610dc43c922f077e4aa42ca87fd1aee36c42df960907d2310c19786d117c21d0428c86ed0fbd0136366804c817f0dbc05f80c78b464aa404140bf86de02fc041922f07ae0a5436984371b3a0f146b6870b001230e41ba86d1018e32341c1803517a2527425a831c818f30e436982950dda031c381892917a102fe1b780bf0a8f020c269c3d7245d108e2698bc91a2a360c6418b571a7e128c71640bf86de1c2c14a8009017e527425a8083063b1a0432e86d3086e031c18e9428817f2c4c004870b01061b4c954922f086e16541df8dc70a2a1744211867f096a151c356828f08ea39342ff881d0b7a1b3405f8c7107322fca211c8c5171a313c610842317e5231628a86df1b8a2f84420957518f1174628a86df0dda3ed438186ff23820e242ff8619189a55d46e68505107e4a340348921118a237c32a85d09b9b30846e08bbe9b8f0efc36f8bc90f1230b2626c84510824ac46e28c1522f631326e2c515102d3706b0c87de8bcf11ac26241418282179a6d7c57d03521612063c40b063e49f406080c72bfe50a23dec51d073e1d2228ccc95191a574c5f981830a321ef267ac183014503f6205831f018203f264ec01319a50dbe14a95bf0106368467a8d870dbe14541f4836f1942314c5f0c3310da2192c8e1879a86df33d43768c5307b647041978dc5069a13045bd87b3294a0dba18ec619063920765f08c9d103a37026c0d4eb12650dbeae0836e9abb092c332404b809616326adc3290bb310bc01945718bb2371a14ac2950ae10afe5bd8d351ac2314c5f382bf1b8934ce152961a985f1a0402a48178da2205a5e9c3df085125d64ba8da0974f48ec7364b1387d256ca4bdd38907b632a243cc6df0dba36723c4c3fb1c1e2022292c3d5270d0946197825126c90bee67895c92a450bbe1928916858b34ccaba42959b020b1414a88771476291436f851d05de30bc03a8a2f14aa4aa42ca85a705f60ca445f84fd1406288c22bc3e92b690bee25f92a90b2a48bc1df86d30e160c7c9f980090586272417d8a0328c60fcc3f28a2285df0a5451d86df058a29146c082ef0ab230bc03a8a55255225ec2ca85a7065213f43408a230eba2e9c57642959b020bbc2928ca7185e01d414a922f08ae0ca48d6816d0f11115e168938907510a5629282c52552169c27e849b185e329c6c088850a4a0bbc162897b196e15cc0b68075185e0ca434092a90b4e1974917870b10f21bd414a8b1308ad21e6340865d0da61c2c43c93512a261de4294497ba552169c917865d0da61c2c18f93f300120b0ca31849b00ea30bc6538573110a05b46ee897b2cbe190c3768bd297cb39c47708e1e92f7597c1d3840c90f348bc3698e1307ad1c161f987d08a4b0b146c082ef0a4a30bc2d48df31b9a25bc1688173222514961628d8105de16a49ce940b1f76439c82983050372455a27fc70522610b166c0870d194e30bc03a84ff058a1b4c917836116fe1494b2e42c5858a295227fc2c500ea30bc3868d8105de21e452a922f25521974ad185891aba19fc27f86ad0ae6379c19442c580ea30bc653870d1b020bbc6ad8daf058a1b4c9178b7f12f6149633f939f096a1d74356852517ca0ca24bdc2ef1b02329c6178d5b1b5e0b141b0965c92cb25ec4b28f3f03463c4a6d7d3891b5d0b162d7804b0d864e2434682c490fb08141b48200858b12bc38691e110fa0b141ee930b05810b1616182c50581356e3868d8105de21e46ad922f25521974ad185891aba19fc27f86ad0ae653ec6f3c16d05f2579222bc457040d377619495b10d5a1034345900c9ab70644adf8ddd02f20bbc6ad90dd086244c26eec075194e1e246c04dafa35636ba5bfc6c30d6e2dfa6e3cff31e7606ac8424daf86aa24c42c74d8185de126c2b9817902353576617965c9ab706441ed493f810237d49e547dd8fba24fa699d1952a71330e2179102974f11ac5284b9fa542455a5cdc363040d21e64268878972713f41b547dd8fba3d1c0dc8f1c8d07376c160433985520ce411542ff810e03940fc82ff0199116e36f868308b52dfe36288790c452d265a49137085e44825bec33327c52db684e8f630356408a5a4c41f0836446259ec6bb0e010dd61ba8d6c965f1ac435c8700964b429481881ab1ee125ce7b390250356427a26fc4df12e602c226fc4df103524c6386863b0c8612bca6b437192620dc48714b138d5a1a4c17c8328953b0e0c54e4adb95b62aac0f18fa2844b2cf411246118c26184403b4b03892a51b256dc1e5155524c61b8893095573f3c85581e120f92a86859908103c6459a536c6091a65) (ReplayFast.packedGroup 6 0xfa4aba88412326211491b843b1936509c5b98661063e50a43c683308877258c67686810dda09dc62583db294a1c945b942a7854e028a0c4c51d0dbe166cada846b0a3a166c0c4891087bb166466b43c399ea1ccc42383e92ae90cc62ff88331b790bc6351869d0d4a0e7c2c142958dda3182149c8192381088e1538223199234042848cbb19c6335c1498c6711b2210c3ce864b18150a4e2ce84a312261a04376827719f61b3422a8c0b05fe472c599426188aa0bfa111c2a7044636b415382230dbe09846b492832aea21046c88dc518b50986284840b052a0f741e183e92295088e28486810e1a0bc41498d51192634a46ba8677094659641308da70b82183c35e8e4d28520c842868b03044509862de86550d9a115417f826116d10bfea1485ff21a10a4e94185090d021c3436f843b09f219dcaba84a3108a21049588743246e464c1e2956329ee0bfc28a850b066214641ee839d1d9a0a4a28cc6810cc20c7ca14878d1c9a17fc4198dce86631b348bd95950bfe0cc4a148b288a17452c57483dc85ff2d7c330831f28521e342ff82fe89f34a0c285443b8dbe31d468e83c50a2a2f8460d42f188160f141f483db22950a9e178840d054e338c6648bab18ce4a0c170815d1a0219f4489825312661824374926525f209dc2e68cfa854f0bc4206843b1b5a10ec5f68d69250655d44209193054e32aa21dc50909f235445eb8d291aea128c21d44f9a5061b7c27c8b9d179a14541e28be1172113e6b11829709f2142caba84a3108a3b5c3cb96410ca61e4c1e288fa8a171b7c63e8d45078a14545f08c2689f3343c63a9575232a0a9a178c2f119c633245d5884b1a021b7c67888450e86244c2848cbb094604ec220d17702b90dd622a8ad685e30bc46d682f117da1b7c06f8c5a85ff20cc6c742f18a120bc417f84a306ea2f5c6ba843b878a31041fd832f10121ed43d996430f3a369c21bc4f91d0d0dd6b118437078a0dd221bc6df179a0fa4aba88411b8a2e421bac6df09460a5c1fd89150f12211442087972c86464cab187550ca61e4c62c83db18ae11ac35e926522a10bfe6948bb70dbe0f143c48c1a85e335445e18d450dbe0fec1e28515126a04ec6b385bf184e0b1619786d1272104ee12e8609114220641c4813b04221d640bd42bf8892115435e8cc4852b1a04330831f07b65332149c65b0d7a393458182f884c30a4c90785ec84bf0fec162422184be0c3c17f831683131fec1a8923705e219920a9c76f0dfd03ee34282610bf9037e1e4878881831ba436a85fb0c0e10ec486860d24ca0a1411040bf88821f02051c0a313c2030405f80a314761b7c14a8083145e1b4c95484370a2a1654528867101be29142d380fb13e25714196851881f74fcc4d986d310ee22ac37691c10dfe293c2ff82e51392108c45f40df81460a5405f80830da610dc52885bf147628bc28a80c10dbe1ab42858a2313e257140a987e68183028c50180bf052a278404186d3086e294433883e914761b7c5178dc510821c8a05fca55014702fc07d80df014623342048485013e22fa051c2bf014603ec0c488eb017e030404180df0da6197457988792552165427e95af06ea570c391884310821e7491a923318f234fc3258c2086eb4aa4369870f080e0ccc45594c10dda3c7ca03864509b6550c72b91fd0751062605f82bf0146030407d808301be1b4c32e8af310f2364c4ac8c431aee36c445f9609023a13f45ec8d5307e633c423590eb101e325475084072089037e05f82bf014603ec04186d3245e19740608af325520a540be818928860e9c1d683ab0b56037c46684cf0909037e04192a90b2a13f4ad780df0ba20dd464683ef20891746382863306d9037e01486d30cba1c3c45588af0dda3c7c22280df0dfe187c328868b01e2433420f90e28b571c3c6c98959188635dc6d888c9023a518c6a9904508d60fcc8268bd90ef2120207dc0a3057e03ea2a2c3ef1ef5108e32e92550da622bc3768fb510a2470412494b681f7020c2d392a8818302fc3f280a3857e02fc6e580a308460f7caa8857511d2030407d8b7b1b9232845f3824f105d108e05182bf1b9602fc1ef84230cbe12c49fa88791b4236d45f3851d19e2210491a854488470f7ca4985ab173d028e15f8dcb017e0a7c05194c111d2030407d897718a632846e488bf07de2f9c47a824f2a06210a060cda11b6a34d428e89110ff21e7435440a39b9605f414f870f018236844bb8db50dbe2324a318d61014619dc25487fb0e661d0c4238cf12aea2f9c1f08ae881834a846d08db50e0a2f9c18f94bf28521864288840901810d7e25492112ccd0afe05f8191057e19743569385018e020c369850b15e60d7c1e3c40906390d7e474842306be2f445c68bbf17322f8c28a86d111b20cb4afe435f99e22114421878f0f3a0d7ca918c150c9631c21afcb110c962c8a15fc0bf057e0d7c1ef81910106197c2e8835f27ea13f42ba897486bf1744041829f0c5a555407d8974857f02fc0c89645052a372c1af83df2aa2120cad7881d057d0d7e14f83c72aaa23a46d08c531ac22f9c65083f319e20e0c19682e1108637243d4835f1265207630780650c2e1c1a051cda11b6a028c6b047e5a7e6020a356c1910cba1c3c33f84b5273e0c743618651074a48bc04144b1919a036c20484852822027c25846a998a6)) (q (ReplayFast.packedGroup 6 0x24442848d0e84ef0fac33a9322844b1b54112424d8cf20ffc196931f2569003e00180a3001e366c6ac824d0a12102462583cf0cee34c4251827719360fbc46c88450e862ba41ef914a84ef36fc199840918963c7c0968d7f1e9216b4a37424d801e312c6cd86df1ab22f7c1f98cf110861ea413b8c9b05c209346de824b126636fa13bc00f080e0ccc6df8bdf07e6312c78f812d1afe0474822400f8322500418e83e10812101c00740c196522e7417d8c74801f003c6208bd71aea324c32586e10f361e94126824b049e36b44998daa801f0bfcaba88430f3a003ca728c5b195636441e78e52801f55d442187a90f3a1f1442292370faa1b7c13b800f06b6192c60d8c592cb60304a2e8c56801f1794007853b0c962e421adcc351b02363a13bcc8b18ea2fec2ce851504ee2b5c1ad8ca485ff1b7cb118c27126a35145e18c7d116a1b4428a832d0706192c1ef94df0f3e1e6c6b48d670f2e1d04330862f0f250bc633982bf88d61d0c91b84e90f561992153c3ef1901086610c8910852b064443888a284ef14543258c7508aa167456b422798820f4c5b442238cf20fcc9694219ab0a548a001c0a30a02000a0c5c3d7234503ee62483831931000e07d82190146000c0c58ce081f31b5c8e4934b01f1062e051821901f6000c0c58cd50446331c28487470e66211c3fc87c50ff61d0c2cc8517044e12a433b95b507c232e428d8cf118ca2ea43408ae927762cc40ae865906bd089e2cc8517197230241ba8cf8831733542848ceb0b424b2c0c5812b044e167465c4227a0a6047460440038da6516c0018227197e23fc6658cb10a2e1d1c2cc851b0e66317c42386ed027601f40ae8cdd0dba09dc67886811745089ea2d82270da61b7c28e82950cee0a9c3a387fb0ff21d0c937854108810a9e28e86df195e48bc2cd89112b6a1fec1f083f318ba48dc5d0843b07ad0a5628e8cbd195a166415f89110ff21f1456b8bfc80070e7c0018cff19b1000e17886d30dbe145467f922f077e0bfc67386bd24ca094c0ae85bf07ae0194116860f1206000c2878c01054e1b449f7829485ff516c65984a3245e145436f83d70d9a11542ce82ff18022e9456b87e119e10e7e67f8ccc85e333fc66042278952129465641cf9346548a07dc2190146089c07d82f1039e353c6b98d9903061664aa58c3f07331ffc92e87690ff21e741e48250839f089c07d82f10dbe073c61985151892166422b8436839f089c07d82f107920cbc0e786d10732355c149c6df07d20a4caba43998dbe060c2cc87bc839f0cbc0e78d7c85e3516c12f8595073e0f741788c1d186e1a043ae83e90a2e367c61e42f18da60f2422982f11a3e0fa4340922f07ae0c7ca148e4d0bfe0e646ca42f18792145c17844538da20cbc1e48d471a0a060c4a783e90db653721eec3dd086e0f141f487fd2aea2114340922f0eba48dc1eb8c472c8e20ca21bc437183d0f761cf85150dbe0f741f4881712bd0f761e4839f0d0248bc1f483d70ffa0c7ca148d071c9a17fc1cc8d54873f0e7c69d8d6b185212a41e1c3e912150e7e1cf843718550e7e1e4839f07d21ff4aba849f108a2d54340875d246e50a43b78d7a873f0f7469e40fb844e168412f94af0cba1a0428495eb2c2a1c5c965861507ae193c355831f2852488424e871f118211e416f80fb04761872178c6d1065e060caa5894f0db60e7a149cdc51081097e3698c9c844f089c12f8293078616641788b89086f0f141eec3e90ff90bc628b859903060f2419786d107ba1d1c92882f1073e1b4c36d87de87bb0fa428c43c3979e2ef41f486df2aea21046e28b8a85e316640c183c90da2160a149cbb9178e0f0c5e2425f8a12089c12f85950c2a0a4c17885990b3a347c36f80df18250bc61fd829705e2060c254877f078a49e2178c3fb1a2635ac6bc84cb2ae90a4e1498d411a0634f432a83c505e10a4e2cc859d1a0d097e11383c507f60a5c1ee825f08a60a4c6cc8d1f186e0cbc27b87b50f6620a43ce84371b290a4e1fd82970dbe55d43fe80df1082464c9058c4907f655d442286d3182620a45f888db188a1bb47da829284bf0f741fd82970a161b7c28a87fd04be1b4c60f8dc117c21bb463b43dd87f60a5c1ee85ab1a2235ac25181830efe49e22d5c3fb0dbe1ff406f8c2a8a17351ca988d0487bb0fec69e83dd1a75097e6ab8d432a623432113d5a304be1684a57861508ca4aa45e58bb5044e2fa212fc50b19fe1684965817d2a721ed430a865d2c2a12842d5825f1a4e20a46d245ab9a1a590c6b2458397aa2e3c36f832f0f790bc60c184a50b360bc48e6451997761ff45de450b877e20c2178c69905e113e636f92d288b7140405143e3840e2d9410241cf87d2073a1eec1830fa10866051850104310cc61f9873e854f20e437f42238dbe338210cc0a304460cc4153412f843204bc9a9433186620f8c6718cc90a3a116c63383dd0a35116e67186771a02102c4898681100e1bb40ae827707b633eca528b330cae0f741afc46b0b7e1474919835106be1fec059828f246e357418b443b85360c7cb1d8753049619940ae43e3866213e4941843b1aa2324c37083e3232a58ba21dd28308b610ea27cc3310d0213e46a8895507d236b440386ed21ee09dc62083db2c5e529439b8b6889f30f0c21dc3c507d21ff428491ba8663366c6ac8dbf19da) (ReplayFast.packedGroup 6 0x472c2848d0c843307446a18d730a1203042cd8d1a83a32d742cc818983122d3a0e7c615044e142407ccb7101f235f208fd1cb1b2903e66248db9239634ba056c00f00060efc051822708b60c642ca85a50e2a1c4c056948501f2047c0c481cb8182054e6938d73187e026428b811d0a3608643a78c912a8e2f52060c4a90cee1b7c28e96672b6a146c3fd87f90ffe10841f9841b0f3a1da406081cf18322fe45c7954705710306b3387f924de147436f95b507e60f8428d8c891a362f2c06081528313250c5b392330e66211c3fc926f0ff6146c25486770dbe55d467883e1160a2c9c152868101820afc5c1411f96e235f46cc81178dbe3124697811d2396047c04c82fb1b7232645ee85c127764d8492a8dbb22f2510c2358f1681f3355c5a78d431a1a145c25280990cb2495c10c87fb0ff21f543ce84c9068211246128bc11aca1b4408e864b054a1024340940f01f231eca608381044102b600787130e2a028c2d2859500060efc113845b06322bcc15380ad0cee12a408b81890e8e145c3fd87f90ffe1ccc28d87d50f1e1e743b48847039607446928c1111ea108420d81ce83a31d1c39988470ffe1da43fc879d0ff612a433b86df2aea33c41f084210836073c5c3839f182d073e368811d0e760d4c15b81d08397026432c83410992112435e81cb1876368c08e88f508424e0a0e5c4f906ea107c9c182b9057a04740be828f29822fd20c4c003001e028c11385950b4a0a9c05681891a22246468c86df0a3a11ac28d95b515da31ac1f9855911560ccc5d7842310750626001800f0146089c2ca85a5054e02b4254809902a635c40e78bc5119a102492a929b290a22bc2a28c7e82a712a433b86df0a3a599cada82fb0a361fec1f0841f08421e3c15e82b9051e05f4a608c8703962e5a08bc4a91286146c2be87fb0ff21ccc91b87c5108e045c1ee86d1023a06243018b3916362cfc2ac86ed02a50f7658a8b0d0cee1b7caba8cf107c22be41cfc2a503971a0415f4189823a2b5c3b884490d7a0e7208bc677166e2d4c58f8b5b031222ac457843715f902b60e5839f0a2e0f746828c0d1a1604740568bad119a4954250929b0afa22bc3fc936f18d102b660686d10dbe145c6788705022e2114421817d18d21e3c3e28407294e47bc05685cb1a110f7625283eb183a35348e581cf1a962eec2e083dc87d7196404c84a524ae1fec3ff87d50ed20d0426484490d7a308c6b1811d0ce20dd49c1439f9a76340c28e820e83972cd45a18b09168a2d3408e86df24ae19c41ba92d30ffe0fcc1f7876915f6072c58e42a787d610d4153839f1826347c696811d023e11ac637840711560ccc4578f1f253604b492a83ff17650e7e1f58435054e128c1cf8d97186e073c8e58bcf1b2a23341ee439f87d610d404c82a70dbe0bec1cf8b8b188e2334204925508d64a6c8bc9485115e3ddc1f78bf0873f1b7c17d85152396047c1cf8c9717b622ac4578437a5364952153cd6b1a2635ec36f809908d60bec5e388cd0812495494d9179290a22bc1538f76886b2c3c5aa8b6116de047408f846b1642101c4558333115e3c7c94d812d24aa2bfc1ffc3f3207e110c24043eb9a0e307c5a38d3d1a8e472c28a839f1aa90f7635e8b0324a90e7e35e8065089208b43e98ad68397551c0e54375884213e208fc64b023e23621add4db06b606fc0d48f2a86b70d6c842436f86de0dd40dd81a91fc10dd6a87902c86df421486981af1fe50d7e1af902d21a606dc7b5435face606ec0df8f0e86b706cc79d431987aa0a7c68b9183270a29f40f8871f0fb90bfe4b686b32b0d09de21090cc84e33d9c31290ce849f510c16c424d86aa0e9c7bc42278b42064496541cf8cb216fc1488675039d04be2df86752ae1045e36f824c801f116c00740a1849e0fac19683832975003e007800301421024466870f0146045c6a884a904e2089c5b483df0eda12c44e18c93025e34a2138c6770a1258eca14831f24fa5274574824b0bfe0dac3c287d923fe4864af388271b55045e2bd8117027714247a441178dbe147420482a5119a15ec08b84a90cee599c3fd87f90e862ba41ef95610eda4b74258818d065609c409d84c10a362fea138c65b087a12f492a413b8a36329208bc409119a1c3c61383cf022e0f7c5a8876d0962270c63e8d0f025f0fbcae341178a1258eca14831f24fa5274687824b0bfe0dac3c2891123fe1fec679860481830ccc09740a1801e15ec05180a11aa22f5c06096571ae903061f980c10a2e35d2060c9552b6a146c87b8c93027636b2050c00f0006028c0508599179a166c2bd8dfb0a12030206ac733108e33c2060c4a90dbe147460d83cf19e20fcc4208849246a1efc2c28daf02fa03541ef8b410aea0c6c06083830869035628e84a90dbe33c442092350b0a05f46d788490f7e0fcc1e7829f0cc2530463a838305c210d469b8d3906321e32050c6df001e147400180a301420f7c06a96672b6a1ffc3b483f317220f3c28d8421173a15d40be923f1799035636f851d17862d4467882190e0a2114687817d1ad21e5c32f857527ea31f413b8d6681431b7c28e9623053e0bfcb3395b50ff61ffc91b8769014223445c888cb119e0f3c28d8421173a2fb4a60813b02fa2facb3081cb039a20cc3328aed06a2045c08e80d504e20dba17fc6df0a3a2f0c6788841246a))) (q (q (ReplayFast.packedGroup 6 0xb6470480eb275a0c94aee89168293118437585a90b5e147c0c785f70b12024432f855703d60f649fa84fd08f60094156829881bb103420d82f2807b02b415f81490422084c01e85650d5a186c383403d829217f40ad803d237e07b44ad403d82b608241ed80ad0bfa57541ef829f04c60afc0a486610a120b7ca228f4928d219842848213042214f42a7850d00923afc52988d716f2138ca14855304f6045c06b803d1ed640b488b9141228e03740aa827882b7056c0a481f51691056e05682bf029208241ef82db28d21404109854f0a1a142402488d70156154c265415582b6055209bc0fb014e04dc08b4209857e052410980ad0412051c8df81ed03e607d435a85fd063a1614392860506611c9681890a5035e4522302c5bb077117f615f85b5029116ee14f930a876b16ec0f8818d28220ed435d81108b77153c02485ba841308242fe82bf029202b439281f10a9616d430185b70a12153c21d8ebf0c091c9610485fd02925114392897284130afc0a480ad076e08242db8509274202742dd4209815a0afc1048148876f1424afa42098422084c3a083b70412103437985b70a1a1424280809d26fa1984ad4855311ad1d06284937d0f0250a428682808e7f064439dc5090b590526214873b1d860f6c0c882bf0a1216b47a481488e7702b421483db0e7625bc34c83a88e77510c342c3dd0d7620ec34247378d320b02391c61b11751bbe4bd85b88dcb142438f82d8876f14241b542bf815a372c3758723057e019c1ed862f0e0607b40fa86ee857f1c8c0568dcb0e6e0afc37590bb0e0607b40fa86b3076d0afe0568dcb0e460afc39b8295273a16a42d593bd0bfa1b94301473781821c8c0379203057e02b46e585ab0e6e04f40f681f51b160c7239bcdcb015a1c8ca3490ba8e4b10bc0a947238e4610a41ed8ec3032216a49ce81488e4702b46e585ab1c7258041b7939d19851bbe35987448dcb10bc88d46cd86d613f461793b88d6b03049c38b1880ef01dc356d4570fd21c1a351d4430d451aa671c8ca88d4b38e41aa454584aa532c60382070a9e114c278848f0a891a8e8df91ad0d0b46fc238938907ba1a142a7446da5561c6438d85a70c760e3a0d2c1a508d91a760d78fa48d33136c7728e330b591a1637780d68cd31ac435f86b90d86550a221c6970cfe144203cc65d0e161bbc33e844300f1194e02488a08c67159485d462f80ce42ea316c25508f50d5e022835711e514ee37984e92942154435f86c30a75161e2c385508c4b010c2a785512b521afc36180c48b774f6c2dd461d8402153c4f189408b9308045c985c88c1b0c7c00489408b93172402a424f849e127a302c767022d180e8128f67038a44ba2fec0c1163217b614f95e08bcb40b486981b9225d12c60c493cb053e4eb49e380811c3612c421a92f9027a24cc38445d1a0a6070c7c245cd837e06ec77c44a781da129a2e5c0ad093e32a48df83dd04021aec9738dda8b77154427486c710c516ae37583dc8b0b49f4985927a8693170c33e853a84e309c49878348860f1ad4377925908f6194400f8023060e59ac06641a7834e06e48944229845240ba1a4c349219d160e1c780911261001686c800521bd15f62a785510a8b1bbc23d45418e1e565a29dc6f304c6544a002d0c32172001479e45198c8e24c2238d1bf2886080214ec2cb05b61942088c54f00922182062c471018a13d414e81108a17154429186c70bde57dc6fa8861075a092411544e98d561ac42a843199ee60c6485344e3a0a6138c8b944cb803e11ea08bc11718651306a6a84c1036606bc78744c19e5607147f0438b828e04f41c5449f97ee30c46c68966814f2e54612402f826a245c0538240805b00b40178fee8903532c0a386f30901069624f8f19034a3fa224fc1b703463cc2052c5ad014a2c1c42e411190ba21a408880268903301c229443b8de610ea166d3c70fd9032616680c90455116e040819f002e114a13cc2792acd114e09a88610286067a20bcb9917920cb420b40778ad615a403b44438b862522220c0552c7d10f60a38437040510ee0a3938b243510de0a3840b2b4d10d697288011069108e2b08e60869319a47f941a79fc2069c7f94343869240241a19026882f0474a7e873a86630fa419843ff823a045a060c3cf01810d962dd9156845343540db8f6c80f3170c2f7935100f222e41b2822887d7427c81281a3219d0f76096812b271204e2037c06f2cc90e7e8aa853f20ed0dd6854903903563dd218ec97302a6105c5924319835640da0e8d27d07ad0626036874a82a7406c7ad81ab212d00ce0198964823f05e42b94033883e00ca08bc383191102b6056800e81830f1460540ad814602b48d18003044e116c18c8117245e57ac2ca8189189230fc1e880c11849045e05180ad23464724001822708b60c6418e865d2bd61c642ca86b32cde062408b811f079e054c0e8411f9a3e047c6be4117879e045c06081d0822f35f408b8d56831306245b8431d815a48ba050c6e501410afe02d9214857b06ac82740a18cea028215bc065059a3932153c68104424cea06fc0df195d088626792a881bf037c5d742198cfa1d720e8cd651a86472c68641cf880e0c720e5c1a31f2102f60218049017902b600780ad0c2a000c1df80a308b60c6495481cf03a208642cc82210a12072a110cd65184a) (ReplayFast.packedGroup 6 0x5ec0a185ab009e12fc00281910b523eea002c137015a00f409e94250dd61bfc358854d0daa03840c482cd100207ec2d5804f07b603041798c85084200120bdc143015a16ac02780d7040e3b0c16c4143815a16ac375804f007a21f414686ff0da61a9209bc04f007a02b41c69453028e1bcc131854f0aa219a409b84f1030e56a409080870112022c16084ad07b504de04185b9015a00f41c681470a9e13a4a50804f040214242d68ebf22fa01e404694a104c604d437981470aa214842a784e907ae1c5416f853b050a13bc76840dd88ea578a062d045036e438a027c03d015a013c0408079071a06249e593ad0cda037406284db0b710376375808103f207f4274854f0aa2044437f86bf0d86147c2908135055250449e684f5060a1f3c71340c5815a013c01e808100f20e340c480c5275a1bac0be8093070251c4aee87a3273a116c06e8ec3060a0cf409e82cd061a0ba420b8b8c81bb013c01e80ad010201e40c493ad09a24f2c1c686eb28e2577422d829f0e1e03149ce87a31d920a6427e84b0818b4eb49e586eb0da64d24adc893e80f3051c379826329420372027c079007a02b4027838d0dd604dc0628ddb10fa0a3437f86d307be1aa209bc5b909b60dac43e828d026d031601e80ad00f2013c0c4838d018a010c1b58583247a327c654939d059602a45d386cc818b02b401e8079009e0e34375887d051a1bfc3698e3912dd013e0a386f3087a0cdc100854f0aa2013c0218ddb06d61afc33680c4826f11dc34c40dd826a044206bc6eb0b0d01e6750803c80ef251416c400181b2000201ec0ad007a09e403b826300f20f5c06b80dd03e210ec90d85b32b9d0376056807704c600f413c80790316035ca5e83d70de6051c1ee82d90cba1c642d884e881af02b403b826300f20f5c379814707ba035c341820081af02b401e827900ee051c131807907ae197406e407984f2140401e807704f202b406b86f307ba098c0758079028607c409b4143828e54a40a140799062168403c41438cd6050c2b18263028e09542878cfd122e1d5c12e847a8287098c0a389530a7609540c741378876486c2d986b327cd035e056827900ee1bcc1ee80d728d201dc056803d04f21bcc0a383dd01ae19ac274944a81af051c1018201086e102c2b895290086035c2b181eb0bb1035e021854f1142097406b407784f21404056803d04f203ac03b8227106216840c68079802623e44da85a1295e22c4502918500f207b40f881ef1c8613a203cc9b52b46254c2b1871f0af207ac11d878480ef09e401e80ad00f201dc0f685b50b6e13a49f340dd8e3a1c642d984e8817f3db485181ab205d01de13c8079042204b40a180ad007a09e403c82130e1616dca28850901564df49d0801f010a19ac328944b0d561ac42a6848f00ed01e613c807901ba510ca3b85b11f7501e6056827928a216e401e80dd288603aca3887dd0e2601e41d5870b0b4a1c5428783a7017e152445d813d29960eb4286859502360a0c13e8299045621442a686db0452106c09b40bf8a9e56c405f925480f309e428685b9007a02b406e944328e21f7438983d700f2153c022813d03d6046a06ec27901ba4e242d8896e81bb09e401e85b90b4a02b4a28850f01ba46fc1d482090161037613c850f007a19742dc85a5015a5144101820109d20dac38c80dd0d0a0ea206ec54f081a0f5c184942901ba1e1c0bd8a5280f301e43164279807a02b4041865d019909c62678650834f069c1f542098cba1c2c9c284410d0237b4772418f8de6051c2a78551091e11ec36385f31d890636113815587ae20c20a4c3a707ad03ae3758565267903768df9389025a11c41ee854f00e60c2c18340cd8dd61b4c27580670e0501fe152927a80ef19f423d403d80ee03348df803d01d607b406e807f028716d44ad40dd81ba033407581f503da00f407791bf0d6a0ee42dd837481d702b403b80cd027a011401e80eb0a1a189a075c077019a46fc01e81430fba03aca3a4143815a037406691bf0e6e172a06ec0ad019a03740fa81ed01820f6c03b91bf028e16d4941872481bb01dc05680cd027a011401e80dd0aca216a06ec0ad007a03340a191bf00ee0f6c06e87dd01d65464a4d93ac81bb02b406691bf07b603040a383eb18b60ffc81c4077819a02b409e8045007a01dc6e586eb00ce208c2a687070926189a03bc03d015a033409e91fd237e011403b82951b961aa42d4814905b101de06691bf015a04f40a38045007a372c354814904e20374190832300ed0526075947b064a01da066c03d02aa0f7c19280ad019a052410894690ca6153a0aac0cd28d206340aa803d019a03bc0a48211015a18cc2a780490d2a1434284850103d609f49be8ebf163254043b386032b521bcc08b418d819a16d40a44155a88a03360a4803d02aa08240c6818f07be0cf418f83270a0203320c7c155041206440568149007a1a8c0c785091e920d920c7c155041206440c74209815a00f435185c907510556056803d02921a8c1ed81550dca00f40a4815507b602b4351818f0a3e526c3bb85b104e205ec2a788250a1a01241ec80dc831f1cec0a4415b864e0bba0aac3db015a1a8c39b86ee829302b401e8dcb0b5618bc85d93fb0ad615a4354814904c606442d4939d05b238242f280eb03d609f41ab84270862555a0a4c6a90292)) (q (ReplayFast.packedGroup 6 0x17042e18e811c2e373a0dace4517dd0676056802f02e6126c0c580670ae5064e0c783da830f502c0c340ad8d6e1abc3818ea10d6e1abc381802f01e2062c9e1402f8316191c361802f0326162c05694d10012248a0c9cbe503160632017c18b113606340c592a9005d06368a78009221d062e0c5938903161adc3578ea10e05058e0b281631cb9062e0c5818d015a3b8c22486470c6e1384361858b0d5e512c7a48ef2831b16c40c6418f8c8e171c2e28195106d06362da818b00161adc35786ff0e0625ac34a828d0a02143ca2880ff00c639240c680090d6e1abc37f85c70b82064c0298e8516a635bc1198c28831b1adc35786ff0e060a3442a83de8317062c9c4818d031e51dc4b7418f8b6e062a0c6c5b10317062c1db85b928e2062e35b86c30d5e1bfc381828d031603a40ba818d0fd2153400791de83171abc35b86c50d86188c0c580ed09b616b40c6d45b001202c20c5c637252246ac35b86af0dfe1c0c24e828d01da142404e8f4923e62e9a0c3c561084637640d88e3a82f7041c472415b81da136c40841539c1a39bc71e81b51cc5050e1f48aa882731a2c2ad41378cbe09c209acf7f057a42ba017d1ab005d0386387954281af2a7454840d38e2a1552005c00b1bb239840e18e06819312e41bc40ad9bc2469a054c0a91ef2077c0f38e1101a502a620e85cd06b10296208841f1ef10246aad8716811b0344b3680ce80ef487c9688241004a117a027cdf11e2206cc7f1403d80da01c4a1a402fa73a2e9a002c0ad007a00140ba802f00ee02342b284770426013c0a3942480ef02b401785ab007a00140ba8077011a1594109804f028e07d40f692e5284a1fac359874501820f6c592841f02a5023601e800500f303c49e14077815a00f401785ab0dd600140ba80e927861594027814703ea07b4a1287eb0d621acc36a854d0e8a038406083db0b6a1d9c62e8724809f1bac2a784e90aa2012449b844c805f00f40028175015a1e84717838d28a651540a386f30fda54042db85012b5100160568005005e01e4027856500ce334a027c079000a013c01e860b02f202b419f838d0726098c9c4828505b203741eb404f805e00f400280ad00ee15941c69455028e14240274079800a16c4002802f015a01e401e92e9000901e6033922e80ef4ba403386fb08da4d2495594bc809f0dac647402f807a00140bc80ad009e1bac2b285ab00ce1bec37e85690d5201dc16c8081005e4b94596941304c617dc0ad402f810258a423a80ed29a21c7c8c284351c36505c131802e80ef02b4002804f0ad200f437d85650dd605e42d4870d0a3e17dc0488077051217e4972838b173501de0568005009e1594033803d0dfa16ac35485a9032201dc2fb80910b5e05e423a85070e720e1c206818c80ef02b402785ab000a159403394710d51013e01e80ad071a098c1ed804f00ee0b6465494771b9501de056803d071a1bcc1ee404f800a16c46e54005807a02b40028289071613a402780770e160a241c5854f091e03cc1c686f300f213c4ad481870cba19f430694f480f30a241c5887d00f2081a027c0ad007a0014144838b09d2013c03bc6eb0d2a1bfa027c03d015a013c2dc838d29421cea027c0ad007a0014144838b0a9e0124274807701ca013c38580830dd624dc37f8551107e1a44361851f0a4213ac9e6808d010e37d429989cb0a15023610191ad0c3a1daa027c077015a00f400282890716153c024804f1b961bac2d585510d4a1afc363851f010e035c088845305b20aa41ef82d3019101de056803d000a0a241c584e9009e21f41038127014a1c2c03c86eb0dfe1544361851f00ee0524169833d0d16544a03cc2890716153c02484e9071a514ca2a87f50de6098ca508079081604e42a88135011a53d433083490d8622f4ad440a5807a001414480ad071605ec6e54005807a02b409b80050286010c07380a508ee0a34133838b200213c472f868f0f1902960a180050b7202b409b86eb009e02a40fe808703f204440ce939528621514a0880a507bd02a60a180050b7202b401e81370b56013c160889b01520f6c1ef8263053e029409e81ff284a0ef435987ea814b010c37584e90a9e4e542a887eb0b5a148405284cf279a0b1a0a1c005015a00f409b86eb02861b4c4a98477051a0e2c43e854f0aa250c429084ef03160cf4917418b8e161974a894143800a16e405681370b56013c0a1818b03f61cfc0c6c3db05e6107c642418b8b721bac274854f033a4e542a8820728621fac2d6852109de136426791a52a25050e00285b9015a00f409b85ab009e0b04102887d07b60f7c14283a50f0a0b7c1c784d90b590016056803d026e16ac375804f000a010c0a186d30dfe0a341c5854f0aa21b0c28f852100ee062c0fe808700f20444229818905524aa49e6870b0e2a169c27a87cf061e56c20c5c0ad007a04dc375804f0b5600140a186d30dfe0a341c5854f0aa214849e6851f00ee1b0c363893700860d5438a85a703160f5c3c6862483171b4c38586eb10b2088432841438d4a07f40fc80d71ef2107c5c04005815a04dc2d586eb009e00f40a180050e161b4c37f828d0716153c2a882070d86147c2908077074e052433584ef2a25001609b80ad02f6051c056813702f604f42d5804f007a06249e39425000a16bc16c83df0cc2110a002c137015a) (q (ReplayFast.packedGroup 6 0x1400fc3dd0b2a007c526859f0a0229844d08a1b145228dc06284a30cee27dc993884510861f543a1926f28ba139452d846911a617ec11d8a42803f030c57b810307ba030c28485011b7e147c386850f0a1a063c0c586f3048215449f6801f004a04fc18388a10db2184c32d85df047e0a0c30b8bd2831f164c1fb8519237e0ea20c5d471298e062c20e818e83170fd48df81272056109c21889092626438a081c0c30b2a14242d6870d0a022bdc69c850f1b2236b46b48103041a0fd433b84a30d0255d418288451e8e1f543a1809928ba13945c28dd12ca207fa081cd391b5a35a45f686df09461062061c0c30e76167c28f88d3272a123c8df850f02060f6c20584228187030c062c50f0a1a20fc0c540c38e76167c2ca850101862afc5688a9f15862b6433b84a311b221143ea874328ba1394578846908d617ec57a40c38e1a0fd4065811f28e2492c06280c3081d107698987dc83171c1c34a811a8187047ca3887dd074e062c0618401191604745fd44178dc6179a081c41d0b5a040c97587070d1e1a2420b44238b261464160441d907e04fc4594103918620b408184130c1250a2120c51f0a02143437989cd0aa211ec09f82408833100c39644178b12510c1db840ba8e21f721ffd2c106160c8a1fec0cb07510fde2c983eba52a11621eec57b0e75056e0c08183155d001e003815a8273001c09c40e1800e03821dcc007094d04de0038136876f001c2a04397800e137a0abc00702ad0a8e00382a2871f001c29a4387800e252a1bfc00708590dde00388ae86eb001caf742f9800e0be21b2c00710350d8e0038e2a86b3001c7254357800e535a19fc0071bd10cf6003956e866f001ca324327800e2a3a191c00711d90c7600389ce8593001c1644313800e1062187c00709090c260038396860f001c3934305800e204217ec00719d109b6003826c85df001caa142db800e4952169c0072be10b3600385ee858f001ca8d42bf800e478215ec00729390ab6003924c8553001c4a0429d800e362214cc00725a90a2600384f484f7001c1b14279800e4efa092c007024909c60039078820b001c0824267800e47a212ac0070ca1090e00386c884830974450423b9352297a11cc40b09025492110c1810afd084e25b91c684131b844fa42078f5204c20ffcdd308d636b2039c09911b9008e095812d004601ca0b1c1630c4501ce039845e836f083458281b717b902c6a5e80b083fb1f9c47a8a2483df060498c40b186d602bc0588459003601ac0a541e5841a0ae20ecc3f511e906de0c082b883132dd429787da8207001c1ef8461036e123408181610582062440841b78c8a55dcab04103891a040c96f8160836b26047ff419da46624445584193940e0fdc4fa40cba37e04b4095944300d6006c293939f019611620c5c0070315047e08f83a8831f32ac20080c4831b1b7c520418b83b64efc06240c381863ffa0c3c18703b242440f28fb8830f0764871411f86d6047c22c417987d2263a0b8c3f507de26320b1c45d0b2503160628f7a82c31acc3e4414fac9a27f208fc14f2876054207fc007053a55ba076c17d15b500be35c802e819b03ac06640b78cc21b0204dc6b906ed01ee2db93d880c7133458140378cae00da029c02b00f501063278b6280631ac4226402f8a4e229a006c6551275002e1fe89c0800f002c28480070d5e4f9c0174007800e213400680070092011435b86c312e216c47248950800f001c005c00d01050026079849b1109001e08f80f3001216d4003850d2c1a18dc28486af0e32191c36191bf0b5a0bf45bf8593031e39c42078238800f002408f85b10b6a003412180ed02c246fc34a800d1dc600c42e1800728620bf423e8edf0082392405b8da92aa61df2004c6370d5e002438c85b5001618dc35780090e32142435b86c30d8a51c43c540098b6a32dc2da85b1023e140407f85090d36058c2d0800928a21434079828900c639240b886b7001a1b140a4838d07ae014c1bf88ab158a026c47141719136014c51541638a12191c36185ad0326164a08fc5b5001a357a017c00d1dc6170469c8dd108aa3642005c00b005d03b6144938e805f2984006c00d28d203b48c88049008a00bc724886e81db0034a349249001a1adc3578a6f0e0500360b886b70d5e370c07686fd287e05e424d800d0d5e05c414480f30f5a047c31b8719036e10ac766411f82e203b403386b70d5e058c34a87010936142408f416382e203b403386b70d5e058c6538187120a1c020c3c69502e1058e0b180ed02e215b42b78637252200bc3138ee30b82062a0b8c0ed0626243a033c56500cd058e35b86af02c6370c74d816381da16c4033849b023d03b60768b008083010404d921681db05c48df943108fa03b4a1f86b70c9218dc35786ff0d2a0b7c0b1417182e200bc51781871dc6112435b86af0dfe1a54219849882e31adc3578703005e3b8c2e0817102d61404284943101fe39245078a3d08aa28aa0b8c02f0d6e170c35786ff0bfe0a342808509114221fc8c8886f10ce2194371846b09461312076d24901da05c4b078266831721ec436845510c9058e01785c11c92277451e920d135d05860b181611cd50106020803b1bed061e77184491c8102b61f789ec805f02b4a3480ad005e06740c3819d005e02b40c5818d281606d20dbcee30892) (ReplayFast.packedGroup 6 0x279c06a84bd29e20094a07811e81ab12cc0a040bb880e460c19982630cba074c369821900ca0ddc3768f1f0176144c37f861f0bfe140c94d82db0c4203544eb89ab05ca285206ac0d52525022600f800700ee16542d28089146a145c28089f50a36289a044c6d327e648bc10c8065077e022428b897d01f225a407589d713d626ac50b8a150b7e4d1a075c96901d503e610c84770a1a1404391870881d725f407592570ff64ac407c89d3026627ca07cc3ef01f20cb428b847325a503e64ee80df13c903ae4d389af136e0fbc06fc67109f102264d689ed13b628c437085bd0d9e173c9a385ff0a3a1fac5154077800a001a039c54f2b5219f41a482010242022c0448254800f007c2d285a100e6001c03b8997140228b407c89df2c961b445258219149216fc36e86710f1220ac31085130a2a1404340933b1472143492c8e0080ef007c03980070b4a165406f8077030a03ac99b87ff24ba18ac1df922f0782279a075c185141a053c252931d0c55037e4c9899102f2495c399884711ea267c10c899c80ef27e44fe83f524ae1ccc42388f501be281a003c5a100ee04fc5538ac703162a24368832f07d22b8410c8adf0b7e1b7400387b30f3a4a5c1a78515070203ac5694007a45e2a2432e870b0f2213dc1478a790d020c7c99d8007056e576c16f418f87d20cbc1e4811d1cb5062e2d083d7245e2b8209fc0770b42066c2d2813f02fe14da09fcccd1802083408e8ceb199a3004368870b0da608640ae813f0dd61bb466c88ef2652318209fcccd19660bbc8e0919d123e339a03bc5a50b2a01dc0c5813f0306063c5418399266d063e0c195170ff21ffc399879d0ed2497442383e9078a09441cd86a10a0258bc542413f8316145c540818f0ff204fa0c7c7c515ae112432086bd1559062e5528ab3150e12941e1413fa4c6140455140778b2a01dc0c093370ffe49749b18181266e1ccc42387f707ea23d460480df8432057203bc1810b4a1684385859500ee04fc11085810d3e12842529495057a037a09fc3f50ffe1ccc92e884711ea04fc9a2815d0432335209fd36317fd01de0c08077195e2cdc8d083cb0f6e1ccc11085810d3e18a496d4077830212942c087ff0ed249749b1886b165501ce00f85a50b421654036807300ee265c07cca4b1362277c5168a11043201945248a4707ea04cc78088f480ef01b403b80f91322262c4c492570ff64ac4099899b00ca267a07cc06d00ee145c07c8a190da608644c283f50dba56d42808a0a81f3145c03692570ff61ccc958884701f2279c36889b9026604fc1fa88f514b227d452e86d7031504fe1969320823f26e40998a5881f3086403280f9023e04cc0ec8a56823f07644db40f983b2279203bc993146a283425289ad13b648bc10c83bf00ca28cc51883f50d9e08cc47a8845108621043c7879d246a529c9cd85810c42551c4f64073803e16842d2806d027e01cc03b8c13023a1b446978ab718262cec1e9865d0da6086408f8d2d1a560fd447a8233108a210c958879d0ba623541a940778b42169403680f9151229a48e58add15c201963078065103a4704383823d0dda4f1c03b40f9831e16542d085a500da067408e8b7107a60fd410693830eca1d8c3af878f0f3a20f4a91864b11ea06dc64c80f9277636ea0c7c5950b42169491783bf04321b4c036819d023a19740f291cb023e36dc1fa820d11ea0d9c9c1411f8d7a063c47391c100461bb408f41e584321b4408e8b6f07ea23d442187c50f3a192c59083770dda144c8e085e30a710676624865d0e1648bc10c83bf188e0fd410686dd161e196404c88f505f621144208b8b0faa1d8416d86812706128419e834b099101ce00f813f0b4a16842ca851700e6079454186d1157a2a0c0ff8501033907fe10c8abb0dba19743fc873326ce211c54b88f519e20ddc1f081ff14ed079628b82210e66211c0f287f71831079610c87f703c907fea6282db10a24d820f2c1d9182d01ce2d085a500da165403981e50a2e083a0f2c51714c6047492b87f90f8a2b5c3b88449073a1af45384073894a145c036818104421fec3ff87d50ed2079404c834100e607fc11d87f718a908ee32e91c90dae063c1df94851e6214bc3a741ffa45e0efcab641e583ca1fdc58b41e58a2e0884399884704321fdc0ec8b14827f007c2d085a500da07945598d13166e303c1e9813e83cb007c2d085a500da16540f28ac716aa0fd46be865d043235ec36e8659013223d417d8845178e1f5416d84a1098d079600f85a10b4a01b42ca81e5159e2a1c53383d30cb202649028a870a261a9c28e8377158a2a64473847707062b2c2ff873c83cb12940c085810ffe1da40f281ff16ba02641e9956c83ff12940c085810e66211c3ff8769245e08641df917f03b22d6a0f2c18103ca2c2a0c7c5dd293217820c5c6f10e5d01b61ea806c827f0fd410681ee80db52ac335829f270a17ac3d8806d05061fc209ecf3d245a431a081c1bd1e6903160c081831549030e1cf9150803f16541ee801f018629342cf850114c228a450d8a37018a528c4568a4313d20a4c50440c593ee0fbc0628a4311a64e5424781031412239c45d872314b61c1c4f483db069a505c4dd4103a72a04f44528799052a1eec31d86270f1903164fb84a30cee236442287d50e8651742728a5b08d211ac2fd8a5e8187))))) (q (q (q (ReplayFast.packedGroup 6 0x3340318035148a020c0dc894713c204cc4f886d326aa26cc37580670dfe17fc28b82170e6a06f40e089c905ca04de09b8a4e838303340318083006a29140dc89470da61bac03387030dfe0a341fa8217054a0702099c6d10a2e1b84196813283831c2c3b9931706d2153c22c8dd70e2a0a220deca4500c60fd4511851b269a1dcc4f88405139106de031895d14060f9c0db40cd806a020c36986eb0cba48bc9548219019a019c2ca8a510dfe1b7414681c1148a169c28b81bd039313f451141c180ce1bac28f838b0aa106f628d95b513e20fa41318a028373165471441b7a6ca27820cec3b706e9063e83b81d521b9035622c91bf01a9058e84890a9037206f47f68f35237e09e422c4143805e0dda031c06301062bac3308999112e48bc954821927e6050c1df859515ce2aa454585bf0dba00d40c7817d12ba058c0708ad482c7145414982c51582593c53d40e18da61bac06680670a3e15344168163278d018e0418aeb033a2aa4070806314f503865458999006a047410c8ae70da629ac148831b01422a6c3768fb501c204dc57282490466404209bc6ed245e197430791c10bb6499c03383890ae5018e0ce8aa9255205ac09b80630d7904de340819d15520a9401a8a8b0e1e29ac4cc8ae5239604dc55c419d95d6020c1ca84d28327028c4cc400183ce00020c5c107262906163758703230e515a091c49d050103de07b837d068e048a05dc0bb228505ae32e82da82bb196c35e86d50a124704299913b1f6a006440c401f803e05062b286eb02821fac35881470e0e05d423b8509000a2094274854d278e39fc97281f503da07cc499830d105a16d44e88f4905d1007e2b281410e0e051c0ba86eb0fd61ac48b2850d0a02143c41f87ed1266007a012c5650dd605043f586b122ca009409040af882655dc18840258aca05043f5870702ba15940a0870702ea11dc28484750a1a140428787ed015e24cc41f8025000a286a0aec1750d6203bc972882523bd053e47a8d8e8283050430c861b0aca053c274889f0241053e0a086eb0aca1c0c537814782821594090413b8b2a4aa409d41418aca02ba09ec9f7148628a41708a5e8243001c2dc40ffa0760d62063c3d5234601b2057c04522d500461e694a711e2004201ac03502422b2201aca2f185a00d46bb80af1792100c0e98217041a0f3c0f74035806a031c6c34035806a333c0a084b50cfe0ab468a8b57013202bc5e4840303a600d4667870f042e08341e8831b027a361c32e80ff04aa0e9479f41419a2a34fc25180af179202e433c8d87028221143a184e6828302bc5e4840311ea360c10c8082815f361c5178005159205041df821707ea083405781ef1aed02be04192a90da6197401a8ccf05b628bc0028141042e0f5456492c50b1212ec05783fc828328bc0028ac9185a00d4667876d1906085c1c183cf041a433c917838c806b30b41ca8d870a8e361c01a8bc9010650a424e870b057a0a6c18f86810cba4a441538e4d0b4e28bc3a882c7000a47fc184962c806b361c1f483c1065e19e473a925d1092020c517800515921dd46b6865d127a1b4c10c922f0dd603346c1806707021b7401a86ff0ef6320c30c8d3f0a0a20fa09fc6eb05f904ce239821282430014517409b9822349c04d8c6d065a1b846948d210706048465893f316720f3410c92a91a2234942d08a0f0b7e135c68f41219a5204fc68286770782086409092a8813704fc68286771a52026c6588d270da604cc1e0825f0cba2404090409b9a4e04fc6948d2127e60ddc3768b3901362ec43e6829119fe2ce469483cd027e341433b870b1a3e12a411b8d230cc6176c21f822481372ce46828677123610149b094bd141e001455a8265013600bc1fa8d251bca347c47a85bf095243fc7bd82b1108904860908d24827f140469041339a522ec4917821925520efc692867502430e5436e8d210b42283c68f800325b62ad208fc595252503f640580fd0836107c86240fd90164e9a07cc43106b503ae0e481c11e8d03567ff8f9303ae3fb205dc53f227d02262d8800680fb4d3c1b140778cc2099a039c3ef07e62e5a032c2bd252a49f2012c4610dd656a400f816b0e0e515c31c8124803f4634247944d239e56a2003c025000e007c2d285a100ee28b403980651402292c280807d144101962808263080e460c52589b11472277c5108a2d14221b4c10c86ed1f6a019452486ff233a0924523846b27821154119910080e714045108a2d00e62804525807d81f228e414989de80e727bc3708a4b145a277c368922f043203e49f98065077e292451c89b1148e16fc28a9346804b01dc003801f0b4a16843858595004a197428080890a1a01f441281470de608e4358807280fb165400f85a5000e01dc012807d146a145c2808209144e064cada408980fa28d4503818d0a2e140422b8a2680fb1404369922f043203e404485170176035437683d70dfe1c0c8e0861907120fa407e86210cf201f45058d9f142d01f603e84f91479035628b896907d256d45058a250ce24b4a05dc219245e27fc4fd815d0dbe19dcada846b06a20f841f980b303a21882044c9fd143a28cc51583e90dba1474ada402580ee001c00f85a50b4216540448407230602ec50c8263031a0aac32e85a50b4228d492b87fb0e664ac44238cf10c42036c3b682db0e26) (ReplayFast.packedGroup 6 0x5430f40f5802a03d20cfc01507b1064e00a81ea831300543134141802a0c9a094c01514e900c600a8030816f005405b4115802a15e2066c015118d02f600a88c281530054460409f802a22d2017c015005d027600a88a080d3005441b4061802a362a02fc01510e9017600a885080b7005441f4059802a20e2024c015103d011e00a8802808b005440c4043802a204a019c0150fdd009e00a802680333c940f08f04802f079c82f4015802a005c4bb4015802e005402d804900ba006410a4015802e00cc44e8501126a005c024820d00b600540218fb90a1202e4055892b11a23d1c0c98099116d00ce00b80490033003c0a08986802f012402e805b002e005400c8043008a01840198047042a065c02c805f00d21694b0780ab08be027444788f711fa06240d2409d8092016c2ca805d042a033444a88931122060c28b94d92a6e1fec3ff888b0f1e1da492e8193233e2222034c0170066005402381970391017e00b8033002a011c0cb805b00ba08540218045034e0124b0783550a12027202cc049002e00cc00a8047032e016c02e82150cba01640cf81bd2c1e14641aa40598b42020c00a805b0b46005c0198047032e017410a801900c2117c2d08043008a1af403180690fb5011e002804880670124002805d00b6017c030811500663d2c023809d1b66168c1ea82fe808f01240198f4b022a017400b812900b60854021804500c2460c04f8047017a02a2023c043008e0c3402e8017009204a444688891126222c08e831b00b100ce08a805d002e0124094805b042a005429291d5013e00ca08ac05d00b6085432e870b0086011408a922f074e0e940e8957704aa069c9548015003214242d087ae83a34aa400b801906ee072400f85a10a51072602d805d042a010c02281a788b2018a08ac05d002e04a432e80470086011402f8393034e0454199837b0d5607241d387188393016c024805d042a017c0e48571270a356a0e4c05d00b6017c0308db30b7607061ea83ba834f017c02e8393002e0124094805b042a19743858043008a55dc0e0845901ae15c40d3836f013a13541b241c18cba1c2c024805b002a3d2c1d883a7057e09540558589049d06f62d0809083732cbc2c541b7a0fe07847e8419f80b601841b095410a21064e14d831f0d0248820a1c2f90825027e02d805f1a66027c194412f908a55d2050c845052204ba04fc04700861a0418b4049910e017402d8049043a027c10a81f1136a21cc050861510f60064030886d08c6050c4bf88648287012402d805d0a120872050c04900b601742da821c80930124441922f110d01260c98049110e005c00a8043008a220c9548877040216840cf4049813e221c02e805b0092017c0308409080e0f549f8885f10a6215c18d82910142050c4414193813e005c00a91d7109e0336021804508b1027e443805d00b6064c10e8017013e005410a9407033e16840dc409f819a24bc04f82da819b016c443805f27e20fcc8c18853065203320c9c1932996213a0c9c887008601140e98193082a06dc0dcd2a9110506de0e98f4b110e016c03080bd8b1216842d180bd0a21064e02d87b88287094c43f410d821a37e40cb413fa1aa41cc0ea90a2826f0e0c0064133ac920304504411f8cb614ca006c11f1522279c61981331892145c2cc800d0f6e1ccc110400d826631249368c5b001a1c741df811f152219bc3158c088267047c0068c5b0cde4bb461989e702663154ad182351831003662d855d0cde302408f8a9113ce05fc0998c5518b6312404185a51866306489c800d25e904ce62d86d70266306497b8082826719bc604811f1522279c0bf8c5b23920efc0998c4918664bd489c413398b618542d08c50823f00144f340cd86364482036d1bf066e154201bc0871211004606681931476004450183e713c200dc4f886e702621e9c6e28034806f004450189e1065e5664066819307ce028c51d803707ae19ac041825f0b2a01b401a811f065e1e4473a828f13920b1c1498a22823f278406680111476280c1978083006a1b4428a87b32a1a047a036ca03148a257449340378106472452780111406278419780cd03260f9c36986ed1bde00dc4d9401193c203340c98a3b00da020c00882a5026627c41f681310f52210c32e8219058e07f2008c9c901064fcc4d9831b052204cc4f889e1065a0e0c050801114a2293c37486070cc64822099c06d019a028c04186d3258a284c9f989b310ee050c4e489e105220c6c01a83cd057604da08fc21914a101b60668a3b148a14740c986df07ea01b45098035010606e4ada81c880db033451d8193148a028c10b83f50ee61b7c28e84bf094a01b44d98133080a27844e483cd0cf20a4418d9373046e21045279235023e1852099c08313e227840668a3b0a3a064c09887a7246a047c95440cd81061b4c09980cd0b2a004c38d413381061b4c099813f06564b1450986eb006a0b4c9aa89f11366572c4f083830cba14cc4bc8a4e819b033404186d302664b1401a922f140604fc1958a130dd6018c1fa83bf00ce1bfc2ff89e107ae1b440db87911cea18c44e491c104c2293a0dbc7b5256245ec8e08a4e826703340418035148a06e4099895d2b2606da099c0cd00c6020c37586d3128e019c37f85ff006a29140dc93551366278409989f1037a20342e98136837b)) (q (ReplayFast.packedGroup 6 0x24c23c841103fa045ca5a8073005602ec83740978c2a008c3359291012a025c0028355097e447423382170e3a0f5407c8099016a3d0204cc615004619ac948871d07aa02540028355042e447404b80f9013202d62cd92cb00b9026630a80230cd64a4438e83d5012a00141aa8217223a53fc260809701f2090404c813502ca121c0068eab19aa0e143f9817f016a3cca07cc4bf08ce16747a98f41013204d42978feb02fe33e204cc5b706a9025e0028355097e44742338aef1ea62b3a04ac0230cd64a44a229389009b16e4041401b897e082c0268ea1288604b4095806b003602ac07c404d804619ac38b871d07aa001402688211caa024c105841108423de2049d4292762036a026c0230cd61c74168820b097e1c7c2199082804712fc011804d086659d2026c0230416024c25f804d000a1854218835f27ee025404b959101320e742488a628133001404c84dd1efa11545464097800a299c5438edb15950256002859d037606fc5338a87159608cc7854093a886008c1058ea101f1013610680228073082c17581a9007100ae0028ccb1a7630a44c18ac48047008c25f802b01320134a428f46809b02642cd859d00ba4b2caf5814907ae0eac25f937d255200142ce94ff27ce03c4355817906f2045c7b6402b804616749548b5c804709440498099004600ac002911d0c2a0e7425f92a9288a119c7a98b5c8057008c128802b013257ac1d683ab074e12fc30a8005223a119c8fd8249042e0e7438592a927ce03c4a7f86ab02f20de428089bf22ce43bc2ff81250d2a128493d804d00e500ae01180050336055410b402384a202640158023012a024ca2183f5049902560028a6314ce0474a218ffc8047094404984bf06aa008c00282510132024c0ad8355237e0bac30a8259073900ae128809901260014015815b06aa060c8df82eb14c900ae30a825101320e7425f80052a0e395412390bf08ca4394167845108aa112c34a90cb04e6026404a809700562474a2188a9045e3ff4089872a830718541288099073a12fc002908f02fe060c976846504b3575c5334251897e52147a2800523f6185495480f1288a3c6c00282491eaa08540ba8f6b068e0032067c0cf0cfe09c20acc6b3167903de0ac80f6849b093416c424f8fae0dd2120c15b1c09014e079805280d300cc034423f83a624b2086c64d021907e60fc82f681ff16c407f423b85920e1a11cc783001a08de1a18898809f013c18c415b846e08e4002827909561c3c3868dfd02b508e611b8e51000a09e211bc00512b63b1c4ad91bf2712375c2dc8062840f13cc191810d0539060e49c818302fe29a20adc15b15c50766002821680a71a3418284d1071d00fe01f82b300a507366de85971b1d065624d85b71389062e0f6818a831b41147f681e31fb506068df93890aa100460088a5482f305a45bb413793fe290c09b8501147504de1ca8a1f13ba04dc9f8868114824aa4917859507ae0adc153933b147a026c25086cf04c228aa09bc3fb0cf6197414b83c109ee1e243da86dd031a1e5c3c98a3e81ff16d400340db863e0a6caf140c984b208aa050c13713e9000e0508003000a28d2001c0a10106028406385090016000c5ae80c901b6083456740db8572060456740c9814228d2056c5091f761c7c4b740a1a552165491783bf27e6086436980030e1600d4284801f001602b40bc80a1032a1ffc3998769108e073447a83e100e65314376833301fe0322050c9ad1466036c9f88659014105e61df817903b2276c06f8a2b01b627b4103884283b3002c0ec8195832a4a4c28e8ac483b31ffc3998769108e073447a83ef03b105e6376817883b30fd42108a671532551c8c041cd96b62b3404c820d0302073206dca3303b2037a056c0350a12002c00f92a90b2a4fcc10c8003000a26b45198a2b0cb216fc338851d25261fec3999571108e0a4447a8621015a05ac06d844506ed08d6a7d94ce844b17448ab421da712511400341958302157a012c65d004901a60ca806884270fd41f48aac841f06b486e4209838e24220fec6ab283101d69d99397050e01d4aa741f384b658b2012c0e7067d002e68e8d1b03fa2ebc0f98d190cea303c00580250135002e1f98a0d000a2acc0058775195e21149f98797166e4d346818501006907f60f98d1903fa344468e820900ba19c4506800515660fd40c0836d11c2346a104cd1d181e07f468881f31a3219c450680051566002c1fa8caf11ea05ac421826f0f5204c463541ff8eda55ec1ef41fd9a360096012803483e7346c10c8d1c80bb35fc001c05d199a35f401a8219003e35ec5168d6b000619c4563800b185501760f98a2d1afa01745e38d7f07aa08645aa8d7b0dba00d428482fb1a250176516805d000a2b1a02ec1d303fa32049b094991afe05ac02e83771af907f620086e1185635fc6be80350432007c6bd8d6b0ce2430409841f39afe48bc6be41eb8aca28d2086c6450c7a039c13840df9342018c4cf810d0b42265c4c985a513221b4c10c80df245e007c4ce89950ce213e40b883f30dda4fc40bcc07d26c10436954899e81bf05e44cf8219003e267406f8994820b041496f4015802a0432070c01501c1048600a812083cb00541204007802a001a044c0150111002600a800883a3005453741c9802a235a0dec0150c21069e00a8730834b) (ReplayFast.packedGroup 6 0x2ae95680ab0ed501c60e9817500e23db47828f7b01721dac05a40b99bd602ac05ac42f1ec502ae180866104d902960f08f2481332fb405c8d68812b2db421780be8123089481c81c51ee901f6002920680cf019c37d807c80eb168412f406f9f1e3bfc0e28fc880d30dcc4de4043a8d201a414f83bb0d664d2414f806f008607d41da8069000a0eec35d86b30bda03a403a8211034a298203ac29f00d20eec19986bb1b9652b408f807480df01a48fd848300de0914a56406f853e01a41dd85ed0e1e0ccc021866705ba55dc11d40698bda57d402181f10a12085a021c5ed01d20a7c3879411270e4c44a4f818b010257d470d833b00860504013850906fe19f436386bb277a01bc901811108fe111c9d940539c7e03ac4844047859a20540ce403f83a637fc0b180d50346083a00ed2a91831003e65c87ff24ba18ac55e40018a0204842da850f255204840ba84610a12007c10a800f00020c1405586810cfa00749f894d30a120dac005846122223f4c02982ed22550006000812102ea0854954801f001e0334750800b0a1a027402387ed050a414c8b9912b22ea3e148599111220e057c245803e800304840ba8215003e3a8400581f11cca26fc28680470fda414c84091731fa6459c895911102be0002005c00b012201a4052805d0b2a4aa412984690c1202549d791991a8a19dc04c4095801624cc048827f008902462ca92a900d2002c052805d003e35d436f8933049619f430487070ade15b404a8091033e2d7c4178bcc814b165495485090af63d22005c0a50b2a4aa400f80691aea363c3718509001614046a284a308d619cc20b84e50bfe1f643a1870702b249bc90c88450ab219940a7854304960f841ae9399191502962ca92a900d2007c6ba8d8f0a023514338846b01331424034800b09461654954801f1aea143c28684e500b61d0c645884511b1024e2868695033e15bc38340698132024c03480990ada15bc2ca92a90a120294b1484750a1e01147a480950152162c3f682852c4102962ca8069013216dc280856d0ade4aa42308509003e064c0cf850f00121a4c346827d02b22cbc15480a50dda0e842c68f48814b16541f1840d1e920f7c0d34095ac5206e2034c09900d202542b6856f0326533c2848595255202d40528461003e002406286f90dea186c14583590532092406140c58a12165495480b50ade533c004856d033e3d2400f8b2f233242f402282830b1a377c8ed80c3acb6109421c40698186165495485091e9202d404c83f5023615b42b786fd2c5211d428780450b16163c02d87ed050a52bc3b986c7045601a420740c38b6e026604c86ed014a16549548509003e16e4280850f0a1a564402d80310e0e058438186090c364f04066889f02de3d24b2c965b03fa0dec814858d1d8647fc0614099814a16549548509003e026434085b90a02143c2869591006204eca57858b0b1a11e43278e65137e152c12980c50e0e40a430d869525c60c44b2c8ec30f8e596c061c345018503662179124818b14342dc8129008e58a205ac68701bd02662ca85b9014a1424ac8850d0a1e165495480990e0e186c34a80cd039205bc20983f101690266287850d006214042ca92a90a12007c09481750fda011c49996290b16026205dc6010a56410205ac595205210bc7c540998132026c6878c75176e0b8469b40a58a121af42ca92a9012e52bc7a440998b2e07346cd8bdf1ab20b8464d4097892a117a04ac5b10ada15bc287809d012e02542b780cd2c5216c495485090b1e162c9d68b2f050a03741ef4097a5520622049c56f0125025604a85b125520f7a04ac5090b624aa47a4856d0ade007c0c9912b032a10cc87340938a1e0332048c1932c2102160c3820501bd017e20f827680af017c4ea83e900ae27a202fc00d00be27a4a2d801080bf003402f89dd00e7007c008405f805a277c28e853d0076017c9f889d913d205ac954929b0b2a146c1bb89d280bf27a41f980578076276433b802d13be0044006945b003e275c4ed84f913b900ee2808010805b27a400692a90b420042015d2a90019008e00d800b193e1424041401b800a185438584bf004619ac38e929107aa0254015827905a20b5c016801b2bea03a488e94ff23a60854055846702d20214048805d0b3603147d5909b212642b47f590a1215e417406c848701ed006e01680230cd61c7401582cb00360f5425f80050e161c7c1dc8643012201742cd80c5211d00b6011866b0e3a00ac16b82d10e16001413c809500360abc25f86150b3a017c7fe8fb7219600b485f8119023a00ec06c827300ae5644872405788aa113c02b405f8b3a008c335871d00560b4404a9291097e001430a911d29fe474c2339029085e448a015c095004619ac38b871d07aa4a4425f80050c2a025c0cd95071caa1194041802b0b3a017c8fd911d29fe1f0c03994cf009205a418f9029082207f406b823f0f2901ce33587852c29017e011866b25221c5c002871d07aa025c0418e55012a017a015c005004619ac38e83d5012e395404a87170056017e02f8b810126029202fc0230cd61c5c38e83d5000a025c72a809501e60b0c049868d0a1a10441278f790b72041c198805f03f900ae011866b0e2e1ac4002871d07aa025c0cd92c32a0e39541df9291000a53fc88e91fb0d621aac03d889f0aa2))) (q (q (ReplayFast.packedGroup 6 0x1b403a915d0a5a40f203ac52f0a56410a036c95722c500de01b819680bf000c2d6405d8006002c6c8405180062bda020cfb705d63eac8df81ca805f3e940d98efc804b00940dd869c805b000c04c40259f1206a47c340238006364200dd4af03c9004e0018d68801f42c482881ab1f01000e0098003000a018c0098003001e0f4404183f5002600140168003042e006c01192a9245e07bc62187730292004c002802d0006085c011870b0b4e017427e811d1ffe0354046830b0049003e00d80230006003c5b58013000a000c031922f077e004c002802d0006085c01183f503dd009e10383fe8037009c007801b0046000c9f980a3033500a602f8772804f006c00180270146085a013c0030022003c011800327e6001401680508037000c00e801300361acc011802726aa066a013c01b0d664d2400d86b30d761b1c01480270006085c1d440298e1601b2013c3d50006085c36386b30e160b44013811b04f6103a00dc01b0a46003c38580408037006c014802f005a000c10b802300a3257484840278006085c02f802680831b4c3758242805f0a7c0e040298cd6008c0cd9499275606641ea808105420b8c14187b0804f000c10b808f21c5008e00d8003011e085c014870b01064aa491780270b12438c0a483a70045009e0018083006a4aa42d18219245e1974008808f042e009c07080cb07523ffc84880b1023a05fc1ea8c02805b000c047402b87ea2a52014c3f5004f000c0314023857a104200ec0050021006e002801380060042007c0830007006c009857b001e000c09480ed0056296200dc0130af6003c001812900361fdc061401b82520032007c0cd01fe04a4009801d0cd61c741df802700a20014011801b0b32145c01482210a12003a014c1290185009e09480ff00ea03b4009812901fe033400e866b0e3a0efc0138029005714242618a188053145c2cc80fd0185009e014802700a230143fb80b88053008c518402794b2145c2cc80fd0171007607f83d72bd5004e07f80ed00260074284805d2b224aa4af580270b6e03e49f386b30d56143c286865d0e1647eca7f889f205203ec1bc837b23fe00a4063923901b100a61eb841101b61a041ab4027a7ce1ac43558509003a00a40158181290a3eec013402b8b7200a42b3809d0a1a1404284865d003a004c38580c7032600ac0328681081e0ffc0f9402b833610449608187010a006c55b40298b724aa400e962502e602b45254027a552292a00ec013136a19742d0961501da007432180f52bd6510cad194af27ce33fc015802d0b72009cb15814900523eba013c4bb0c9e1acc0048567013a097431c8757028a0324013402d936a14042d094c70a1e1434a57809727ce1ac4af58cff0b6e477c016802f03ca0022017d5eb012e4f9c35986ab1cca11e4a2183d7029201fc1bc80410036008c08e809b169602ec821402da3be510c0be94af046a0c841eb814902f200bc08f802d008305c40509136805b082c00d8023013640a405380d718e619dc0f4402b8b4200aa00ed5a30b4200b402b801b003900b607685a12b46039c2d0866b0e2e1ac48cc871d07aa0efc9488213008228640288a59144e16f432a82930eaa04dc01680088083168433587170e3a0f543589199077e4a4400d8cb91a1a2af40bf832f05ea0a4c10687b301360fe43ce91852a4e2ed474380ad09760c7c116804081cf19ac9488075804628d2016c65d0e160a3c14b93f100ca0c7ca148681004a14341dc95e323ea47b2009c0ed0026089c00289df148e00b44f7832d070601d44d893f3149501d602e83cd0e5211542848a10805b089c00280e71495004e01686790cee001409185a100ea20c49f8801301521c440ab8a26824700b4338800514920864525402d800a048c1f480ed005a292c094c6d3019900b632e80050e16568c2d08cff106200b450c83d7146a29641df89b52c2a0cbc32a85bd02fa128432193650462143c3da829706ae4ac49f88cdf01b5048e0028a01000a16844188051002503f697a822081db03fc30a402f805e09bc2c5408f81d60042004c00901fe461432180a92baa47dca4d801f011e07b40fc81fb1176048412b849728160cc4002838d01da07ac81391330a6244d2047c50d0a1e4614321864f0c7652bc8cd851f022e159c04e812302521aec2a990f2801303fca4d91f702261c7c9ca811700f6502c00483e1081e4c4c126883114c100268fb8113022e502c03d85670ac64e54a579185011e00548cd851f0a1e0274091803301fa00240c9819f29120f5c11c40fd8c7658a42a981bd1c1603f2091c6430c9e04a4b1481231c4504a634a827d0506087c35d822a823f01242be411981c626fc6514117a95e466c28f961f289a153a089c18b19a20482076c0050141005e0768aab002e3eb2088cfc503c241ca07cd389043a51142dc40f7849e0ec4166881504a903d69f292770d2d03cea2280ca81d7083403140e7a5521b4c37685b100021c0a06ec5b901e9033e387929501ce0b6c06740cd81fe4f9a062c3f327e1030e0028af7018603fc062850901850316002801b1579030e00280628173001457740b582ea01f2052c0010e0d01c603885b5014a3d8c0ba81770d2a1c1c04140a5885e05d47b6407180e20844008800500e301c40be816f12b6037a038c169014a05a479281e300e1) (ReplayFast.packedGroup 6 0x85c01484590e1a026403a80068097085c02583eb0051012e02580370976015425a936101a2013202ac11f02a1013625780290baa086c22c811f0296012e085804a808302f4386929502ea01fc2c7403d854a043201cc0c103b500be04584ed28cd003602080f5000a00a4006870f028a0e34017807d02de05a48179073007a3f140f38039226e44c40e381c3228a3db418982d5028500f68fd8279015600f405f404181ea0014014800d0e1e05141c6802f00fa05bc0b4804320e600e47e28279017e04a401ec0650eb500e60f081e7214604a489b402f801a0e340a280f5000a00a438790d5005e077c0ee8fc520e609e48df8228805f03d40068145071a00bc86a8039000a00a489b80a102265242017d0d5000a00bc0144039871a0514002808f21a900be09f90a3237e068c817400d801a03d2012c3e1049a46fc0b54013841238fa006cf83002610140588029005a00940fb807d02de008c006811d1f25009604180ff010614240268013080a3e0c0588029005a020c1f0802528161c7c1264025805200bc02a8041004a05cc01e809c805f00a4126815b237e023401c802e81430e9c38782790141004e07e82e7066602c40148f830026058c3a640fd81621c3c0328140819f198406740c18bd21222048c76d01f901e61b88203005100fe83a8dd5020100de04d8037042e00fc01b80ff0132152c04d819b00ea030404895f500f22392096d1671fa6079c840412b818e452a080d21320c100de03a809b007e1f5c04c8029018200dc0bd8279121100de03a8099006e1f72027c0a705b100de04c80c100ea026c01f8029237e040401b403f825a013c01f8075019204aa096c07501fe04ae02781330132026c014849f1952054c8df8279026d04160b4807c809f013c04d80ff042d013e04d8217020a04ac27d836b0266026404d804e8257026c0998099274a013e03a8315009d041604d8217013604ac082810e825700a44b081a0821f142408d410581321c342c794450c76193c32183b912b5040e00581a081e701ec3478706807f1c3404c809b005203cc03a82c104f200fa07ec00527e103ee199961281f341b484e81e11f85018e2db815e805300a40314003826a000a079c1d301e5037e11b8056818f031c06f83f500c5037e06383f50051037605c876c818f031c1f783f3000a02649f8936101c1031e051817d000a02c404d80110a12002c00f83ef07e603b406c80cb01c24fc43a484a5100e0a9434087fb01aa0bc405dc501019902c600280f48147064404d400784f2055c00382c080ff136401340079d8e0efc13c8007093e021c0808199252a46149c480dc800f3b1c03f80870e421624a0580070202065c70182a5024a020c3ac91da80ff3b1c8df82790112028c0d8807f00c5028e76383bf04f2040c5ac40a19bc617b204dc005013101e6087928e80b705dc03e40518b6e01e2022c4ff185100ae3b3802280530144014802b008a016c052856f299d016e34a802a808b00ac0228695014901160158045001615bc2d8856d0326067c09590db084210448a4402b808a002c04d8429000216c42b6850f00b604b4015840f2291026e04d85b70149026e022800b02fe04b42da80ba808b011434a804502fe00a42148043008a05fc014842901be183c284937d27ca028c05080b108de026a05dd11b085e44ba022c0290a12118405285b10176011403d812f08521bdc37d810501be521416c40bb8ada16c42b78029032602ec2b7856d033e142400f813b014603f407c80c70dbe088a05dd4e101be533c49240298a12007c01480a301fa1b7c0ae80a50ade15b40c9819f014203e432c83f30522140407d84a32aea20bc422824b2a6624cc05d402980520576304860f0bfe142400f813b0136028c07e80bb22f620143e588330a0203ea014c00b08c20294b1485b10ada16dc287815d00b600a420982bd017105fe37e800082bb330c8698433222d04f6321864f0de6155c2a8856324b217d419a401b800e006a09bc9a5138e3612097c325282e10a206bc5d721cd026607a80110a12032c06b801f026e140406680990dda1ba409e80d527e216fc0bf40998a021424065815d003e04dc06b80cd094602642de8655025e4fc40bfc4a30cee0fa4aba884529ee039ca1485ff0c12105c06a412f852e19ec1f287e3025d05e600080f482eb029c2c74171a1ae074c7e3907503ae46c4852416b88b20e9c029416582d6143423f416382ca4b5c1de40db8d02198414d83b901b5056e0ad816306a905ae840917122e50596152930c82c746fc175415f8e06074437f4159881e0c3c2094157831e42a2001c00319ed05560018d38829f000c3654149800607fa099c003026504f6001813c828b000ca72414180062fb209dc00315a104d60018b188183000c060404b8006012a096c0030c7d04ae00195048253000c761412380064e7208fc0032c01046e0018f4881fb000c56c40fb80062b0a07cc00314fd03d60018a6081db000c52640e7800626ea070c00313ed03660018a4281af000c50440d58006297a066c0031451032e0018a1a8193000c2d440c780062b8a061c00318a502ee0018af48173000c1ef40b180062a4a053c0030b5d028e0018abe8143000c539409b80062bc204cc00314b5021600186d880ff3d1c79281d51e6901d600183da80db)) (q (ReplayFast.packedGroup 6 0xa40038003018e0bcc040827923aa01ac0b84017802600a404180270fae005c01c827928863eea00bc027000e059c66892eb2496061400e80348027022401380ad28160482006c00f0825001e0138017002600340028007042e53443ee4017801a02e2009d443004d001e004800d0172009c0029499002647ec00386ed002e0ccc3b6805b016a04141bd826904a61bb41bd85f10149004e0448027000a007c009850125ad004e0028027002e0034014801b0026008c75893ca8027001401380170012004a00dd1bf004e0034a688fba800f001400d8006804705ac01c4013800a00a40118fbb1c6200e40da83a70025008e0068ddb1f75006e07f8023005e101400680050052006ca688e030049006e011802f080a1d6c00693ff074e001401483150a0200b400d402f800a00a407f802f020a140428489bf003100be002800d00521404a6894c71f7646fc01c401f801a0374011401b800601ba006c005003e00bc00f800d000a005ca4f803123f6447400480432956422c0248105003500c60028027003e005c14f800d293e00240508d17011200a40128e31002606d200fc037053e003468b814f018600d408e9038801b007c0068036805f003400b4027800a001a00fc005003e00dc00383a7042e031c3b9401f804e007c0028007002e0e9c73280b516f9009e00f86ed000a008c0038009074e04846ef806716f9008e0028016803f00dc002801f042e001c2d583a7018e00d4061811d01d63fda00ec0c700d9005e01180068023009c01483f501ea00ec03980d9002202640138029003a039c0669575108a210c3cb87a9269a005c9f8401181da03d4008801f0016036436f851d005e56d405d402f804e0fd401440278132007405c8011001203b401380d9005e0384048857502fa03d40058704805f147407a800b0a02146c06640278022007c07a401d8132004400480ed001a00740058010803b0034008801f0a12036406586df0a3a4a4c3fd8733246e211c67893f1285214042ff8609019a20cc06a4015802a1c3c01080271bc60074014957708260c7ca3d80111212009401581070cbe03da015c029014e0092013c02128224b74988948929f6476c015802928f246c401f40158e1e00841d783b3005e00a4041802719a200fc04380e528f24b3400a84b302720c84809402f83220324091915680430084095402b800a031406f402782c2020a011c0090335008601b81f101de42648988021001a05143b68234804307c410b80ef213200840498234804307c410b80092932533c0bb80ef2892426400dc31f014a29b413a8412802f015c0a4813101c1002607f8009002e0014051858d0d621ae403180f4802f52bc00485010052001c8fd911d137e152c07885b70a121c7c44f91df012e045c23c80170d7a002c05282530062059409686950b16193c09495e10492000c3b38044802f00dc0068016803304b407a81550b3a008a00bc0b9000600aa004c017028e005c28f800901fe162a004c017006e002416980850036159c0e78007001a147c280864f006604f400c8339047a045200cc037017201a200bc017003200140518099078e03fc017858e8033005c28094c7000d005e00b80210052006401c4021802e028c1004019802e03fc71f84590a121c7c00c805300b100660948458802f005c07f80a90b7200840b6814d039e026a00bc0071bbe0482007c6610536036c18f8065004e58dc20785910019001e003803d001e05a42878214801f0064014800f000e005c02c8aa0802f006400780290096005a00cc02900aa003c020801704f2006401e81ab1d8e063200ccf2503c63dea007c055008200f400391fb009a0efc007827901c602ac10a80710362006415a80e70bda00da00cc0ff00b244aa007c04d00aa00f4014800f035a06c400c400f809a003c2ac8055000e00a40bc842702210136003804d00ba03fc00380290342016600580f4803300648f1805880bb013401e91fb223a0154020802900ba006407491e300c2477c02c8111035e0684189807520ee0e5c02f842f01f101d618980e903c23f2c1cb842f1f86017e18182d129f50176026803d00aa00a40d5805902de01f202ccf9303c23f6a026c03d23f6010413c8ec7212a02ac04a803d0082425401380f301e9012e0078559000e00f484a80f528b2012c026400f801e00f48fd8041000e00a402e85b300a201642b280e328fe1bd437c831d02050176007800701fe002c8b9400f80aa010401e805f00ba0c5400780f480bf01ec01e405da3f64474014806104f205a40db4055807a001c07f85b7062a42cc8588fed0a5a0172026c50900bd012e9cf811880831c3c01b403d800e00f4284870d0236017c77a403d800e04840038029007a010406b804b23ee043a025c029007a1164003804101ae05b40058576808303fc003403d807a4e240908006807b001c01e80ff04f20d542dc856501e900f601b8279252a00f402080270c6a012c1dd80770171012e01b803d008200a419981090746055c20983010bda000a020c07901f60ef2003c041009646fc02680b3000e048c13c80c904820042026c0070192085c01480070246035a025c217011e39ca020c0070052085c06481231bad001e02585930a4e147c003814b006e164c35c86b1013e02e481d800c800f085c01484590082) (q (ReplayFast.packedGroup 3 0x1c013818b03b203fc2848501137e002c00280190051002e002800b025a00a2000c051000e085c8fd80010721003601b80270fae001c00b800d0026020c0138017074e000c003841300360ec40148013003a0054057890919a246c4383806b0c123a8c9e59499054600aa00ec027002e0e9c001801b0052001c97589088037004c0138017074e4a5400381590fae09e402780271bc60e9c0938428802f009ca218017002600a404180270fae001c00d83ad0172034c067803919a2041c97580470e0e190c092401b802600a404180270fae001c00d800f262202dc96b80390d761acc0138007207646c200dc0270fae) (ReplayFast.packedGroup 2 0x88001000a0032000c001006e009c00581f1000e104c387800e8003000c004801500010026013800b03e2002410b4001804e002c0f88037042e004c1d88007015e00048fd83a7295609ac89881450c1251fa00ac027001607c410b8501137d004e01b8027001607c40038413074e008418f80028017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31875 : (runProg 6 (evenMask 217) (s31875,get4 s31875 0) p31875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h47 h63 h64 h78 h90 h96 h104 h106 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s31875 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7080,(R u1 Z12 1)⟩,⟨(R Z753 u111 111),(R Z4818 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u63 Z1572 63),(R Z5332 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2669,Z6094,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4038 u60 60) u78 78),(R (R Z7287 u47 47) u111 111),(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),(R Z4938 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,(R Z5465 u106 106),Z1817,Z1817⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6374,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4390,Z7539,(R u65 Z418 65)⟩,⟨Z1163,(R Z5066 u48 48),Z1163,Z1163⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5584 u60 60) u62 62),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R Z3100 u128 128),Z6723,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z603,(R Z4702 u62 62),Z603,Z603⟩,⟨Z1394,(R Z5181 u62 62),Z1394,Z1394⟩,⟨(R (R Z2319 u47 47) u61 61),(R (R Z5768 u48 48) u106 106),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3500,(R (R Z6875 u47 47) u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,Z7114,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4851 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5366 u48 48) u90 90),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u53 Z2722 53),Z6162,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z253,(R Z4126 u90 90),Z7349,Z253⟩,⟨(R u117 Z1059 117),Z4967,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R (R Z5492 u48 48) u62 62),Z1871,Z1871⟩,⟨(R u57 Z2922 57),Z6458,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z462,(R Z4488 u48 48),(R (R Z7657 u47 47) u111 111),Z462⟩,⟨(R u120 Z1215 120),Z5094,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2123 121),(R Z5673 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z6748,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨Z651,(R (R Z4749 u62 62) u78 78),Z651,Z651⟩,⟨(R Z1473 u61 61),(R Z5225 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2377,(R (R Z5800 u48 48) u62 62),Z2377,Z2377⟩,⟨Z3569,Z6913,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,Z7140,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z911 u90 90),(R (R Z4873 u60 60) u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5388 u62 62) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),Z6246,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z315,Z4222,(R (R Z7408 u47 47) u111 111),Z315⟩,⟨Z1102,(R Z5005 u48 48),Z1102,Z1102⟩,⟨Z1942,Z5534,Z1942,Z1942⟩,⟨(R u121 Z2941 121),Z6534,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z531,(R Z4571 u106 106),Z7723,Z531⟩,⟨Z1296,(R Z5136 u62 62),Z1296,Z1296⟩,⟨(R Z2210 u47 47),(R Z5711 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3357,Z6785,Z3357,Z3357⟩⟩,⟨⟨Z668,(R Z4770 u78 78),Z668,Z668⟩,⟨(R u32 Z1501 32),(R Z5265 u60 60),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5838 u48 48),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,Z6978,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3994 u78 78),Z7192,(R u68 Z163 68)⟩,⟨Z956,(R (R (R Z4901 u60 60) u62 62) u78 78),Z956,Z956⟩,⟨Z1761,Z5423,Z1761,Z1761⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6310,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4290 u90 90),Z7457,(R u68 Z361 68)⟩,⟨Z1126,(R Z5033 u60 60),Z1126,Z1126⟩,⟨Z1975,(R Z5556 u60 60),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6610,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4642 u62 62),(R (R Z7779 u47 47) u111 111),(R u4 Z563 4)⟩,⟨Z1364,Z5157,Z1364,Z1364⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z5736 u48 48) u62 62),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3452,Z6825,Z3452,Z3452⟩⟩,⟨⟨Z716,(R (R (R Z4792 u48 48) u78 78) u90 90),Z716,Z716⟩,⟨Z1553,(R Z5292 u48 48),Z1553,Z1553⟩,⟨Z2610,Z5994,Z2610,Z2610⟩,⟨Z3708,Z7057,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7086,(R u1 Z16 1)⟩,⟨(R Z757 u111 111),(R (R Z4824 u62 62) u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1593,(R (R Z5337 u60 60) u90 90),Z1593,Z1593⟩,⟨(R u120 Z2697 120),Z6114,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4052,Z7298,(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),(R Z4944 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R (R Z5470 u60 60) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6406,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,Z7574,(R u65 Z427 65)⟩,⟨Z1172,(R Z5077 u90 90),Z1172,Z1172⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5657,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R Z3104 u128 128),Z6733,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z637,(R Z4733 u78 78),Z637,Z637⟩,⟨Z1430,(R Z5199 u90 90),Z1430,Z1430⟩,⟨Z2330,(R Z5774 u106 106),Z2330,Z2330⟩,⟨Z3527,Z6886,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z7120,Z35⟩,⟨(R u65 Z854 65),(R (R Z4857 u62 62) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5373 u90 90) u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u53 Z2728 53),Z6182,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4151 u106 106),(R (R Z7359 u47 47) u111 111),(R Z275 u78 78)⟩,⟨(R u117 Z1067 117),(R Z4972 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R Z5501 u62 62),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6482 u47 47) u111 111),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4506 u62 62),(R (R Z7679 u47 47) u111 111),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1229 u96 96),(R Z5100 u62 62),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2131 u106 106),(R Z5678 u62 62),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3321,Z6767,Z3321,Z3321⟩⟩,⟨⟨Z656,(R Z4754 u78 78),Z656,Z656⟩,⟨Z1478,(R Z5232 u60 60),Z1478,Z1478⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5808 u60 60),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3575,Z6924,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,Z7148,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z916 u90 90),(R Z4878 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1712,(R (R Z5394 u60 60) u90 90),Z1712,Z1712⟩,⟨(R u117 Z2748 117),Z6258,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z328,(R Z4242 u60 60),Z7425,Z328⟩,⟨Z1108,(R (R Z5014 u48 48) u106 106),Z1108,Z1108⟩,⟨Z1949,(R Z5540 u62 62),Z1949,Z1949⟩,⟨(R u121 Z2945 121),Z6554,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z540,Z4590,Z7737,Z540⟩,⟨Z1305,(R Z5141 u48 48),Z1305,Z1305⟩,⟨Z2230,(R Z5718 u48 48),Z2230,Z2230⟩,⟨Z3382,Z6791,Z3382,Z3382⟩⟩,⟨⟨Z672,(R (R Z4777 u48 48) u78 78),Z672,Z672⟩,⟨Z1506,(R (R Z5270 u48 48) u106 106),Z1506,Z1506⟩,⟨Z2560,(R (R Z5845 u48 48) u62 62),Z2560,Z2560⟩,⟨Z3644,Z6997,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4010 u78 78) u106 106),(R (R Z7199 u47 47) u111 111),(R u68 Z167 68)⟩,⟨Z966,Z4913,Z966,Z966⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨(R u117 Z2787 117),Z6322,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4322,Z7484,(R u68 Z371 68)⟩,⟨Z1130,(R (R Z5039 u48 48) u60 60),Z1130,Z1130⟩,⟨(R Z2003 u47 47),Z5561,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z3027 121),Z6638,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4654 u48 48),(R (R Z7794 u47 47) u111 111),(R u68 Z577 68)⟩,⟨Z1373,(R Z5163 u62 62),Z1373,Z1373⟩,⟨Z2276,(R (R Z5750 u60 60) u62 62),Z2276,Z2276⟩,⟨Z3458,Z6830,Z3458,Z3458⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4797 u62 62) u78 78) u90 90),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5300 u60 60),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2634,(R (R Z6018 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3715,Z7063,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R (R Z7092 u47 47) u111 111),(R u65 Z22 65)⟩,⟨Z791,(R Z4841 u78 78),Z791,Z791⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5354 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u120 Z2704 120),Z6129,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z225,Z4076,(R (R Z7304 u47 47) u111 111),Z225⟩,⟨(R u53 Z1027 53),(R (R Z4949 u60 60) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z5478 u60 60),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2898 120),Z6418,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z436,(R Z4414 u62 62),(R (R Z7627 u47 47) u111 111),Z436⟩,⟨Z1178,(R (R Z5081 u48 48) u90 90),Z1178,Z1178⟩,⟨(R u104 Z2078 104),(R Z5663 u106 106),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3202,Z6738,Z3202,Z3202⟩⟩,⟨⟨Z641,(R Z4739 u78 78),Z641,Z641⟩,⟨(R Z1445 u96 96),(R (R Z5206 u62 62) u90 90),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2346,(R (R (R Z5786 u60 60) u62 62) u106 106),Z2346,Z2346⟩,⟨Z3534,Z6897,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,Z7128,(R u4 (R u1 Z39 1) 4)⟩,⟨Z879,(R (R Z4862 u78 78) u106 106),Z879,Z879⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5377 u90 90) u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u53 Z2735 53),Z6206,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4170,(R (R Z7389 u47 47) u111 111),(R Z280 u78 78)⟩,⟨Z1082,Z4991,Z1082,Z1082⟩,⟨(R u117 Z1907 117),Z5523,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2933 121),Z6496,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,(R Z4528 u48 48),(R (R Z7694 u47 47) u111 111),Z512⟩,⟨(R u57 Z1248 57),(R Z5112 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,(R Z5685 u62 62),Z2154,Z2154⟩,⟨Z3335,Z6774,Z3335,Z3335⟩⟩,⟨⟨Z660,(R Z4760 u78 78),Z660,Z660⟩,⟨Z1487,Z5249,Z1487,Z1487⟩,⟨(R u104 Z2491 104),(R Z5818 u48 48),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3591,Z6936,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3978 u78 78),(R (R Z7164 u47 47) u111 111),(R u4 Z154 4)⟩,⟨Z938,(R (R Z4884 u48 48) u78 78),Z938,Z938⟩,⟨Z1724,(R (R (R Z5400 u48 48) u60 60) u90 90),Z1724,Z1724⟩,⟨(R u117 Z2752 117),Z6280,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z333,(R Z4248 u62 62),Z7435,Z333⟩,⟨Z1116,(R (R Z5019 u62 62) u106 106),Z1116,Z1116⟩,⟨(R u104 Z1954 104),(R Z5545 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2956 57),Z6570,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z545,(R Z4612 u60 60),(R (R Z7751 u47 47) u111 111),Z545⟩,⟨Z1313,(R Z5146 u62 62),Z1313,Z1313⟩,⟨(R Z2238 u111 111),(R Z5723 u62 62),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3417,Z6797,Z3417,Z3417⟩⟩,⟨⟨Z678,(R (R Z4782 u62 62) u78 78),Z678,Z678⟩,⟨(R u32 Z1514 32),(R Z5278 u48 48),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2581,(R (R Z5860 u60 60) u62 62),Z2581,Z2581⟩,⟨Z3671,(R (R Z7028 u47 47) u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4018 u78 78),Z7243,(R u68 Z171 68)⟩,⟨(R u4 Z980 4),(R Z4918 u60 60),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1802,(R Z5447 u48 48),Z1802,Z1802⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z6338 u47 47) u111 111),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4362 u62 62),Z7504,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1146,(R Z5045 u62 62),Z1146,Z1146⟩,⟨(R u104 Z2010 104),(R Z5567 u48 48),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z3040 121),Z6682,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4663 u48 48) u60 60),(R (R Z7827 u47 47) u111 111),(R u68 Z586 68)⟩,⟨Z1379,(R Z5169 u60 60),Z1379,Z1379⟩,⟨(R Z2289 u106 106),(R Z5756 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3469,Z6839,Z3469,Z3469⟩⟩,⟨⟨Z734,(R (R Z4806 u48 48) u78 78),Z734,Z734⟩,⟨(R u32 Z1561 32),(R Z5319 u90 90),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2649,Z6042,Z2649,Z2649⟩,⟨Z3727,Z7070,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3801,Z7107,(R u65 Z27 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4846 u60 60) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1612 32),(R (R Z5360 u60 60) u90 90),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u120 Z2709 120),Z6142,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z248,Z4104,Z7334,Z248⟩,⟨(R u53 Z1039 53),(R Z4956 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),(R Z5485 u60 60),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),Z6442,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z453,(R Z4476 u106 106),(R (R Z7640 u47 47) u111 111),Z453⟩,⟨Z1182,(R (R Z5086 u62 62) u90 90),Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R Z5667 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3206 u128 128),Z6743,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4744 u48 48) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1469 u61 61),(R Z5215 u48 48),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2355,(R Z5793 u60 60),Z2355,Z2355⟩,⟨Z3543,Z6904,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R (R Z7134 u47 47) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z890,(R Z4868 u78 78),Z890,Z890⟩,⟨(R u1 Z1668 1),(R (R Z5383 u48 48) u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2739 117),Z6226,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z301,(R Z4190 u90 90),Z7401,Z301⟩,⟨Z1097,(R Z4995 u48 48),Z1097,Z1097⟩,⟨(R u117 Z1914 117),(R Z5529 u60 60),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2937 121),Z6514,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z523,(R Z4558 u106 106),Z7707,Z523⟩,⟨(R u121 Z1279 121),Z5129,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,(R (R Z5705 u60 60) u62 62),Z2161,Z2161⟩,⟨Z3351,Z6781,Z3351,Z3351⟩⟩,⟨⟨Z664,(R (R Z4765 u60 60) u78 78),Z664,Z664⟩,⟨Z1497,(R Z5258 u106 106),Z1497,Z1497⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5825 u60 60),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3596,(R (R Z6943 u47 47) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3986 u78 78) u90 90),Z7179,(R u68 Z159 68)⟩,⟨Z945,(R (R Z4891 u60 60) u78 78),Z945,Z945⟩,⟨Z1735,(R (R Z5410 u62 62) u90 90),Z1735,Z1735⟩,⟨(R u53 Z2763 53),Z6298,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4282 u90 90),Z7445,(R u4 Z340 4)⟩,⟨Z1120,(R Z5027 u62 62),Z1120,Z1120⟩,⟨(R u104 Z1964 104),Z5551,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z6590 u47 47) u111 111),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4624 u48 48),Z7769,(R u4 Z554 4)⟩,⟨Z1347,(R Z5151 u106 106),Z1347,Z1347⟩,⟨Z2242,(R Z5730 u62 62),Z2242,Z2242⟩,⟨Z3427,Z6818,Z3427,Z3427⟩⟩,⟨⟨Z708,(R (R Z4788 u78 78) u90 90),Z708,Z708⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5285 u48 48),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2605,Z5970,Z2605,Z2605⟩,⟨Z3683,Z7042,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4026 u78 78),Z7257,(R u1 Z176 1)⟩,⟨(R u4 Z989 4),Z4929,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,(R Z5457 u48 48),Z1813,Z1813⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6358,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4380,Z7522,(R u1 Z392 1)⟩,⟨Z1157,(R Z5057 u90 90),Z1157,Z1157⟩,⟨(R Z2029 u111 111),(R Z5574 u60 60),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3092,Z6713,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z592 68),Z4674,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,(R (R Z5175 u48 48) u60 60),Z1390,Z1390⟩,⟨(R Z2294 u106 106),(R Z5762 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3491,Z6852,Z3491,Z3491⟩⟩,⟨⟨Z742,(R Z4814 u78 78),Z742,Z742⟩,⟨Z1567,(R (R Z5324 u60 60) u90 90),Z1567,Z1567⟩,⟨Z2661,Z6082,Z2661,Z2661⟩,⟨Z3737,Z7074,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7082,(R u1 Z13 1)⟩,⟨(R Z754 u111 111),(R (R Z4819 u48 48) u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u63 Z1573 63),(R (R Z5333 u48 48) u90 90),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2670,Z6102,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4040 u60 60) u78 78),Z7295,(R u65 Z207 65)⟩,⟨(R u68 Z1008 68),(R Z4940 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R (R Z5466 u48 48) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2844 117),Z6382,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4392,Z7544,(R u65 Z421 65)⟩,⟨Z1164,Z5067,Z1164,Z1164⟩,⟨(R u104 Z2065 104),(R Z5653 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3101 u128 128),Z6727,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z609,(R Z4704 u62 62),Z609,Z609⟩,⟨(R u32 Z1395 32),(R Z5184 u60 60),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2320 u61 61),(R (R Z5769 u48 48) u106 106),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3501,Z6876,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7115 u47 47) u111 111),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4852 u48 48) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1617 32),(R Z5367 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2724 53),Z6170,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,Z4130,(R (R Z7350 u47 47) u111 111),Z254⟩,⟨(R u117 Z1062 117),Z4968,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z5494,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),Z6462,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z464,Z4490,Z7663,Z464⟩,⟨(R u120 Z1218 120),(R Z5095 u48 48),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2125 121),Z5674,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6749,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z653,(R Z4751 u78 78),Z653,Z653⟩,⟨Z1474,Z5226,Z1474,Z1474⟩,⟨Z2382,Z5802,Z2382,Z2382⟩,⟨Z3570,(R (R Z6914 u47 47) u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,Z7141,(R u68 (R u65 Z115 65) 68)⟩,⟨Z913,(R (R Z4874 u62 62) u78 78),Z913,Z913⟩,⟨(R u65 Z1700 65),(R (R Z5390 u48 48) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),Z6250,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z321,(R Z4226 u48 48),Z7413,Z321⟩,⟨Z1104,(R Z5010 u62 62),Z1104,Z1104⟩,⟨(R Z1945 u40 40),(R Z5535 u48 48),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2942 121),Z6538,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z532,(R (R Z4578 u60 60) u106 106),(R (R Z7724 u47 47) u111 111),Z532⟩,⟨Z1299,(R Z5138 u106 106),Z1299,Z1299⟩,⟨(R Z2214 u47 47),(R (R Z5714 u60 60) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3372,Z6788,Z3372,Z3372⟩⟩,⟨⟨Z669,(R Z4772 u78 78),Z669,Z669⟩,⟨(R u32 Z1502 32),(R Z5266 u62 62),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5840 u48 48) u60 60),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,(R (R Z6979 u47 47) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4002 u78 78),Z7193,(R u68 Z164 68)⟩,⟨Z958,(R Z4905 u90 90),Z958,Z958⟩,⟨(R Z1762 u106 106),(R Z5424 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2784 117),Z6312,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4302 u60 60) u90 90),(R (R Z7458 u47 47) u111 111),(R u68 Z365 68)⟩,⟨Z1127,(R Z5034 u62 62),Z1127,Z1127⟩,⟨Z1977,(R Z5557 u62 62),Z1977,Z1977⟩,⟨(R u57 Z3013 57),(R (R Z6618 u47 47) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4644 u62 62),Z7787,(R u4 Z564 4)⟩,⟨Z1368,Z5159,Z1368,Z1368⟩,⟨Z2273,Z5738,Z2273,Z2273⟩,⟨Z3454,(R (R Z6826 u47 47) u111 111),Z3454,Z3454⟩⟩,⟨⟨Z717,(R (R Z4793 u78 78) u90 90),Z717,Z717⟩,⟨(R u32 Z1554 32),(R Z5293 u48 48),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2611,Z5998,Z2611,Z2611⟩,⟨Z3710,Z7058,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7087,(R u1 Z18 1)⟩,⟨Z758,(R Z4838 u78 78),Z758,Z758⟩,⟨Z1596,(R (R Z5338 u62 62) u90 90),Z1596,Z1596⟩,⟨(R u120 Z2699 120),Z6118,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4056,Z7299,(R u65 Z214 65)⟩,⟨(R u68 Z1015 68),(R (R Z4945 u48 48) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R Z5471 u62 62) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2892 120),Z6410,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4400,Z7579,(R u65 Z428 65)⟩,⟨Z1175,(R (R Z5078 u90 90) u106 106),Z1175,Z1175⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5658,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6734,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z638,(R (R Z4735 u78 78) u90 90),Z638,Z638⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5200 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2342 u111 111),(R (R Z5776 u60 60) u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3528,Z6887,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,Z7123,(R u4 (R u1 Z36 1) 4)⟩,⟨Z859,(R (R Z4859 u78 78) u106 106),Z859,Z859⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5374 u90 90) u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u53 Z2729 53),Z6190,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4158,(R (R Z7367 u47 47) u111 111),(R Z276 u78 78)⟩,⟨(R u117 Z1069 117),Z4973,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),(R (R Z5506 u60 60) u62 62),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2930 121),(R (R Z6484 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4508 u62 62),(R (R Z7682 u47 47) u111 111),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1235,(R Z5105 u106 106),Z1235,Z1235⟩,⟨Z2147,Z5681,Z2147,Z2147⟩,⟨Z3323,Z6768,Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4756 u78 78),Z657,Z657⟩,⟨Z1479,(R Z5233 u62 62),Z1479,Z1479⟩,⟨(R Z2398 u78 78),(R Z5809 u62 62),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3577,Z6928,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3951,Z7150,(R u4 Z144 4)⟩,⟨Z917,(R (R Z4880 u60 60) u78 78),Z917,Z917⟩,⟨Z1718,(R (R Z5395 u62 62) u90 90),Z1718,Z1718⟩,⟨(R u117 Z2749 117),Z6262,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z329,(R Z4245 u62 62),Z7430,Z329⟩,⟨Z1110,(R Z5015 u106 106),Z1110,Z1110⟩,⟨(R Z1950 u40 40),(R Z5542 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2946,Z6556,Z2946,Z2946⟩⟩,⟨⟨Z541,(R Z4594 u48 48),(R (R Z7738 u47 47) u111 111),Z541⟩,⟨Z1308,Z5142,Z1308,Z1308⟩,⟨Z2235,Z5719,Z2235,Z2235⟩,⟨Z3385,Z6793,Z3385,Z3385⟩⟩,⟨⟨Z675,(R Z4778 u78 78),Z675,Z675⟩,⟨Z1508,(R (R Z5274 u60 60) u106 106),Z1508,Z1508⟩,⟨Z2573,(R (R (R Z5850 u48 48) u60 60) u62 62),Z2573,Z2573⟩,⟨Z3647,(R (R Z6998 u47 47) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4011 u78 78) u106 106),Z7223,(R u68 Z168 68)⟩,⟨Z967,(R Z4914 u48 48),Z967,Z967⟩,⟨Z1782,(R Z5444 u106 106),Z1782,Z1782⟩,⟨(R u117 Z2788 117),Z6330,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4334,Z7490,(R u68 Z372 68)⟩,⟨Z1134,(R (R Z5040 u48 48) u62 62),Z1134,Z1134⟩,⟨(R u104 Z2004 104),(R Z5563 u60 60),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u121 Z3028 121),(R (R Z6642 u47 47) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4656 u48 48),Z7801,(R u68 Z580 68)⟩,⟨Z1374,(R Z5165 u48 48),Z1374,Z1374⟩,⟨Z2278,(R Z5753 u106 106),Z2278,Z2278⟩,⟨Z3462,Z6835,Z3462,Z3462⟩⟩,⟨⟨(R Z729 u47 47),(R Z4801 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1558 32),(R Z5305 u62 62),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2635,(R (R Z6020 u47 47) u111 111),Z2635,Z2635⟩,⟨Z3719,Z7064,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7093,(R u65 Z23 65)⟩,⟨Z793,(R (R Z4842 u48 48) u78 78),Z793,Z793⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5355 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u120 Z2705 120),Z6130,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z228,(R Z4084 u106 106),Z7316,Z228⟩,⟨(R u53 Z1032 53),(R (R Z4950 u62 62) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R Z5479 u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6422,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z446,(R Z4416 u62 62),Z7633,Z446⟩,⟨Z1179,(R Z5082 u90 90),Z1179,Z1179⟩,⟨Z2083,(R Z5664 u106 106),Z2083,Z2083⟩,⟨Z3203,Z6739,Z3203,Z3203⟩⟩,⟨⟨Z644,(R (R Z4741 u78 78) u106 106),Z644,Z644⟩,⟨(R (R Z1446 u90 90) u96 96),Z5208,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2347 u111 111),(R Z5789 u48 48),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3536,(R (R Z6898 u47 47) u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,Z7129,(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,(R (R Z4863 u78 78) u106 106),Z882,Z882⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R (R Z5379 u60 60) u90 90) u106 106),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6214,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z281,(R Z4178 u60 60),(R (R Z7392 u47 47) u111 111),Z281⟩,⟨Z1088,(R Z4992 u106 106),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z5524,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2934 121),Z6498,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z514,(R Z4546 u62 62),Z7697,Z514⟩,⟨(R u121 Z1274 121),(R Z5113 u62 62),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2157,(R (R Z5690 u48 48) u60 60),Z2157,Z2157⟩,⟨Z3337,Z6775,Z3337,Z3337⟩⟩,⟨⟨Z661,(R (R Z4761 u48 48) u78 78),Z661,Z661⟩,⟨Z1490,Z5250,Z1490,Z1490⟩,⟨Z2493,(R (R Z5820 u48 48) u60 60),Z2493,Z2493⟩,⟨Z3593,Z6937,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3980 u78 78),(R (R Z7167 u47 47) u111 111),(R u4 Z155 4)⟩,⟨Z940,(R (R (R Z4886 u48 48) u60 60) u78 78),Z940,Z940⟩,⟨Z1726,(R (R (R Z5401 u48 48) u62 62) u90 90),Z1726,Z1726⟩,⟨Z2753,(R (R Z6282 u47 47) u111 111),Z2753,Z2753⟩⟩,⟨⟨Z334,(R Z4258 u90 90),Z7440,Z334⟩,⟨Z1117,Z5021,Z1117,Z1117⟩,⟨Z1955,(R Z5546 u106 106),Z1955,Z1955⟩,⟨(R u121 Z2973 121),Z6574,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z546,(R Z4614 u62 62),Z7759,Z546⟩,⟨Z1314,(R Z5148 u106 106),Z1314,Z1314⟩,⟨Z2239,(R Z5725 u48 48),Z2239,Z2239⟩,⟨Z3420,Z6798,Z3420,Z3420⟩⟩,⟨⟨Z705,(R (R Z4784 u78 78) u90 90),Z705,Z705⟩,⟨Z1517,Z5280,Z1517,Z1517⟩,⟨Z2582,(R (R Z5866 u60 60) u62 62),Z2582,Z2582⟩,⟨Z3674,(R (R Z7031 u47 47) u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4020 u78 78),(R (R Z7245 u47 47) u111 111),(R u68 Z172 68)⟩,⟨(R u4 Z982 4),(R Z4919 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,(R Z5451 u60 60),Z1803,Z1803⟩,⟨(R u53 Z2818 53),(R (R Z6340 u47 47) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4364 u62 62),Z7512,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1151,(R Z5048 u60 60),Z1151,Z1151⟩,⟨(R u104 Z2013 104),(R (R Z5569 u48 48) u60 60),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z3041 121),(R (R Z6690 u47 47) u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4664 u48 48) u60 60),(R (R Z7843 u47 47) u111 111),(R u68 Z587 68)⟩,⟨Z1384,(R Z5170 u62 62),Z1384,Z1384⟩,⟨(R Z2290 u106 106),(R (R Z5758 u60 60) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3470,Z6844,Z3470,Z3470⟩⟩,⟨⟨Z736,(R Z4807 u78 78),Z736,Z736⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z5320 u48 48) u90 90),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2658,Z6058,Z2658,Z2658⟩,⟨Z3729,Z7071,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3803,Z7108,(R u65 Z28 65)⟩,⟨(R Z809 u96 96),(R (R Z4847 u62 62) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5361 u62 62) u90 90),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u120 Z2710 120),Z6150,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z249,(R Z4114 u62 62),Z7339,Z249⟩,⟨(R u117 Z1053 117),(R Z4959 u48 48),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5486 u62 62),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u57 Z2917 57),Z6450,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z456,Z4480,Z7648,Z456⟩,⟨(R u32 Z1184 32),Z5090,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2093 57),(R (R Z5669 u60 60) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3207 u128 128),Z6744,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4745 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1470 u61 61),(R Z5219 u60 60),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2357,(R Z5794 u62 62),Z2357,Z2357⟩,⟨Z3563,Z6907,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,Z7135,(R u4 (R u1 Z89 1) 4)⟩,⟨Z891,(R (R Z4869 u48 48) u78 78),Z891,Z891⟩,⟨(R u65 Z1689 65),(R Z5384 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z6234,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,Z4198,Z7402,Z302⟩,⟨Z1098,Z4997,Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R Z5530 u62 62),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2938 121),Z6518,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z525,(R (R Z4562 u48 48) u106 106),Z7708,Z525⟩,⟨(R u121 Z1280 121),Z5130,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2162,(R Z5708 u106 106),Z2162,Z2162⟩,⟨Z3352,Z6782,Z3352,Z3352⟩⟩,⟨⟨Z665,(R (R Z4766 u62 62) u78 78),Z665,Z665⟩,⟨Z1498,Z5259,Z1498,Z1498⟩,⟨Z2507,(R Z5829 u60 60),Z2507,Z2507⟩,⟨Z3613,Z6947,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3988 u78 78) u90 90),Z7180,(R u68 Z160 68)⟩,⟨Z948,(R (R Z4892 u62 62) u78 78),Z948,Z948⟩,⟨Z1736,(R (R (R Z5415 u60 60) u62 62) u90 90),Z1736,Z1736⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6302,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4284 u90 90),Z7449,(R u4 Z345 4)⟩,⟨Z1122,(R Z5029 u48 48),Z1122,Z1122⟩,⟨(R u104 Z1965 104),(R Z5552 u48 48),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2999,(R (R Z6592 u47 47) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),Z4626,Z7771,(R u4 Z555 4)⟩,⟨Z1349,(R Z5152 u106 106),Z1349,Z1349⟩,⟨Z2244,(R Z5732 u48 48),Z2244,Z2244⟩,⟨Z3428,Z6819,Z3428,Z3428⟩⟩,⟨⟨Z710,(R (R (R Z4789 u78 78) u90 90) u106 106),Z710,Z710⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5286,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2607,Z5974,Z2607,Z2607⟩,⟨Z3684,(R (R Z7050 u47 47) u111 111),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4028 u78 78),Z7261,(R u1 Z180 1)⟩,⟨(R u68 Z999 68),(R Z4930 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R Z5461 u60 60),Z1814,Z1814⟩,⟨(R u53 Z2822 53),Z6362,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4382 u106 106),(R (R Z7528 u47 47) u111 111),(R u1 Z396 1)⟩,⟨Z1158,Z5062,Z1158,Z1158⟩,⟨(R u104 Z2058 104),(R Z5575 u62 62),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3094,Z6715,Z3094,Z3094⟩⟩,⟨⟨Z595,(R Z4682 u60 60),Z595,Z595⟩,⟨Z1391,(R (R Z5176 u48 48) u62 62),Z1391,Z1391⟩,⟨Z2295,(R Z5763 u106 106),Z2295,Z2295⟩,⟨Z3493,(R (R Z6853 u47 47) u111 111),Z3493,Z3493⟩⟩,⟨⟨Z743,(R Z4815 u78 78),Z743,Z743⟩,⟨(R u63 Z1568 63),(R (R Z5325 u62 62) u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2663,Z6086,Z2663,Z2663⟩,⟨Z3738,Z7077,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3775,Z7084,(R u1 Z14 1)⟩,⟨(R Z755 u111 111),(R Z4821 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1590,(R Z5334 u90 90),Z1590,Z1590⟩,⟨(R u120 Z2693 120),Z6106,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4042 u62 62) u78 78),Z7296,(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),(R Z4941 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R Z5467 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2845 117),(R (R Z6390 u47 47) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4394 u48 48),Z7559,(R u65 Z422 65)⟩,⟨Z1165,(R Z5070 u60 60),Z1165,Z1165⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5654,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z3102,(R (R Z6728 u47 47) u111 111),Z3102,Z3102⟩⟩,⟨⟨Z615,(R (R Z4722 u60 60) u62 62),Z615,Z615⟩,⟨(R u32 Z1405 32),(R (R Z5190 u60 60) u62 62),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R (R Z5771 u48 48) u60 60) u106 106),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3503,(R (R Z6878 u47 47) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,Z7118,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4854 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),(R (R Z5370 u60 60) u90 90),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2725 53),Z6174,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z264,Z4142,Z7353,Z264⟩,⟨(R u117 Z1064 117),(R Z4969 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R Z5497 u62 62),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2927 57),Z6474,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z466,Z4494,(R (R Z7664 u47 47) u111 111),Z466⟩,⟨(R u120 Z1221 120),Z5096,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2126 121),Z5675,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R (R Z6761 u47 47) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z654,(R (R Z4752 u78 78) u90 90),Z654,Z654⟩,⟨Z1475,Z5227,Z1475,Z1475⟩,⟨Z2388,(R Z5804 u60 60),Z2388,Z2388⟩,⟨Z3572,Z6917,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R (R Z7142 u47 47) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z914 u90 90),(R (R Z4876 u48 48) u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u65 Z1703 65),(R Z5391 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2745 117),Z6254,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z322,(R Z4228 u48 48),Z7423,Z322⟩,⟨Z1105,(R Z5012 u106 106),Z1105,Z1105⟩,⟨(R Z1946 u40 40),Z5536,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u121 Z2943 121),Z6544,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z535,(R (R Z4582 u62 62) u106 106),(R (R Z7727 u47 47) u111 111),Z535⟩,⟨Z1300,Z5139,Z1300,Z1300⟩,⟨(R Z2215 u47 47),(R (R Z5715 u62 62) u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3373,Z6789,Z3373,Z3373⟩⟩,⟨⟨Z670,(R (R Z4774 u78 78) u106 106),Z670,Z670⟩,⟨(R u32 Z1503 32),(R Z5268 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5841 u48 48) u62 62),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3641,(R (R Z6989 u47 47) u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4004 u78 78),Z7194,(R u68 Z165 68)⟩,⟨Z961,Z4907,Z961,Z961⟩,⟨(R Z1763 u106 106),(R Z5428 u60 60),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2785 117),Z6314,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4306 u62 62) u90 90),Z7464,(R u68 Z366 68)⟩,⟨Z1128,(R Z5036 u48 48),Z1128,Z1128⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5559 u48 48),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z3014 57),Z6622,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4650 u48 48),(R (R Z7788 u47 47) u111 111),(R u4 Z566 4)⟩,⟨Z1370,Z5160,Z1370,Z1370⟩,⟨Z2274,(R Z5740 u60 60),Z2274,Z2274⟩,⟨Z3455,Z6827,Z3455,Z3455⟩⟩,⟨⟨Z719,(R (R Z4794 u78 78) u90 90),Z719,Z719⟩,⟨(R u32 Z1555 32),(R (R Z5295 u48 48) u60 60),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2613,Z6010,Z2613,Z2613⟩,⟨Z3712,Z7059,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,Z7088,(R u65 Z20 65)⟩,⟨(R u32 Z761 32),(R (R Z4839 u78 78) u106 106),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5352 u90 90),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2700,Z6122,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z218 65),(R Z4060 u90 90),Z7302,(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),(R Z4946 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5474 u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6412,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4410 u60 60),Z7601,(R u65 Z430 65)⟩,⟨Z1176,(R Z5079 u90 90),Z1176,Z1176⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5660 u60 60),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6736,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z639,(R Z4736 u78 78),Z639,Z639⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5201 u48 48) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2344 u111 111),(R (R Z5777 u62 62) u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3530,Z6889,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,Z7124,(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,(R (R Z4860 u78 78) u106 106),Z864,Z864⟩,⟨(R u32 Z1623 32),(R (R (R Z5375 u48 48) u90 90) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2731 53),Z6194,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z277,(R Z4162 u48 48),Z7373,Z277⟩,⟨Z1070,(R Z4976 u60 60),Z1070,Z1070⟩,⟨(R u117 Z1903 117),Z5521,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2931 121),Z6493,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4518,Z7688,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u57 Z1239 57),Z5107,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,Z5682,Z2149,Z2149⟩,⟨Z3331,Z6769,Z3331,Z3331⟩⟩,⟨⟨Z658,(R (R Z4758 u78 78) u106 106),Z658,Z658⟩,⟨Z1481,Z5247,Z1481,Z1481⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z5814 u60 60) u62 62),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3579,(R (R Z6929 u47 47) u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3967 u62 62),(R (R Z7155 u47 47) u111 111),(R u4 Z152 4)⟩,⟨Z930,(R (R Z4881 u62 62) u78 78),Z930,Z930⟩,⟨Z1720,(R (R Z5397 u48 48) u90 90),Z1720,Z1720⟩,⟨(R u117 Z2750 117),Z6274,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z330,(R Z4246 u62 62),(R (R Z7431 u47 47) u111 111),Z330⟩,⟨Z1113,(R Z5016 u106 106),Z1113,Z1113⟩,⟨(R u104 Z1951 104),(R Z5543 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2954 57),(R (R Z6558 u47 47) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z543,(R Z4596 u48 48),Z7743,Z543⟩,⟨Z1310,Z5143,Z1310,Z1310⟩,⟨(R Z2236 u111 111),Z5720,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3412,Z6794,Z3412,Z3412⟩⟩,⟨⟨Z676,(R Z4779 u78 78),Z676,Z676⟩,⟨(R u32 Z1511 32),(R (R Z5275 u62 62) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2576,(R Z5854 u60 60),Z2576,Z2576⟩,⟨Z3649,Z7005,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4012 u78 78) u106 106),(R (R Z7235 u47 47) u111 111),(R u68 Z169 68)⟩,⟨(R u4 Z973 4),Z4915,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z5445,Z1788,Z1788⟩,⟨(R u117 Z2789 117),Z6334,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4346,Z7493,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1135,Z5042,Z1135,Z1135⟩,⟨(R u104 Z2007 104),(R Z5564 u62 62),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u121 Z3029 121),Z6674,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4661 u48 48) u60 60),Z7810,(R u68 Z581 68)⟩,⟨Z1375,Z5166,Z1375,Z1375⟩,⟨Z2285,(R (R Z5754 u48 48) u106 106),Z2285,Z2285⟩,⟨Z3465,(R (R Z6836 u47 47) u111 111),Z3465,Z3465⟩⟩,⟨⟨Z732,(R (R Z4803 u78 78) u106 106),Z732,Z732⟩,⟨(R u32 Z1559 32),(R (R Z5310 u60 60) u62 62),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2639,Z6022,Z2639,Z2639⟩,⟨Z3725,(R (R Z7065 u47 47) u111 111),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,Z7095,(R u65 Z24 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4843 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1609 32),(R (R Z5356 u48 48) u90 90),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2706,Z6134,Z2706,Z2706⟩⟩,⟨⟨Z237,Z4092,Z7332,Z237⟩,⟨(R u53 Z1033 53),Z4952,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5481 u48 48),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6430,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z450,Z4470,Z7634,Z450⟩,⟨Z1180,(R Z5083 u90 90),Z1180,Z1180⟩,⟨(R u57 Z2086 57),(R (R Z5665 u48 48) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3204,Z6740,Z3204,Z3204⟩⟩,⟨⟨Z645,(R Z4742 u78 78),Z645,Z645⟩,⟨Z1447,Z5210,Z1447,Z1447⟩,⟨Z2348,Z5790,Z2348,Z2348⟩,⟨Z3538,Z6901,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,Z7132,(R u68 (R u65 Z63 65) 68)⟩,⟨Z887,(R (R (R Z4865 u60 60) u78 78) u106 106),Z887,Z887⟩,⟨(R u32 Z1627 32),(R (R (R Z5380 u62 62) u90 90) u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u117 Z2737 117),Z6218,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z291,(R Z4182 u62 62),Z7399,Z291⟩,⟨Z1090,Z4993,Z1090,Z1090⟩,⟨(R u117 Z1911 117),(R Z5525 u48 48),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2935 121),Z6502,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z515,(R Z4548 u62 62),Z7701,Z515⟩,⟨(R u121 Z1276 121),Z5127,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2158,(R (R Z5691 u48 48) u62 62),Z2158,Z2158⟩,⟨Z3339,(R (R Z6776 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z662,(R Z4762 u78 78),Z662,Z662⟩,⟨Z1495,(R Z5255 u60 60),Z1495,Z1495⟩,⟨(R u104 Z2495 104),(R (R Z5821 u48 48) u62 62),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3594,Z6938,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3982 u78 78),Z7173,(R u4 Z157 4)⟩,⟨Z941,(R (R (R Z4887 u48 48) u62 62) u78 78),Z941,Z941⟩,⟨Z1729,(R (R Z5405 u60 60) u90 90),Z1729,Z1729⟩,⟨(R u53 Z2759 53),(R (R Z6284 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4266 u90 90),(R (R Z7441 u47 47) u111 111),(R u4 Z335 4)⟩,⟨Z1118,(R Z5022 u48 48),Z1118,Z1118⟩,⟨Z1959,(R (R Z5548 u60 60) u106 106),Z1959,Z1959⟩,⟨(R u121 Z2974 121),Z6582,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4616 u62 62),(R (R Z7760 u47 47) u111 111),(R u4 Z548 4)⟩,⟨Z1341,(R Z5149 u106 106),Z1341,Z1341⟩,⟨(R Z2240 u111 111),Z5726,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3422,Z6802,Z3422,Z3422⟩⟩,⟨⟨Z706,(R (R Z4785 u78 78) u90 90),Z706,Z706⟩,⟨Z1535,(R Z5282 u60 60),Z1535,Z1535⟩,⟨Z2585,Z5958,Z2585,Z2585⟩,⟨Z3675,Z7037,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4022 u48 48) u78 78),Z7248,(R u68 Z173 68)⟩,⟨(R u4 Z984 4),Z4923,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R Z5452 u62 62),Z1805,Z1805⟩,⟨(R u53 Z2819 53),Z6342,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,Z4374,Z7513,Z387⟩,⟨Z1153,(R Z5049 u62 62),Z1153,Z1153⟩,⟨Z2016,(R (R Z5570 u48 48) u62 62),Z2016,Z2016⟩,⟨Z3086,(R (R Z6692 u47 47) u111 111),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4666 u48 48) u62 62),(R (R Z7849 u47 47) u111 111),(R u68 Z589 68)⟩,⟨Z1388,(R Z5172 u48 48),Z1388,Z1388⟩,⟨(R Z2291 u106 106),(R (R Z5759 u62 62) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3471,(R (R Z6845 u47 47) u111 111),Z3471,Z3471⟩⟩,⟨⟨Z737,(R (R Z4810 u60 60) u78 78),Z737,Z737⟩,⟨(R u63 (R u32 Z1563 32) 63),(R Z5321 u90 90),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2659,Z6070,Z2659,Z2659⟩,⟨Z3733,Z7072,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3806,Z7109,(R u65 Z29 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4849 u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1614 32),(R Z5364 u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2716,Z6154,Z2716,Z2716⟩⟩,⟨⟨Z250,(R Z4116 u62 62),(R (R Z7340 u47 47) u111 111),Z250⟩,⟨(R u117 Z1056 117),(R Z4963 u60 60),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5488 u48 48),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u57 Z2920 57),Z6452,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z459,Z4482,Z7655,Z459⟩,⟨Z1211,Z5091,Z1211,Z1211⟩,⟨(R u57 Z2095 57),(R (R Z5670 u62 62) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3208 u128 128),(R (R Z6745 u47 47) u111 111),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4746 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1471 u61 61),(R Z5220 u62 62),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2366,(R Z5797 u48 48),Z2366,Z2366⟩,⟨Z3566,Z6908,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,Z7137,(R u4 (R u1 Z90 1) 4)⟩,⟨Z894,(R Z4870 u78 78),Z894,Z894⟩,⟨(R u65 Z1692 65),(R Z5385 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),Z6236,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z303,Z4206,Z7403,Z303⟩,⟨Z1100,(R Z4999 u60 60),Z1100,Z1100⟩,⟨Z1919,(R Z5532 u106 106),Z1919,Z1919⟩,⟨(R u121 Z2939 121),(R (R Z6522 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z526,(R (R Z4564 u48 48) u106 106),Z7710,Z526⟩,⟨(R Z1282 u90 90),Z5132,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R Z5709 u106 106),Z2189,Z2189⟩,⟨Z3353,Z6783,Z3353,Z3353⟩⟩,⟨⟨Z666,(R (R Z4768 u78 78) u90 90),Z666,Z666⟩,⟨Z1499,Z5260,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5830 u62 62),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3617,Z6950,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3990 u78 78),Z7184,(R u68 Z161 68)⟩,⟨Z952,(R (R Z4895 u60 60) u78 78),Z952,Z952⟩,⟨Z1744,(R Z5421 u106 106),Z1744,Z1744⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6306,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4286 u48 48) u90 90),(R (R Z7450 u47 47) u111 111),(R u4 Z346 4)⟩,⟨Z1124,Z5030,Z1124,Z1124⟩,⟨(R u104 Z1966 104),Z5553,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6594,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u4 Z557 4),Z4628,Z7772,(R u4 Z557 4)⟩,⟨Z1358,(R (R Z5154 u60 60) u106 106),Z1358,Z1358⟩,⟨(R Z2264 u48 48),(R Z5733 u48 48),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3430,Z6820,Z3430,Z3430⟩⟩,⟨⟨Z711,(R (R Z4790 u78 78) u90 90),Z711,Z711⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5289 u60 60),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2608,Z5982,Z2608,Z2608⟩,⟨Z3686,Z7053,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4030 u78 78),(R (R Z7262 u47 47) u111 111),(R u1 Z182 1)⟩,⟨(R u68 Z1002 68),Z4932,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R Z5462 u62 62),Z1815,Z1815⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6366,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4384 u106 106),Z7531,(R u1 Z398 1)⟩,⟨Z1160,(R Z5063 u106 106),Z1160,Z1160⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5578 u60 60),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3098,Z6716,Z3098,Z3098⟩⟩,⟨⟨Z599,(R Z4686 u62 62),Z599,Z599⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z5765 u60 60) u106 106),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3495,Z6859,Z3495,Z3495⟩⟩,⟨⟨Z745,(R (R Z4816 u78 78) u106 106),Z745,Z745⟩,⟨(R u63 Z1569 63),(R Z5329 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2665,(R (R Z6090 u47 47) u111 111),Z2665,Z2665⟩,⟨Z3739,Z7078,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7085,(R u1 Z15 1)⟩,⟨(R Z756 u111 111),(R (R Z4823 u60 60) u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1591,(R Z5335 u90 90),Z1591,Z1591⟩,⟨Z2694,Z6110,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4044 u62 62) u78 78),Z7297,(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),(R (R Z4942 u90 90) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z5468 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2848 117),Z6394,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4396 u48 48),(R (R Z7561 u47 47) u111 111),(R u65 Z424 65)⟩,⟨Z1169,(R Z5074 u90 90),Z1169,Z1169⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5655,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R Z3103 u128 128),Z6732,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z619,(R (R Z4724 u60 60) u62 62),Z619,Z619⟩,⟨Z1429,(R Z5196 u90 90),Z1429,Z1429⟩,⟨Z2328,(R (R (R Z5772 u48 48) u62 62) u106 106),Z2328,Z2328⟩,⟨Z3505,Z6885,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,Z7119,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4856 u60 60) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5371 u62 62) u90 90),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u53 Z2726 53),Z6178,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z270,(R Z4150 u106 106),Z7358,Z270⟩,⟨(R u117 Z1065 117),Z4971,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1881 53),(R Z5500 u60 60),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2928 57),Z6478,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4502 u60 60),Z7678,(R (R Z487 u78 78) u90 90)⟩,⟨(R u120 Z1224 120),(R Z5099 u60 60),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),(R Z5677 u60 60),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z6764,Z3319,Z3319⟩⟩,⟨⟨Z655,(R Z4753 u78 78),Z655,Z655⟩,⟨Z1476,(R Z5228 u48 48),Z1476,Z1476⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5805 u62 62),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3574,Z6923,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,Z7143,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z915 u90 90),(R Z4877 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1706,(R Z5392 u90 90),Z1706,Z1706⟩,⟨(R u117 Z2747 117),Z6256,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z327,Z4230,Z7424,Z327⟩,⟨Z1107,(R Z5013 u106 106),Z1107,Z1107⟩,⟨(R Z1948 u40 40),(R Z5539 u60 60),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2944 121),Z6550,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z538,(R (R Z4584 u62 62) u106 106),Z7728,Z538⟩,⟨Z1302,Z5140,Z1302,Z1302⟩,⟨Z2219,Z5717,Z2219,Z2219⟩,⟨Z3375,(R (R Z6790 u47 47) u111 111),Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z4776 u78 78),Z671,Z671⟩,⟨Z1505,(R Z5269 u106 106),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5844 u48 48) u60 60),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,Z6992,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4008 u78 78),Z7198,(R u68 Z166 68)⟩,⟨Z964,(R Z4911 u106 106),Z964,Z964⟩,⟨(R Z1764 u106 106),(R Z5429 u62 62),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2786 117),Z6318,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4308 u62 62) u90 90),(R (R Z7483 u47 47) u111 111),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1129,(R Z5037 u48 48),Z1129,Z1129⟩,⟨(R (R Z2001 u40 40) u47 47),Z5560,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z3015 57),Z6634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4652 u48 48),(R (R Z7791 u47 47) u111 111),(R u68 Z574 68)⟩,⟨Z1372,(R Z5162 u60 60),Z1372,Z1372⟩,⟨Z2275,(R Z5745 u62 62),Z2275,Z2275⟩,⟨Z3456,Z6829,Z3456,Z3456⟩⟩,⟨⟨Z722,(R (R (R Z4796 u60 60) u78 78) u90 90),Z722,Z722⟩,⟨(R u32 Z1556 32),(R (R Z5296 u48 48) u62 62),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2623,Z6014,Z2623,Z2623⟩,⟨Z3713,Z7060,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7090,(R u65 Z21 65)⟩,⟨(R Z780 u48 48),(R Z4840 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5353 u90 90) u106 106),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u120 Z2703 120),Z6126,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4068,Z7303,(R u65 Z219 65)⟩,⟨Z1023,(R Z4947 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5476,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6414,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4412 u60 60),(R (R Z7602 u47 47) u111 111),(R u65 Z431 65)⟩,⟨Z1177,(R Z5080 u90 90),Z1177,Z1177⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5661 u62 62),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6737,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z640,(R Z4737 u78 78),Z640,Z640⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5205 u60 60) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2345 u111 111),(R (R Z5781 u62 62) u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3531,Z6891,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R (R Z7125 u47 47) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z873,(R (R (R Z4861 u48 48) u78 78) u106 106),Z873,Z873⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5376 u90 90) u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u53 Z2732 53),Z6202,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4166,Z7388,(R Z279 u78 78)⟩,⟨Z1076,(R Z4977 u62 62),Z1076,Z1076⟩,⟨(R u117 Z1905 117),(R Z5522 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2932 121),Z6494,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,(R Z4526 u48 48),Z7693,Z493⟩,⟨(R u57 Z1242 57),Z5109,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5684 u60 60),Z2151,Z2151⟩,⟨Z3333,Z6770,Z3333,Z3333⟩⟩,⟨⟨Z659,(R Z4759 u78 78),Z659,Z659⟩,⟨Z1485,(R Z5248 u106 106),Z1485,Z1485⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5817 u48 48),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3589,Z6932,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3976 u78 78),Z7163,(R u4 Z153 4)⟩,⟨Z935,(R (R Z4883 u48 48) u78 78),Z935,Z935⟩,⟨Z1723,(R (R Z5398 u48 48) u90 90),Z1723,Z1723⟩,⟨(R u117 Z2751 117),Z6278,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z332,(R Z4247 u62 62),Z7434,Z332⟩,⟨Z1114,(R (R Z5018 u60 60) u106 106),Z1114,Z1114⟩,⟨(R u104 Z1952 104),(R (R Z5544 u48 48) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2955 57),Z6564,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z544,Z4604,Z7744,Z544⟩,⟨Z1311,(R Z5145 u60 60),Z1311,Z1311⟩,⟨(R Z2237 u111 111),(R Z5722 u60 60),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3413,Z6796,Z3413,Z3413⟩⟩,⟨⟨Z677,(R (R Z4781 u60 60) u78 78),Z677,Z677⟩,⟨(R u32 Z1512 32),Z5277,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2579,(R Z5855 u62 62),Z2579,Z2579⟩,⟨Z3651,(R (R Z7006 u47 47) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4016 u78 78),Z7239,(R u68 Z170 68)⟩,⟨(R u4 Z976 4),Z4916,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z5446,Z1789,Z1789⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R Z4358 u60 60),Z7501,(R u68 Z377 68)⟩,⟨Z1137,(R Z5044 u60 60),Z1137,Z1137⟩,⟨(R u104 Z2009 104),(R Z5566 u48 48),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u121 Z3039 121),(R (R Z6678 u47 47) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4662 u48 48) u60 60),(R (R Z7812 u47 47) u111 111),(R u68 Z583 68)⟩,⟨Z1378,Z5167,Z1378,Z1378⟩,⟨Z2287,(R Z5755 u106 106),Z2287,Z2287⟩,⟨Z3467,Z6837,Z3467,Z3467⟩⟩,⟨⟨Z733,(R Z4805 u78 78),Z733,Z733⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z5317 u90 90) u106 106),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2645,Z6034,Z2645,Z2645⟩,⟨Z3726,Z7068,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,Z7099,(R u65 Z25 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4844 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 Z1611 32),(R Z5358 u90 90),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2707,Z6138,Z2707,Z2707⟩⟩,⟨⟨Z243,(R Z4096 u48 48),Z7333,Z243⟩,⟨(R u53 Z1038 53),Z4954,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5482,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z6438 u47 47) u111 111),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z452,(R Z4474 u106 106),Z7639,Z452⟩,⟨Z1181,(R (R Z5085 u60 60) u90 90),Z1181,Z1181⟩,⟨(R u57 Z2089 57),(R Z5666 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3205 u128 128),Z6741,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4743 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1464,(R Z5212 u106 106),Z1464,Z1464⟩,⟨Z2353,Z5791,Z2353,Z2353⟩,⟨Z3540,Z6902,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,Z7133,(R u68 (R u65 Z64 65) 68)⟩,⟨Z888,(R (R (R Z4866 u62 62) u78 78) u106 106),Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z5382 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),(R (R Z6222 u47 47) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z297,(R Z4184 u62 62),Z7400,Z297⟩,⟨Z1095,Z4994,Z1095,Z1095⟩,⟨(R u117 Z1913 117),Z5527,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2936 121),Z6506,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R Z4556 u106 106),(R (R Z7702 u47 47) u111 111),Z517⟩,⟨(R u121 Z1277 121),(R Z5128 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,(R Z5700 u62 62),Z2159,Z2159⟩,⟨Z3341,Z6779,Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4763 u78 78),Z663,Z663⟩,⟨Z1496,(R Z5256 u62 62),Z1496,Z1496⟩,⟨(R u104 Z2498 104),Z5823,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3595,Z6942,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3984 u78 78),Z7178,(R u4 Z158 4)⟩,⟨Z944,(R Z4889 u78 78),Z944,Z944⟩,⟨Z1734,(R (R Z5406 u62 62) u90 90),Z1734,Z1734⟩,⟨(R u53 Z2760 53),Z6294,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4274 u90 90) u106 106),Z7444,(R u4 Z339 4)⟩,⟨Z1119,Z5024,Z1119,Z1119⟩,⟨(R u104 Z1961 104),(R (R Z5549 u62 62) u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2977 121),(R (R Z6589 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4622 u48 48),(R (R Z7763 u47 47) u111 111),(R u4 Z551 4)⟩,⟨Z1346,(R (R Z5150 u48 48) u106 106),Z1346,Z1346⟩,⟨(R Z2241 u111 111),(R Z5729 u60 60),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3425,(R (R Z6803 u47 47) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z707,(R (R Z4787 u78 78) u90 90),Z707,Z707⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5283 u62 62),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2601,Z5966,Z2601,Z2601⟩,⟨Z3677,Z7038,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4024 u48 48) u78 78),(R (R Z7254 u47 47) u111 111),(R u68 Z174 68)⟩,⟨(R u4 Z986 4),Z4925,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z5456,Z1808,Z1808⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6350,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4376,Z7520,(R u1 Z389 1)⟩,⟨Z1156,(R (R Z5054 u60 60) u62 62),Z1156,Z1156⟩,⟨Z2022,Z5572,Z2022,Z2022⟩,⟨Z3088,(R (R Z6702 u47 47) u111 111),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4668 u48 48) u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,(R Z5173 u48 48),Z1389,Z1389⟩,⟨(R Z2292 u106 106),(R (R Z5761 u48 48) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3472,Z6849,Z3472,Z3472⟩⟩,⟨⟨Z739,(R (R Z4811 u62 62) u78 78),Z739,Z739⟩,⟨(R u63 Z1566 63),(R Z5322 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2660,Z6074,Z2660,Z2660⟩,⟨Z3735,Z7073,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3808,Z7110,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4850 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5365 u90 90),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u53 Z2721 53),(R (R Z6158 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z4122,Z7343,Z251⟩,⟨(R u117 Z1058 117),(R Z4964 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R (R Z5491 u48 48) u60 60),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),Z6456,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z461,(R Z4486 u48 48),Z7656,Z461⟩,⟨(R u120 Z1212 120),(R Z5092 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2121 121),Z5672,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3209,Z6746,Z3209,Z3209⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4748 u60 60) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1472 u61 61),Z5224,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2376,(R (R Z5799 u48 48) u60 60),Z2376,Z2376⟩,⟨Z3568,Z6909,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,Z7138,(R u4 (R u1 Z91 1) 4)⟩,⟨Z903,(R Z4871 u78 78),Z903,Z903⟩,⟨(R u65 Z1694 65),(R (R Z5387 u60 60) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),Z6242,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z304,(R Z4214 u106 106),Z7407,Z304⟩,⟨Z1101,(R Z5000 u62 62),Z1101,Z1101⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨(R u121 Z2940 121),Z6526,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z529,(R Z4566 u106 106),(R (R Z7715 u47 47) u111 111),Z529⟩,⟨Z1290,Z5133,Z1290,Z1290⟩,⟨Z2198,(R (R Z5710 u48 48) u106 106),Z2198,Z2198⟩,⟨Z3355,Z6784,Z3355,Z3355⟩⟩,⟨⟨Z667,(R Z4769 u78 78),Z667,Z667⟩,⟨Z1500,(R Z5261 u48 48),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5835 u60 60) u62 62),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3619,Z6967,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3992 u78 78),(R (R Z7185 u47 47) u111 111),(R u68 Z162 68)⟩,⟨Z954,(R (R Z4896 u62 62) u78 78),Z954,Z954⟩,⟨(R Z1760 u106 106),Z5422,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6308,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4288 u48 48) u90 90),Z7451,(R u4 Z351 4)⟩,⟨Z1125,Z5031,Z1125,Z1125⟩,⟨Z1970,Z5554,Z1970,Z1970⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6602,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4638 u60 60),(R (R Z7773 u47 47) u111 111),(R u4 Z561 4)⟩,⟨Z1363,(R (R Z5155 u62 62) u106 106),Z1363,Z1363⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z5735 u48 48) u60 60),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3451,Z6821,Z3451,Z3451⟩⟩,⟨⟨Z713,(R (R Z4791 u78 78) u90 90),Z713,Z713⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5290 u62 62),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2609,Z5990,Z2609,Z2609⟩,⟨Z3707,Z7056,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4032 u78 78),(R (R Z7284 u47 47) u111 111),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),(R Z4935 u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R Z5464 u106 106),Z1816,Z1816⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6370,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4388,(R (R Z7536 u47 47) u111 111),(R u65 Z415 65)⟩,⟨Z1161,Z5065,Z1161,Z1161⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5579 u62 62),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R Z3099 u128 128),Z6721,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z602,(R Z4688 u62 62),Z602,Z602⟩,⟨Z1393,(R Z5180 u60 60),Z1393,Z1393⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R Z5766 u62 62) u106 106),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3496,Z6874,Z3496,Z3496⟩⟩,⟨⟨Z748,(R Z4817 u78 78),Z748,Z748⟩,⟨(R u63 Z1571 63),(R (R Z5330 u90 90) u106 106),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2666,(R (R Z6092 u47 47) u111 111),Z2666,Z2666⟩,⟨Z3741,(R (R Z7079 u47 47) u111 111),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31875 ok31875)
