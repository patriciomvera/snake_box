import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s41509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2072821) (lf 7010609521500759752752) (lf 90117)) (node (lf 6509830175) (lf 3359103) (lf 6509830175) (lf 6509830175)) (node (lf 102816351084699) (lf 13825212494) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510599237829) (lf 7010555458514021908492) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 1646727) (lf 141304291885296) (lf 1153035866970128452) (lf 1646727)) (node (lf 15637749925) (lf 927828393717252126) (lf 15637749925) (lf 15637749925)) (node (lf 4094107681) (lf 963857188119035934) (lf 4094107681) (lf 4094107681)) (node (lf 1810587) (lf 8560145012202737745934) (lf 1810587) (lf 1810587))) (node (node (lf 9731956877) (lf 3211559) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 102263507845178) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399365) (lf 9298122882434240004148) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 7969822184643240591382) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3825475609) (lf 3342673) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405666967751) (lf 1135024762163822678) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 7010591498306157215776) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1597573) (lf 7986667575) (lf 1153042462697816112) (lf 1597573)) (node (lf 12013854883) (lf 11678031918) (lf 12013854883) (lf 12013854883)) (node (lf 68723570810925) (lf 14362280022) (lf 68723570810925) (lf 68723570810925)) (node (lf 48934106587159) (lf 6789068429939049660430) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 5033271307) (lf 3211529) (lf 5033271307) (lf 5033271307)) (node (lf 11745452195) (lf 94564442800135) (lf 11745452195) (lf 11745452195)) (node (lf 945866985711370435) (lf 94564442882092) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 139103053717709) (lf 1153006176934510612) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 5570224147) (lf 3375413) (lf 5570224147) (lf 5570224147)) (node (lf 131404458745999) (lf 1135020364721520718) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695947) (lf 117654187327542) (lf 1695947) (lf 1695947)) (node (lf 16175145191) (lf 1153042460952985622) (lf 16175145191) (lf 16175145191))) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002839869819446395028) (lf 126455514972206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192783) (lf 936838890701586468) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 7969849211738563002400) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 565253) (lf 2072701) (lf 8117504242315940200504) (lf 565253)) (node (lf 1368103) (lf 13825064967) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 139654889193596) (lf 4228309023) (lf 4228309023)) (node (lf 118211661586583) (lf 7010456380421731205134) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9887797121270329483268) (lf 3326223) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238059478307651596) (lf 837768495663366196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47834058006599) (lf 1144009971319881774) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332287299617) (lf 1153024868632461332) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 83418980840614172431630340) (lf 3506491) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583703085) (lf 131950321729632) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301387) (lf 963872581281824826) (lf 121510062301387) (lf 121510062301387)) (node (lf 614443) (lf 1153024869035114522) (lf 614443) (lf 614443))) (node (node (lf 34636696870935) (lf 3391851) (lf 34636696870935) (lf 34636696870935)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 8855378520966094717072) (lf 891816086956720188) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419117745) (lf 1153042461624074272) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 598023) (lf 1139544861982818492) (lf 7969930291925018607676) (lf 598023)) (node (lf 2751782949) (lf 1089656) (lf 2751782949) (lf 2751782949)) (node (lf 140200551866543) (lf 86869472100382) (lf 140200551866543) (lf 140200551866543)) (node (lf 66526426865689) (lf 8117315068041846112270) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 6420178585566483398790) (lf 3277083) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 112159112134710) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466157489704943750) (lf 927840484519755828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134156258181316) (lf 6936696430122569564182) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 84023517546408279848181766) (lf 3162439) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 112160789856286) (lf 3959857203) (lf 3959857203)) (node (lf 8117504253868195217548) (lf 1144026463994642508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974509) (lf 6494001599448057430048) (lf 1974509) (lf 1974509))) (node (node (lf 87421577519247) (lf 3375481) (lf 87421577519247) (lf 87421577519247)) (node (lf 101716906541208) (lf 12483035194) (lf 101716906541208) (lf 101716906541208)) (node (lf 1744981) (lf 7674485122781442850828) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 1153018272770555942) (lf 679987) (lf 679987))))) (node (node (node (node (lf 155655) (lf 2007221) (lf 1153024870511509552) (lf 155655)) (node (lf 88521290481808) (lf 3473791) (lf 88521290481808) (lf 88521290481808)) (node (lf 846779546229620890) (lf 138552290541646) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 119311307415701) (lf 7231952416195958210572) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1646725) (lf 17249059056) (lf 1153040265150922822) (lf 1646725)) (node (lf 1400875) (lf 86870479274014) (lf 1400875) (lf 1400875)) (node (lf 1441185969646010400) (lf 1080950779504492574) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1728667) (lf 1153030365788028942) (lf 1728667) (lf 1728667))) (node (node (lf 10805715085) (lf 3326247) (lf 10805715085) (lf 10805715085)) (node (lf 97318524510351) (lf 954875280114745420) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 1135006070466347060) (lf 15638077641) (lf 15638077641)) (node (lf 1108013067185733798) (lf 1153024868766679062) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10805780631) (lf 3359063) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995749) (lf 131952938975276) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405666967695) (lf 139646433427552) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 8560118000500578123808) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1597575) (lf 139654554501334) (lf 7969840217733447778360) (lf 1597575)) (node (lf 10773096719422698307588) (lf 12080701492) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139100905971885) (lf 16107044960) (lf 139100905971885) (lf 139100905971885)) (node (lf 12618104419007622332438) (lf 5682272792713718054926) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 11476770955) (lf 3326217) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 94566926450732) (lf 12550758539) (lf 12550758539)) (node (lf 97926090784102505085681668) (lf 927836087681400876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1761439) (lf 7010483405318030360596) (lf 1761439) (lf 1761439))) (node (node (lf 14161191059) (lf 3359031) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 116554675683335) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 138546787385398) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 7010483408616565243930) (lf 16175145129) (lf 16175145129))) (node (node (lf 12550660251) (lf 3490145) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930775) (lf 139649654702126) (lf 34638441930775) (lf 34638441930775)) (node (lf 62128917192777) (lf 140749300326448) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 7969876233336327274528) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1613957) (lf 14020088513050138345532) (lf 8560280143281303289912) (lf 1613957)) (node (lf 56628540203047) (lf 14362001413) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341855) (lf 7527055295275178770462) (lf 8523341855) (lf 8523341855)) (node (lf 135804116066455) (lf 6493974567954688507918) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 918813498284261508) (lf 3277077) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292621) (lf 954862085975212084) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 9371783754641110941742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401323032608) (lf 1153035863748902932) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 117110136316053) (lf 3408193) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 139646903238752) (lf 97318524526761) (lf 97318524526761)) (node (lf 121509793849485) (lf 1144016568389992506) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 1153025968546758682) (lf 1941675) (lf 1941675))) (node (node (lf 10551816850933027127310) (lf 3375473) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 66524279136281) (lf 14227767350) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728595) (lf 1044938474623098940) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 7674638258362913259556) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 598021) (lf 1720444884832141374) (lf 1153040264479834172) (lf 598021)) (node (lf 3288670245) (lf 16912523388) (lf 3288670245) (lf 3288670245)) (node (lf 139650796044462) (lf 837756398552432670) (lf 139650796044462) (lf 139650796044462)) (node (lf 103972048137830297584074776) (lf 7969786151448175050766) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 7600842271574514024582) (lf 3178785) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709974640019669132) (lf 116557292929078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973286983) (lf 1135006070465806388) (lf 5973286983) (lf 5973286983)) (node (lf 134156257886372) (lf 7969714098252183502870) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 7895918115861830975622) (lf 3293511) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 10603986974) (lf 3959840787) (lf 3959840787)) (node (lf 8707854109071898083468) (lf 8855401038958056620110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2072813) (lf 7969741125347505913888) (lf 2072813) (lf 2072813))) (node (node (lf 10671579279) (lf 3473785) (lf 10671579279) (lf 10671579279)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 46734814781461) (lf 1153002877862707212) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 7010609516003201613862) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 286731) (lf 8121147495) (lf 1153025970023153712) (lf 286731)) (node (lf 88521290481808) (lf 8926461959) (lf 88521290481808) (lf 88521290481808)) (node (lf 4094124077) (lf 126458065109076) (lf 4094124077) (lf 4094124077)) (node (lf 134704470204565) (lf 8117414146134136815628) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1384601) (lf 3227907) (lf 1153040265822011472) (lf 1384601)) (node (lf 3020251147) (lf 810742494416699397) (lf 3020251147) (lf 3020251147)) (node (lf 1597507) (lf 1134993975838441502) (lf 1597507) (lf 1597507)) (node (lf 53332555767885) (lf 1153040261392826382) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 14027071633) (lf 3359023) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155279) (lf 1135019265209892940) (lf 105015240155279) (lf 105015240155279)) (node (lf 5167996995) (lf 102262634922038) (lf 5167996995) (lf 5167996995)) (node (lf 62129454243913) (lf 8117423158830949711894) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12416393365) (lf 3178841) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447573) (lf 98967723868206) (lf 103916265447573) (lf 103916265447573)) (node (lf 13893165199) (lf 936826794463068174) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 7674692299359418548256) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1335443) (lf 13872496543863466164280) (lf 7969849224932702535736) (lf 1335443)) (node (lf 99517413499043) (lf 1105974) (lf 99517413499043) (lf 99517413499043)) (node (lf 138551150198956) (lf 15436021862) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564384967) (lf 7010438366023221690382) (lf 14564384967) (lf 14564384967))) (node (node (lf 13624270987) (lf 3260685) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 918829990421299246) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289283) (lf 1144008871808598060) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114521807) (lf 1153009475469443092) (lf 17114521807) (lf 17114521807))) (node (node (lf 12013756563) (lf 3522871) (lf 12013756563) (lf 12013756563)) (node (lf 26941189365801) (lf 116556286296071) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132727140421) (lf 7600977394952135344186) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007725) (lf 1153009475872096282) (lf 1007725) (lf 1007725))) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (node (lf 34638307581975) (lf 113261777895476) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178595533) (lf 855785090914435128) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363505) (lf 8560181050895361425440) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 319495) (lf 141304224653501) (lf 7674701321951836094524) (lf 319495)) (node (lf 88859811120685952419553286) (lf 1089632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 34638576082975) (lf 9371729702649489375262) (lf 34638576082975) (lf 34638576082975)) (node (lf 66526426882133) (lf 7305631307199385174030) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1171471) (lf 3211543) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 1080962874132037637) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 927837187193028654) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 6789095455934860443670) (lf 811043) (lf 811043))) (node (node (lf 954862087049461892) (lf 3547567) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833297) (lf 138547391594616) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306960662733) (lf 927853679867445324) (lf 130306960662733) (lf 130306960662733)) (node (lf 130857723052202) (lf 1153040262198132762) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 105014166282395) (lf 3482023) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639529) (lf 16107044918) (lf 8120639529) (lf 8120639529)) (node (lf 1745107) (lf 972891875365814352) (lf 1745107) (lf 1745107)) (node (lf 958563) (lf 1153022670682914852) (lf 958563) (lf 958563)))) (node (node (node (lf 335897) (lf 141304358953151) (lf 1153030369009254462) (lf 335897)) (node (lf 7046832169) (lf 17046741118) (lf 7046832169) (lf 7046832169)) (node (lf 1144019321196232862) (lf 7600977379558972555294) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 119311374647496) (lf 7674674275065304383502) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 3288473615) (lf 3326241) (lf 3288473615) (lf 3288473615)) (node (lf 26941189349391) (lf 126452763508790) (lf 26941189349391) (lf 26941189349391)) (node (lf 7047028805) (lf 9371783757939645825076) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 6936723451720333836310) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253401) (lf 3359055) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 138549069316126) (lf 12550824099) (lf 12550824099)) (node (lf 12322920481182758551622) (lf 9371981930616901648462) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484269) (lf 6936768493214165762080) (lf 16980484269) (lf 16980484269))) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559979) (lf 117661435084876) (lf 105016045559979) (lf 105016045559979)) (node (lf 51132995510293) (lf 6936696424625011425292) (lf 51132995510293) (lf 51132995510293)) (node (lf 135256306499762) (lf 6936804530807277813808) (lf 135256306499762) (lf 135256306499762))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523800663) (lf 8117504237917893689392) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 10604306462) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 139652204838996) (lf 68723570860077) (lf 68723570860077)) (node (lf 9002984002601856041108) (lf 1153035863212032012) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 1138699) (lf 3514795) (lf 1153049062720471132) (lf 1138699)) (node (lf 11745468587) (lf 918828890909671468) (lf 11745468587) (lf 11745468587)) (node (lf 13624713411) (lf 783720899605282860) (lf 13624713411) (lf 13624713411)) (node (lf 12839492374438441812044) (lf 6789077440436839301140) (lf 12839492374438441812044) (lf 12839492374438441812044))) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 113258623926350) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980291) (lf 113256140750902) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642281) (lf 8117504223624242528278) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14564139161) (lf 3293529) (lf 14564139161) (lf 14564139161)) (node (lf 103915996881045) (lf 113261375242286) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 846764697520144416) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 1153024869437767712) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1089541) (lf 13872496542763149099064) (lf 1153029269094957112) (lf 1089541)) (node (lf 11611218085) (lf 12483354682) (lf 11611218085) (lf 11611218085)) (node (lf 4228341807) (lf 138554572243056) (lf 4228341807) (lf 4228341807)) (node (lf 119311441649815) (lf 1153003977508569102) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 42334217707533) (lf 3211535) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350157) (lf 1080959577006932014) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758963909) (lf 918829986595913774) (lf 13758963909) (lf 13758963909)) (node (lf 139652339712158) (lf 7010591491709087449108) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 46732801122323) (lf 3359035) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719377) (lf 117656804655190) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947140) (lf 8855364999165921312826) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 7010591495007622332442) (lf 909355) (lf 909355))) (node (node (lf 18144022421519) (lf 3260777) (lf 18144022421519) (lf 18144022421519)) (node (lf 93696104730988573316399126) (lf 126455917625396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178579145) (lf 140749837197368) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 8560226086891635212320) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1368199) (lf 1153060609204256988) (lf 1153025970828460092) (lf 1368199)) (node (lf 1035920284480454790) (lf 15436144742) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216672815) (lf 9297969747952281223198) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426882121) (lf 7674584203072756809742) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 81605370723237347941498886) (lf 3326231) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304007577741) (lf 1135006071070359604) (lf 130304007577741) (lf 130304007577741)) (node (lf 7896134315035445444742) (lf 963865985822670894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443580581) (lf 8117261029244364079126) (lf 16443580581) (lf 16443580581))) (node (node (lf 47832447049751) (lf 3227973) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080961229026295952) (lf 95668115193886) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 121509793800333) (lf 963882476886474828) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 6789140497428692369440) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (node (lf 12416614568) (lf 112162668904506) (lf 12416614568) (lf 12416614568)) (node (lf 14430134467) (lf 140751984681048) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 7674728330355460833316) (lf 974931) (lf 974931)))) (node (node (node (lf 1106053) (lf 17114783935) (lf 8117540274411494113342) (lf 1106053)) (node (lf 12416524455) (lf 86870344515614) (lf 12416524455) (lf 12416524455)) (node (lf 4228325425) (lf 7896161313535881281566) (lf 4228325425) (lf 4228325425)) (node (lf 119311374549144) (lf 7969840194643703595022) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 5435957261) (lf 3260709) (lf 5435957261) (lf 5435957261)) (node (lf 34637770743823) (lf 138547525812278) (lf 34637770743823) (lf 34637770743823)) (node (lf 13490512069) (lf 7896161325630509187124) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 1153018271696814102) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5972893719) (lf 3490127) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286613) (lf 11543167020) (lf 33538930286613) (lf 33538930286613)) (node (lf 12322920480632667160590) (lf 9371909876321398472788) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 8117360113933724549152) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214846489) (lf 3441021) (lf 2214846489) (lf 2214846489)) (node (lf 103916399583387) (lf 138552156323916) (lf 103916399583387) (lf 103916399583387)) (node (lf 102762974726246480931749908) (lf 1153009474932572172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131061) (lf 7969822198936891752496) (lf 8121131061) (lf 8121131061)))))) (node (node (node (node (node (lf 155653) (lf 16980549845) (lf 7674692308155511570480) (lf 155653)) (node (lf 6509830169) (lf 3383707) (lf 6509830169) (lf 6509830169)) (node (lf 855787295844221098) (lf 126457662455886) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 134705007239381) (lf 7674638245168773726220) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 1187973) (lf 141304291885296) (lf 1153042464039993412) (lf 1187973)) (node (lf 12416589993) (lf 954849991481524254) (lf 12416589993) (lf 12416589993)) (node (lf 4094042145) (lf 8855401012569777553438) (lf 4094042145) (lf 4094042145)) (node (lf 14832787611) (lf 1153025967741452302) (lf 14832787611) (lf 14832787611))) (node (node (lf 10805715087) (lf 3227943) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 1135009369605242938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564270277) (lf 1135006070466150452) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365787996358) (lf 1153022669743390742) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 5972959257) (lf 3375445) (lf 5972959257) (lf 5972959257)) (node (lf 93091568007182266614972436) (lf 117659287601196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 114912858267791) (lf 1144031961552781398) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 7674674284960909033504) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1138823) (lf 17114783975) (lf 1153049059767681072) (lf 1138823)) (node (lf 801734203301724323) (lf 11678048302) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 103916399665325) (lf 138552827412566) (lf 103916399665325) (lf 103916399665325)) (node (lf 48934106488855) (lf 7010429358823966933006) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1812062219) (lf 3227913) (lf 1812062219) (lf 1812062219)) (node (lf 12550791339) (lf 1035922481221517356) (lf 12550791339) (lf 12550791339)) (node (lf 1613893) (lf 837764095133827116) (lf 1613893) (lf 1613893)) (node (lf 138553297895628) (lf 6493974571253223391252) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 1135020364855738446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197963) (lf 1080981565829988406) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 1153049058022850582) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671579283) (lf 3408225) (lf 10671579283) (lf 10671579283)) (node (lf 9002857884217955877012) (lf 131953073193006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412305) (lf 846767996055027750) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 8117423164328507850784) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1155205) (lf 14020088513050675347548) (lf 1153035866164822072) (lf 1155205)) (node (lf 30239724216359) (lf 13825531982) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341879) (lf 6641602572536254922782) (lf 8523341879) (lf 8523341879)) (node (lf 16577650887) (lf 7674539167076483022862) (lf 16577650887) (lf 16577650887))) (node (node (lf 112711552835723) (lf 3178773) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 918833288956182580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 47834057990211) (lf 7527109347266800336942) (lf 47834057990211) (lf 47834057990211)) (node (lf 1585320401323098192) (lf 7674701299961603538964) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10182981059645284720644) (lf 3522875) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7583703081) (lf 8926462048) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082829) (lf 9298122885732774887482) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 7674701303260138422298) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 34636696870927) (lf 3457387) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825655849) (lf 12482723894) (lf 3825655849) (lf 3825655849)) (node (lf 1080978823360118928) (lf 936852083230507068) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9445818464107210014928) (lf 1153049058693939232) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 139269) (lf 2089087) (lf 8117504244514963456060) (lf 139269)) (node (lf 3288670247) (lf 983047) (lf 3288670247) (lf 3288670247)) (node (lf 140200551866527) (lf 1134993975837900830) (lf 140200551866527) (lf 140200551866527)) (node (lf 66526963769417) (lf 1153012773601722382) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 7600770206283894702214) (lf 3359007) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 113258623778870) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 954862082686631988) (lf 1646665) (lf 1646665)) (node (lf 134156258181284) (lf 7010483406417541988374) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 118207768879251) (lf 3211591) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 113260301500446) (lf 3959873587) (lf 3959873587)) (node (lf 8707800064226900869260) (lf 9372026965513663807564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980517101) (lf 6789149504627947126816) (lf 16980517101) (lf 16980517101))) (node (node (lf 105014032031895) (lf 3408249) (lf 105014032031895) (lf 105014032031895)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 51133264076883) (lf 1152999579327774732) (lf 51133264076883) (lf 51133264076883)) (node (lf 111830139851395718072385586) (lf 6936804525309719674918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))))) (node (node (node (node (lf 286727) (lf 16443416757) (lf 7674701315354766327856) (lf 286727)) (node (lf 88521290481808) (lf 3506559) (lf 88521290481808) (lf 88521290481808)) (node (lf 855786745484361882) (lf 139651802185806) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 134704738771093) (lf 7674674273965792755724) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1253521) (lf 17249042672) (lf 1153042464174211142) (lf 1253521)) (node (lf 3154485291) (lf 1134993976442454046) (lf 3154485291) (lf 3154485291)) (node (lf 1441185969645944864) (lf 1134993975838244894) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1663131) (lf 7969930266636251168782) (lf 1663131) (lf 1663131))) (node (node (lf 11879456909) (lf 3375405) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155303) (lf 112159112298572) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638143177) (lf 1144013269855305780) (lf 15638143177) (lf 15638143177)) (node (lf 1108016365720617126) (lf 7305766419586253045782) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12416393367) (lf 3424599) (lf 12416393367) (lf 12416393367)) (node (lf 103915996995733) (lf 11543707692) (lf 103915996995733) (lf 103915996995733)) (node (lf 13893198023) (lf 1144052852273938528) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 1153022670414479392) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1204363) (lf 66528306077785) (lf 8117414170323392626744) (lf 1204363)) (node (lf 10773132748219717271556) (lf 442373) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 103916332548268) (lf 983136) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564384979) (lf 5903633721598635327502) (lf 14564384979) (lf 14564384979))) (node (node (lf 13624254603) (lf 3178765) (lf 13624254603) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 1135001673023848492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11953832472922519257092) (lf 963864884700430380) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2089167) (lf 7674566191972782178324) (lf 2089167) (lf 2089167))) (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1035944471454072916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388921869) (lf 139646433230902) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110232232) (lf 7674566195271317061658) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12550627475) (lf 3514795) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 12080037940) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553310987325458780586000) (lf 140749300523056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312604388730732592) (lf 1153029267484344352) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1105927) (lf 114852565098911132447113276) (lf 1153042463234687032) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 14362001415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 7600842271570151194654) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076770979996205891734) (lf 6789122473134578204686) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 7527046280383705464964) (lf 3293461) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 954862086109429812) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821732469624815622) (lf 7600977388355065577518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401054597152) (lf 1153049057888632852) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 810731505810817156) (lf 3440961) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524526737) (lf 1135033558995271782) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301381) (lf 1135009369001230394) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 1153030366593335322) (lf 1958091) (lf 1958091))) (node (node (lf 10551816850933027094542) (lf 3408241) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 3825639465) (lf 14362001462) (lf 3825639465) (lf 3825639465)) (node (lf 5839167571) (lf 140750105632828) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464106941382832) (lf 1153018272636338212) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 204817) (lf 1720444884832075838) (lf 8560280145480326545468) (lf 204817)) (node (lf 3825541157) (lf 16912449543) (lf 3825541157) (lf 3825541157)) (node (lf 139650796044446) (lf 837756400163045406) (lf 139650796044446) (lf 139650796044446)) (node (lf 103972048137830297449857048) (lf 1153018271159943182) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 1187857) (lf 3211553) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 117656670355510) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028807) (lf 1144013269854765108) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 8117288050842128351254) (lf 1892455) (lf 1892455))) (node (node (lf 963853893275631750) (lf 3342663) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550840499) (lf 126454441230366) (lf 12550840499) (lf 12550840499)) (node (lf 1695823) (lf 1035941170838765646) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 8560036935707285307424) (lf 1941709) (lf 1941709))) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550600218) (lf 139650460008506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133264076869) (lf 1153003977374351372) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023635) (lf 8560136018197622521894) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 548875) (lf 8121147479) (lf 1153029268558086192) (lf 548875)) (node (lf 10805772432) (lf 10603446277) (lf 10805772432) (lf 10805772432)) (node (lf 8389107771) (lf 131955623329876) (lf 8389107771) (lf 8389107771)) (node (lf 9003002018649834406084) (lf 1153024868095590412) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1646745) (lf 3260675) (lf 1153042464845299792) (lf 1646745)) (node (lf 3959808043) (lf 810742494416699399) (lf 3959808043) (lf 3959808043)) (node (lf 4765294659) (lf 6641611587432091074604) (lf 4765294659) (lf 4765294659)) (node (lf 68725987057749) (lf 1153042460416114702) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 14027202705) (lf 3408175) (lf 14027202705) (lf 14027202705)) (node (lf 131404458762415) (lf 1144026464464650316) (lf 131404458762415) (lf 131404458762415)) (node (lf 5167996939) (lf 1135009369000722486) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755017) (lf 1153025968278323222) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14563877013) (lf 3211609) (lf 14563877013) (lf 14563877013)) (node (lf 101716973625493) (lf 11677384750) (lf 101716973625493) (lf 101716973625493)) (node (lf 131405532684431) (lf 846758100450377748) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 7969840204539308245024) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597587) (lf 13872496543863466033208) (lf 8117423177522647384120) (lf 1597587)) (node (lf 11611185315) (lf 12482723845) (lf 11611185315) (lf 11611185315)) (node (lf 138551150149804) (lf 138553901154406) (lf 138551150149804) (lf 138551150149804)) (node (lf 16577667287) (lf 7674521152677973508110) (lf 16577667287) (lf 16577667287))) (node (node (lf 11476885643) (lf 3293453) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 927837189676056622) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758931139) (lf 9298194935630231552044) (lf 13758931139) (lf 13758931139)) (node (lf 14430101663) (lf 7674638249566820237332) (lf 14430101663) (lf 14430101663))) (node (node (lf 14161240211) (lf 3211577) (lf 14161240211) (lf 14161240211)) (node (lf 3288719405) (lf 1135023663256404052) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 918836585008037946) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 7969786158045244817434) (lf 893003) (lf 893003))) (node (node (lf 18144022454295) (lf 3178857) (lf 18144022454295) (lf 18144022454295)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858316945) (lf 972878681226281016) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507191877809) (lf 1153030366995988512) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 581639) (lf 141304224522429) (lf 7969849227131725791292) (lf 581639)) (node (lf 127005338427555) (lf 786439) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705583) (lf 810734797969588254) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287348809) (lf 7674566188674247294990) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 43433863667727) (lf 3227927) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 1080962875541815348) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211393151171) (lf 954858784957300782) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906709701) (lf 7010456384819777716246) (lf 15906709701) (lf 15906709701))) (node (node (lf 954862087250813060) (lf 3424579) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 797232803100295312) (lf 139646903238776) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510062301325) (lf 927853681478058060) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1153042461221421082) (lf 1941613) (lf 1941613))) (node (node (lf 10805829787) (lf 3506545) (lf 10805829787) (lf 10805829787)) (node (lf 8120639513) (lf 983094) (lf 8120639513) (lf 8120639513)) (node (lf 14295916739) (lf 972891876976427088) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 7010609514903689986084) (lf 958547) (lf 958547)))) (node (node (node (lf 598041) (lf 17249067247) (lf 7969930293024530235454) (lf 598041)) (node (lf 7046897705) (lf 17046683655) (lf 7046897705) (lf 7046897705)) (node (lf 4228358201) (lf 918821191845249054) (lf 4228358201) (lf 4228358201)) (node (lf 977398781112287384) (lf 7969822180245194080270) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 5435957263) (lf 3178789) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994343) (lf 131950321729590) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973352521) (lf 9371864822732938641460) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 1153012774138593302) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1677910037) (lf 3408207) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 139648580960286) (lf 12550824083) (lf 12550824083)) (node (lf 100949364581849158054887438) (lf 1080977168320561230) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906480301) (lf 7010555469509138186272) (lf 15906480301) (lf 15906480301))) (node (node (lf 12819095695) (lf 3375485) (lf 12819095695) (lf 12819095695)) (node (lf 105016045559963) (lf 13690994764) (lf 105016045559963) (lf 105016045559963)) (node (lf 102762974726248130400632900) (lf 7010483400919983849484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 7010591507102250238000) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1138821) (lf 8523800631) (lf 1153035865627951152) (lf 1138821)) (node (lf 11476967587) (lf 11543085061) (lf 11476967587) (lf 11476967587)) (node (lf 4094074925) (lf 14362083414) (lf 4094074925) (lf 4094074925)) (node (lf 9003002017000365523092) (lf 1153042460281896972) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 11611234467) (lf 954857687928700972) (lf 11611234467) (lf 11611234467)) (node (lf 14161584323) (lf 9297942734051098345516) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 7010438369321756573716) (lf 14832804045) (lf 14832804045))) (node (node (lf 1812111379) (lf 3244337) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904783) (lf 1080977169192976462) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679563) (lf 1080977167783411766) (lf 1679563) (lf 1679563)) (node (lf 13282160193960348811304) (lf 1153035863883120662) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1269787) (lf 3342681) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 116559910174766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412365) (lf 972865487086747680) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 7231979448788838760480) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 106501) (lf 1024123) (lf 7674737348549831868472) (lf 106501)) (node (lf 12148088997) (lf 13691297868) (lf 12148088997) (lf 12148088997)) (node (lf 4228341791) (lf 139654083887216) (lf 4228341791) (lf 4228341791)) (node (lf 135804250415255) (lf 5903651735997144842254) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 9887652990688889487364) (lf 3244303) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 1135002772535476270) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295867589) (lf 95663954509870) (lf 14295867589) (lf 14295867589)) (node (lf 53332555800657) (lf 7674674278363839266836) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 46732801155093) (lf 3391803) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 117655797940229) (lf 7583703087) (lf 7583703087)) (node (lf 100344827885064449117683724) (lf 927843785873408058) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811083) (lf 7674674281662374150170) (lf 811083) (lf 811083))) (node (node (lf 34636831121431) (lf 3309929) (lf 34636831121431) (lf 34636831121431)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 132505178579089) (lf 140749837393976) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 1153035864554209312) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1630343) (lf 1153060609204256956) (lf 1153029269363392572) (lf 1630343)) (node (lf 1035923583082487942) (lf 16107217008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 69823216672799) (lf 9371756724247253647390) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287332425) (lf 1153011674090078222) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 81605370723245044590043142) (lf 3162395) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 1135006071204577332) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486430125394151096454) (lf 1080959575597514798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15637979301) (lf 1153006177068728342) (lf 15637979301) (lf 15637979301))) (node (node (lf 84022336846697872777953286) (lf 3260741) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961228892078224) (lf 98966650126366) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130305886822541) (lf 8855401037858544992332) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 6936714450018637217824) (lf 8389501005) (lf 8389501005))) (node (node (lf 105014166282383) (lf 3424627) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416614552) (lf 113262180548666) (lf 12416614552) (lf 12416614552)) (node (lf 14430134419) (lf 140751984877656) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 1153035864822644772) (lf 974899) (lf 974899)))) (node (node (node (lf 1187975) (lf 17114718399) (lf 1153040264614051902) (lf 1187975)) (node (lf 15637749927) (lf 86870478733342) (lf 15637749927) (lf 15637749927)) (node (lf 4228325409) (lf 954849988864278558) (lf 4228325409) (lf 4228325409)) (node (lf 119311240331416) (lf 8117414147233648443406) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 3288604689) (lf 3309861) (lf 3288604689) (lf 3288604689)) (node (lf 34637770711055) (lf 139646903238710) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399367) (lf 954862085102796852) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 6936804516513626652694) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214797333) (lf 3211601) (lf 2214797333) (lf 2214797333)) (node (lf 31339638464533) (lf 102266124582956) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858300615) (lf 9372026969911710318676) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 8560081971703559094304) (lf 7584211023) (lf 7584211023))) (node (node (lf 53328528793625) (lf 3473789) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911276715) (lf 139651667968076) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510599237843) (lf 7010501415318493364236) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389566549) (lf 8117396151526836600880) (lf 8389566549) (lf 8389566549)))))) (node (node (node (node (node (lf 286725) (lf 16980549813) (lf 7969840213335401267248) (lf 286725)) (node (lf 6509830161) (lf 3408255) (lf 6509830161) (lf 6509830161)) (node (lf 855787295844221082) (lf 131955220676686) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510599237781) (lf 1153018271025725452) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 1253509) (lf 17249059068) (lf 1153049061109858372) (lf 1253509)) (node (lf 15637815465) (lf 963857190736281630) (lf 15637815465) (lf 15637815465)) (node (lf 3825606689) (lf 963857189729648670) (lf 3825606689) (lf 3825606689)) (node (lf 14832722075) (lf 1153029266276384782) (lf 14832722075) (lf 14832722075))) (node (node (lf 11879456911) (lf 3260711) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510375) (lf 1144016568860000314) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 1144013269855109172) (lf 15638012101) (lf 15638012101)) (node (lf 1108016365787996326) (lf 7010609507207108591638) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5973155865) (lf 3391829) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740197) (lf 11543511084) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730831) (lf 1144031961552978006) (lf 16040730831) (lf 16040730831)) (node (lf 8523735119) (lf 7969822190140798730272) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1204359) (lf 17114783959) (lf 7010609525898806263864) (lf 1204359)) (node (lf 1351717) (lf 12080021509) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (node (lf 12618104419557713788998) (lf 8117234003248553295886) (lf 12618104419557713788998) (lf 12618104419557713788998))) (node (node (lf 9597722763) (lf 3260681) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 1080958476085460997) (lf 11745452171) (lf 11745452171)) (node (lf 42336097181763) (lf 918828888426643500) (lf 42336097181763) (lf 42336097181763)) (node (lf 1761487) (lf 6789122476433113088020) (lf 1761487) (lf 1761487))) (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 963886877416013908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663171) (lf 117655797940278) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 6493974574551758274586) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 102815008776331) (lf 3440993) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857885867424645268) (lf 11677925422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 936839988602601510) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 8560145022098342395936) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1220741) (lf 14020088513050675347516) (lf 8117540271112959230008) (lf 1220741)) (node (lf 56628003282983) (lf 14228168788) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228243487) (lf 774706003769131038) (lf 4228243487) (lf 4228243487)) (node (lf 14430036119) (lf 7969687072256372719630) (lf 14430036119) (lf 14430036119))) (node (node (lf 112711552868493) (lf 3195157) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 918833289090400308) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687948871) (lf 837765194645454894) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944727638820388896) (lf 7674728321559367811092) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703057) (lf 8053850119) (lf 7583703057) (lf 7583703057)) (node (lf 121509793849541) (lf 1080966172667281466) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958125) (lf 7969849208440028119066) (lf 1958125) (lf 1958125))) (node (node (lf 34636696838159) (lf 3506539) (lf 34636696838159) (lf 34636696838159)) (node (lf 3825655833) (lf 13690830902) (lf 3825655833) (lf 3825655833)) (node (lf 1080978823360086160) (lf 972880880249536572) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464107210014896) (lf 7674593222366639472676) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 204805) (lf 1720444884832141422) (lf 1153035866433257532) (lf 204805)) (node (lf 3825541159) (lf 1106040) (lf 3825541159) (lf 3825541159)) (node (lf 140200551768223) (lf 1144001175226859550) (lf 140200551768223) (lf 140200551768223)) (node (lf 103971162662587912732344344) (lf 7010555459613533536270) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 7600842263877932630150) (lf 3490079) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 113258757996598) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528773) (lf 963869282075590708) (lf 4899528773) (lf 4899528773)) (node (lf 129757942939812) (lf 7305631311597431685142) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 116558836432926) (lf 3691405347) (lf 3691405347)) (node (lf 8707854109071898132620) (lf 954876377143345230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 6936723457217891975200) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (node (lf 48933972369429) (lf 5903624713299868942348) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 8560118003799113007142) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 548871) (lf 2023543) (lf 7969849220534656024624) (lf 548871)) (node (lf 10805821592) (lf 3539327) (lf 10805821592) (lf 10805821592)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (node (lf 121510330671253) (lf 1153022669072302092) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1384593) (lf 3162371) (lf 1153049061244076102) (lf 1384593)) (node (lf 3020251171) (lf 1134993976576671774) (lf 3020251171) (lf 3020251171)) (node (lf 1441185969377509408) (lf 1144001175227203614) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 120960373571738) (lf 8117504219226196017166) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 14026940557) (lf 3391789) (lf 14026940557) (lf 14026940557)) (node (lf 97318524477583) (lf 1080976069681348684) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 9372080995515052818484) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 7674701301061115166742) (lf 1908841) (lf 1908841))) (node (node (lf 14563877015) (lf 3473751) (lf 14563877015) (lf 14563877015)) (node (lf 99517816152213) (lf 138550008840236) (lf 99517816152213) (lf 99517816152213)) (node (lf 13893197967) (lf 846753702403866636) (lf 13893197967) (lf 13893197967)) (node (lf 17114734831) (lf 7010609512704666730528) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1335435) (lf 66527500640313) (lf 1153024871048380472) (lf 1335435)) (node (lf 10773132750418740527108) (lf 1089590) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1135011022429913260) (lf 16912449632) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 119311441748167) (lf 6493929531958414721038) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 10403045515) (lf 3195149) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 95666437537838) (lf 1417261) (lf 1417261)) (node (lf 11953868501719538221060) (lf 8855401020266358947884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1695903) (lf 7969714097152671875092) (lf 1695903) (lf 1695903))) (node (node (lf 12013723795) (lf 3424567) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 1080980467727859796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 138546787582006) (lf 42336231399437) (lf 42336231399437)) (node (lf 909421) (lf 7969714100451206758426) (lf 909421) (lf 909421))) (node (node (lf 12550627467) (lf 3359079) (lf 12550627467) (lf 12550627467)) (node (lf 34638307680279) (lf 102266661453876) (lf 34638307680279) (lf 34638307680279)) (node (lf 101553901283135817486237712) (lf 846777891659677752) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363561) (lf 7674737335355692335136) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 122887) (lf 141304224719037) (lf 7231979464182001549372) (lf 122887)) (node (lf 88859811084653856798556166) (lf 14362402902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 783713203023888414) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777753) (lf 6936696425724523053070) (lf 1777753) (lf 1777753))) (node (node (lf 918828891447050372) (lf 3326229) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 98962489376773) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768226848774) (lf 918829987938271278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 5903651740395191353366) (lf 843875) (lf 843875))) (node (node (lf 954846693886673028) (lf 3473729) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030849709) (lf 1135039056419192944) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323589) (lf 1144016568390189114) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 7969930273233320935450) (lf 1958059) (lf 1958059))) (node (node (lf 88521357615255) (lf 3441009) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639541) (lf 786486) (lf 8120639541) (lf 8120639541)) (node (lf 5839151171) (lf 140750105829436) (lf 5839151171) (lf 5839151171)) (node (lf 9445818463007429755056) (lf 7010591500505180471332) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 335889) (lf 14093884496544902529086) (lf 1153042463503122492) (lf 335889)) (node (lf 7046766629) (lf 16912539772) (lf 7046766629) (lf 7046766629)) (node (lf 1144019321196232862) (lf 9297996769550045495326) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 119311441764553) (lf 6936804512115580141582) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1140973581) (lf 3244321) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 6442893319) (lf 1433647) (lf 1433647)) (node (lf 5436416069) (lf 837768493180338228) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 8560009908611962896406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 963857191877664902) (lf 3391821) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170915) (lf 131951999451166) (lf 12148170915) (lf 12148170915)) (node (lf 44535523139599) (lf 1080977167783559246) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941677) (lf 1153012774809681952) (lf 1941677) (lf 1941677))) (node (node (lf 105014031999119) (lf 3539321) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124557991190806554) (lf 113263388508236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133264076821) (lf 6493974566855176880140) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023603) (lf 1153024869840420902) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 286739) (lf 8121147447) (lf 1153030368069730352) (lf 286739)) (node (lf 1335331) (lf 10604290078) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 14228062292) (lf 33539064504365) (lf 33539064504365)) (node (lf 8117540287063797563540) (lf 1153029266142167052) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1646761) (lf 3293443) (lf 1153049061915164752) (lf 1646761)) (node (lf 3959775267) (lf 94566925910060) (lf 3959775267) (lf 3959775267)) (node (lf 97322144410151951708749891) (lf 7822203208151649861676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 68725987057741) (lf 1153049057485979662) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 7674638256168252850316) (lf 3440943) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403519221903) (lf 954876379760590926) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302214723) (lf 1144016568389681206) (lf 5302214723) (lf 5302214723)) (node (lf 66527500754985) (lf 1153030366324899862) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12416458905) (lf 3227993) (lf 12416458905) (lf 12416458905)) (node (lf 134702591025317) (lf 102266258800686) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040714383) (lf 846759199962005526) (lf 16040714383) (lf 16040714383)) (node (lf 16040911055) (lf 8117414157129253093408) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1597603) (lf 113643491687329514818043960) (lf 1153025970560024632) (lf 1597603)) (node (lf 12148056227) (lf 12483338298) (lf 12148056227) (lf 12148056227)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 14564384919) (lf 7969669057857863204878) (lf 14564384919) (lf 14564384919))) (node (node (lf 13624369291) (lf 3326221) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350181) (lf 954858787440328750) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295802051) (lf 9298239971626505338924) (lf 14295802051) (lf 14295802051)) (node (lf 17114521759) (lf 1153018271562596372) (lf 17114521759) (lf 17114521759))) (node (node (lf 7748434236364146507923) (lf 3277113) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 1144030862511161428) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132727140365) (lf 8855355991966666555450) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 1153018271965249562) (lf 892971) (lf 892971))) (node (node (lf 18144022454287) (lf 3211625) (lf 18144022454287) (lf 18144022454287)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595529) (lf 972878682836893752) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 7969930276531855818784) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1171591) (lf 139104664395965) (lf 8117423179721670639676) (lf 1171591)) (node (lf 783718705347707014) (lf 1106016) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 69823216705567) (lf 6862999530218191224862) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526963769431) (lf 7969714093854136991758) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 81604190059559036492267526) (lf 3277079) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 98964972961844) (lf 103915728511117) (lf 103915728511117)) (node (lf 127007486173379) (lf 963865984212058158) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906709669) (lf 7674539171474529533974) (lf 15906709669) (lf 15906709669))) (node (node (lf 1237015) (lf 3178821) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 1144052852743716988) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 130306155323533) (lf 9371873843126332932172) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 1153049058291286042) (lf 8389533805) (lf 8389533805))) (node (node (lf 88521357582479) (lf 3539313) (lf 88521357582479) (lf 88521357582479)) (node (lf 94300641405253634983526424) (lf 16912449590) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14295916691) (lf 140751447810128) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 1153024869706203172) (lf 958515) (lf 958515)))) (node (node (node (lf 598057) (lf 141304358887615) (lf 8117504245614475083838) (lf 598057)) (node (lf 11342766245) (lf 17046757502) (lf 11342766245) (lf 11342766245)) (node (lf 4228358193) (lf 927828391100006430) (lf 4228358193) (lf 4228358193)) (node (lf 119311374647448) (lf 8117396132835138928654) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 2214731789) (lf 3195173) (lf 2214731789) (lf 2214731789)) (node (lf 26941189316623) (lf 8926462006) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047094345) (lf 927840485727911988) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 7010555464011580047382) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214797335) (lf 3440975) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 12322920481182758551566) (lf 9372026966613175435342) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 7674638256163890004000) (lf 1957999) (lf 1957999))) (node (node (lf 7010483411371519295630) (lf 3391869) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399648939) (lf 131955086458956) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762974726248130400632852) (lf 7674566187574735667212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389599349) (lf 7231952435987167510576) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1204357) (lf 7986798679) (lf 8117540266714912718896) (lf 1204357)) (node (lf 12013838499) (lf 11543814188) (lf 12013838499) (lf 12013838499)) (node (lf 8389107765) (lf 126458199326806) (lf 8389107765) (lf 8389107765)) (node (lf 9003002018649834291348) (lf 1153049057351761932) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 12550774955) (lf 94564442800133) (lf 12550774955) (lf 12550774955)) (node (lf 13624729795) (lf 7600869300864496861228) (lf 13624729795) (lf 13624729795)) (node (lf 16980353237) (lf 7969669061156398088212) (lf 16980353237) (lf 16980353237))) (node (node (lf 5570207763) (lf 3260721) (lf 5570207763) (lf 5570207763)) (node (lf 105015105872015) (lf 113258624122958) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 113257751363638) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757367775272) (lf 8117540252421261557782) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10404224882845061103626) (lf 3244381) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843434573) (lf 846766896543399972) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040714415) (lf 7305766425083811184672) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 172037) (lf 1040507) (lf 8117459206319666413624) (lf 172037)) (node (lf 12148121765) (lf 13691314252) (lf 12148121765) (lf 12148121765)) (node (lf 8523341883) (lf 16912449656) (lf 8523341883) (lf 8523341883)) (node (lf 14430134471) (lf 6493947546356924235790) (lf 14430134471) (lf 14430134471))) (node (node (lf 9887797105876965343236) (lf 3260687) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90671650296583557193433100) (lf 1144009971790233646) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7822338331541218279556) (lf 95665565122606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332555800609) (lf 1153022669609173012) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 10182836929063844724740) (lf 3440955) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3288703017) (lf 117656670634070) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114947084) (lf 9298086856935755857978) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 1153022670011826202) (lf 811051) (lf 811051))) (node (node (lf 34636831121423) (lf 3342697) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825655861) (lf 12080578612) (lf 3825655861) (lf 3825655861)) (node (lf 1080978823360118984) (lf 855787289937690684) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314353) (lf 8117540257918819696672) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 204807) (lf 1153060609204125884) (lf 8117459208518689669180) (lf 204807)) (node (lf 1035923583015338118) (lf 16107233392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69823216607263) (lf 837756396002263070) (lf 69823216607263) (lf 69823216607263)) (node (lf 66526963769429) (lf 7010510423617259749390) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 96217938927759) (lf 3195163) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884133) (lf 102263507337270) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 1135002771931267118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906414757) (lf 6493974572352735019030) (lf 15906414757) (lf 15906414757))) (node (node (lf 84023517438318590189256710) (lf 3293509) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 10603642910) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 1035940071327137868) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 7010501426313609642016) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805829775) (lf 3539315) (lf 10805829775) (lf 10805829775)) (node (lf 101716906541208) (lf 116560715481146) (lf 101716906541208) (lf 101716906541208)) (node (lf 1728707) (lf 5903597691702104670220) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 6789194543922755797030) (lf 811091) (lf 811091)))) (node (node (node (lf 1253511) (lf 1153061708850118846) (lf 1153042463637340222) (lf 1253511)) (node (lf 11879653541) (lf 837756401035460638) (lf 11879653541) (lf 11879653541)) (node (lf 4228259873) (lf 8855392005370522796062) (lf 4228259873) (lf 4228259873)) (node (lf 1810643) (lf 1153024868229808142) (lf 1810643) (lf 1810643))) (node (node (lf 5436088337) (lf 3326245) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169894) (lf 954865384510095418) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564270279) (lf 963869282746941492) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 7010591492808599076886) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410069) (lf 3244369) (lf 3825410069) (lf 3825410069)) (node (lf 33538661720085) (lf 112161729380396) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300559) (lf 1144030862041350228) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 1153018272367902752) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214846481) (lf 3506557) (lf 2214846481) (lf 2214846481)) (node (lf 105015911276699) (lf 116562057658446) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311307530437) (lf 7674584201973245181964) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566517) (lf 8560118009296671146032) (lf 8389566517) (lf 8389566517)))))) (node (node (node (node (node (lf 90119) (lf 2007253) (lf 8117414165925346115632) (lf 90119)) (node (lf 10625756950164884619280) (lf 3441023) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 855787295844155546) (lf 13825409102) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 134704738771141) (lf 6936804511016068513804) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 1384581) (lf 141304291885296) (lf 1153035867104346182) (lf 1384581)) (node (lf 15637881001) (lf 86870345056286) (lf 15637881001) (lf 15637881001)) (node (lf 1441185969646010416) (lf 9298122870339612098590) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1728715) (lf 8117459183229922230286) (lf 1728715) (lf 1728715))) (node (node (lf 14026940559) (lf 3309863) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155307) (lf 927853682350473292) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564335817) (lf 1080962874669400116) (lf 14564335817) (lf 14564335817)) (node (lf 1071984270166769830) (lf 7969840199041750106134) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10268893333) (lf 3424597) (lf 10268893333) (lf 10268893333)) (node (lf 101716973740181) (lf 126455380754476) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448463) (lf 1144046255204073568) (lf 14027448463) (lf 14027448463)) (node (lf 8523735087) (lf 8117396142730743578656) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1335431) (lf 16577781975) (lf 7674692312553558081592) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 12080685108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 15435874400) (lf 139100906021037) (lf 139100906021037)) (node (lf 12618104419557713788950) (lf 1153002877996924942) (lf 12618104419557713788950) (lf 12618104419557713788950))) (node (node (lf 10403029131) (lf 3293449) (lf 10403029131) (lf 10403029131)) (node (lf 12550758563) (lf 1080958477495304236) (lf 12550758563) (lf 12550758563)) (node (lf 46734412161093) (lf 918828890037256236) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089175) (lf 6936696429023057936404) (lf 2089175) (lf 2089175))) (node (node (lf 12013707411) (lf 3522869) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 116557158809684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663115) (lf 131948912312374) (lf 1663115) (lf 1663115)) (node (lf 16175145161) (lf 6789122479731647971354) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671579275) (lf 3473761) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930791) (lf 138550143057966) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395921) (lf 846773493613166640) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510795824) (lf 1153025968949411872) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1351813) (lf 14020088513050675216444) (lf 1153040264211398712) (lf 1351813)) (node (lf 30239724199971) (lf 14228185172) (lf 30239724199971) (lf 30239724199971)) (node (lf 8523341871) (lf 9297933719155262193694) (lf 8523341871) (lf 8523341871)) (node (lf 16577650839) (lf 1153006176531857422) (lf 16577650839) (lf 16577650839))) (node (node (lf 774698310208405636) (lf 3227925) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511147) (lf 927840488345157684) (lf 103915728511147) (lf 103915728511147)) (node (lf 98530627489893313900199942) (lf 9297996778346138517550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401323098144) (lf 1153029266679037972) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 117110136283283) (lf 3375425) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 138547391594592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 112713566560397) (lf 1135009369001033786) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 8117423161029972967450) (lf 1941707) (lf 1941707))) (node (node (lf 10551816850933027127318) (lf 3285391) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8120639543) (lf 13825065014) (lf 8120639543) (lf 8120639543)) (node (lf 1080978823225868432) (lf 990895278759051324) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8892402629997261095088) (lf 7010555471708161441828) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 335877) (lf 14093884496544902529086) (lf 8117540273311982485564) (lf 335877)) (node (lf 7046766631) (lf 16912449541) (lf 7046766631) (lf 7046766631)) (node (lf 105015844126878) (lf 7600896314765679738910) (lf 105015844126878) (lf 105015844126878)) (node (lf 103972048106303450790821912) (lf 7674638246268285353998) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 7600842271574581174406) (lf 3522847) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709976289488486540) (lf 116557158711350) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416071) (lf 98962489393204) (lf 5436416071) (lf 5436416071)) (node (lf 134155989450916) (lf 7674566193072293806102) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 711652314142883974) (lf 3260743) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840803) (lf 117658348077086) (lf 3959840803) (lf 3959840803)) (node (lf 8707854107422429315212) (lf 963883576398102606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 7010510433512864399392) (lf 16175177901) (lf 16175177901))) (node (node (lf 105014032031887) (lf 3449251) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 12483231802) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995624981) (lf 7674512144379207122956) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007251) (lf 1153022670817132582) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 155659) (lf 8523817079) (lf 8117423173124600873008) (lf 155659)) (node (lf 10805821584) (lf 1105925) (lf 10805821584) (lf 10805821584)) (node (lf 4094124085) (lf 14227865684) (lf 4094124085) (lf 4094124085)) (node (lf 134705007206549) (lf 7010609501709550452748) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 1646737) (lf 3195139) (lf 8117540284307098763344) (lf 1646737)) (node (lf 3959791659) (lf 783720902088310828) (lf 3959791659) (lf 3959791659)) (node (lf 1441184869865881632) (lf 9372026940224896368670) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1810525) (lf 1153035863346249742) (lf 1810525) (lf 1810525))) (node (node (lf 11879587985) (lf 3457325) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221927) (lf 112159112495180) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 102261024309302) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 7969849206241004863510) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805780629) (lf 3539287) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447589) (lf 139649520484396) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040714439) (lf 846754801915494414) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 7305757417884556427296) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1597579) (lf 13872496543863466164312) (lf 7674701319752812838968) (lf 1597579)) (node (lf 10773132750418941878276) (lf 442375) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 138551150198964) (lf 17046683744) (lf 138551150198964) (lf 138551150198964)) (node (lf 119311441748119) (lf 6789077437138304417806) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 11476787339) (lf 3244301) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 95666571755566) (lf 26941055131661) (lf 26941055131661)) (node (lf 11953868503918561476612) (lf 1135001672419639340) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2089119) (lf 8560009907512451268628) (lf 2089119) (lf 2089119))) (node (node (lf 14161207443) (lf 3473719) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 116557159006292) (lf 1450033) (lf 1450033)) (node (lf 51132458688525) (lf 139646433427510) (lf 51132458688525) (lf 51132458688525)) (node (lf 893027) (lf 8117288053041151606810) (lf 893027) (lf 893027))) (node (node (lf 837756402512576650) (lf 3424615) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 101553901350691461164236816) (lf 846777893270290488) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419363537) (lf 8117459193125526880288) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 188423) (lf 141304224653533) (lf 7305766440476973973564) (lf 188423)) (node (lf 88859811120682653817520134) (lf 786437) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 9297942726354516951070) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287348821) (lf 7010483402019495477262) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 918828891648401540) (lf 3162391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059277) (lf 98962489376775) (lf 103915460059277) (lf 103915460059277)) (node (lf 98531217821735768159698950) (lf 8855355985369596788782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811075) (lf 6493947550754970746902) (lf 811075) (lf 811075))) (node (node (lf 7822230218758660702340) (lf 3522881) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833321) (lf 1144046255673950320) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724033677) (lf 7896134317226884448332) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 1153035864151556122) (lf 1663147) (lf 1663147))) (node (node (lf 88521357615247) (lf 3457393) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279119897) (lf 15435874358) (lf 66524279119897) (lf 66524279119897)) (node (lf 14430150867) (lf 972881979761164350) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 7231952429390097743908) (lf 974965) (lf 974965)))) (node (node (node (lf 598033) (lf 17249067255) (lf 1153049060572987452) (lf 598033)) (node (lf 3825606697) (lf 17046683653) (lf 3825606697) (lf 3825606697)) (node (lf 139650795946142) (lf 9371783745845017919518) (lf 139650795946142) (lf 139650795946142)) (node (lf 119311441764505) (lf 7010591488410552565774) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 2214731791) (lf 3277089) (lf 2214731791) (lf 2214731791)) (node (lf 26941189349415) (lf 9060483126) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973286981) (lf 837768494790950964) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 1153009475603660822) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 963857191810515078) (lf 3457357) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170899) (lf 10604183582) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 1144027563506270286) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 6789194540624220913696) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671546511) (lf 3187075) (lf 10671546511) (lf 10671546511)) (node (lf 105016045559987) (lf 116561923440716) (lf 105016045559987) (lf 105016045559987)) (node (lf 48933972254741) (lf 6789122472035066576908) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1153025969352065062) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 548899) (lf 8523800679) (lf 7969930285327948841008) (lf 548899)) (node (lf 2617548835) (lf 10603446279) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 138552693194836) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003002018649834406036) (lf 1153030365653811212) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7379454317793767374980) (lf 3416479) (lf 1153042465382170712) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 837764097616855084) (lf 3959775243) (lf 3959775243)) (node (lf 13356277955) (lf 7895990184446622285868) (lf 13356277955) (lf 13356277955)) (node (lf 68725718556749) (lf 5903633724897170210836) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1204243) (lf 3457327) (lf 1204243) (lf 1204243)) (node (lf 105015105904807) (lf 963883579015348302) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893214411) (lf 112156629106742) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 7969930271034297679894) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14563942553) (lf 3277145) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025301) (lf 112161863598126) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781587041621250719886) (lf 846761398985261082) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911023) (lf 8560136014899087638560) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7158066364012550996100) (lf 13872496543862660726840) (lf 7674728341350577111096) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 12482723847) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341815) (lf 16107110512) (lf 4228341815) (lf 4228341815)) (node (lf 135804250415303) (lf 8117243010447808053262) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1155085) (lf 3162383) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 95666572099630) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 837765192095285294) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114456223) (lf 6936804515414115024916) (lf 17114456223) (lf 17114456223))) (node (node (lf 1220629) (lf 3309881) (lf 1220629) (lf 1220629)) (node (lf 3288719401) (lf 117654187327495) (lf 3288719401) (lf 3288719401)) (node (lf 51132458639373) (lf 927843784262795322) (lf 51132458639373) (lf 51132458639373)) (node (lf 909411) (lf 6936804518712649908250) (lf 909411) (lf 909411))) (node (node (lf 34636831121435) (lf 3228009) (lf 34636831121435) (lf 34636831121435)) (node (lf 93696104730989123407757334) (lf 12080382004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595473) (lf 990893079735795768) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347121) (lf 8117504229121800667168) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1237127) (lf 139104127525053) (lf 8560145037491505184828) (lf 1237127)) (node (lf 8486285992611741450374) (lf 15435874309) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638307647519) (lf 810734802398773278) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332287348761) (lf 1153009475066789902) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 81605370651179753903570950) (lf 3293463) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 98964099989511) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023109831) (lf 8855401021365870575662) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580613) (lf 7969687076654419230742) (lf 16443580613) (lf 16443580613))) (node (node (lf 30238650327059) (lf 3195205) (lf 30238650327059) (lf 30238650327059)) (node (lf 1080961229026328720) (lf 94568603549726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130306960629957) (lf 954875277631717452) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 6493992592248802672672) (lf 7584194637) (lf 7584194637))) (node (node (lf 105014166282391) (lf 3359091) (lf 105014166282391) (lf 105014166282391)) (node (lf 101716906541208) (lf 17046683702) (lf 101716906541208) (lf 101716906541208)) (node (lf 1761491) (lf 140751448006736) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 7674701308757696561188) (lf 974947) (lf 974947)))) (node (node (node (lf 79791760605869320014184452) (lf 17249067199) (lf 1153035866567475262) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 810734803405406238) (lf 11879653543) (lf 11879653543)) (node (lf 4228358177) (lf 9371873817837565493278) (lf 4228358177) (lf 4228358177)) (node (lf 977398781112287384) (lf 1153022669206519822) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 3288473613) (lf 3227941) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994319) (lf 138547391594550) (lf 34637904994319) (lf 34637904994319)) (node (lf 7047159881) (lf 927840487338524724) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 7969786155846221561878) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3825410071) (lf 3457359) (lf 3825410071) (lf 3825410071)) (node (lf 29140480991253) (lf 98967589650476) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920481182758518798) (lf 963886876543598676) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211047) (lf 7969786161343779700768) (lf 7584211047) (lf 7584211047))) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (node (lf 103916399648923) (lf 13691191372) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974708232082422267924) (lf 7969714092754625363980) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 7674674293757002055728) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1335429) (lf 7986798647) (lf 1153040263674527792) (lf 1335429)) (node (lf 11476983971) (lf 11543830572) (lf 11476983971) (lf 11476983971)) (node (lf 8389107757) (lf 131955757547606) (lf 8389107757) (lf 8389107757)) (node (lf 1761367) (lf 5534689832924518449166) (lf 1761367) (lf 1761367))) (node (node (lf 2885787659) (lf 3178761) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 94566926254124) (lf 11611234443) (lf 11611234443)) (node (lf 14161600707) (lf 810742497369554988) (lf 14161600707) (lf 14161600707)) (node (lf 16980353229) (lf 1153003977911222292) (lf 16980353229) (lf 16980353229))) (node (node (lf 1812127763) (lf 3309873) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 113258758340686) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893198019) (lf 116556286296118) (lf 13893198019) (lf 13893198019)) (node (lf 13282196226605859799080) (lf 1153040261929697302) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1270031589404983306) (lf 3318163) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9002857885867424759956) (lf 11677728814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412361) (lf 936838889090973732) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 7674701306558673305632) (lf 1974385) (lf 1974385)))) (node (node (node (lf 303109) (lf 1007675) (lf 7969930289725995352120) (lf 303109)) (node (lf 6641602578041397330052) (lf 13825064965) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 17046683768) (lf 4228309039) (lf 4228309039)) (node (lf 14430134423) (lf 6789095451536813932558) (lf 14430134423) (lf 14430134423))) (node (node (lf 81000834017446539126980612) (lf 3293455) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 98964972421172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 1135002771930923054) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 7010609506107596963860) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10182981044251920580612) (lf 3473723) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3288702993) (lf 117655797940231) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082885) (lf 954865382027067450) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007659) (lf 7969840201240773361690) (lf 1007659) (lf 1007659))) (node (node (lf 17044242358287) (lf 3359083) (lf 17044242358287) (lf 17044242358287)) (node (lf 31339772813353) (lf 138550545711156) (lf 31339772813353) (lf 31339772813353)) (node (lf 941365585509941392) (lf 882808887701962812) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132506789224625) (lf 1153040262600785952) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 335879) (lf 1153060608667254972) (lf 1153030368875036732) (lf 335879)) (node (lf 1384489) (lf 983045) (lf 1384489) (lf 1384489)) (node (lf 105015911243935) (lf 86867861487646) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332287332377) (lf 7674593210272011567118) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 113811198828687) (lf 3244315) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304812884109) (lf 102263641554998) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466157489772093574) (lf 9298239972726016966702) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16443285669) (lf 6789122477532624715798) (lf 16443285669) (lf 16443285669))) (node (node (lf 84023517546404981246148614) (lf 3342661) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 102265185058846) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1135019264605683788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 1153011675298037792) (lf 7315497005) (lf 7315497005))) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (node (lf 12416516248) (lf 117660227125306) (lf 12416516248) (lf 12416516248)) (node (lf 1728659) (lf 6936615359831718608908) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 8560081975002093977638) (lf 811059) (lf 811059)))) (node (node (node (lf 1384583) (lf 141304359002353) (lf 1153030369411907652) (lf 1384583)) (node (lf 12416524453) (lf 837756401169678366) (lf 12416524453) (lf 12416524453)) (node (lf 4094107697) (lf 954849990474891294) (lf 4094107697) (lf 4094107697)) (node (lf 1810635) (lf 7969849201842958352398) (lf 1810635) (lf 1810635))) (node (node (lf 5436219409) (lf 3162407) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 963872583764852794) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 963869284357554228) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 7674674279463350894614) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893717) (lf 3260753) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 113261241024556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448519) (lf 1080981565830070358) (lf 14027448519) (lf 14027448519)) (node (lf 8523735143) (lf 6936804522011184791584) (lf 8523735143) (lf 8523735143))) (node (node (lf 53328528793617) (lf 3539325) (lf 53328528793617) (lf 53328528793617)) (node (lf 105015911211163) (lf 117661569302606) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311307530389) (lf 1153011673955860492) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852433461) (lf 1153022671488221232) (lf 7852433461) (lf 7852433461)))))))
set_option maxRecDepth 524288 in
private def p41509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207431291630ddd48fe4f888aca47b065c91dc10f012d48e60888096a46f22b44f888d0a46b01dc114923391ea2282918c66b114b01dc4528996a45b48b4451522f932a48b64ef897ca4570dd41eb48f793be23da914c107012d489e8548486a44b066404b5223869a48863c88328a43f05dc0c286268c3b09a411346158c2a1f9c30e521d8d1a1d442ef85dd053e0a6c01b521b893e125c30952198eba107c424521786e60dc428e51918f36464290ac8230f2621f2909c83f089e26a28f4c82123d1456e34e915aa423043c108520f84021b228e7d1cf10f9262e4f3898a93831dec2ce8743138215c2906c9ab12f1482e0898096a41325444a15207925e26c64e889b0a2c320fc2279160a40b20fc1b1844d07cd2806500893910cf20f443387db07cd480e5018a0110c9480686f89f2a3ff20fc21b9160a3fb044c2e391fb812a0d6a8fcc1d3041947de42d87e9080547d63ac9174a3e727dc4d1518788c21e6c3a8868b0a4e14948c3840aa3e327cc4b8ca0312e145963669164a3df11248e351ed902e1dfc43251eb820a038a8c3c371230d47a60ac83b8a3cf131437751e58fd20dc430984b1006d478e84d91e185060f828efc78710d547762d88596a3b7107c8ecc3330915475e2828096a317146c2e8869b0d194286107840921420dc48c551d58ec6222246dc9ef11b5474e4528076841f1d3c15382a9041d27064e089f712e524de4cf8936875f0ebc181489d913a242a8e8c7650f85473e3f68402a39b1de443249c393861d0a8e5c767239314848cf51c79076206443451b7a36e100a44bc89713e947162ce87a6a3870a8c3a851c18fda102a8dfc4bb0abd148e291898a90d720f443551bd855206b420451bb8126082a8dcc78510d546de3f48860a36b20ec3ae841f066621248d9c48b236327d44fb8948a35f1e3c89849a9903621a244cc899135146b6095816ea3571a1443051a98ef2469e40d8864a34b06a420451939006185a33ac64f0c4d19c63ae919310c9174e33880930ce90d5e2e985d5006d0d561ab808d06a9468e3b38432a3431e1c41e881b08b2219a8cfc78f0ea1148e4f38a068a3f148c28f8036a33b20f4421919ba2da466641e88170efe219a379c6cd0de5465e3ca84d7104e1c2a8cac51722f5464e8b68848a323118443e518f84f609d437149bf913a26fc3a1518b86e6149c8c5518d816a06ac8c5c525006d147628e8519006d4626213877105c5461e1b98036a30b0d043d25183a2d2281a8c0c81910c925be4e8896ea2ff27d44fb89caa2fb429c4e4517b8ee644c28bcc77922ef20f4433517586821e9a8b9c8010ed21b8a8b8c59901a2165a8b7c76d226145b68ab8a00a2ab20f41459154a2d711fc1d9516993ce26ba8b3c29305f90f6e1ed8742a2cb13143795163936227444c65155888e0ccc436915505f945861b183e6a2bf0a4c1b183eca2bb172c3124865907a21928adc80310b1456640086e2a2af280c4f9491793a2245a8aac91713a228228a9c2550f2e09628a8c05904aa1e5c87c514f80ee24d4452c9c711490e9624b84da861f016437b830f04ad0e6e1cd87e9074945360878212a297016413b830b04a9031e02182d5018d4526462914793e223aa094c129024e1fc28a2c36b0805450e31586330fe14506047808b0c0e19da89fc0450322025a89ec6fd09fe445a24ec05b093a145c26c513b9f3a13ac7d251398b16127426c5137a26644d426f84dd0afe125c2af513589f213ec2af51338b16427a898c29d0ea144be0cc850b225144b63ca912b8a2e1d42887c299221d445e02c9116a253016413c8096a24f04940a55125835e448e1ff91218d161d4288fc1250322052a88ed0fd0192446e14c87732233146c3a8511784b200d426e51158c8618f43f8511389f615fc2e251118f76171a887c797064d443602d84ff012d3f0e7e187a11f75442e0219104a21321dc7be510790461fc2882c1250726052a881d0fd019244063b982e2a1ff0fcc0d750fd8086031a47ac9f111e943de02c90f6a1f309d487c50fb832a084287cc0590432096287bc259003e025a4b0c9ef12c143d606981c8a1e71da4400885aa1e320f440d845b10d943be2848096a1db43a442590eb93e6227449c89d707ce1cf43f150e98e5e1cd43f183e721cf276c4f3893ca1cb048c0a850e3811619ca0d3c5cb0c9e18920d1c1a3034e00da870c52509b5437e5018938a1bb20f41b1881b07da42fc43345c3a1921b0a2dec5bd011e170a86dd04d1c1e14cc82850d98b361b2286bc3bd091143561b583a2a1a7193c36150d18e922182867c8d313be22ea866c51b0d19432e3b7851b10c2253e3f3868c9137226c4a750c9a14e26820e3c159038d431e1b590c58d021022861c23d218312ec37450bb8ffa1d742108844a16b1744346493b907a42ec44e89f3216a24ec44b8a0510d221ac3e7872d108942d61f487d5216942fe50290bd93ee24ea85dc83d127228041f487db10d142e61b083e6a16f166c36150b587d61cd442250b38e1a20c21edc9f713810f661ed809107b142c63fa875b108942be32a8813215b1fe41e68832a1570ccc3c38447090e219c854c947214f280c50050a590062182851c8991415428634687ef0811083e34685dd0bbe00da106c20d0116083a84fc49d09c1427628784c50ae1426e045809106b5) (ReplayFast.packedGroup 6 0x4ac63b4915aa55f1a54956c75b10854aae3b58807255312ec37052a78ede1a7c42c49dd8b362772952c10701cd4a8e3b786a110b14a76088820aa52318c433c526791321b0a869c69321a5496e72b81bb1c71495e10086c6a49b04ac0b352418fee197441752198eb61a548ce51e78ee20d528f2c655105d461e142872aa2c70414073515f892e13728aac6010ced44de4468892a24b1944417511d907a4902888c37323c944160f59124a20700ec93350ed8546461a4e0c50f138119c641d8670a1d309fc1ee50dd907643b285cc055253942ae3669162a13b010c88e4a038086440a398c73121d127de41e90aa93e320748f349ef8f0e45524f3c5072221279602d913693bf113c86e49dd8f0242724ebc83d252125e6366897893a320fc85c49cf809e49324e3c6cd24b5271602c92568c3b00fc30e49c3907648624dec18b07ad26e6225915e935320f44d441538086054a4dbc19122090fae41f83ea827b00f409e46ef8d9a1bba116c03f045908a601f8228845700fc1154227807e089a257c041095d12ae02084aa8953010425444ad808212b205fc03b017d02ee01d80ba817b00ec05e40c1807603020afc04f02bd0576027815c82c3013c0b0415b809e056a0a0c03d0281035602680d481b3013406c40d7809a035a06dc04d01b50936028824c849f0144127424b80a2092a0a1c03d028508be01f822e84a30144128413f807a04fa264c0530991132e02984ca898f014c26344cf80a6133a266c053099921a641e88688de31b34378490d93ee24324b6c9f712d926164fb8984914f280c45349ad940626b24c4ca03131124a6501892891c7280c4714019938e00624adc9c712b524164e3890491f3271c47c48b1938e22c24d5c9c7137124764e3891c917b271c45e497f938e25fa4b3c9c712cd22464ef889092cb277c4db495993be2562481c9df1205234e4ef88d2918f277c463495193be2592498c9511261249e4a8892691cf254447348e5935623924ddc9d11385267e4e889ce892b279c24a498793ce2792492c9e71249257e4f38986928b25144af499b928a26f24c0c945133525ae4a2898092af25144b54953933e26ea48fc99f123d241e4cf890691f7267c47d488f93e2223a47fc9f112ad23764f888dc911b27bc44648a993de23fa3f1c9dd0fc5229e4eb87e28e8727143a1449592a6125203bc8a900ed22864538076913f228403b4893913e01da00cc8930031225644a80189123224400c488f911e00624a1c94312a228348bb51b9907a46e21f3c83f07cd0fb641f83ec87d320fc1f448439076210a425c83b1095212641d8848a16320ec85850e180b64382949c0552525451e02b9146a3d701548f552758eca49d2911c29924450c3e13b830ea2a309d48a8515380b2454a063c10b018d0e9602d83a4a3130a748c451ad80ae46b28c0c785230144ce02d9132a273016c89c511f808a447a89ec27b2279449e0229126a2170644885425580b2095212bc05904ad096602c825884bb016412e44dd80b61372270c05b09c1136e02d84da89b3016c26c44df80b6137a84fc05b213d096e02c825aa1971a7c86540cd80860332064c043019105460228150829b01140a6414b808a052a072c05501c903a602a80e8a1cb0114872416980ae05a20b5c05702d505be02b816e82db015c0b640e780aa039a070c05501c1038e02a80e28197010c06540cf8086033a0a7c045029d059e02b8166a54301140a9423f808e08fa25ec049097942ee41d90baa52b015494a526f8ece49ba6ffc2b9056a37fa94fc2011f4d4a4622e9290911b223400c529d81c202bc94dc0b10ea1337e03b813d118a228265ad023203e20b47ff4c9b996a0cec1a08c9a996b337c1998cb4a533137424f87f08bb70aa415387f10bb317642ed8036a52f3e6483286c120d1428e7cc902d090a40224bcc77f0de121b641e87850aea21b48518978a52b041c2be9292a1c315ec87052938162038a948c783102e21b2947c50f0b3615d2946ce8305ea3fba945c5cf0c314a260cb8212a50f2dc41008c2ca4eb1e3c2d887c8a3e7113c8b0894312a249d2500c6cd0f06207c50049f5a3e627d2942c70d0f89280612486f0927320ec500489d913a24e2422c83b1089243e4e8890ea5073f54760837b20594a0649689f8a4ff110c2238aaca4fb42a4244527b852647fa423c83b108d42e614990b8858f0b1c3a851578f161f12500c84522ae28024bbc9d112ed49e64ff889b090d466e41d919b108949de1b0837ea4eb28348cc5273a40e49b2938c28f082247fa937c043008e0d3414c82e4a4bb0ccc92e526d86be0ef41d9526b8e9a1f22934c917127d439e87387e29223280c488524fa49e01da933c077249e0302932c78d10f9498e3c58704a4c3437c4a3525f8d22434a92ec28b05f926be4d789e712e9496e3bf86ee9147277c451807691e32604103894511e148b69168076a46701dc9198226a4b3062c04b52578616095a92ac991119f27bc46749d993ee27643f15245840e49144695253932623164f888c4a4a301dc05d924fa47e2282926c11902b9451e0c68166915b451c456524b876a281c496c9e71259276e4f389db0fc5248e4fb8922a49323a445bc9ef116d491e1038995932a49164ef88eca48710f42218d12a483205c3bf864b097e21b48c186eea2c7)) (q (ReplayFast.packedGroup 6 0x20c2a1dcca3083e351aa1cc72d22ed50de87389d0a86b229c4f047db8fb60f9aa19c11f02b550c607880ef1ee950be0c8839107c150b605180d6a85703f40798e48a8530c7423754278f0e0a4c49c542583220e8aa11c5ed027d508608283112171507e049809507bd505e0469416a83b062c1ef541b8eba1fec42254199ef240743609018a82f022c1ef519d8fea4672a0ac29305fd457e27c915ea827261c5035411842e089aa07c40f08362deaa06c311020a0d4aa05c0490086158aa04d07b208e11e480f540790364e6a9ffc86b277f43243644d73883a211a473c8e70d1e35cc34e869f185230ec10093bf141622643648bf527fe166c3528c04a80b0daca01c409245a10126b9cd7311ce221a9fcc75d109135ce6148d7311ce4fe4347869d27fd500614e938727a14ffe1008c3b183e304c2249336a7f335cc3528c290d3e16f40d8820d04024fe29fec19325414fee14e8406a7f330149ea8bf4a70f1fa42044d73a7f230e461481b1041a19fc473868f04024fec6b986b9081a06c45e8845b27763e9c502846f07e2225c3ce9387109135ce352840d03622f4422d93bb1f4e2814505846f07de0fc444b88991092211c36487530fe61fd43a8911506423ecc72b856f1ae54fee34088e7040206c41068f9917a2116c7d3846f054610241b5841d17754fe64738c3aa53f110494f53f78b9617d29fac109019d4fce0c4816ca7e3040c07353ef827a4fb646288d0a7b31e543a84d078202033a667c78722ed239e0d88d070d3a1a7c340867f0d561a9c9d1820d17a21104473885310ee101c9ba8f2905520a8c77180e9131f06fc72748e783622f44106868f11ce1e6c151935d10ae1d42473c5bd274630a49ec8c05104205642208c130c9e19d44c7898b11ce26940e586c501a6166c66753d9a7da3eea9e5c44127b1341e4458c29187206c45e88441041a4e8c35386ab0cfa19fc7d3887910f611849e5869b0b7a3eec9f681591dde05b40b7818b06e63e2c3f883bd078e202c68353cb8d1e1a8c8bd93caa7db35a46adc59b1ab5262632789890ce94fae13691d2a383118415191c123214fa63fa8846a7cf101420387ed0e9a21f29f2c64f0d8d4f8e45888c8a7c30d8420783e8a7bf022c1ac53dd8546102a9ebd1d327ad4f6e4078868a7b3056441093c8a6bb11849ae53d7932e199a9eac59b1f754f4e1ec8f80a7a31dc4213885aa79f1d6c42453cd825605a24c4c6c7131226829e5d3a317122e8c8dac44523694f261de835f07694f1e50589fd10d621a439687cf108534d669c859b1a694f16212885aa787202c3f853c1811605329dfd3bb17a14ef63ca882709ae1c0a9ddc45b13514ee61af89daa76f11748ef53b5882e27429d9c80510b54ec640889daa75f1cd442553ad85320b9a9d5c29906514ea614c8750a74f08f41d150d7883a435a9d2c3c710654e8e1008c28a7430fdc3f851e9849247a29cfc51f0ea14e763ad939aa5872024961539b908645b4434539981860b9a9cbc8270fe14e5640486e0a7271d7442153918f0a43c29c7c18702cd4e3611e86e2a717092417e5207903e0924500920707654e261b58404a70f1d4c3a853858552101a9c1c70d0e094e062ab8750a187201c861537f8ffa211a9bec28f083248129bdc98710654de6069878905fd4dde0d981b71e1d4dd60b791ad025a10129b9c8a311754dc60698789251d4dbe0ac88210ceb172c33a536d8fea4aba9b5c74f05cd4da61b183e8a6cf06340b653658212158a9b1c27904b54d86046809104154d7e38686e2a6bb1e6c15191cea6b70ffc3a85359811e08429abc8070c2d4d561998486a6a7173c30b5351832a0f7a9a7c4b10c254d3644c89eaa697022c2e3534986d60e7a16ec2dd0ea14d1e0c48166a68b231444f5343847a1db43745341811619ea99fc42510c14cf6208828f07d54cee3ce8750a673261c49e53379032193c99ac86921921b1a999c3f308d544462e8918b0d3606b48885331853a100a997c36b0fe14cb63fd864f108e4cae4fa86c6a45b0a8c23745ada45a16b2994ca05112e210a993c0af01d14c9614e9144a64702a487e5319901e4c62990c7fb1032193c98fd3150d8d4c7622491b88937126c25e531b8eba107c4225319889221a298bc6550d8d148e2918626a62b268c4d08897214e4c4e42193118e5a2192987c20d1f4d4c0e38684bf0e051c2638187090e8a1e5c8c7930304a94c36326882ea61722844a9871aa61317443095307a2da2112982c21d047d4c0e10c86e2a603090425f870aa5ff125c26c52fd8d36174496092a90976142c33c81930c35499e34a92af0b36499c4fe52fba4020fa297cc793104613f42858702a5ef173c30952f583663c4a979c96325e323fc25552ef84f60952976c19107ad4bae1c3814aa5d31fec95752e78952251403b52e58ed2200442c52e384023eea970c9f1105e26b64d689e0a5bf080496ecfbf1f66188c77744b98ed612e437052b98ed24ae296dc0ad01c14b6644b89e2a5af09fc1ef52d582564b4e0c58166a5a3066433d52cf86520cac1508258a59b06440a552cb8546100a964c36107d14b1e05680e8a5531dac95452c58252052a961c23d07394b062e8869b0976184a95fc88f11714af60af92bb919e224a95cc8010dc146fe3b591bea56f1dbc42c52b5815a47aa959c0ad01c5) (q (ReplayFast.packedGroup 6 0x17842578ea909da3e7c0838e4f043a08fc156809b0b663e84269807300de138c05d88af118e04fc08c8ee30c7219e210ec09b002e3d742d98fa100de01d42718035042a086410e8f670fe20bd42fd862d1f46137429b86eb017a51d412644af802e3d7402385b31f42134c03784e311663ca404e94790c1218142ff860b1f363e8c27884e509da14dc7d28f9d1f3e02f4140805b115e025c4ac84af0df2522c3f8948d871a052aa3cc0171eba16cc7d084d309c651e47cd84f109ca3e947ce9483029a522e36c8128a8f3005c7ae85b31f42134c27194791f1a0e640a786db0dbe44ec09494838c6e19caa3cc0171eba134c23f8f8107264a82a3bc27504a922ce00b88b31eb912be2f084af0922136c2db872a9167134c02389b7224e3e041cc847f1f19005ea418f9b28f20adc00b94771d52523413d8f67042e16cc7d0806f00ea22cc3028fa30a6e522a459d4771d520adc269806f116602ec04e814d024a3ca2459d479056e005ca3b8ea9291a09ec7b3821700ea22caa41d479056e005ca3b8ea9291a09ec7b382170b663e8430484d300de01d4271814d254200cc0928375097a3ca41138529013a23dca41548d808a16cc7d084d309c6443404b8f9d004a13947cd94858c120532a41c8af017d51dea3b947aa90304f400780baa8ef0adc2f0948100e601bc008801528ed5206a3c84d3056e520c039948111925212a40c0752901520e039807504f60a1c7b38f81042e0dec0a1946d044d51e615b85b31f4201cc03780751f4a44ec2788f9b28f617843048ea928f222bc05d800f002204fc464948191f208a2a3cc5b31f4213c47cd86091d5217842698073118e04fc08b81191dc651a631c816a802f0adc2d98fa109a6138c00b8fa509ea13c47cf8f9b0cf6041c727809b28f1005ea418f9b09da3e7c0838e4f01360adc0379481011a520c7cd84ed1f3e041c7278017002a0adc03a8228802f026c2728f9d056e01bc03a80bb115e22ac47b8229042a005c10b8f670dfa51a2a43c61f0ce5520e15b806f00ea138ca41800f0022026c72781071f3e139c7ce8497290e12f4294948b845223dc45780c0a91304940a654878b663e84039806f0bc218243008ea91f4604fc29a88c911620302a42c14306ea0dec1ee8f80a907138c15b94790b663e84269867aa90323dca3ec8af017551e6037807528f2005405d88b3845223ec459547b8b663e8426984e30cf551e62d98fa100e601bc2f086091d5251de05d9471a7c604fa2d9c4f309d23e7c7ce9471020e393c2d9857f28f516ce2798f9f28e204346f981071c9e044c7b984ef1f3613a47ce849709ee3e9427185290b66136c37586fd1ece51f4a3c821728ed51f615b94778db63d72a38d47d1dc613bc7cd84e91f3a125c02d84f31f3e13dc7d284d300e601d427191d704f60a0414382851ece3d747c08f73042e0eaca3885290a9e14fc2a68df3056e51dc727858309b2136c30f86eb0dea093c3a88907015e235c07181b102c151de037807505ea026ca3b824aa8e3125c2bf9470a8f713dc7d284ef1f3613a47ce849709c61b6c7ae84f31f3e01d426d94710dd61bf408681131ece37cc7b9821705ea51eaa3fc11b027d51f627184f31f3e13a47ce84ef1f36125ca2e547b856e51be126946f045151e6037807505ea026c1269477817e51d691f8900a8bb15fc32284d889a7138c2698fa109d23e742798f9f011613dc7d2857f28b951ce05380c8a8e3136c39085c089af01cc03a822b28da050a269c075031a06640c98ee31f023aa426984d71f3e139c27684f51f3a3e6c7d2915f0dfa1bac7b383ab0db63d741bd82170456093ca37c8a911e551b647d88ca89af135c26985d2a8d70eac10b824ea8d301a4030888d042e09647b354678136035c05e945ba47e22e226bc4d728b615fc89d54658eda1d4416686e2a8c33aa4039806f0a52153c6f9809b027e4f8c05e545b89ae022c271945b0b8e12ec7cd84e50afe3e7226bc4d30116138c26b8f9f28c23e6c278945d1f49518e09e93ed02b9518627184d325fe44ec26b8f9f031a3b8c0c98ea9023206647c0807300de01d4a2f85290a9e37cc36d8f5d06f604f446488b111f202f4008822aa8bf022c2df44d789c6139c2768f9d25fe3e6a269c08b09c619bc26b84d30b7e3e7c27384ed1f3a3e6c24b84bc89af063477181931d5204640cc8f810122517c7cd946328ca3e7ca3085b10ad6187c039807509c6135c3958f9d0dd61b6c7ae837b027a230c464896111f2133c00b822aa8cb139c3188f9ca8c7517c7cd861f031a3b8c0c98ea9023206647c0807300ea138ca318f9f09ce13d47ce8fa5074a1bf436d8f671eba0eac10b837b02be08ac47d88d6a8c7022c27185c528b65186318913aa8bf022c04884e309e213942768fa51f3a3e7c26b945da8b6171226bc4d70b621caa269c4e328be134ca2e8f9e89a7138c27384ed09a63e72a2fc4e31f4a44ec27884d389a612f47cd545d8b8e516e3dd8fa681b3026c06c54598c0a0532a2bc11f033e057446988dea8ab18c426c5453813a02eca28c19f11b622aaa27c0a50202038a433d0a721be219aa26c83f289626ec49f8a0910cd512e3eb87df289345dca23d0bf07cd511628f93d8a8870d7c1de837ea8831fec3498846a87f06e40ba942d023e22ec469815ca3af01248eb543d930e) (ReplayFast.packedGroup 6 0x2e72745d2a917523a2c3538b9310422e72745d5452aaa2e7c9548ba90d562e642d086af16b22e743cf9503174a19549708ba11d1616f428d917b16ea3d34971c2010d953d363ac85a10ef6269c4cf91749d172e7c5ce8ba50caa4aa45d486ab173216843578b5925c621dcaab90731d1608347da4e8b836e06f47a692c71d15555e9548ba9173e16843cf92f928ca19e40cc93df04023dd47cf84791f054b8e5cf8b9d174a195484892f928ca4b8aaaad2a91752551435786ab173e2e642d0879310e62e745cc8ba1098a2d645cf820d04023ecc7dd84fb09bd4b863bd86cd0e1e4b82aa9c18b02d955464fd899f0f4555169549544aa9f225c422554d8d124282aa5c50f0ae153b62cc870d0f454aa65cf94ed25522e92aa4c76f2a8f1a7c43052a98ef22194502889725522e9c506889b140e261c504899f10c61e7ca81888921e61034213842516ea2e441a08759079a123c3d386c11065550e35090a4aa7f550ca9f95458d4e2ea2a9fc863100a54faaa1c8270bae1fc41b586a72a7d550634e90a4aa7f2e945d48b9317220f0422183d90d5254fc2379034aa7f2e945d4881b104e2e7ca81888910d2281c49689872a6e20c432e870d1736498c2e7880304821fc41ae83b2aa7b08341008eeea183201c860553b84fa0d4aa9cd50308464c6c5ba5537aa0620caa9ad0a72a0154ce1b78129074554c68bb873907cd54be492898713b60e042f28832aa5b20c4a95c987139954a61a082bea4ef0f3493b51858eb246121f2c73d07ca2762a93c2250dc55496390878b0f85548ea099176aa430d7c453551f8ef210f4a26551d887a0a3ca245515898a460450489770ae1540ea819514aa171aac2de55038ed2540c5d250ab898a42aaa81d50b17521fcc3fc8b912a062164430887f081a10942148ba3172a2dd41a08b932a370f1c21b92712a23498424355038fee540aa86c341090d542e3f99511174e2e943fb8b9b0ed254345d287f9172254445d3842508522e54a858b74aa331de43ab85a50f45545e14783e6aa2b54445d355138e1a0cbc3d255118fea2e92a87c4252a1b1a74430550b851e10f43fa8ba70ed21fdc5cd87d50fe61a74430840d2a130f9c9048a0d27b5541e32a88332a0b0f1c5c955038d3a2e6aa80c77929ff203c43254fd850e0f7a861c7732185071e22d81c6a9f71fb41ce54f789761dac37483990c3553c61b590d5073a06440a654d9847a1db417152a9a55253c2a1ed43d140d4aa63aa94d90ef2202c5d2880f0fea210c9578b9710ca2824503899f130e53dc38692a8a9f3173c33c54f78f461aec41754f5832e4a72a79c60d073553c67278b90a9df267c3d254ed90362e4aa75cb75053a4514a74c409198706a42374cb99986113c65c54e78ffa105c42254e5a1922192a71c1a9231553868be8864a9bf12ec30d54dd88262122a6cc75529b1536e2eb87f0a71b1db49c654d99736535e34987fb108553560df9466a9a70bec125449d89ba136424e93d8a9a305aca67c12f025a1fc2a66c0a5020243f4064944f01c2532e28b879d28f523064ab88c08ad31d143a585628ac315a43a3856091e303f447885aaa9930dc41538408a98f063c0a654c58dda0932a61c76d0dc553060c594bf84f20f72484c6ed049a13344ab8908a25712f43b5912aa97b00ec07c8892a977227ca5cc8c5027d52de3a4874f0ac952d60ca810323ad52ce1c9814ea963142c37487610e5552be40486e8a95b255c46c54ab9142247e48f8346a8df111c21c843f1a291c4602882170e2251ba257c4af11e522d62548945116952a639594a7812219e2a52c1130b8d528e0458678a943154c2e3549f821a17129efc09127bd52760ad949b802a092aa4cc1950425525e27f84dea92b1f943f58616a927065ca329491811e084aa47c7450e961592a3dc773275151e64a288cca8cb065c33c54618236514a91ad0df128e1222388c03f0e2248d289dc12b228d3e9608492889f3713ac4514f67822617147aec09506b1393e3aa87fd083a21124f3c771100a218231bc5430aaa1d42316c26b007e013c0bb91d28b6705fc08c862302bd15ee2fe86070fe1087628d8564802f005c7b9821d02263e7c27386371f39087600b8f73043a3e6c27884e509da3e947ce8f9f09a71efc889421d802e3dcc2698049043a3e7c27384f51f3a3e94142910c843b012400b8f730b663e8426984e3043a0a143df809700ae01547718e4f28f617843048ea9023251842e3421d8b663e8426984e30cf644ec00b8f7309c60124269805b012e09f47ae82771ece085c1418f810b6608747d044d78b06039210ec5e10c12135c75440178c6e3e742738f9f002e37cc2728f9b0a9e043410e85b31f42279c7d344d786f6135a257c8a9049908762718fa5227613d42788f9f1f3604342a78497097a201c2df85810af6519406740178b663e8426984e3043a005c89d86310ce5005e00b8f5d095e08742728f9d0b663e8426984e30c5a19da459c1310fe1087610e88b2a8eb046409f48b3a27618de2d98fa109a6138c33c862d8b6618c47d0421d900e005c7ae821d1f3a1394257421d8b663e8426984e3043a18dc33c421d89a616cc7d084e3043a18b445987f08c5b18b433c48b3802e3d741c483851f1a11fc7c0421d802e3d7410e84af8db63e6a10ec0171eba0a042698047221a)))) (q (q (ReplayFast.packedGroup 6 0x55d60ba815caae7256c46a557183320f82ab7c02b029555b61008b6caad721dc444556985020b92ab3c587289d55961a887c8a4e7207c21f8a01049249caab1ca271452025aab0ca211446025a1a7c34f050e1f12a50c191254151a6280810d0a9e171a9c6ca05217a0fa291dc10d2941445e08685be9d2322a44494e89869a1f12742c08d0425396e21b8d2a9c4f14243df8b458226171256bc80110c128463bc880f22ed2296404938c80c3013c0308e388cd7229433246498e8a1d2419444d192ce265a030c0511cc6014c7448ad70e021924a67806116523a42030c4d100a2398ca608e7700a63a2456b87010c92533c37e8e950dd6018402f882d0e3a26ac4cb8a110cd605aa59fc76d0dc12b5e0288e6300a63a2456b8259006208843248641222e05aa324c8070c912ca60c6946895af014473190f91cb6014c744809501222b5c748863909ba00cc0b54ad780a2398c13c8e7704f63a5404884d1105a2b5c1bd8e270dff048c0a544d180a63a2432280511cc6014c74486ff09a2062c0c691171cee3a4437e882d1d291bfe32483750bc2002402e84d1029219ac7138993118a0502268c4d10c92202c0288e6300a62ca4744466b8c92178402e80610312063472b8e910dfe19aa508c6490bc2014c744805d00c2187c31c86671d21134626880531d1213f427c80930c92202c30c85cf0baa05aa268c0930c92202c0298e890246134473b83871421134632480531d1213f404a8093011e202c268464980a63a2432286489663256c4cb4649a4763a440298e8900a2398c89e8e950c9205ac0c58e77105a2cc459f864f1689192632481231c4e202432480511cc6530473b882d16622b5c2f7837b1d0a1b7c72d523b80a63a240c684fd0ced19260288e6300a63a24324818d0c7213f4594c16b0066533c38084dc89a3014473180531d12134412c803104422846320816a89a33a440288e6300a63a2402b86fd0e023a54a67882d02d6284426880968c93192472b81891d22014473180531d12015cab086fd0e023a54a67816b02ce13440eb8e8316524d4473b8479105a39ac508923aaac3014473180531d1255840198031025a0964320809509b955860c480511cc6014c744816b02ce19040eb82211d060964594c27704f239ac23c8e768c933a440298e890dfe558459486418c8219243f8556180a2398cab082212ac6507473b5563890a11ec735914b1d05558613b82792abf39ac2428e76aabb23ac462813ca22f024c0489116966f09e412c4b299d222cdc5948651168954fe091818702d51bfe0288e6300a63a243608e8f09f615fca2e86452272137c01980350dfa1bfc0b580910116095488985bf0eca1f141828e8aaa73086411f52a390064a8aa9bc10b21f9100e1b882a70805543e38592ef0e05541637482810dc1332e2d285a1199544468c5869b222153ae3b982e8a22300841b587ef0fd24444258861b29cb064c89353c58216044c2b1536582224d929bdc65d101e53943634f4d82064b6a745c7b90f661d425d0c10f25112e6622189a9078e4dec5034b97903645da5c8d20313c12dd620e94408f9b3a2c5d18b97172220243e68ba70ec64f123e6c7cd173a3d345d48b91174a0dac5cc8a07130e2e845cd8b75173d2e864078b9f0cba53aa5ccc7cd173a3d345d48ba5101e4f6c43284490f0a2d643598b98972f2e5c7a68884972f2e5c5cd87cd173a2e7c5d2865d2a0a54fc5d055059e9a2ea45d2880f23da281c4c394ebaa0a54da5cbce8b17462e444058b97174e1d8ca874b979e9a2ea43e68b9d17220dacaad8ba123da281444b95032a724c6ca754b759016173ca818a05112e4db45cb90c30976450c5ba86130eba1a3c421555b904e26225c8cf4d2ab611bc5c8555b8f9a1aa45ce4b91973e2e445d283cd1e9a2ea45ac820d040211249e95507917a23827a6c7cd1e994f0e3b19337884a4eca4c4c5cf27851f364c48b590f9a1abc5d45141a60e21923e6c8190f9a21945038987173e2064a81950717491f364c48b590d5e2ea43c286ad17311f2e3e687450f9527c636689f0931306c430f89890d7214847458ba30f1e2ea440c8b9f1442288c2248201041a21a45028a0b112e22648a0955b172e1d949ad918b17364cdc347820f0ea1556e7458ba32a064abc5d3876326b62e9498b868f0d221a342e88b9aa28314847458ba30f1e540c5108a232ab245045cb92af174e1d8c3a89131174a0aa40668655262e37cc29a86caa28314847458ba30f1e187ca8187650b6245ec3a88b7505524c6c5d3869f174a1a342b2855f0caa0fe487e8fa1228221824c4cb9f03623a2c5d195031442288c3c686ab1732556c43f8877174e2e941069559102619541009267172e146c3b2955d13121a34963917b0ea22dd41fc841f1dc23e340e28e4c93132e7c5d286551026187c34786810d362e6c2e989891f420704796555d8a36187c0aa955d02d206ac8c5868d17361a3c4c4555d8122022c0c5818d1f423e148bd847906a63ddaaadc6ab17323a2c5d1878d173e06c430f8b932ab605bc0b680330062024c048818909b2095410084412aba21e43858ba1098a3ecaaaed2151f3a13145d0555b972605645cf81b12a7955663f7867d0d12083c2055557912e393aaaad31b22fe4612aa2c03104a91c461368710a55308047db4f4d8d4e) (q (ReplayFast.packedGroup 6 0xe5e0c892a1072e586ab48d69109795c4e27980ff11255c4608680ceae1f201c3734921881e2482b86c8ff13695c2e27d857f09bd13462688664ae1302540498255006205aab83c04f02f2228a9cad395047d5c161339703842e08a2b80c2a5063e4a6ab7fc6fd09b55bf608385872df707a495956f98f3a165aa11c11b02fe508ab7bc2732deb0614451561d8ece1f1a11bc14d254200acb0e823721f95bce02089591146003425456f182165abab77c0010006067ab76c11104255bae91f9692add304342a99472adcf06d4adf56e58e8a1d3417156e382224a22877c28521dd02d605a80b30ea1160637a858109b559d60869674a31f463c12c56e186da00dab6fc6f50ea15b7624b9454a8ef0864a3b56db892e5702b6cc5872daf041c2df56d58f1e145cb69c7650ea124861b089d112420e02b68c1ab006d48e60c49238acbb597425456cf904a4992b66c79b08ca21f2a8dc4112a355b2e184810521715b262878538ad8f0d0498d96c5a2fe1e9ab61c33b0f495b0627d84daad7f063c10456698c2a184c4059126a94757cc08f96688657023ca51432386561d3419156bd8efa0bfa56bc76915ad5aee8a2880521a15ae6506886aad6b1a342eb86b8ad535aa42af41c9ad6a0722b5bc189025f04bc9e6868c838f4eec0e396b591ca282ab59c02f006617740d7868cad630424b57c0a721f94b8640e865125c15ab63fa9140ad57303c34b8bf2ad531dcc87e8560ad4f1e2c38156a5a14e4602b51c19f11b6230aad8c1192b6151d60b99474ad430534aad814aad3f19140b4569da3a65a6e4cb8668ad3348fcb1d56978ec21b8ab04c8e1033d242607180e10ad60bb448448b389b2582426e4133826622cab4ac5352d27026cb4950c18ed64302742c0911d095a4e07680bcad231dac371568f892658e2b46c63701915a2e02084ed23a55a260d99456aaf703d404e957b01795a1e27e8096ad0b028cafc5683813a00ec07e81750366013c44988db033d5a060e195f8a8bb13eca2e567f83b2082aab3c1ef2acd59f627d858309b159ee2c881dd289d59e61ba83d8acef255c03b56758a9e0322b39d1d311de081aacec10d2b3959c62c3810701c559be27e8197252159b60df819ea49f52ec45785e1017a14a425e42eb813a03e4927963c85c30b843a482eaacd752b42655669a19e056a2d9c5ef092616ccab9d5730959599e0cb8588accb1bdc12b87910e55598e33394b9132559863758258acbf073ca66565d96621992b2dc4cb2bce12b2b2cc25922a61c0ab2bc6fd04b15576aae8206acab06641ef565389fe1372b28c1092c9f1564064564d8332592e2858676ac93042406456478c3e07640b65645821243f2b21c49709f212f2b20c54f0b7d58fe2818672ac7b03e429980bcac77027405e563989ce131ab1bc175036649140ae55cd850e025aad8c1732b9a56c2b1ac09b01da035ab19c7610f8958c62b585aaac5f13f426c562d83d25332b15c0a502020322b14d44f08be563ab13c281221958960918b28ac470a1c1f056218a0e19e2b0fc5370952004c05e4a03814e280a7cdc0531f35587600e8025012d586e094814c872b0e541c287f0ac33079489d56178a6e02f2b0ad4cf228d584eac59288ac23141c08885bea8ab141c2bf945492fb25f44bd88c7247e04f4b07c00f01795836029849325cd582e0a78387072e1fc2b04c7950e09581e1c892ccac0b05eca3f56038722447ab00c0a901561d42affc5072bfb063431a8672abf70bec06a553984ea54e2afcc56f01ad57de0df82f501a957d60468095019600bc25e55f3837e50b2a5dc03d297557c601e817f09e652eaaf7c4930dda132296dc1e725b552160929484817f026c29980beaacb1d9cab255ed90062172af5c10121f916260218109012d15f62be85890ea157a628385c6abcf23fc4b149d1881e10e44e855e588ca0952af1c7f51089219e21e828f10cd578640d8443077a489c8bb49e78852279a184c309062a1d429e6c1e52799577e311815cabbb046c1bd813c85870adc05f42bd857a1cd41614995840e265433255db807e05e402784f727d557660ba811f036649140ad5253827e494c332412f8c7e04bc0b455d78b1a4a4aa2cc19328b157562c884d8a1c7023c8715359832e4d64a3255d384c2085c11555d1850e09fc37155cf8b224acaae6d3ed027d572e2e285bf0eca159aae4c0af061203928a4c207229204faae3c4f90b224bfa877c11321dd57161868257005a0392ae1c04109de474aae0c5010a96183425e55bf81460352adecb7316be114c5ac55bb85c60ba408580c8a87f03bca1f55b99a5610dc6a455b7a14e21a2adac6052b410de61bc817d027956ce0b995b18232056aad7c8c9027d56b608080a501c156ae34e814cab53011c02182e8ab4f03d4ad2c09d0175568e0c986050cf552460499490ab43061c091814cab3f0774196559d8aa60322a12c3d9284a0f7a919c2172465566ea099198ab33565c44f54819146227c45788c52901565e4628142ab2b06441ef5593804601ec064559185060f7aac7c0a501c956360cc84fd0cf5562e046808b07c15626049809507c1561e0c792a0ab0b057492a8664ab07052c30b5581824a0542abfc0ed23a51bfe0c386feaafb03d404e81b3017655ee4568206aaf30f345db4921a1be2482abbc02b0191) (ReplayFast.packedGroup 6 0x36da892c7f722495dc6bb89184aa4f1fdca9357c38ef65f0abe4c79d0a421d42892c81322495f0e2ce87a2aefb426cac85775881e2f028a8c23d2f6200bcadd42e385325df4bbd915105c549de3bb870f2ee9248640e89da82770f3420797c3086e122424380fb102a0d843fb89d1124224f409d8925125a261c1039277076a5c9c41995db11dd4e0e48b899f05fa1e941209382af8f23ec44a57c58e1a2292111c36d04451c4632885f48bcb544420783610fee10dcbe19369090e24f41a28925125a261c93b838102761c421f2c40f06c20f3421d87f7102a5f0c24481b3076a24ac49890bd124627b48ff8381106617941f257c3902a103c1b083cd107e252c4a4952f217a1cf48ff552f8fee54ba388c8152e4e1c4493642238536088abe0c7470e9e0ba2bdfc3412a355ef61a0848aaf77011c02182e0af730904382452b8a561e9abd7d4af2f5e1b8abdbc9872e4d5ed62088b8caf6700bc01981aeaf634d0c45297af8a0a12f2bd6c5170ac9313ebd68c6d0872313abd6c43b088a331a9d3c809274d5eae24184751f4544663b29118a77320549dc5263904e498abd4c09101160d4abd3d797046246349ad57a58216032abd1c2832f43505c1a9579f8ec252babcec75f13755e6e1418352a05740a42f6902aa7bb0644a44532586be0e028e2c29d06d6108c2044d2d88464c92684c77b23891bc612486f099d333a468483bd1a5933a61e38ce89d6f11849ee415186e605441ec8eb6af3358040644ff3a04a3fcc2418f80af2f56ec05382e8af2b042c0675793913627b2868d0d108115e463be87a4af1f08d401b578d893212f2bc5c45f2eb55e2603b896b0b55549e40986511065342e386952699d733ac68583bd1a5d5e1e0c9814eaf0b025433b5783821a5ababc0c5990ac15dfe84d92109ff33fe423c847b1eed3fe67fc847d1f095df6173962b064533ae1e683c719d55dee173962b27555de63f783f70d19463ebbc918ea3d70c948f5832caef354e437d86e298a33144222844119813146628843f18c932fea82872b0dc1318e80284771eed26b6631843f0882313a378c8110eee1c3c37889ad1061318e6318445197d5dde3ac82c0aeeb4614a959726aee700ccb484ce9879a33a28c3c76d05a21b8c3748505230d5dc6a95882eaedf0f7c1d052e18fee4b82bb6c6e92a0a08fabb5c9b10de535de40788191aed5da6151845f08155d9e7098f412ecb029c0665763a30a5d864df89c8aebf1d9c3e4575d87660bf448b892ea9f71f94a7d575b854645120b4c12302d15d66aa9816d030e0e7ababc81b214e437c8bb873923fd5d5628d876526b55d4e506889b140e24b41e2848902ea0ed2ba8c52126b55d3e40787f51292251c44b90a728722112b61c77d2d855c9e40a9726a2f7146c8bd574d808e021c022808507be0e6aba5d4250739088e1188222a40b21149009204ae931d9c14e82e2a87b50f450857478ef2106c1a095e0ae8b106c5c05743882621144f990df087a206c8ff8739260d5c864f987392e415d0614c87670ea15cfe422973da2da4eea8d7c7670a4246ba0e4c78701a607248bb552daa5a1e92a8bc02d053656ea8fbc771053a47da983d30722ed4ed6a739201276910561b084152a2d582600c9608ae770f0440a8830a23b1b3488e53298eaa4ca2b95c7552e555ce62e79356acbb13bcb2e566382fe598ab06c4e52c19582e0c8960a9733203c5cc514982f64522996c69326594a6602d929893831d5c4e049439036250ab94c8092e512cc62748b30adef13dcb7b56c78eaa5b1ab61c7552d85528e0df94a290cf10444335637823e58dab40c0f32d0116ce27485b2ad5b203cb565683823e5a0aafbc0a32bed54560ef820ca9ab03b4a6a538f82464e3a39fc7852a290f9639f83e4a9ef2024a7b54b1850e52c2a54c50b2951553633e954ca8971cdca2552fd900e4bf2b98c3632e612e5e3bc8b96a473015c91c55dd82fa5772b42c0f32d090b0e07b82c2abf303ccafc55ef89e257bab32c27b2cc9577e0bc95de817f03cc05f56b38a4a5acaabec1752af9571608295c4869f1d9c1a7573782f604faa33c0ed28cd52d614394b4a98b099ca6254838a16520a8aac50322a912563678494ae2b0634b8a56ff89fe5bfa2c0c4ff0b015aee21296baae6b065cb105629820258a2a42c193290955c61439570acaf09ecb2b541184c25042ae7c1e92b9d52ce0c894b293e31e044f855258ec25492a00c4272801036607680d8a86303cca18542b81fe50aa960c807258125e640b8978939f05cc4e749c584ee27124dcc83f1371054e0c78152936f01144db4b958f9a2e52af5c0a52bd55cce0c79488ab930414ae44061809a0182ac7c1012b1d4d0e4049342aa871dbcaa152ff89f24bfa870c4fb21c1454610c9150874b13e41d251618f3a037c1964943889e250c8b05731851e113c1f3572f8e422222a88c40f06765442b96c41d067649e47275329a6522e5ab70c36f2dc15cae9838b96ae5308f49a1855929d55c9e1e38830a4ef1fe493b56b9a4125ae2b92c87f21e5494e0bf9252aa2310e4a8889d0a75b0d349d65723a41227fc4235721a1be0f9a25cc72709714ece21493b2ae3f590c381571d8e5a1cd4a24571b8a1619ea912c28324495c663cb8706ae2f09f411f4b3182f2124c31184ad1662199ab8ac63b02d5))) (q (ReplayFast.packedGroup 6 0x32aac59cbcd078e203c616974f311e5434243878518520cbc93a8c00b163498c61355478ede20142129546b15b62b45f058af8f0a45dac56c51b314e203c3fb843d179a0d8c2fa869f13ce60fc3f185c90d1a066c90990bf2f9517d621e87f7185a104c2fa58ab8ca22e623f1c83d0fc562a6b8e9742b14f5ca461758678b96619aadbd5b713c1619ec33985f907e42f4c2f55cbab961a32c07c5b1301e6162c52ccfd2a623502c51cd81263632aac4bc787312d62863bc8755260d627e5f09531176d35ce40787f70d1a1a3c4348a05112e30b46b98bb6b13b1e4488d5893b12611246344c4d88923132c4dc41b13ed54c621e880f107a0f341b0840f0e7a54bca25c93d28951f8e39e87e313b64824a25ca072a611cf639e944a989b111c62658998ef25ab2c4bc78519a16256209840f1a05624e21e843b1919470e3c891c2b12341a482d85ef1d81623e3ae841f260d5d063c89740b11b140c33d588b9cfa03bcaec58898826104465758878f0a4c1ab94d729310b1a9cc41c5e10ba655e41ec98418fee306c2e586511b6a36ccc2058818f36470ac1dcced3076343ac3fc83f2af20f643fb85cb0ca2204ca938db313c650d44ec836119cd61ce217902cb0cf278ca935729b0ce1a9cb94888b0d5e3c7ac27cd471a82172cc274f1f8bc2174c60d86511e3e2da2b94d7290d3e1dbc4028861084a2f82c2dc6af18d15ca6c39972930de61fc35783e30fee119c3539881189e10ecc2d58818bc2174cc3d907ab0ff1a9cc3c85e10ba60f8c218983f30ee61f63289068b0f7194460d4f5d811e3d72c3cc79b223561de69097bf19555ca6c3998672e52222ac3ac439201961cec338c28b0e333b49dc8d0eb0df2014953586da0625e8c8065867b0d61784c3386a70ba606c460d86511e3f2f341e38159208e554c78f584f90821fdc6a0865130a2613c20f8ca2b0d310745db586790fe30b43c6851b30d21a9cc33986cb00b6014205586d976e306c5f083cd2a4e278c44b90bb22de2e12c30c7f7176e306c1e685cb1026549cc3089e2b0d71abc5b458698d4e1e343fb8c1b30d22f84c3589f926362e146969755238961ae32887f7130e6192c34c6a730cf306c2e587f7300e2f32c32d3a51799618e1fc8750ae470a4cb9191feb0c342f441f840f06c210ecc2fd80113b1617639087c6b0b7320462f85cb300d5f5e21d83eaab9717742ef97d70ea1502e04480490086020cae5940ab0b31d942d897acb0af345c1e38ca5199a615620f9354b0a716c428b8562b0a3351c687884725b24e92c27c9851a52104c68749858fee4e944f189850be6128c9a1584d844a20049af50178d7e405ac25c79b2752109cc254c9986820cec64c584ba42e4b2ac23c3c7086e611c9d2584990ee07d2c23c9ed113612229f7c11902e64fbac22d2bb02b9610e35b8b5eb0531094c145339a6725f2ab94ca5114aa2f34bdf8b850852279c9a1823d2e5215642598299053e0b84b7093df2b224b0ac20cbcd30762eda99cd339274960fe2088b84b07760ec9d2583d832e0842c1dd52113c14b2e23092caaa432054a905435907e0d8c40a9435274960e63c987029b9f20fc21b8363102a4e946e79434a7531dc49d4579186765e42c1bd06110a6423ac1ac439081e0f3491a89d0aee31ddc38788112ee160ce40098318ed21ba2c16c33b305960be4f4882eaa230f34a88582d8efa1e9ac15c049008e1ba2bd7c20108821232bc7d78f2f5d60a6230975ab04f08042208488b04b040c85c53a5902a4e92968d58925a13bf60dc8efcafdb10dc2fac5f52fda211a388c5cb0e21608e1e38bd6b0431a5c5fd581f93f2261ca93581d886e5fb29d8c6cd2761606e328912530335fd42f9581784d252aa9aac43f26a960563c8846eb0271c844525811883a2f02c07d5eb0b2d603602d85d90c8204d2c05d601019902e614580b8b013590c3705807882620ec21b836310421cc48758844b00b0a742195803adc21fc2490c7fb1076172c49058018e7a1f7c1f357ff865e0b92bfec44117ad5fee205840706d610ca7fdd7d31ff55fe627a9672afef13d445157f58e1a128c37057f388de34b2bf8c2a308be101a8edc36b2ed10c06028804d06012476900931a8cc30d1c48e88d48beb104c3fd85f50cc21cd4af145f588261fec1e3881506c647fc330893d2bc6261c39885e3106502e63fd884713fe226c4fc895f13f6243c8ed8333090e0b041e883d32af602e42fa514fa29e0f529b9d42d03024dcabf7c3bd07015fb620987fb0cc15a2602c805b0e1550563a782e4920b092c48288d48bf30cec3be97d1282a06d424545f5840e557447785f52b8617e2330c9ff113627cc86f89f9130e24b41e3881506c65f2c8ff9527091220cc1da82970cc25a22bf5c8dd03395fa640a835f2a5d5f9e404932ea6f311149bc57d3afa6403aa86d31b23625432748c76d0dc90d961da83b706ca0144748824cafcb492410357e388f212147d157e1823604f29f7d3ef02b5557608d817b2ab95f7e01e80410bf15f76387881110615f6e3b586e4aa1b107ca86537389ea4dca490c6cd12415f664838894afaf0a941508036afab1674b6450e7907e0d8c938882121cd5f4e23d8f78afa310e414983ea8973202425c57cf8a3a157abe6d27126725c9abe5c43726d136de3fb8925130e54bc1c088330bda) (q (ReplayFast.packedGroup 6 0x54c421e873d198b2f346628c1aa05756044319893017210342f186a517c22e145f9902b180156063538c2eaa6302e42188be1179a2e1461797bf26f230a2a01c5e10ba61a8c6168c1b2d5656029dacc2d170a2da4b55875d08924e6a9c5c86712154de63b1887f10b133d641e957907b21fdc2f085d3314a172c328987f19e947ce1e6880f313540ae1478ca58ebe32926dac7f71a523484c0f92ac9b673fe48184d5f9b6a33d66d9983a996360acbc74c998bc634cc6a38697309d05461c487f08173326405c87f7179a30bcc558c1a8173054464c80b9196233d440291d506d6175c3548d5f2806209c3428b850fee2f346178c2708860f1c8cc877f1412281c48b89872fba30a43b491c3173e339e1458333271532c62f0902b0ba6339c81580b902a232643fb880523aa47cc6508cab315632c28f9c36b185e439cbc5880f179a2e7c1e389f6a1cf1a04a01502ba0563264abc83d91b5e36b45e68c2f176e110cbf48db0a057175c05c81511932357c40688270d522e1440291d506d6500c34287f7179a30bc6138443078e46644fb8a070f9a261cbee8c291e031da48e14c99970a178405c8151193233d481585d3305220141b58bcd173e306c1e38333087e1944c3684632eb22da40ac8f012f463bda815c5d7104a357a64ccb850bc21a9c2e98c9919cf0f64abc987b205132662f080b902a21a9c2e9982919320cccb92835519ce306a6b5c5e317e5357e1b588050fe10546c2b85e30bc21a8c0a8888520da345eb558c2c82a3178c05c8b850bc21a8c35385d31a2e17841b583d92af240ac0a84d178bc21a9c2e985e30d4602e43fb92cb1a2e306c3288c2d0d2e419a68cc3c7303d345ebbc8d5e99eb2edc20d8b8498bf1e1cc4740b997c22e1405c843d10c660fc14787f70bc61cf462f8cf50ebe32942f085d330f6414c2358d1706c61ab468c4d17887a203c3fb87e32896172c4c393a51a4133d668b8d59198b172c8734c5f851e02e4a98983f087a178c3fb8cc50ebe329462f86a519e9317e05c843d10c660fc62f88891aa24162693c8bd01a9317e62f80b9100a60fc3fb85e3198a1d8c6934d518d5211aa693c5e11a4e209cb8f4d27887a0a3c3af8ca50d4a34648f98d6a998b0a3c68b89432f9a1dfc3c28d509977011c02283a2994b1e14287944c98bf02e46938863110a317c2f18d331a8e1a5c2f0989498bf02e46938863110a10f482c85e30fee11ac62f8ca5195e32843ad974298bf218c44285e30fee178462f875f0d52174c83486511b025d0c6904c5f9abe345c3ae9742817302e46178cbb198a317c687844130b5317e21d84370d5e317a662ccc517c1339e3289004998b5c942f086a70ba63314328906910ee414a662d8771afd32eec1f8be0993317842e98cd50ca241a443f835519b6326480240b99a4e622405c8cbb0d4e56e265dc7f71976351c6a086970ca2614265dc5e10ba6178c21b8d291a421a5cc5340b9b112349cc518cbb01722214234905899771fdc6518d47198a343c34b92ad078e2bb68d898548173349c3fb8cbb15da1a5c3ad92ad01724ed44ff9579193e339c44d935495db32bc69483332a3502e61ba82930fee1a5c3ad92ad13f627cc48b90df23fe5f441f38aed19421f8419980b926f21aac68c4cbb8fee3374c0e8cbab14762243fb98a31a92362c695981d8d2e607495658a39a4e1fdcc518d470d2e614432886a71a81628ec51846531461a9c43b8f1eb1471fdc2f086a70ba6414c3288d811a426074c5158a78ca21a8c83352d1a5a240b2c4ac6a320d905a60c38168b113178c3fb8d331abe329498d89f321be49c468b587188862f3277ac443088e32ea732c447199d35767b98ef5037239926a8cd5d0e1a4ef46a8504b87b255e48255857b1722e12bf6d7e913f15c7e3c5971eaef71dc48c487bd0dc5475642e91d510c15de698d89ff1136615ab94c72127795c7e390971f0dc15b9606f8322ab03194484b543bb12a33b420e8d469a4f6224a1d4d0585321d9c1a6977a8bc71fdc2f097292dca0f64abc8d050ede146c34f85e3314e349c2068bcd2196217c22181a92b0222248e1846f20663ae42f68b989a4f629c407883d1a0a178c34f851b0ede5b94abc83d92e525fb42139779316e4f6c5038a0d1136121c5db8db706be3284c3883411a4d61c66738ca13136470c65d57ed8d3e146c3b790cb10be21840d488890fd2470cc5b846f204936c650389a88bc7341434f96e52af20f64b9487f7314e20f440797ed08862e644348651140e6294354846b1b6240cc2f189db06c661c2c3ed03510a640cabf6d6e519ce54c46874d05adca34146b9d86918593416c53880f1a0a5b941ec95792e5222146dc8dbb205a35cc221843322f61dd48bb8a072fd22eda6b9d8a70a363414b7283d92af25ca444297ed1a42175c3548c5f089240d41f98d729a0b5b94c4f8d04afdb178430f86510ba6411a682d7292dca1fdc6828d491a56362c20797ecadcb62b4aa398ad2e5261f420698b90a362e1414e87731a5a47140d4846f0ea20c4c11e96e4b173107c61658b7888611242238c5f316632eac5ad1c308dd62ce0d49768b0fb629c5e684432e522214c5398ad0fee62ccc3e8423170961f63fb98ad314e5ca444298b3179a0f1c1b585e1205a61f4a0193dd274e2e12c3ec5e103521aa48e285d330fa) (ReplayFast.packedGroup 6 0x61f495189430b7a161c23482890f3a0c9a566c6650cd626640028ad11543241cbee824c953b10343cf9779153a198640a844f06c61f8ca258987125a33541e39757274a5c9c1da83b3128e19541338121090e1224c13957501f6198254ed779081a205422783630fc6512c4c3892d2c522b342148aa1153a5e8a566c40d102a113c1b187e32896261c4969629159e2b34bd1c3c72eae4e94b9383b50766251c27b82670c4205e4243848901f619aa942c40d089e0d8c40a944b130e24b4492886307c65e8c1ba83c12e760e041bf972b07b220cc1da83b304ce085c32a92852ef2222481a846b0362273cbd8c8d72e9323ec1145285881a5e8c1e0844f06c62054a258925130e20ccb95865507020dd43f185c907c610acbd88739250a214cba457b186c6113ca25892d076a05cc4a19177052e281450690bd11364da4c139456a50b1d8c20697a306ea0f6494257a3aef258a4bc7979d88522e02bc7d62917655de6206976bae6248245069212ae9310344a187852c5220541f6852117f95cae2068815089e0d8c3f1944b130e24b4492962907825cec1c08833076a046427b862124a55c7e1f18430ac93197405c56298fee1034227881506c602e432e944b130e4e92942c44f10c60f8c1e39757206a278423497270f220d34942561d889e1e144a1874110d957161b1844f315156e614c8326ab03209c3cb87048e0f1e2c3834d178fee345aabcc76f0d3e217aa98c29d06a532c63b088091961549eb8e9306a9e31e749d44709904e1c22a24c78b104e1c843815439825a05ba9bec509222d212e20c937d2402212a661c78b198550d63bc972aa8171e4c41197b8a8071d94a014ced994642ec67654038092010cc29940a8e231fdc38853b58eaa210a9d7c1e526e94e76141913ea7230dac1d1812529e135b63bc87851ad94cbe02b805503e9412e3b0872120954c0ec4b88648e131b84b218708a3ef175c9cb51b7acee58e21f6c44f06c61a340cd83ed10d14276124893d125a0eca825d8090e0d40ae28787a3260615c278fc76310025c7a78ed4cf02dd36debb5898c9b6b42f444b93af07cd360ea2796fd0ac935fe0c5816a99871d846614d6b8a1216fa6b3c7792651357e29097409ab30a64a6c4d518a1e5e721f6d0bf07d9348638786ee9a2f172cc0d4d0f814e592267ec51b0d3e1a3267ac45508293356229878705265122662c0b5035d0cd619a87a499871c843e249bf8f12143c4df4c998e9a0b9a628c76705c93136a1c88428de712cc25045f58efe1bca2f2c453199d178e40986510b96262c4c3862526064492203c2772b890f96c1580968277040c07140b98bea0f64abc8cc50bea55e41f285e5027602e421385e3080e1a0e44490f2880f109c3b882e3080e500466191f6880f1dc421382e307b21aa42138771053a11bc8db829d08de083420386850ea21ec47f98c4d18a10b8e8d7829d23861e441a682e30a4e5d241739629213a0c9c08690f90f925cbcb0e45e587ca22142fa85e30bc21a8c68b904a87cb17d4c42413b82761a0c6a086510b9617d467683cd0bc2174c3fb83d91abd04ee2f086830ba617d409d8cf530fe360a09dc5e10d06174c2fa83d92af261fc6908cfd07ca3354c30813a87cb02e42f18d590bea33f421b840f19321dc415682992f92359c6a88d7f0b7a17942ce83e51a1e40ba6a8c5f510fe40d4c308d0f88ca320264cc83f0fee360464c898530025fb264cc7f7127a48244c389ff2a4e36044c2c69725591a0e35385f5313e30ba2fac0b90bea20143b889e70852216c4c28d2d238a06a43418685265e21c4c5a8888930b32642fa80b913ce1a3c5e68c1b0b9619444c24c9997c217d440280b908521dc442d86a71112178c3fb85e11b6e2f34617836319322e7c14c915099330f1c40a878722ee281c496898707665c9c12082490e1a62c2171c34d05c517d605c85e30fee17842fa8423238a06a410686a31a2e32642e991ad183635ac32890671f7a3c742408f1f1b6a22140ac986a9933471435181a9041a34b421a86a7110a30bc7e0880f17e64e7494345f58bc617843518d172056221468785d31932425c3288d210bea360a687d02b1b62178c3fb86a51aa234cc6a38d0f1a9234dc3ad88150886621a6a8c5e30bc21a8c81588851a2e36dc6a8907ca0571abc2f185e10d4602e4b5997b09a2f178468b4db7887a56e26d8cd2b17c124ee21e893a9a57104c6164d19a0d241bc416902c8e7b1d3c29285272b5200da05ccd191b6e34ac39e957907b202e42068bcd185e2edc2218815107a0d7c6dc952f1b6136de695873d2af20f6405c8433081a214c35286a9179a30bc5db8c0116d2205441e835f272236dc5034d2b8d4e346639e9882998b17842e9984081570334bb280ab0d193286b8897950f911cf605c85e30e7a10946508863110a500c39e85e30bc202e421286a90fee328440793b4994302e439e84252b022e143fb8c2d179a306c68c931a8e7b02e421888052ef234ac5f0880f017210343fb843d0e7a328465583630b961f8a39ec0b9081a10f439e87f7198934ae81580b9086254c44298be10bc2174c3fb8d2b194232ac2e586511bb250d2695cd2b078e49c449e89872a4e1abc6c14d2b8d5e34aabbcc0b908622014354902aae4b20943f8502b817210c420687f720563c7c4298be1170a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8ab8fc0a32e3d5e3ea678166990f1da4400865d0fee257c4c38c86aeeb128c38692b8aa07254c44a4dcf914e278c4c18c87b0324902405c7f7102a0d8c41f8c871b9e540c05c972b1016278c20984112e762e343538c230b962764366981318655d4e1008fbeadbf08047d05503aa06202c05c5503990e373c43f8763078e1784206885b100a0f6405c865d208e518e35385d29b9f001405c880b267202e4b9589eb1132202c208840d0cba0014bba8b8f100a279caa4868f17f6373c85b8c0a9bb30464a314dcf8172202c2088005171e19743fb85e107c61484a7884690d4a174c6e78c24990f0f1c3fb85e1102a0d8c41f95032dbe02e4445865d2e56202c4f084130d5e1a9c2e98dd9208e229ca0b90fb0b963efc1008c86ae930a4c1f356dfaa06001405c9339101534263ab8d08aba3001461d55038172202c206950321e5373e2e58dceaa07001421b80b91016103c20895030cba1fdc2f088770d5e1a9c10685d31f42373c10085cb16cd540e4449212a5f7104c97d8846a673104c6205213971e24645e0480b86c6205421b83c72e56278449483b513da226c4f190bd0cba1fdc4059827308e4ce41f38175052e515a405c7f730cd1cf61a6832681b713dc3354005a426281c4c394d9000a281485e92710e7a036c34e8b80800b036c0028ad68e7b036c00287710e7a202c3f987f70ff2216c5d98863111228244d88863114a1c34b9787bd1822356450095029017281c405898729b35cac05c480b940e261cb93870d114a202a88ec40f1765202e50389872e4e1c341e3873d01b61dc4492836322b208944058bb2a0970904ac0480b881e0dfa39ec0db0ee20014aa042238ee2200c42d90a5047a22949a1904b0f7a505ca6c82e1053e593a06dc2230826036a111ca05217a49c45c682232e92281c4c388a50e1a5c9c3fb8c168447281485e9271171a281c496844f06c620541e383b304825d2411183b502aa261c00288a50e1a20dc326873d18461954616473d8b9e4d0c02488a50e1a12d43b6823d101629b4ba995d1284a1fb41b796e1223a192c39e829f2dbe30cabbcd7c52e4d5d5e14d8254aea708f49a1876d218612d4961951707360dbcb70860d0e7a0a7cbcb868cae93001443183d9078e5cec442902cae77103c5df4b3f900e2cfab95c7f70cba4e92acfc1df2b3d3a263b387911d115c7e0df9456ac531e3c2cb561d8b421e9aac2c5a50eae1e9aaa5c7790f45544e28084bca9e71e5c88d53b38b36552a9cfc78b30b931364f189e1112e429c626537b8b321b0a986c807255612ec386930d0c254da63c7939ea61f05e4ac252bb80a2013c1dc52b18f465fd429d5285914a544ca6c485d900a2172887c7f92e75412e56b823d29e64d0a739c9872895388634e95ec993b1e149bd4c938a06186a621d7c704512b4611e82e0954b1e2c82549198ee24eca002c00510c6221420680db089e0f8c48c846b15274a1c98749198d5a06c4549840d089e0d8c40a8aa5289624b406d8cd5000a24645688785128645dc14b8a09140a28344bb90bd11364da40cd918b174e2fe41e39753251e0ed41d9848728ae0344120832f13ba443c6194ad1881a036c0028c08959f085cba44acd8caa1b0a552c005081a036c6164a9d89ee228a549c0052e3d2a461e383b4944b0a643c8834d06490376284922301ba16fa48cc0052c52103460b80db902a036a330d3450281036e3fa95c4800b218c06d888925620012257c88922b50016bbc96292f3a00143fc978e87db085c257822a81b70014206844f06c62054a25892d19aa58a4bbc8661144a1e3c06d8429078e0ecc1209757128e609c243832f1702540c5ab80df07d9036e512878f0cc25de43b1879f000a1fe43f9840d089e0d8c40a944b125a3354b1483d9078e5d5c1da83b3128e013c1209827090e1224197826302ea03ec1a3891b118e51d45d980db2a062d6c14c8a9c81b715ac1a38919116e036c1978a911926310ca5580df0cc60c9c7108e7305421824bb64a258cc25de43cf840d089e0d8c40a944b125a33545128429078e5d5c1da83b3128e013cc1384870912098c0ba80fb068e2dfc50d89190f0a52ac45b89430b3e0a5c06a961c944b1984bbc879f000a1fe4206844f06c62054a25892d19aa2a4c1e39757076a0ecc4a3804f0482121c244832f04c605d407d8bb12a0628943c8829915492a4e3cf844f06c62054a25892d19aa32745488c9315261e141e397570f22250c8bb83b3128e0a24ba98241090e1224197826301f62a9619394ab01a2167cb0e4aa1878e12221f6c32705120fb254ec0df064d1986bbc866108522e12330c0050ff22eda1f6c69d0ba214841f64005881a113c1b188152896261c496892510c60f8c3f185c9250a200c002837507825cec1c0837f2e560f6441983b50766099c09b811902e6085c32a864d0c2e1a3cc3e842b08d60ab40d897b102b900162068815089e0d8c3f1944b130e24b466a9629153a5de41e39757274a5c9c1da83b3128e13dc133804f024218840bc8487091203ec3308429000a609c0ae8a1b25750016332866b133200145508aa48cc3113c1b18a9d2ef20f1c2069757128e121c24480fb065e2054a25892d076609044c393a5076a05e43f18621009e5c9c13384f7250a3354b14886307c60f6456686610d821af444487792086) (q (ReplayFast.packedGroup 6 0x32ee2118cbaae3b1a748ea552788220f9a6c4c43d2e3a549cb9088449b0b59246c4864f1b094ce699c8beaaedf20240438047008a0214bb7439790120e741cb83a2997720241b58cbb2f4d48069009748b147231c448805d0279440614e84232201627e73b8f0303723e2ac4ac6a71845360e0288d82b1270834ba95889882660fa8d8d1b1304d621e21d881506c60f1c54881b309114986208927124c2609abd3d7a72389479640991e4b10b1e2ca8753ad8ece4eb2bd3d7a71a59566e221959b2e4d620e3bc880f13f627e44f9899f130e429c3d2883108f22842c3fc1a921990b0607f80f9058161f63488bf8b0f721a4c3bc44908862d72c39c45d08b22d72c36c00517a961ae22189a8b0cf45b443553f78c9e4fda1f5c45507d5477e22391de8fb721ac43487390fb561762f78ebeb0b722644a04db794124eda314cdb70c514c069808628b0a71de44355851851e1064902584f8b42535c4fa90d2b08f193c80f581789aa543a8dac2012369571640d95c495db2bb498d58118f224462bf4c75529ad5e9e1ff97a68beb014c02885f4af9f1d948e1574f878e5d3c24457cd887a104c8bb916d28813136349972b08863132be5c6350ba55ee622d8d10aef327ec4cf96c2a66b08042249334a63f1a4c3fd865d101e4c7a86cc20121b1573619d8d08a6574db432a932aa9b3112493e93daa93b043c1ad5403a7c651d29d8c5092b99497e1e687f9106148ce1a08d08a3a3166c92f518990324732893c5a10eaa1b0c4fa884293b30d7c3ff89d8a1970cec24550458f8e1f2c3b18884a05309dc10f830504a939d62248bea9b0709849194d0d91a6240ca4e4d0b8136035263bc2d52de127ae80f8eb50bde404a493cfab1f7e17bc75849238ff224944c394431a16443a415c42730351b8e0c791268cc311f481a449982fe046c33042e991920502171cbc105d20b8c20687f709321c343719443044a45ca371c92713da536224cc7f7081a5c9c4f18923288608941e389ed113627a44b7822317d6109c5c79355172a0a8c3b488010dc61ba4251849925ca1a3c34f97c901722fec605875f2f7112662828a7114ea088c5f585e1078e222405c91c3304e12645b984bd03524742174cbc1110a0b8c20683d9078e02e46dd8db92fd227e4a208c4085c70b8c44283d9078e40b4174841d18810ba617198111a190b8e5e0882b0a52178405c865d2e5627844f68929113643cc1118beb11121d8c1ec83c7102a20044f5841b171e0ba41718ba928ee10fc552926d049230d24f5d82720522dcc35485d290570f645e080b917f65cac4f588990cba0f1c111876f0d3e218442f87e9111231dc6c1841b105536be28d94029b07278c49189e106be1fdc6d783810bce4622415d0cb17d62e3c415933098ef1dbc2f090450ba6432c28d86a50d5218c46c186c30d8e40f473a820118ed4d1628b85b10abd16b607e85aca31336b4a9047b1a5fa450c96042e9853a109c3b191892b760ba43d89600a67711bc8a252638caa499a909c01911c206728e8c7652ed2485c8e1411d823a179c8a44d518b621e3c8e8493185464cea415d75503526052111c00507c60f1c1119339110a20ac0028c412ef21fd4c2d482b87b261ca11ac7630d42550c95192ab218212eca7b87bb046a1754be74223b09e088c0029851078e10dc1b1883f102a614c6178b8f0ec60a3c938893f127a437c4968987128e0ecc244982704822dcc49887d10ff22f0434e915b0d5a55044158c0b17f635443c08c350e424ae4931984690574aac860870d071e20ac41b493184060f1c1b18815086e49c449e892d076609041da89872a360cf419f800514e629bc41f97cd274a1c3427b865523a6309446a92632aea30d409093b08447613c00289310ff20ab49098bc1111210a41114931b0ba1dc4156984f078e10dc002836307c620545378a73185e619c5e0986b0f3e4d14be5927b23fe066c5d482890e721d048c597c917f6302c2cd986d04820ecc497892b125a24c44bb8923129627b4947857107020dfc24484872e4e03bc275817b302d61b61a68791064e28940f9846aa68b0f1c21b83631016205449e90df124a24b44c3894707020dfc1da93a50912121c0bd8119027e09a43318205268961ae3b884af309d619ec2798618d3a279ac2ec771309e1034aa0585b971e24746205855933e24fabbcc00518821fd482489e32ef1000e98780030cd5614e0028c3b2f7e2e3ac28c411171d613e002880b18315c6697f9718b0770464a5d5049882660ea48ec91d24e120ae41586c10d7a41243dd9040b09b1c3441b5847a5fe1c1ac20d1732a721c12c1fc7f5274a278cc1dd0bd112e47fc39a884487db09841f6583989e212aabdac4132f695a060519680abef03c4afb5111805244429cfc761273d60ae40c98ae8beb205c2fa49858ff62612c0fc76530a552d602a94b49213099c484581d8eca1f12c0dc7712149606639092aa906b24944c3837f309a20d21f4c19b07d142761b1909d24f5604e28385beb013208cc1c4c778ade31dabc2c5990ac9212e3ae884aa56f0664bc283dc900b201495b57b181265ec2c00c79f1115373e32e87f713b2373a68bc95f130e345abfac76930555fb639086e4af8f22741f35341811e4d02bdcc59b2d911d0e44c8742af63022c2e057a38ef616843d1579d8eee) (ReplayFast.packedGroup 6 0x27e44fe898711322bf45708b0315c61a945758813215a5e7c55f4b03a1b2474453c86b515d52bf63b28afc952f1a4c4058a972e564b644e14afd8d26010c0248a95138627f444c851b26f6158a57bcaf710162c0a57dd7f511152b3e408870f2481232e43b8afd15ce2cbc0428045008e021c40a83c706c610dc1ef8fcd1d723ce4bfa8b33082660fc3fa904902fe2474495947f0766232c1308ace8f6f2bec23082a3332221048e0998f33260a8c230998f0f362cd419487b70d166202cc9c8411115470623082a323825fec937888ab3235fd4534598f8f36021404180870112485487b8b350659229e4f085e9114d66363558b538d5e038a59ac083003607a435580e295f72cd457d8b53331a0b8a582cafb166a2d4c4058b04a8b7026c076945b1a1566365a98afb2ede088c1b58b04b3174b6441c57f590025fd2cc4c05900aa1d3c3a5832c87cb20248eb934306b61d8439383e4a90f124c03b960d12ae1784a4384c6b30f06841b99768aaff00ec026957eb30b51b4aee5983838656faab7c08d012255bc87e5981a2a64eac12a597f889210ec664597981e65a2acbbd3fd2c372024b0d577381220254950814d10125dcac49c5ff0c161fc298fd8e5181d0f3e1e78bdf32ee1a945ed4713910a35421e7cbe1079e16b632a8be6879f624c5f5881932ee2f6c3f983cf17ca4624503898717ce20bc3878be30f2a65e21e7cbe70f3e624c5f5881917c265dc4048bad146628dc3f9997f17c647b45038a051416261c44b8899105e20cc38a8713079e20044038be917ba4abc86985ad263d65fecbb8bdb0f1e65e65f0989317d620643f28801100e2fa45ee85e313f2281c98894d6b2ef2f9ccbc989317d620245d687f3101e53fc503898732ee20cacbcd97917cd65ee40d8bc2b2f35924cbd5893b2f62f844048bad312665fc5f458938bc265e45f2887f17ce59245f086a70d5e174cc498b5eb2ff107435386af17be2d7ccbec201265965e65f399790d562f6acbcd97932f7201c5ee597997c21fccb24880117d2449e3499126b2ef0f045e159758bde56c2cb9c0eb042565c60ee820cacd759ac4e7596f842e01bc036890711f6254c12795d307821c72cb6c493098d2416482815ab1e348fc46298f1017965ae3dd85c4b2d303d4b0293e3a7c658eac8dc18d0362646acb3c4e723a5659627591d2a5b7041496d596383624b4ab4cd699113d65860d89552b2bf0414b7d595d823652eacadc28723ad65666068c11098a2ff2917c4f30b5648bc3325957836a5a12caac1b3329d654e311866aafcb06d4bf296e6b2a32f2c0028bdeb29f047c987594d850e44faca5cbbd32932eac0028bacb28f28e45328005146137660b98dd8b28b22c405d583b82e660ea45fc907117d5bd627496f4b2871834b99594180fa084a867d0cf139d64fe0e994f4b27b0424105593ba71e192ac9cc18f03a64a72a2dd45b01752abe1d88aaeb26f1f04a5259358d522dbac99c5530d4564c60c99620b25f1abc106592d8d7e2fcac7dc60531f564ae2a99710addb063cb7659298cca59243345927813a03dc05d58f3822263ca96dc31125b564962f0867ab24714d40605921813602eac8fc0d70b36081ac88c11b3221647604683deb23718d40b6591983165642c8bc0fd040d64560288267113d644e00880ba99bf046466f591182f604f2c87c2650756092a65bc443196d6436220843718dd642e21b8bd6b1d763ac617590987e610bac83c7fd108964161e38c3eb20709ec12c590197ae088c5f5514d832a4532c7fcc1918821a4c61758fd83320f7c04a867ab1f70e44a5058f984f6095ac7bc08701060d4ac7ac75b0d2a2122c79c189041135c63bb877b1ae163c60079736b1df4d04c76c5070b8963ae1008b72b1d31d243a687c4a453141c91458e79ebe37e415b8f7cb1cb02e461558e38eba578ac70cfc1212e1b048495805b00a1012c6fc0b9164d637635f86bd2121636e199834115716366b248832b1af173c8c958d58eb61fd43879551255947763c7805b00aa145c8ee58838d4e19e2a7fc78529fd53be3b1915a9f6f1e4c41196889f5f06e47d7856f1f6d50f63fa87550ef2203cc41943d08e611d4a96543db1061fd43aa8779101e2844a1e8a0908fe53bac41c7550fea620caf15627808e589ac69c4fd165218e401984d8a4db206c221926caa2f1db41199516b1a34afc06b58cf90a6222ac66c3092171072622e81c8b197032406787672c0163260bc9456b18f120c23e9058b18b0eac127568780b65a1a8b5d16b22cd630e28b854f092e165ac60d2a32a86200c43793a0b17f1dc443058bd8b361a5484958bb83164f3293dc78324f562e63c38938b16f1094bad53878ee2109c14e938710c162d63e79176a2b31c848ac58b1903245dac57c7d51089459640e9164b00720242939802a13b172c40c87e2903f207c84e57c788fe0bf2bb1c439202143763ac97628fbf1d64be395288fbb1f743e887d70fbe4372c56c43d127324e4c5687d5288d62b68bb87cf12715cc620c9730b1571d54422527b889649ec124926905f962a6404947704aa09e41ce58a786e20a9c20558a5ac02031abd3cf09037239f2736ce6d03723beab96c4b50c3545963c09164a6bf21449af87a4ae4320648a05401835250029d3c43f2e594b0e21191c506d64e9c96190c327b9))) (q (ReplayFast.packedGroup 6 0x1a3c00e87550ef2011c9da87fd084228244cf90c10072011c0248ab115865c3c9a1870d066a2a62210c01d15b21a3c9da87cf239901e656c868f003a1d543cf884110c6020c02180470092022429485c714a216944408fdb1c3201e44fd936d255e212456a82bb26862aa203cc01d14a2169402480470ef21d544cf87a30e1a5c3a010c6950b4a424a00eca5b0dca1d6c57d80391402007457e87b716022cbc55a8a9b0842203c3c3930708b22b9a00ec6e50a5201e400e801b00421edc6584a01940201249a14a018dca1d6c57d8a0115a62bf45608413284d2b063b38af5081a56a414e841d15812bd657d8afd15a61e1c50086e50eb64c1c407881b15e92bf63fe8b0095a72bec01c8ac98f6e2ad2500c03924fd1b9657d8ac9160a1b943db8b088dcb1b945878039088e2ad2372cad30072011c02487b7156a1b9457e870d1656466450489b114022b9a587c69b1b5d2c0e14998b895932bec0238ac916061edc5874b1d883224e2587c809114e2c22564cafb00722c143db8ab515921e1c21083332bc22b9a582cafb008e2c0e59690c116192b563fa87fd15a92c063db8ac895ff1d8457e4afb95f628b257ec04700925fb257dc81b0ff6178498f8c4d14c12bce124926c95bb10749834ad38eca1d9c54c4abfa39a2a8e8b693b48beb17d438e4a9588860d0491391a8914f011c024876b0dd11e962219271241228344d44753a44e21aa381c7790f4917a60428083010e0224ab143778ef246121b2c04f30750ac63b086e480731c0ccc885e905621fd498d89ff113627e44c3892d083e1d7440782ed00720ddc3a983c708865c9c9d28af12336122427b818304e20cfc38d83651336013c03b4753808e012457987610dca52bc3868abf10610dde043808507be1c0ccc885e905621fd498d89f3214e0ab4420886301061e7c3bc83412352220c1ad88671ffe2b743a98abe856366442f487f50e06011c02482b106ee229ca1e870d0dca1dac54c8a950d2e110c6b348a786ee1c0ccc885e90fea011c0248aa7114e1b9438687211546566c54a48a786ee1d8455343778eda49bc57d870310c666444208883056217a43fa880f107a021402280470092021c37293430e1a0f8456983cd1d7a20c46dc90391fa20ddc4534afb85321c0ccc885e90fea010c02380490ef21d543b682e52b520cbc20698ab13f6267c3d2870d0dc90ac62f4999105621c0c0238049153649bc596943d15c71c3474845e98e0666441588b2f0ff62bf4554931b13fe226c4fc8925083e1d7441e8085010e2bd41ef881b2e86110c580988f0ea61cdc56a8ae306be0e0424389db065e17a457d4afdb3220ac459787fb0086011c14c926f186e1d5457e8985108a2c3c20694ea95fb49bc61b870313e6429c8d48af495f7010c02380491f9e382415b8ff495b301140248807152d2aae1e0835f06fd2a7e02792bc905f53fc8b6936c8ea70dacbb74619a16e4324a7f452d906611ec36342b195f62bac3818863107a020c0218047009202242968c2b161e5fd440386e90f6e22043a9876d186e171c1588aa88a5b1c0c02380490a5a5fd440386e90f6e2d1c56c876d16821fd43478619153d14b63818afb15d6218c041804700920224bfa88070dd21edc4408ad90ea61db42e3868f0a5a2c4454c8b0d0fea18669c9953513e514b641e8043008e01245558619169a0ac63bc85a51c323f6c8408dd50f4614b415897608c33203c02280490fea4db44fc8987105e19342e8861895572aac553936d0ef21694aa84afb8e1a0124023970e95e3110c1e3848695d7011c8604ad9810a011402480890c2a53e430d47b7808e012440387610dd11c0e3db870314e12a1e218974c8e071c0c3578a1494fb1d5442447038362021404182090e06202402280492ede1fbc53e8618909710ecbda8f8c8e0728b40d88703150e2984347884b158228d434e8ad8946b0d8c22084130fea36d497d892b1292621a425c1b10e062a1c5308ae3003a02140b3808707c21a3c3fc869d0362010c00e801b035e10bc5758201146a29a4207884b1df6381cabe8f3695d701140238ea51eb20df47bf4ae3957e2b541de8af4957f0f1c1e68abe952f174430d4a87808a012430a8a7d810a0224c4147bd88265cea381c79b010a020c022801b0092021c04482a308c229f430a8a87232219e435885cf0c62038c8f5861b0652200c44587bd0e0643da543c04500921f943f5861a94fb021402280490112174435386810cf23adc3f48618931f3ca44c78ee294f3080452848cb8eaa613a3dbc7b7160a1edc465801d0036249e35781ae91971edc4658927164e0214044867b14f21a9c5924a7995ce2cbc32a8a96924f249c6158a35101628b2493c085010601140108049011219ec54386ab14fa187c26c8afb10162b8c5758af110465b344938a7895d719745754afb8cba2a5c56e4aeb898a422254bc085010e2a5a53ec085010601140248aeb15fe1ad453e8927842208044934aeb90161a9c5754a9787be0f1c8234a8796021aac54386a716792a1e58e8af5010602243278a8724e22aa49378c370b8a16848484a878c9e2bd441085cb127a262c31381590d5e2a1a465c7b711962a5c5808afb24de21fc5548b510ff6247457a4af7898a457254bc7b71196011c0248afb24de21fcc6f964915ee1a4c54b8a951386) (q (ReplayFast.packedGroup 6 0x295403e8025004e2a045918ac710022b5c206883507ba1954b248b1700522c521eec40d15ca1fe43b4880f07b920d63fc8769101e193457283dda7760f041af8835140d009e40794ff140e261c0138a8d14ee20043fc83dd0c9a2a0a1eeca770ff22954a7f8a07130e203c1ee8a8390660f0453d43dd80fa009432a9649150a2a0c014c5d72b05009e52a94ff140e261c496880f00fa016c02b807f004e2b6c3fc86b90bae00a4325882715f20f745a5845b0782443c1af883307661bb481d86bb207900a63fc864d10660f0457c402794aa1ae4a7f8a07130e203c56280270e1a49045748aca804f2b5c3b48801004e00a403f808125725a4425e823f05b60872574d241221e2ba2562d4ff140e261c03e8025160e2b145828b08958b53fc505889900fa0094562864d1613052cb9c4b078a3646fa562cac50b364b8a582c64d101e42b2581c42515ad2c060c1818110652bfe03d802321f92bf6bf4916d23112bee00d82a72da12bd66a89275050a1d943c7851730b2042c8ca91c306a52bae2ca858d0ea12b9e218843307ee0e8640483a095c718d49b34ae1a48e64a256ccad92c9230ac3278c8495b331ec63c865518fd2b560c186bd040d2b4e404860f21c92b260c5816702da191ca6749d3a41a274a561c72522ad2b0694a80e701c617142df80af0f225b4a55ec01b27610b0e15b82c3002208a255dc193312665da55cc03b2d312ad60d9815c956703bcbf24ab1883a107c5bb44c7917a259c06b8013098d2a9e24984e509592a6e0c892ea951f00ec07c88a0951713b402080fd0302227a543c03b01da224a53cc58301c529c61e6814294c318240c9988c94b71644a274a51ae22032416c9600945b014c32f864f236d28761b5955a935f023c046872a8ddf204c3bd84c50e1e1bbc4d78570942b1dec2d0870f159e54ac3d44a01803643bc3df909a8dcb08049df98528cc3141cc9b45e981ea58ea2e0c03d007637922b9c1930bfe65da26ec77b133e25dc2ce902a89af261c49688150782443c1d9870d281510866208695185d0d6617c8fa708f23e2a17cc4850cc10ac608384d684af13bc2544089815a021e0f481ae810b078c96a4083807e4faa03cc80906de0e8a024c17902b9011e2d2859d1a6d011600d805724b1010e31c8b290066137201cc3a92b650076020853309da4b9a00dc01b00924d0c00e801b2fea2a1a00ec01d14e2010c00d8809008a011c86a8423007202140418087011255841998a1c80870214357801b01062024022804721aa082401c842331ee021c0448a2d142a29e4ab0843f14c1006ebfa801b00861c3403c86e5162101e601c82b100362a6c2f4807915622c345838e4f0eaa27ec4cf982d0b422c2a03cc0430e1a1b92021c0390106021c1588359003617a4bfa808500862c3412b8aa731b60f8417c8c368087010c01c8083010e0ac41ac85e92fea021419d807907c22d4417cc3cd11163ffa12bc0390106021c15883592fea10845284079aef2393a021c0390562006c54d85e92fea2aec55c8ab315621ff43bd9555151e10842178078803f1d1443e401b953600e400d8ab305622c6c3be97f516421d6c2f48e4f067627ec4cf87a70b4a2c6200dc01b00720ac455c877b0bd25fd455d87fd0b3a007cb638a8e803f00e4158801b157216743bd97f515761d6c0418089153614a42e085e904ae010c4fd899f003e1e8a12bc5e9008a011c0248fd91d8a0dec2b9903680871d6c3fe8845108614dc021401f808e0124571401b80360ac452d401b810602241588a9b0a521704500801b00720394bfa801f008e021c2ce8257156a367c6d08e5901a62a2c17c8fd72bca3f141ac82f51f910be63ab82f705f234244df89c8956b0ac455a803901060114043835906763aca55ac5e9056200e4041808706f615cc1ac833b1fed15ce042808707c1095e2ce8757010602241588a9b0a5217042f48045008e012441d87fd04ae211442180430a6e3f641be8ec48087011402180471bce0df46fe42578b3a1d5c3c4850f010602241588a9b0a521704500801b0072039400f808713f627cc4bb899f0f4e1e8c3868ab50ae6364425f89bf30120bbc12b8e5e956b16743ab8039003e021c17882f5137e09546d24aad8e9e158a554c7fd27692a6e355801d05622d3cbfa8b5500722af42f48e4f13f6267cb618755305a2d24386801d169e16943728b12953306f40e28edc94c344247b94a51885e5eea513d649203d0ac65139991056229823dbc43524290ac6023804905622a643db8a5095330f34386841d0ffa00e454c8ac90ffa10741e6870d15321edc57f8ae724e62caa54cd64933165102534d0091c0a0aec7e54a51b1be2d0a40fc437103d291642c8771085528ee149927a9443214c7c34a01803a29c2453d0a730a522061b08cd4803b5fd400e8a688dcb011c02497da80f31dcc3aa8043008e012417097c1065e159c2b1868f0b325b149da401d8072288451680791102007419d86e491031fcc45346e580f200743aa8779008601248d084591412359c4cf868f2f021e9a210c0390106010c02380870ee60a741ac82e480f301e4223842080f3007401c8ab100f22ad44c289f3214e46a45564421947601e4522801d0ef21fec34b932914590cd62298b0280f300e403c833513e6429c5758ab123422b8219ac07915b2) (ReplayFast.packedGroup 6 0x4326138866aa16f0d746e741a186e6068420250a18fee63621e0c3c1102a20ca295c779051e0d0421e841110ce3acca2689c90a5542263ff8361213940f620f828f315940ee049934aa0730a0414383a0a06f1d5c2d2979ca0571d7c8ba4aa395464622649cc930c2d3fd604e819c96430a64bab400b850609fc1704007801a002c0048007164251f27edc39d06da0952166c10d059a3f66b00968c9faf00ec07b91d29fa3040cae74fcf8d7a060cb2e4fcd82f219a492a80489f9303e4b1d4fc5888649f4c3549c18d9a13144e044178386516a1eec41707b922d6b1e853311693ebe08f966c9ebf04dc30b4d0d807a05ec07d8892920b098c68688bb01aa003c00889049e9b064c304963e9e6f18d478cc1d902d13b163f687b09d7b09f41ce4eb989f6160cb6b4eb3851e1de41a0938b2eed3a4ebf588b89d230a4c209877d06761d549c1893f13f65d243eec7d531551bee3c587630ea117e628485c68adb1bec87c42fd8fba0a4c41d87550efa0cec42489fb13e627fc48b899f1376437c44d96bd05fa60b4bc897d10bf2122c24380f30ada099c9b94e8d896a051c01b4e6180aa0404ca64e5f829600c411f40cd819a033c01593c09cb300ec01f8341057914ee01d80410a1e1d5c2ce853a9c6f27c48c191808a47056429190f0967b1b6c7af445988b22cf2712c6ad095d38263b6829d0846471411e92c32f2d381e9b691f126e137f608f81c10339379e17b8b06810f049404344db84b6097404a803509b5006e00d92289bcb006cc014db580365a1a6d7c01b26d108d600d82348347006c0d14da58036572a6d0c01b3019367e00d984a9b23006c91c4d8980365b826c1c01b2449359e00d90ee9aa3006caac4d0b80365532684c01b2889176600d85d88bb7006c2ed4cb1803648f263fc01b242d083e00d820e98f3006c90e4c4d803643b25aac01b2141147e00d851e96a3006c8c6451d803614721abc01b06ad2d3e00d9128969b006c8974b4b8036443201bc01b006d025e00d8096969305e4ca94b3d84922cf25a3c2e7053e0a740d74b439c260adc7ea4b418f1a605255bd10f156e278259ed165230660aa59cc32b2bd12cd63f587e71e39210e39a873930ce210a599c7851032219486491d0965f006c283920a965b496c0e281bd1ddd2cae0bb815a964f153c11c95f4964b5dcc048823b25412c8e0bc86230ade48ba590c03d314520d60298834858709a41614b1f81ea63c258dc19332ed2c6602996f4962f14d4c964b15807e360a3d8c8070f612a4640a8a9095df1e3c5774afb81662bea589c04d32f12c46221990c961f0624b3f4b0d8d2661f2563c801158d283e0b98a0e86f3046c1bc4a79820e29e2585c4e532d92c2620f98e2808713f40214b0781de5b9a582c0ed1a152c0e4049348873b20241ce43a390120e8a1cfc809073d073e0e78f4c95ff1f9c3f2860b2c1517e622885f8921313ac4844af9816a4412577c517301d2ba63f2918e95cb1db48a84adf90125d6256dc0f52c3d2b2e4049390958f5dec9e84ac58eb254a255bc7f92a412a363fc93b895135f8cbe94a858a124a42541c0412c192a06404953294ff1a4c9904a7b8eae5f5253bc01b0a160a1491e4a0f823204f2009c5332de622bc05e80070026007234cc6990bc252ca4ebc6d90dfa4a62490c2d32de120d607e99668b4714cc2f445679f3211ec81644af8f1e16c43b2851b0d3e1a94c2c855f299a58042cb915f273e031c56b43dd912e42f41b094e70e6a0f9a0fdc01b097617541ab851d0186159a09cc8191b1100a63b7912c804f015402d80270a42165c3c78a5d14aa0f7453a883523da281444b81390052168c536402994ea286441a91ed141622640fd8a3d0b4a00a43488a4683f7015402d802703f629d4290859707ba20d48f68a05112e04e43c784af14d904e6bf492af027120d6013805b00aa14842cb879514b1168e40085a287bb009c02d80550a42165c3ca8a590faa009c53a83dd00b6015450c85212df220d459c8ab713ae1174503892d23d22bba41ac3dd149a1f3c02d8055004e29d48e68a09133e1484b7c8835147a16943ab982d144520d63e78a75239a281c3f985a30faa2c1c523892114d9168e013805b00aa14840fd856514ea2864b7c807d00f6009401180572a922bfc213820b035e11b453b8201131d0f763528026848b3c8474981b91f810846413968883f71d143a38596829f22249724027804e29d2025c1bd038a3b9a014c05500ae3c6474681b90d91009e521802700522954025869302732a0451e404b943200a452a83dd00aa015c35c804b1e320844746404b80fa01ec03f80812ac628f403e807b004a008c28d876b237e08740a790fd0a3646fc2eb90cd0336167c2d085a30c3e016c02c804b00aa015c5078a4714ba5124c4e8a591446205c06981c91c6e398471281fb048a092409c92bc842301f403d805b04210f761ee883514fe29ec0028a88906b009c41a8a550d2a01f403d805b00aa015c521859b1e323a34108c2111f5d20d61ee88350d712a0628d91bf148d29de22d845515bd20d62eb8025004606bc8668a3c87bb0f7451e836b14aa009c34a875b00522a0435c880929b62b94406845b27361fd458f4029804e295442088853179009e013802914d90f7603d80230ed6087496190fc80532c0cca3402794ca)))) (q (q (ReplayFast.packedGroup 6 0x8648a54d53a8f22a9a66ad79521fa1dacb004b9b84e65fda266c6232bbe52b42664b43a70a00da291c8190a45192e61b85a50b42354a1e4c8270c950ed61e483b502f220ca57cd40f175a10445bb4a699da63ca40dc8e40945728ac0e181b7038238aa515c98f036a06cc718490585ea24124f6c31b264d271e5ad8201176d2506a0180ba913b17c429b8bee90b706fcad847e98fd2216c70d85311c29216e299853521051fa68408e190a6e424a3d2ce6b0ade405228fc26b04de3f2a009c4ed002512665348dff16850dbe24c836f0a3e6184609451f93520dbc3d2880b186d13563548c1e86df1e944d484991232279c3b8844d06da0dbc1b587ed06ba21fc9238223328e206c61587e9182a216c603878f0a3e36bc9d48289053e2e9401b8787199e3354939824918621354c42485b8d1e46e4505869f11322fdc8e890d9326a30823f4d86109311e964d484991232279c5e8887f248e1a7cc308bc517a6203c5e6868f247112663d289a90fda12645e88b89185230dc002880b1876304c95187e913da2db23f4cbf518522e24b6686b717460d542de8d330666406a24cc7a5135211341b783750fda0d743f4876310b62164206838b0d1e227492392650f1a2be44e38a2b145e2de45e68bd3051e0f9c4a090df1132251c24c86af16b912660d88201041a3cc424586c90d8e3ac419f833d0cba13cc24c49c793521e9444e9247138e1fb43b187a5135249848ad880b17022d94b66951b06662e6a930d15b10162e0460789ed878e49824e3c763171630ac938893d1316456c35386af182a30849b78b6e913b1fa43b1885b081a26a42268863113a088cbb58b8a913b1fa442d840d06ba2de45e9828f2a111e964d4844d06ba227443f92470f4a2de45e9828f082254223d2c9a9248e088c3d28b8a913b2f445c48c29186e001461d83c724c21abc5b647df847a271c44e8bd1044a26a4226835d16f20a3c20887de913b271c11289a924fa30dc4f6828f082249c444e8ac4a4fb1da41c489c7135255044058c132f7e08f45c049c7871226a43f4876310b621fc4e3924797ae088c61f49c787121fa43b188610d1e271c5e98bcd101e1a7c5e2869d247348e499a8619246b2d748acc6ad178d271e1c487e90ec6216c43f89a90446271c4f6c23d1715271e3d289a986d648d45f489ed17ca0dbc4d489c717d621fc92349a986d62f0c5f3923517d227b45f2876317c211343f4838910b621fc5f589a9140e261cb95954117b9271e1b58bc317ce48d45f489ed17ca2f8440a844d0fde1fb41ae89a91412281c4d8892d130e2a440aa927d0c9a19545ef864b097e1d8c8ac917317c61c344e3527d878e205441b870d22e527b61b58be117862f9c91a8be9089a49f493f869d17b216943ab83c7102a2f74b9589e913da267c5bd982d08522b9414c8b94a4ff0dac93e8bd917862f9c1e38be1102a48d45f4844d13ce2dec4f6972b24fe2f724f6c34113d227844f6899f214e226c91991792f5e2f6cc218beaa4ff0dac5e18be7078e205491a8be90fde1fa456b838b0712185c8b9864d309949f61b58bc317ce0f1c5f0923517d211343f787e90ede1a7c4f3886116f610341a084871296261cb9594f717b949ee1e38a94a48f2f0c35386af17be2d7c0b78159248d49be4f990a7135148d61b5923517c1496e2588036a46b0dac2268bc3246a2fac4d48a05112e281c4c3926f0d261a545ee8bd924b64aaa939ca07125a282448b97c7076549be4e18b7b114a496e3868be70fea5c9a92ac1eb231548d691a887706d6495492cc6a717bd49561b5923517860dbc30f925924aa05643578b5ea4b307c40b7525586d61abc923cbe12a7a2d7a91ac36b178611341b786af16be1a9c0b78bdf02b22f845af820d04023b8a226c36b089a2f0c91a8443247b1abc5f5444da46a1abc22650ab8f0242aa91ccbd3179a19745e4444d886e1132228c5010b8d113621e8bd68897112c228844d1725112e5ac844b16b948d691a843b086e2d7291ac36b16be11045e1522f870e447a914c419051e1d74c5783e6992b0d0464a45398eae267c4b785392eea1e8a90cc7fd243148960ca81111579487614c92178eda1d4258ec28f1639054640481508037015400d422f941e232445888f9045e08b40369912847f1404a52421b843608fa906c11f09e6653cb248fcca41709cc01e817d1f3547c62b79681118213228f5c03d290108e62a7810d0a02063cb8895930472025a8f4c10d0a0259028e6c50932d526560c18994a383041c02a8199157946de0cb867282730d8420787fd0271466e404933e9c6f1cfc3d08e369e4b487c2448ecf82ea060c3134e3d9c7a3c940dc8ece855700c401582aa81bf1e7406f518f844209628c6cbc517f6113c5ec50ef8d3a43bc8ad4d45820a025a69acf8b208e1b048214cdb80b209ec04b40df81be4b3a668ccdb0b3a3342699c5a50b363012698cc2917e616746004047808e34d46a24047808e34cc2d08d309eab3cd47a787a11ea9460e06f8648a2eb3a3c5828e18a2bb09ccb415157812a0244339515186364a543a850d190120dac21290d0a25f203c92f512d8a4a149c01b51298bae5c92886c7f50826211a882d23527c143de78d93f31f7543c685290ef8e8e42d2876c809084a475286ac361081e0f9a4fac5251bc9212636489f51091) (q (ReplayFast.packedGroup 6 0x17f62fe879f07ea2024755888a9bcb202443989271bca42d22fec6010f3e222c56b879f11160fd4a54886f0bf90bc67c1879f16720b44a498fb92caa0bc25a9c2872ca917f64048eab0bfa45ca1fac3f50c1621bc7d843f587ea2a5e3cf98010d421dbc19598ed043915ee5b88b6916c62dbc5b087f524cd0fd63cf888b0d3a0cac9448e710f3e21dc59c91870f3e222c401832b10e621bc168842b10a22a5c2bd83f50ea24be40588b52a5f30b44215886f0f3e222c401887710e62a5c2bd837107ea4bfc7dc92f929520ca4a8752f985a21e7c445886f1f0615ec982917288f311e47b8525b95622e3420d8bbe98eb1804a47451d8a3a496c7524b43880606845a14c7387e610c2168c2d10ba531c66388c730b3a31d2482c3ab120940ce0c99488a04b140cbc6484f88fa40ca163c2d7058d0b4681282d10f3e213a8c3cbed018940961688ff78f3e633a427c88b109e55027d6c41d17d13e0e04a94a69ebb362463f842e9e533ca455d4f2f8eda32fa794c38b1f613bae1428d449d333bac7d181c11e5d39c60cc95890cf10b4635582d09ccf2d842d28b6885e32fb47d68e66818b0bc47c18f9f08e63e42061c0c3018a5aa2172c39905c90b463cf82d13036222a720c8070c1237d437442d985920b643a84df5832604a4a468aba99331d1c9b54c498e8a326251dc35720490b463cf886f05a2182c0c992c513ce222a168c32b10e60b4416f82cf2c021d4428d80c8893f3a6472042d190e621bcc00880314764be433c849f0122602438582d127161b6c79442d1947621bc439980110064be424f870b0f3e19e40cc882b0ee2249c9a2832b2512279cc7688770bc20ab41688f5d061a43044c78ddd30922dbc5ad8bed079a39c251dc86f10e66004401882b0ee2249c9a2832b25121e7cc768877081a1784a5482dd257245cc8c392ab0a06378433c81990d5e3fdc4c793ab21f237d46248a3aa717200c54b4927826602d44935345900621bc0c694d097db1e7c6988d330b422fb2794c76d16420b9251dcb5916be2dac51d8b5c9beb3ca46fa42dd89fa137a165c2cb05b915862bd85609f63064c9624c4998923ec27aed3df1eba19e268ec3bd1a3920e63b98564906f20dc3e7883881d302c40744c5d9622317421e8c649ae31de46b85025900e5cb401b4fe3900e530a77dcefb204a0ec47f150278e8e5052665c33b1995192e3258c2a9d4b00dc1ab84a085e33a948178477204d0abe15782f128b54b9e0c693cca59f05f4a5d529182f66572755d2b90a163b326faceab1bc337846fa4ea588f612048284e419c823a5c0bb8ea498e731c46394ff7abae42d27dcd09b1f71378607d8de09beb378407f80f71be93ee619591fb0cf13ec624283411ce10ff61fe87f0989713f49484a698c621c2a4c7ca69131d2cfe59f953898930cec625859d18913eb69c5902709063fda766c72b050260c2733cf751f0611fc7c84e3b81f6399a515c79b259d263e4c78a2b1c7607147664f7b86120d52757cfb11ccd3aae7558f7a9d3305ec74c43ef90e20fbc3f84eab9d5e3eb47738eab25ce3ee2757c7a11d5d3ec607f93449d5f3abc2738fb0a7171204242900281b32a1c45b80d89c57013c715538580b209dc04b538385461184196537b9efa39ac0dc8ef8a6e73df40d98ef8965b2cb47418fa703723c4a9b7c74905420a649ca4e2b809a38aa9b4c03d2b31407676b81bb1e893dee7518f611ef6099c80e48b589da22d2720c17d02f605cc76f4e159c82385284ac4ed09593a3e70c99211d1d250672b8df9013625026a2c0551a89168e79a8e050b46404a714c059012d29a65158a69037a06ec7144e039c06425427590869c0713d4273908c9bc3378407a80fd1c0537866f680f91ee937766f08ddd26d131c62d285a118e1377607c80f31bb94da66fa80ed1ca5378607a80fd01de37829a5cf311cae06fc77752e39db63c6c71c99571e2940767ba8f7b1dba13d41b2404b80963e7a80cce8f03723c6a74cc18102ea3a6280bc0550202025a74dd07d0d7e41da733d4312856399a711ce23202e4072711c6c10d7a406270fce9b1c46387a3d5c50b0cf11ea63d5872d0f513aee35f901a928337e475889411ddd39c675d8e0b1ce24b8c77f529b865e4a6c85153499e063cf40df8e76a5b33d3c7dd81b31e354a6e241847f1f15410e82184851f7533460bd92d8999b0a9494d832699971e7c6658cd119994d160788e52a67f016c27c8096a65306e476a5321836a58d297dc11902bd4bae17b945aa5cf13ac1b2449fa5fe136424f861a9693013c5a44e959e4606e474a52e38136250296cc17f02e63ba274ec17503063a7274dc1b9037a3a6a961c05332c917f62fe8150a57b0c74a3b4e238376388a0f1c1e323593bb6322816e9d5f3abc1b28eeca5331d949a2400d82f65814cae88c9001a256c254527f8cf219ec30f85e124fb273c9f69474a4e713f431c9261831a19e2923c04125cd48e60cb81030425420e29485e12c850bae27682ea9ffb13b424988b49fcb21dc4424fdf8c3e23062b7968511822c2a7eec0f91126228c45b88af2c6a166c05e4f8983ae4e3a1c6c809071a1fc27b5c60d02993d8e16997a49e533ca47b1827104c63f927b1cf291fba099c7fe4f2984ca09cc1378fde9da73f9c1318ffe9c83099c1398f629c2b3dac1328f889bff) (ReplayFast.packedGroup 6 0x234491f85e90a5257a42de81070ad6030a534c11f156a234491f83412b4d1f7e34085fb0c3e55f47aa87df1de605d408f815d11a248fcaaf95a68fbf3bcc0ba8a9b023e1f7c0ae48399536273c3efc5a52a691b5e4e792372c75181e08f8ab48ae72d945b88b6916c61fec893455f821260f2010c635004114be2eb90cc818750fc7354021aaee1aa410687df0042030c2af959903265224b8d93b12771030e01085732b32064ca4490cc80431f7c3549577081a030c2af80210d520834abb879f277214bc3528bed1f763c6c80c81bb258e4acc83b831d135e0c843198a688a5f1b5c96c40218c0e19bc33685e1041a187c84c85fb1d963bcc943927f037206eca3a86a50d4e3a544618bed192e53344678e19084214bc01092fb103621b46004607841a181cb8d81991f721b5e3528bec8c0f083484c85fb2ac23cac943455faaee4b92061c7df0d5255dc97280c30b9e433428d86331f861dcc791855f0c0e500a061d5770d5208343ef92e52682175c35290cd0a364acc31980c30a163a54ab040c3841a4b9433d8fc3033220e4061942b280652cc36b8b2d2ac1566631993a88fbf1aa4abb9599041a1e7c20695a92b361a9c3529085165a1f7aad4c79f2aa1566eac985cf0d521a9c99990ccab331e7cac992a32aa1564e3cf95838d4a63baabec63527615586ab09098aaef1e7c353888898f730ac05c8c7aa75f2dbc5b98b5f000a2d72372c4490dc9004e07c801283c7078c9d7536381f2648a1b6d36306d92a6e07a9636800f03d4003452b8eae14aa043c0ad010d049e0938a9a956b05d455a546b8eaa5e8a543c04d150d514e130946a83cf079ca2954eb821253aaa15c13128554bee0b992faa6bf063cc9e4e9d82f63a72958c2612e051bce28c86f28ae71fac2b94f598eae4ac2724c0ef323d38b6400935e800705e40014da18062368200ec0f900392ae607a8ab887cb0a141f24def8eee63526b7cd6f0b3a35826aecf59056e37ba54ccd5d153238b40dd8e48aad32f745f0869317d155865b88b690d262d92aafc3412035556e6388fb8a8071fc4099942aa04b1a348129402aab31114cbf50fdac0243f273ac43b1ce955563538886aaa31a942de4f03890a3c0a743c053009a3a1aaa6cf7d1c0a3ad4cb48f34aa7b2e2c5bd800516f154d691b85e8aa6704442e2552990362eaaa90d55f090a516c706551ba0223be41d48ffea6cb0d649b2901089b71bf426d5085820e63b2840d0852102404a7d7c0a31f5d4f8e35f9916a78303e49f150fda78243f2a84c6b90a4242d2a6fc80729bd53e6ca38a749973111c65c548da89e56b4b1595eb0a2e53c28bed17922fa1c0a391c72322bd325e5fd877917f22fec5fb87552d590d2e19d8341192d045608a948c86930d2c1a48096a9ef2dbc5ad951116bd1f7e5b88b7316de1d54c4c439b87361f7c1cf4ddf81de03d46ef436da8ee09741b6839ca72315549c8512da25a42d2a70d4e10f4d53aeabb94c6a9cf07448514cbf8a1632faa61c11131d952ce16d83a1321152be07980ff1cd552a607a80bca2a3454485c54a781ee03e480d52cf86ca4b3c78154a5a94a06641cf54a5873e4b5c1d14a45948a200c2174a45948a10ba74fc17b02ea3a7aa46d569012d51e6bd38f98a697086c3a842d185a24bf42e942d186564d2ca46879f16725864168947903d61a0435592b325ca509aa46c1d326b1520677c81bb202151f66fc8fc10a6a3eeaa3cc6af26964d6419586ab25661a04b0c82d10c9a4b94596857aa82b21e41fe4e958bf63a549bd87a12829514e18e92c6a88b11ec8085403a8061fa45f78b0d17e550c61b88036a857029c1fb81aea84f4ee45f69415a0323eeaa01cbed21254fb65b78b6516ba202c5af4a2ba42a28aa840c7a121014faebda8b7b083e2fa29f0c21f04a94f063b982cf0ea14d2e9a585d29d5f3abc8115391ac0243f29b2cf7d08f63ffa9a5d18b27214ca6c4f848526953c8e3b988390c02158a779cf231df21e8478d4eaf9fc21bb480a4e3b9c763aba63ac74b0e8a04440848c749ca70ec41d590349c873c4c77983a71e0531d663a93649c67394c71981b5265138ce72181b31c653fae1328feaa77f21ec3a8529b8622458a851d29b21463df42408ffea7732dc45b0802116d14ec62fd8f5503664b6475587a11e454eae76d8f311dde07047d353a98c163ca270ece051c3a1e8470c52f58d7e59ca76dd2f51e9206ec76d52f5836e4bd29c8c5d305a243bc9c84ecb9d963ad29c8c79f16720b4432686af0d564d649b3857b17da4b629c5c58d31993b2e76587a11d914dce0da8e82a6d7047ca295099a12640843d09098a68b408475a85f120254be616a97949dcf4d2c7738e4703723b6a944c3b127dd461e3cd93a8a0870cecb5e4f2b84025aaa773c1b5036638e271ece3d1dce06d40d98e2c9dcf39240df8edc9ca73b9c72981bf1e553f0e21997e708613ee6821901a9d574dcc79a4de5aff610c22fdcfc31ef9036617b80d88ac3158430185fb0fe10e261c49304955b3e7c77381c11e5510b61ba842c952f145c8df42d18d560b42482c1771209032e05380ca87eb1d2455642f18d7e5fe2168c5d305e20b4419580cf2d5e462a178ca9707ea0bc22feccdb063a04521fac5fd0d5e0fd43cf8de49ce35efc5ae4de59f6e208c44585d110a6214421296b31bc9))) (q (ReplayFast.packedGroup 6 0x11d42398f6e88ff3fcc23f8f72846322145d086b9195e08c25d0c5b12daa31c4c2c42318a361d9c8c590cd18f21fbc3f585df0bba1d345d08231072e00dc3d99398995f4ce4442989d03d631ec7d38c9f887a111c5ca4c7b8d7a11dc83d4c718e9a0b24baf4397b1ba3efc35d8fba846308c41cb4ba18f7a55a25a2c88520d92cf608f8e9295833df435e901e956b3e4c35d8f9095372214544d0690d7a3e62534c41317c104e660d8bb717c204e461745978f5e165a4f6c767233d21562fe8c3e8abb1e3c2d8855d24e91f7e3ef8c36909f0f1c7e24839b0e230ba3efcbe52ba22f42395d86d18811ba66998bf48cdf30bc315cbcd000a2f82301cd630b3635d22bdca890af63e1a2fecc1917d6202c5eb45fba6aa5e4c9d245e5901e10f41b08e73215916a60838ac08b2f1ed43a8457b9512213c7fd45739da238fc0dc8f26882b21a450290bd112e15cc20a83dd2452327a20acd03082a32ba2b9cced1a8d15a674c8569037606cc7a345699db206dc78845618a16141c3e5455f878e0f34670455dad96165a2a2c75b0d2a166c42443598402112434986c711324f1a1a4c4392e910c562cd93fe86270ef47e242c7a17e1792010c6a50d4e00841a481158f3e053a010c3490c662154794885310ae00845d0863506b2187c34f86a90d0219fc97c8115055a109c16383151bba0c4c4c78c711d923864a308f4e86270c4c23641158f3e0d547bd82ed060e263c638811487134a4c18443498d4a00842a2866d0cde1aa41a486a90c6218cc31a802117421e7c2a2888b06b2187c2ae8b2d0abe0e2434093b887134ea463b8ba10ac20fdc1c484308abf19348c5857a8abb1aa42ae83f30d4e11aa2aec6a90c6a00845d0879f11161934773857b231615121a4c0552536572495a83488a8b1e7caaa80210bae151416a86a90aba0d6430f86350c6618c458d83890d464094caf942687130b5416b82ad0a52146c10e82c70d020e2418ac31522c51516010879f0a890d268b183491bc915760cb92108a8b426c9a091fb0cf50e267738ddd0bf63a7c7508a9b1156081c1c48ab485d70bac6b785a11aa90e2674780c109ce16846f48deb192e378a183c30706261d421acc79f0042141c3528b4485d716946b74151a51a0bcc17b8e62822b3b248ba90cf1e35030e46989ce8163139c8f8402180421aa4106402180421a04010879f319e00842af80b1018618042e786030f3e142c08a88571d9a1ba441383890fe104563198fc305be0b6c37440c38f3e157c2858021016248ec354971b03320634a668ee7167a1e7c2af850b2e3602443958827004202c4354818d299a3b9c2ac855d018621540a840c38d5219342b940b18abe2d4c010855f05d6142c30085cf0c061e7c0588ecd1e5e18cc7e140b18a8a00842af86a905d6030c05886a5104e19bc285861f0c564b647558ee70c62332c1ac83210bfa1c2a058c6010cde173c301850b0f3e1a841fa85690b5208444138fc31e461dcc08a80b10a323d742b0462b98e229a22d4c76b197d030e175855f0f3e1514aa880210cde178428595a30c3e14a48608e1701860e3cb1140c3aa9a4ca428580c31c391516175866f0042180c35487de85d71aa42af850b0042568c3cf971b012206640c6872b2b2627b42a28b3d25b23aac17585a50b3a30ac05c8d6506b20cec8cb831d19a50bae1758201185602e46ab45458f3e142cb8d80910e5606340cc81712682568c294876b0c560bac2b185a90a8a3b6a2d4c61f18f620e4781804f1bc229a42d48341068612148818e0c93db187c77389ed167b1a94aad49ed9dce378429485fb167a20e22a2c5451d6227b4073832127013ac68cb831715d53a8674f88b7119e4b8c0ae89cf023e3a8270eceb124fe3bba41ccef91e6a381475a88392035385eb8d86031e561544a82801a9c07124c27284ca956b3d2cb1d8e1685f30be455a438985020b6c1c440c39c063be470280c31e69380e78184851c1a030c79e4a9b91d223ac467923f1c065a4c54d8e389c0737a44e78dea967b0d0419d9520956b51147ff4a699c323c6c7dd901b14d23d3a36bc96109950c5e18b93e08c57145c94945fb9d6237e479886d71ddd170618d8aea82a31ba416d862b29b6054498242eb893e17047dd8f7d1d623e2c6fc8f311dde3f24137804f115e0bac4638fab2bba2cf22afc55f0f3e5544010869b0bf51f7e31d978e8bf71e7cac1855f8c6a17ec0d880210abe1814337866d1eaa3b2c93f8ef28bf700842af85fb0c76180cb0a45fb8042157c7fb8ef30c0a3b2c337866d0d0249fc106957c8abf1aa401085fb0abe063431d86a310aa5e3a2afc0210bf62ad43ef855f004217ec55a87df2682033c16d864d203245cc2b94ab590a61a8a2fdc6351eaa14a4010861f1de618cc3188e1d0ab23ee40d885fb0bc2181476589cf1c06420446888ff0952124c843908d0f4240522fdc1b11de6013c58d8ecb02e6273c46a88cf1f4a3b2c2fd803d1c062ad41a18d0c9f73008434d80211eaa38742af90190c9a3ee280cc6812af93ee634f85738d4a15ca70ec6a900423d5434d87df804238749a0983d0fbd3d567fb80209e571804c464e958362083264bc9cf098e235255ad01b204603f427a88930106099c1398fcb1fc23ffc1c782db2a712a6e47488eb119e48fcb07815c818729a43cf811f156a) (q (ReplayFast.packedGroup 6 0x5c5a699cf311cae070c7d3447f9e4e070c7c0447988fe3e3423c8f7e9a53631c80484772021340e68181b703663c32681cf4303763b52680cfaf2a0e57ca595c3a9165533869bb901c99bb33747a281b51cfd33760db81bd1c89334e1ab934f006d331e0928036997f19bc6154cb98c9e3082651cca318290b6608982d8995f1974651c6551819323608693912e21322e5c5865517050b6652882d92721086ea9c821b22c132263f586128b5b16b460c40ab8ba2462c05546e997da1ba2640d95118412d167119419168a3dd263dc81918d3206c5e54c598f3a48725a2c6bb1eed180e086947285d70bac3014ad1968a2b4435d86bd1f3d027e050809f1375313e62780fb01de39a2627cf7701e23952622d5bd08aa11745ca4ba19666301a2fbc65d0fee17da5c8c39d29f61fbc4fa868c968b2b4483986bf1f412c5e12983268e572fa43958c3c95a341e483a86c11f452b063a48326956b203c5c8883095372e146148bb72e8e2f32544c80923a9217e0d48b548eeb0d84207985e8b5b1a445fd4473956a11ca2a6c6910cba186220ac2b71eb50ff6444885e81b32b5c06c43979b0a35e432a864f1af908fe35d8f9e838f120423b95b71065036606c8887047e0e5c5aa819b0352071c20a8f9931d6153460d87790eaa41b45aa81a9103216b45b4844920b24c1c3f987fb1a160ff47628c0e8b5b1de40cd8b6917e611248f7905914120ffc4cf85ad170a5d9c58b902a8b5b20643bc875516d211248f7930714121ff44cf9285138d15369d18c88882b35cc7049856838f36046c592871916071c6944397847e03644438397185a36c483684151a921084c7f8d6124aa396c82c441597c210f482c841524aa15345028c1b10321ab46b691768a9b225c6148c0f0a3b1fecc5544158d5a16f46989064872f08fc06c88871b623e645b498eb089211ac82c424585d6361a11fc0d9110e0b1c1cb823f16aa06a435c857f0b0a09148bd851d083e2ac45c18b8f16ae2024100841514fe2e0228ecb5503520e5c16392871f7e496c61188090c9e105460b4245858e5bf481d93cd0a3a425c84582451e42188c5b3451d8a3a1a545f892df16c1147694392dd184510565aa81ab035a147498484030a9a448a11fc0d9110e0e5c9f580d9110e0e5c163823f0d5a16f428d8773267210542d6877508260f3cab48bdf2612462c97f81e525b910567e08cc7090610548104775858e1ab42de87730a3616b47df87751742193c6114775a31607ac9218cae8b5b31ec2418ac1082b0c1c7b3423f81b2221c1cb823f08262f7c5af82010b5a3efa11fc8870d724a1c7e08775058e1ae42bf839720762c345d085d12a1259a49e69469047e2b4420a4775a99611b46278cae882b1dd410084148eeb31b42078c58882b4b746a1840f1a010e5e544906c858f0e5cc7040d981b20b1c5aa8415185a06a45c28c2f18362da48f78a05112e16d65848c2a882b1dd4163c0d917c20b1c06c8d2b16890d463ae903c858f03645f080d9058e1084c7f92c11ac10b1e20a82c706a2036421e893b110a30ac82c8f99044607c40f9988b1e11105606c8c2c858f0b1c1a880d90d721e3c2da8ca31a8235246a38c69103247bc2248415140a202444b941b1a7e1744a8486170ec231c22dac2c701b230b42da8c45191a320421e91c713db281485e8897245116d606c8351058e30b42da98eb08d6212a2dac93b033654245c28c1b181e47bc8b6941a858f1d9c1a880d90d723384290878f13da5d0463c828903360b1c5f087670a421e3c63c819b12763234aac98eb1f190b1e6c08d471b16322c66e8819058e5f5a1a8c0d91b6108c63ad96ac81b308c41a885b516aa03640d486b915362214c704a9b8f1e2a6c6638fc12ea2120c3dc902095371f043da91232f56334c7bc40d98352419c7ca86c103061a2c35c906d20c6165c2b585b10afe161c3e087bb07fe5d9482e8e871cf6401c83590551c2213a413880d88b6b0d4411893eb168911ce8338f950d82418a1a8cd0316aa06a434586b90f1e0d4455a8a892dfa1f043da893126b62a6c65f8f711c9a0bdc3e6435186a222141cb43518462340c5aa81a90d721e3c3458d0b035616c42da85b70afe2c34442835108e6496c4048617197111ce966913f329a5f9c13c870710510d4685183511f161ee4239935b195d16e62dd85b9012d340e118888527d62a22676c09328bd2ad655a86bd0d7e4182118c2310eeb2d548d781a90d7108c611887751689338635c8d5f08d91dd61188767055a33840d88885198e63840f581f10eea1d3c3a5851b0a4e56ec1668fc11ea63c8470d820526d51dd6c708599198e07ac21a876718f24ce43ba87b327fe120c8104ce184623384663846d313a1e441a68299275a3a24baf91cb26f9338611886b90a425d0423697ab19a63e8caac95bc99a711dc83c900f0d821f0483a4ccb853600da663cfc108ee41f265fca8915363e3265ccc170d2a2fba54dc6bd0d7e414c830847d0f824012118c231153532be83d86bd1f4d0d4635e8481208d08c6118876726722c345d085d1110a0d4435c95090f1e3314092935686a30e5c5868ba10ece1ab465790b50e9e1d2c29395bb059a0b9c1a885bf0a024c2440487bd079d32be34581eb2e8231ec7d38cb9087a111c34a8cc698e304946624ba1aad2104c60b447f88fe) (ReplayFast.packedGroup 6 0x192a638c74d0e9231c26c2c7491e9535f60cc8f8307bd34ce19582c6993336147694c579a6606f40db8e4698930ffc9df460fa542183c9624aeb989232648b740e98ea22bac0744c539afa314c1e38c569c971d84bb64e2fa3921ae242bc857234515ce2b98e2f1c9606fc76f4e2f836a06cc7174fc38b0e4a927dccf8306560d6c9b24fb18222444a6d7c02d004600ac14f8dae9f5713ec7c34fa38ece1e34bcc810d2ac9394e7f78e531e2539b67368f7e9f2b41b483486bb20c9253e4a788589f2314042df4f878aa6445a2c2c5852a653d2e10f8f4a9ef7200c8a198d68df3352437c96289ef314849ec4f7580420b425a1c10f2d7d1576c0f851722be15720d2cb43034a00da7b7c80f2a4620ca7b3c26725853b1e01e80411d8d3d8e1d88fe69ebf0a8c9104f5d83e24d927aac0fd2d153d4e2a796429df7181c7a04ef19de23bec78283ab1fd12a7e0bb8a9e9183406c80a8e6b2026230479a4f4b9e9609527a7c74924d53d2e561825c9e8f13a4277907e9e8b09cc7f54ef19df60ea41d38ef09d3b1bf4c7c4d878ec6361a74bc6331f61036e35e80da9b0f1ebc68fc10d1fb131fea5b856518fe102a68ec485200133ee0c8962299a33a7466842df859e0b7c3a84cf7aed20a8c1918e8f231d338e68f8ce319f5000e0278002808f011c21e8244953f0ea454f455f99ee157c68e4583820e160a668ccd11b0e05e474b4f438f4216ba798c0930295160e2c185c49e5f110c40d924b234d10566f884151ee132de21e8cb69e5309e48a942eb8d824832122c2eb04893c9e279866a8cd313cc33445c589f61712790c5d31f7d3c6e14e8771189232643a84ce3878e338a67fc5d10c2d339667283c719fd33de2af8cf69e230f647bf4f0f85021dac9a54f03833219ca68fc3bd079a347a6a7c5bd1a9e3eea510ca211efd3bd644590929a4b0ef41e68d249a0b1e446824ef380f66502722c1a91c890c563c283149d23111c74890a9199d35a63c293fe948b1a7452295ec95ef207457b4d5bb06e42426a7cd5b1a9e16946b44d5b8b42356a76dc5a115990f0632a83c09db306a46f04ed78e1e4ed48bf946a9d27114cb5c974885bb0b747494ed5921a278a768c70f206d3b363fc83c09d97203c3fa8abe9d9310cc8044eb1a55653b454b4cad866632b2378c70f078e10fc3784e99878e3a62750c7f524ed3a7e1e3902c9d3310fc2434e93a4361382673c43f0f06339a748c44723b1329e9fc93e9279e329a747c79706513a1e4af87109cff248c5034775903210f4c158775140939eea8f87a7016e1434bc24b17b0aa60b2150c2a1162d396e9ef8d669c370a4c21c90428c4310dc3104d738316534265bc447196d1ffe2e587fe8c431fd431041fba1824c3411981fa8fff20fc1b087ff286d34aea7f8c5fa2da4fa254dd13509bd18861b18621311107ee3b981fa8c43601c824862112562a4241cc4391d211d4e1a69223144a5d04b1590f9204d1bc690387d50de1135e1af84d68cdf17247af838085fb0ef49d3411d8d5e047209cc43905f9047608e8cbf02721d8c3378bb723361a7498f466f8272047460d8c2f0cde1ab46009181140e249498f87631006550434e85d1081a185c6158137079a1fe49928bcc827332fc09c811d084a06a46f0931e827304746178cbf1836206454d81a9055a386a08ec11d02720dac6168c2f035262cc8e28d73173e2e143c3875d04635ab4615413997c230b461781391a5630ac118931e82732f84695819b17c230b449d8c2e823b30b46178c1b10322edc73d81391ae604745c28c2d176e1ff421997f1173e3bd462f411d90722f343fe8c2f286a30a41de835f1836206441e81b10d5a396c98198971f8a1d4c5038a05228203ec49288970e5e0e04423811d13b539ee0d48139827230b2722d98708be39148e14e73877a626a72dc1a9330e117cba08e45b14e391272bc2a3302139162938525331200da71bc7411c6d13763ab84dc8eeb172c3ba4e1d90061a749bc466f8d5e174c615864d1c3a30bc72b87630cde55042128bb70ff2391272bcc2f1856193461687f51c8b2e645e642318d5a462c6008bf30f0a08c271ac2a32a61388e2a085969c3b174c70e869d029d38766158c2f185230b43bc8755197e5ab40d48d739ae64714c2b4e1ba70e385c21a8e1a8eeb1ffc3ba4e1b8d1e30a43bc88651412267c4b781b10d5a1a7c6008bf31a62143c3ab982d10da516c29e4e198f220d34baf4e17884e4fea708c427317d37ae21e938d10d537a62b39058920b03c44824de38e8e1d2c3e14de18d3a43c26d9c1b528cd36c6a10876323cd362e7df907b08f6411a6c3ce9d19a23ab26c2c26504de3f826c0c8091e39357e0c8909b1abd35f61e683bd18c135be6a8868c9a07024c04585c499c31f042284aad9a062ab20e0cce11e5a3e840e08ee8838735bc0e18f0f037e39fa0e1c1c1038638d2170c00b05c235e61c983e08e531044ad247278e521c9c04b447f88fe392a66eccdd1af23e8224dc501093535e666e8f2d038639526bac09d0146378a09ad4c907f60aa409a80369adf39147a281c51dad35b694a87b90f665b2a6b2c7470e961f1a6b1c78f2c6535862828cda9abf36cc7fc8fa1090a40326abc30708d9355653c802f2cf917e608987bf0bf135263a4874d0f8d350608d96a32fc134fe7b182d3005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a7218bc0fd01ea03bc80d8e052ace39aa0ffc1b103fe3cd418d825f0dee3ffc64c82730a3e086481181670126599417c83170daa448237bc31b32c507fec8d816f0c8a4054323861f063606c40da81b71cd640449698fff0dee465c0da8e6b203e13a402981b1026e46cc0ff86c122564a428d9d01f09d2046c09b919f24a646cc895c9eb2256406a37bcfff04be3264139851f0432096418e90230dee543a8d9c0fd007a13a402988352d3a23241e697e0a257161c28085a882df0c6c0d8816e8637646c80f81b1006600ac08b812302563cd40da81b71cd640448d191c70b2a161c2c8901b202a1b0402991b32aa605b475a901f0126022c070831d06363264af885e1225627aa8d9d01f09e6048c75a81172365471e0958f35036a39ac0918eb5022e00acc8d901f0362038c045810720361b04279816d2367187cc729252a34703ac07e80e30b0e406a8cfc17502f63be48cbd38f1d6945fe31787f0a2f35334735510d8362533286bc10d0a9e632a6d7d59d325648ec7c387671b5d0ba608c862d06f60ba25a5c2871695432e20d8ab1177d3f160858fc4a17f111486550a98f3621f27fac5352af53f6e2f686648fff028c08c88e911d622dc46788db118a56fc4e7819d141e51d441087fe8e531ca47fa4e63823e0ec40ad4ae18136013407a803b15c259ca3cec79d0f2e0e92720cfe510ee475271cce63075638e2716c57f2d812c0613b8fda8a27015402b8e6c81b7188406d451196020f4c2444367851e10f44079177289a28142898511217a4cf41f3836706d258226dbc5070cf52ea608c85f1027d289e5b28a2716dd2e962e788032e4924f62ba89771b6d19be295866e8fc71ad408e451d882614723eec7590682243c4cf8e2c8e5b10f42f3466f8ef21d64208828f1d660d0499e8ac5090e1e9c245826b09ea060455c45e78bca19341b0840f289624943fc83cd0cde1f8a10dc21b2a7209f4b7243b58fea203cc50415788b6206c41d87fd06be10741de83b52e7a4c6c42288470e5a1cbc8bb8f2f140e28340ab8925125a276c44d9443070249b486b8269042e08a42f3946d2e6d0ed61de841d0ffa5784243872d2a9e25221a4c41117450ce6c2990a917450cde85e88970fba0d2206dc413052647fc86f8947241227fc49e8987125a0d8c21c8e990fea622488683c710165c9c1da8339066e036c2444ba384025ef25cec80f27b6504c9204b9596b21e1c7b743eba17e0faa5c9d2c11c82537a5accb93172a112c5d480051749112e35786a716b22e4c5ce815922f20b449b38ba322fe2e5422587cd08ce3c4a8bfc87f174d45e65d28b9f173a19545ca844b16b22e7c3e68467041a5b7a65bd46f196d3f6ea3b8fda917f22fc58251758eba21128b1cc7b184a204c61f4e2d958a08947165127a4e22f4a66cd1271759332e8cd99009983107c98d8341236532de65b8cc0853f0a7c66544c781e615bc2634c8599b232128b0d90b17d5457e1368fd4a2632024ba54cc98ece44c2227c44f08aa5ee46354cc1998210dc66451359c325d0494a9222a24f088c5d55081a1022f627d1cc3717162f4cba38bbc992b0cec64a4ca18f1a3e8c650511d88d63e9a508d22714212e9e5d38ba5173a2e543108b928f0318845ae462998622f4c60a8c21180e1e0412484c50b9618a2878cc21179630344058bde85cb10bc172843088e35d0423850cfb00e2f5a5cbd0a7172e46245e550c98eaa552a84fcc1917932f2460a50998d1250527b6c2491ed9424e24984caa11b31ec432508b90ca47b440c8c1ca10f1d543ad8bf4a1032f140028bf6a0ff203c40d8bd2a0fb1d243a687c298cb088c6324e5d93565a6a5cbc45b172d38c67378e5d075638c283cc78530ee45da83bcb6f263a301a83ac75d0eb62df20d2c4030349419e3b39066a0d720c48648832a0cf34b45a08cba85cb1d9c14c834d05ca4eb266cc869276e4f6c66c4c85990a21a2831c191072647821aec35d30090ede40983c702b24c041db506188822a4253ec77930ce29f2690c8111a4141768c887cca0ab458c1c4c10507112f265e4800517b934863bb8d20a08730641718bd6a07b429cc358bd0a05310f45e14c69a2f262c46344c6196b610745b842d785ae0c1a227cc6b089e318266cc81919b1321640788191909409e73a9025887a2d7a80ec7fb31413d0e22498529a4b44745ee4c57886a315a672cd2519c93a4e27a8f429cb71e1c7494a9ba13e2a6a56fd43915bd36168148d848f7f1efc72d4ce18226338249dc4131275179620785e49d67104475942a18f2e0a827eec041290d2b860268fdc945b139c51643b5902a0ed240ec18315c104e620981388c5320743144a7182f629c24ebc4ff13ad2c8e0798b22969313a45a444cd89d2133258ec75d16393f3e2f58fce8daf1b5c44950198226141c6c1441997c62e1c20c8c32a01f2dc42098b5ea00f2eac4058bbca00b045c0b54ffb810201ec2df4ff98c8a05b27fbc1f12aa5239e4738b6c9fdf227c47f8aa69fd70a041ce4fe78d5204727ecc5ef02813f260f884049f8b0b4ca9d4fb987be428a7b1c87908dd3d2e0f881688df358a437c96531a9116363c687650b1a3b7e99380e88b1b16343c785872d961f226a6cf832caa3ee2697cd2f086e353276bc7f51dad3b4e2c385bc9c87390c1d48f629c8f191ca9f464b8caa) (ReplayFast.packedGroup 6 0x23404a81b11ffe2d3c13f82871fc23f2c81182171d0a3df40218a9d0196406c1a7901503ce14a425e85592026124c255895d12aa241c4b094c52bde0bb42b5958f0f4912f680d80fd1f9600fc7f080510979079e80d80fd050e2a7413f8fcb007e023404a8091169e3f84028825f03ce12f68108ebb2ce605d40c1817b1df2407c75a812314c22bfc37341e784be0234a398f3503ce05d40c1817b1df2407cada8eb483cf03f401f8051112622dccab81e6869f3ffc7428f7d0196406c07e828700862a7413f8fcb007e023404a8091169e3f84028825f069e227c47a84bd20463f2cb8282ad019d2a6e9f19020897b3ffc1438043153a09fc7e5803f011a02540488b4f1fc201447428f7d0196406c07e825f069e227c47a81b12ba60dd4b3986c1203e18c478192b108364a8c1568ec8869f05d40c1817b1df2407cb128eb481973ffc1438043153a3a147be827f1f9600fc046809501222d3c7f0805104be2b6c80980cb222e527c7c385290aaa1e7cc0e902115861e44ac78e6b01de0d3cb608a9b0922187c2558fcf11fe407c44f863902ea3be21a7d023202a3abc249871b2e1a12aa065cfff050e010c56d9013153a3a147be9023011a02540488b4f1fc206c42b580cb0b8e14a41a7901509264bccaf7434f9ffe010c56d808d03623a147be9113019715ac13f828720262a747e5803f011a02540488b4f1fc20144811825f24ea1e3c1a780cb097a341c79a8e6b285a22ec4a888a32bde05d40c190151df249cc80f4adba3d251a43c790d6953b408c27a84f12036404c8f48d6328d1010e7ff8e851efa09fc7e5803f011a02540488b4f1fc2014414390231c0a010c54e81f103d607cc77c8f351cd62b6c27a84f709e213ac80d901f20265b7480a4adb81ea097c046809511265a0c55c88b7203614a4990856b0b7d2a767be8175093307c477c40439d0a3df4702827f1f9600fc046809501222d3c7f08217050e097c0d89011008639ac24c81ef1df112660d8825f011a02540488b4f050e09fc7e58fe1042e00fc7428f7d1c0a40440218e6b01ea408c0ba8499203e576c46a8e63133b07a479a449982ea404470280f5050e408c046809501222d3c7f0827f04be126493f8eb489333f2c01f805114c2404c27891d3113e235447a8e632e0a3cd4b01849892ff07bc735404381ea3f84028902301360becafd88bb1206534c12683b10dd63abc77c8043203e060c54e497d8b0e16a237bc1d9041918be31d862f2c151a660428f7c8acb142466d451f84e64b0a25ec0f501de38146838e6a839b04ac0e69346885b0e4c7e5437d812a097c26c8491248d0be6ae392ff1cd652bc159c56b2be50986a389694845f178430494751d69079eb158e6a82df0274c6440a78afe4bfa04fc2b3204102160b79021010a3aec117809f0332202405381eb202211348a19620814f40840428ebb03ce381405397832cea4d0a0f3c0872042021475d96fd1cd603bc11796191df2079c04f809b04c222e4b1a8b050ad60bb417c88af118e283c75a9603245e2aec7b18d2885f35a4c29486910d2a16f45b294ef16e1098691f88c52c2e283c80994851d690216130822f03ce027c0438bb7023a202430f82f91d6a376477c80850c5e18ec808831b889a1fc217cc199024a4f744db922f2d425214a58970e845f0be41178ef92042407c35e818303ce027c04381eb03d239ac077820711d623145078eb52c0634a217cd021203e0ace35e8261810e2da2117c1e7013e021c117880903ca2b22117c1e516b5079e1ba816f87b2027e043809f1ffe2d741e38b6e815b54f45c740a1ae2a45fa04fc1eb05f1021e0fb816f1d561a0410081e71c0a021c0d881f702de3aac9bd851f1df25bf480d81ff015a468c0279481233e408429a82611d6a027c8e99789119215ac50796fb06ea562a04fc16f1df206c48cf81f71d5652049bd804f015a468c043820103ce40841308eb50232381418d83bb2dfa406c0ff81bb1b5636a421690230a0a028420683f3090e5ecc345894d013e178425e876b0ac902860b7948103ee4dec043842d1df206c48cf8eab009e02b48d1820103ce098475a81191c0a5bf480d853503fe36ac6d49009045e0284464973684c33814b7e901b0a6a147c0ff80ad024a580c9ee89b7259a06bc80485d11f962024a0a82b304c250a47f042b39146440c4ce8499083e1a62117c42d2046402475a81191c0a36ac6d4837d027a232405086f71f96126411740a1916225fc06085ab0b5e02f4159877b0142437237bc5330db6404a216c26d04ce1bdc7e5437da0123ad41be8fcb085a408c13386f7a57a3f82216d0091d6a0df47e583752ae21b6c4f5409f8a6a2c7cb9b897b119216ac2d788b10ef64d8c05e8759013d0c6e3478eb503ee05bc9bd8ef91d565bf480d81ff0362467c809934517522324458895b15b5079e0b781f7221a4dea043c1b103ee05bc9bd831b02de3be40fb937b03623aac28f86f7214652041f980871d6a1a048108fff2dfa406c0ff80ad2346013c8cf853503ce474c88188c9055a283c972842c83cf32641e581e712fa58c237bc1f702de3aac9bd96fd1d761a04810451f80760c6ea668e0483ff13cc27384ed203e405480985910c624bfa0b7c2010362646c80f816f0c3e191480a938f1d6a00f418b84e900a6467c0ff866b2c92)) (q (ReplayFast.packedGroup 6 0x629c150821f0432488419480df1f96138401f90150c46407c0cb94c303ce025c80d91b718ea011a058c0c30c3e02c410b9465203d085e06186f71df2188c80a861f001a0474329864f02f2077c0ee80cb0c920bb473581d31e6a013c0d882593302454cb2b8e8f0f8a408c1528fb12c8a406c70294af00762c1445d88c72dee5c1ca3f8fff04da3ad40ca842d297d02c606582ed01861bdc77c81d31e6a077473581df009e00340d884e30162407c311901509f613fc27c901b2046404ca5780412b7e22ecb7b97071ffe09b47948fcb26de0ca2058c1df03ba00340e98f351cd64044283850309fa406c80990150926598405840cb801a09540e981df314e032a0f3c0a30a0e140c80d90132d0a124c95f40cb83be4044006825b242a32da061c1d31e6a077473580a30dee3be408f81df202206c4061901f0092235445e80cb203652bcb4295fb2b7e035c80a8fe105da15ac26d81d31e6a06c437b8ef9023e030c80f804911aa22f40ee8e6b0196406ca5781df2022028cafd8fe12b7e0bb481195db28ee3f2a065c1b103a63cd406180cb203d030e37b8ef903a6077c80881dd1cd600340d8819703fe030c08881e6818706c40e981dd03fe065c79a81df0dee3be4006901b042e016c6da86312cce438c89c8e050186404c2998bf11e460fd495197fb1bca4fac80440c38c620be47a688bb01863ad210bc1dd203652bc37b8ef903a639ac0d890151182085c2738c9714c23ad20ffc5070a0613f446041e79c52025c7f0832305f62aba065c6f71df2047c02488d1118a0444326821329325bb47ff8eb528460de4a3a8dd92bba408480489eb06ea3f2c2a584510db633b43c788570f89010e10c9656801b02440468213008608bc00681eb1e6900360f3824b03fe032c0468095001a154c2aa902105621af480f857f222618c456184de8563092c0ff800d0a9e404c02082b11cd603bc03080430302032c12f81b1023a59cc30f84ef2c6e407c31c8ef8801b0ac473580ef049607fc0658fe7203614a412f8ebb0d82408480f85590c62404c8ab84ed0bc218140068eb48563010c0c081f7049607fc06583bb04be02340d895eb0ee60ac480d84bd0642563c2c990fd214512f607e85490a8e408480986bf008213b452996728643010c1dd947b06424d92158c0a50a86160cba082b0869f154c2ac901b1eaa404a125c1ff0a52010c1dd81b11c0a02741258e851efa17a445588db26ca07b477c8251823e067a125c091011a092c73580611c0a07fc29480cb0086097c0468095036206046d9957b157215ac2cf901b0b8a1d9456186a909bd07fe0658043011a02540d881ff00c239ac74282510afe16fa128cf7d01de060412f8091011a025480d8251097a03241a7802b0ad650b445d88b7114623a401e804115363ad47b59012897b3df45708e04869f3df406780c9005e136430f834f0c8a3be21a7c0ef023e55d446a84810c5a402416d8fca84a313d427684f32046404c80f86310e4507fe048808d03fe092e1098f7c83ff032c75c901b2c56381412f81ef1df207fcb4140cb8196079e7428f7c8197092c79a80cb202a010c1dd825f0122023404a81b103ee0944702834f097a39ac2e3901b09ce5a0c0f38ef88b8f06c404a808d0122097c02190150196092c79a82511c0a0d3c25e96d91cd512f607a803b0302171c25e901a8b8f139c57044bd80a616fc2b5942d1176228c58c84e5203e3cac809434f84a2381407a803b0496010c0c08f350196405412f8091011a01fc04a81b1069e39ac25e901b0b7e171c2b5942d11763e6c3939022869f010c23d81f3202109461a78250897b2a6c9249684869f010c0c081f704963cd4065901500a6097c0468095036236bcb1580c90d52406c7358e3b0056047427396850d8222ec80f88a328b2455c3008ec684a34084021818104963cd4065901500a6097c04a81b10d5a445c80d8ebb09ce03f454d967311d2236cb77424b8496074c7be424b83d607dc021822f87764d92065c0cb0dee010c1dd8f5c83cf07b49b240cb8196405474281b100860eec2948ef902ee3df434c8f3503ce39ac0f9936483cf3be4077971f1df2047c029825f0c3e188c80f91570bc22a0c809822f0c12230c75a88b7259e1304a1640cba02a014c021825f0362032c702803b03ce3df437b8ef902ee092c80d94a709ce474c44981d311aa22dc79a9685023e39ac59581db2021092e02181e71efa1bdc77c81770196381401d8529202a06c42a5901303a63cd408f824b01da0774735424b89ca014c12f8a8323a6178446a95df02ba407c30f915683cf032c7028529202a014c021825f012202540c080f503ce406c2a5901309ca2a0c55c85e11e6a522433d89ea83cf405402981b109ce2ae4a5e8f35116e079cb1a81e91cd5079e0f487a4819714a480a805300860eec12f85530ab2406c80984ed0082092c7be818101fa032c0f388931f9615ac3d288a9050209d4ac78fe11d5e0bb40f981ef2a360942125d01500861bdc77c8177042e079c0ee94ae842f07743d240cba02a124c02084ed00a6010c12f8091011a02540c080fd1516224c47f88a93072408c66d8fe1042e079c2b587a52b1e0bb406541e780a613b4020825f112625845418091012a5a3cbc48fdd308d032e021825f321e092c77c83a703da4042021c25f0122) (q (ReplayFast.packedGroup 6 0x36bc0158f30813f48fc46e80c2811303d40448e04808f59240238087001a2da450b86bd0caa198c810809f1d6a49f477c8317024e07dc94890a304be507204fc00d010e2da435e90210d82406c023900903ee4e3c77c809f023e181c468923f11ba030c7028daf283e428a061c0f50e51027e0939020808f003404380471c0a00ec07a80c3013e2da450b938f16de19543318ef903ce181c09341e7801a467c46a91d304be0f44a178ffe8187021c0068eb5018659245b740c3810e00345b48a1716de1af432a8663204249f477c80c32c0a049e3408f348187011c70280f5007600348cf88c923a6097c1e88fff1592062c40483e0808f049c02380c2824f1934043800d16d22dbc36086bd20364084ace8daf00561424b038cb481871934043800d16d22d945b786c10caa406c5b38adb100e4a2a044c00d01de39ac05291a2808f1934043800d13d62b6c80d86c116d1006e37a858f292d00360618e6b133a030c73581e72036041c0238f7d001a381407a803b0112237491f801b203e085477c8175009e06c408f809d0bd206742948eb9202a13a4aef88d523a607cc2c396d91a5240446b58501086e408c80999750106099c75a8fcb024e3f820f3c00d011248fc00d901f042a3be40618e6b008e3df40d881f51e6a168c175861f0c46571c80a400d8036407c0238f7d001a406c36081e6801b030c735800d0c3e006c80f82151df2188c80a95c72026022447f8eb90aa659f42949021092217ac12b41e783ce00360618e6b2c56003446c89810036407c0238f7d042a3be40ba81b103ea3cd4175901b15b6154c809902109de1af4c94400d818639ac080801b203e085477c80471efa00340d88247056201244e786072022546c1d881171d6a3cd47f096072216280c59095ea8113006c80f82151df2030c73580471efa06c446881e90202085c18c8049139e181c08b8eb51e6a51cc88f910b01124404af5431991a2091c80882151df20ac41d88fe103d2006c80f80471efa030c735861f0c4640542c8958f06320c7c190901b0d820472190c6371d710ac60238f7d042a3be40618e6b036202c44ce41e983d2085e02382b083d3011c7be8e0501ea234447582151df205d40618e6b001a06c410381e903e63cd48088d290162027421b942f1bfa085c46f401b818639ac0238f7d03e6085477c81e91e6a047c0d88175003623440ad951b001a595200dc0c31cd6003447f83210326006c08090171b6a140c28590152026408c24982f880370c8491f80c31cd6011c7be801b203607a453085a28643237446282151df2030c73580471efa07a479a811f03623ad4c8883750642381404e819e8643011c7be80c31cd607cc808847b1ffe06640069589202d0be6b1585293071006e02380c31cd6003400d819905634d94123c0c303e639aa117d4ad0c0d08564bf80c381863cd40fac0471efa0216340808483cf187c08e40cb809a20d41a78b13202a590c80940c381960ac477c80471efa091c06182ed014603bc00681b103ce237c47088d3117a181c05880d703ea56547ff41f58ad6187c023800d07760eac8518fe1073209547e580350c5a138c260822e8197032c06180471efa0ac477c824705da03bc00692ed1ffe3ebc0238f7d02ea00340d888df11c2237446988eb0c0e037c1038fe104aa51dc0188fcb2f0e18b4329901e8197030c10a8789008e3df40fa82b11df210d4123800d0362032c23192ed1ffe079c46f88d301620ef41e382f919dd079e15881e685f302c41b180df0902459c9349748842b011c7be82b11df203bc68040cb808e3df40fa82b11df2066c08f8175086a091c06182ed014603bc026800d0362462c7d78d0128ae237c470878911a623dc05880cb10423ffc06f83bd07863f8412a9477042a3f2c113803f0c5a27bc92e8891098233cc48a85150b9a129424a42b183e207d60238247033603440fa80c320220bec7f082ed001a54fc35a8255314e32da123c0c3014606c475a811b048e3be415888c311b606740f897628563011c7be8eb502f65f841ba82471df207c4023800d137a4d92123ceb50236011c7be817b007a066c06180a301de013406881b11b5205540fa8435056223a447588ef116e233c46d88c501ae181c058819d0f1220843ff8363048e0a4c1bc975c85633ad408d80471efa05ec05180ef0362081c10b824b91be067a123c61f0ad6090c12391d30032138c2608491045f136480a4217808e3df475a817b0362231c46996052fc2181c05885e10c9e0dd41de861f203e4adc7ff41e79f5e3be2061c0471efa2c1c45c80c31df223747d74127873254e415682db2b4e3812061c1f10186011c7be8b07116e23a407793651c8e048c0238f7d0362049c6bf86350c7e407c3f88ad515a64082061c0c3008e3df458388bb118e3ad40bd97e106ea07c4a6093648187011c7be8b071172237405181b1018603445ac83231fc2011c7be8b071172237445d88f7014606c40f38fff01960e441ba839320123f2ca0881f11df2047c208819c83cf3f840688b590646011c7be8b071176234c0d8849901bf0eac05840cb832200341eb40c39d6a046c0cf40b182ea50ca023c1dd03be39ac80880471fc20c8c17d8b58808f030c30f86f71df2074c79a811f03be40440ee8e6b009e00340d88059019628ac0588035042a) (ReplayFast.packedGroup 6 0x29547db8a5900b6015402b8a1904021aac52184c51dca39447d981c510ee3e72337c2491461192602c80550f364e0c012802300aa015c35781af143221dc4c7462f8f0a0d4230ec77b2c39179e0989431035d13fe06984fe8b9b0f1c1de8bbc8b8f0ccc5c445c5995a335a2d1c33b16b1167e5c18c212f7e2f7a2cec23d08522a022c9c7fb0d2651044fc895f27ee262c9f786748ad3145c2b4458f901236243f845838b4a40aa2b4c7730ea1157e4d489888ab3592465c45558eae169458b89d08a931d5c92f952b2f8514463de85108a2b1e3488c451197d2143620e8413175913feae689d309c31dec287859d0ae912f63c280d3127912d649f8a090fb5129e3bc875906820a3c43384111d66272473d44a58c1a1564a754499840260d224ac201109d113e100833e885b113c69743d7889234521cccf9f10ee3eea11fc5a50dc90886a7b8b6c82df3e9c9b98f48828b040cb5f401f803e2162055c5cf0d4a1a748c5868d0d4e149c1c880ab1ef605141b983711475051687785cf0d3a1a3429285270d4a462c35383910156464c6f08f7b1b12008431886350e961d3c428820d0fbe4ebca24846b0856263c3a980e88157173c34e868d0d4a1a9c30f938f041a08843f68633073200c40a28147017208fc6f090ef01721a7440687ed041a149c3a5874f10a210348c58803270e102c44480ab086a11bc0b787c1252a2ba4193416f87b24e3c286816f07ae03440718389011a35945a28e5f0e1a10b44348a07130e1254436859b178a2ebc8878bf6892b301c5e38923176110b61ec8ceb171e63ac6ae416f87b2314c5b18b610b36382c79d8eff02de40fa1ccd0ef1bc208349c7869d23161a34293874f10a21034401839921a2102c05c814b259a10d40458ced01c60f5c5ae8b5b16e62dbc73f93da87af15cc719855f0b362f141de8bae87331a7405c823fa75e11ac4c785690382080473a9295047d08866f085cf10061fc4094822132760e2c74b43919ff6009a110c5cf10061fc434e86a70d4a5ad43a590ef00b618c489692f704420e94b97870486f30d54006434f8fc602e219fcfe701710c86407872c863f618c662431d862236c218cc42528090c5e9a393f305f32094a6742ebac2a18ec9b340b996d24c7c05c869d105661844018c2b176e2f8421d82eb185e203c2f342eb96d24c7c05c869d10562f8421d8c2b30c22edc1e6877122b6606c40186ab26f230a47ba951119fe2e7cab5886f02524b1496698792f6234c481740b985d62da498f869d100630ac05c8a4f14a630a45c2876326f25504617840d08924f6c4078a07141a261c44d8cbf21da2edc3fc83cd24be42b48f98511090e13dc3e6833f054641ac30f8e2e85d74c7c34e879f029e1e7c5b4931f0d3a174440186a70d560b441068cff271e1da497292fd15ae21cc43788771a6216f43f88129155a0fdc66242b1a4022112125c87f22b5091e34e882a842f1de421e866f230907fe4038037096a392a0f3c11d16d1067e091862f02d5049e3f28c888197354c09f40b189ce4bd204fca0f28da1872044c0891cee01f403f83de8113016402b8e391461021e08e935e810b0e4ca9c4047863a0864977400d808e3df4006820c808f02140f3819f0bc2066c023901f001a467c043809f0112066410b8ef9023e174c33d8f2b2b1a187c2839013202a07fc0ae901b0926513c46a856b12ce58e2044c19f0bc2022410b8ef881133ffc04f8089008e407c006919f009e02c427185070a06142c27e901b2026408c80a804104e62e6c249807711762514cab82f91cd502c60448fff009e027c0f38047203e00348cf80872b463ad401e8b69299a36bc735901b019602c49f794a311aa0f2c2cf91d2819700f404f81e7033e1784006919f077a0f0cbf080cb1191027e0cf85e1008e407c0068e05024e064c9c78ef9013e3ffc33d8047203e138c283850b20364574811409f801a011c80f819f0bc2049c9c78ef9023e38140f3808731f6402404f9575042b187c2e94127842a38140cd8047203e00348cf80871d6a046c1238ef904960ac427185072036168cb4188af11a6049c0ad42b1808e407c0cc9925033d092e1238ef91d6a046c10a90131c0a027401d8089033e00348cf80871ffe07d4b1d84a70496013c08d88c711a6228cc8883bf02b507d645781f511a602c2123c19f0bc2085e02397cb203d0856702819f0bc2011c80f8503042a57f477c4215808e407c0cf85e1001a467c04385d30c3e07a20fac8af118e0ef4c8841e9813a515a0f3c19f0336011c80f800d010e40842f08b690d222d8429785d2833f00340cf80f501de079a0cfc00d010e2da4023901f03ea408475d8507008e407c0cf819b032607d410a8609202617fc81081e91cd6028c0068ebb042e05a477c8d011f5e15ac47088b1219a585c88b8e04842f011c80f81e91cd6028c006919f010e187c31a94571df108568108047203e303c6db8eba83eb011c80f819f010e00340fa409f813e23420f4c19f008e407c006808703d207d63028b6483d307a480d8047203e00348cf808720423aec7fa8c0f1c0a1824a2790130ad613b429888f083d3011c80f800d0a0e25f20cfceb50236581446188db001a067c04e80a303cf45e4702419f810e067a093c25f078659547ff4085810a3cd2023c047001a021c5b740c3ab3a)))) (q (q (ReplayFast.packedGroup 6 0xd44107887706aa61d45af45e78fd61fbc3f385e729b62d9a2f3c8130b92321c4d28a071db646245b186ab16e5008e01185e68b1f008c2c741fb804607ea0ffc02303fd0a7e011829e8e4f008c83341a580460692391c02320311c1e01192248def008c3df4135804604d237ac0231add1bce011885e8dcf008c9ce46e58046334a06cc02301b11b860118b908d33008c752466f804628ea324c0231d1918a6011995a8bb7008c57d45d980462cba2ebc0232ccd170e0118a768b73008c500458d80462af22c4c02332990f9601183e48aef008c4fa4573804632ea11ac0230469068e01181a28abb008c6d245138046367a26fc0231b0512e6011858888e3008c6b3445d8046354222cc02323ad0e460118d0886ef008c2ec435b8046176a1abc0231961083e011820e86a3008c63c430380463132123c02316a908460118b508417008c1ab41af804644fa01bc023006d025e01180968167008c044887710de3544bf3408981661e340d786af24ca1fac05996cf08464f0c3c687650a365f3c0449863219a2d6460d8b6718462e0c34791b4841330841e38bca835f0fc488c40b386d620240d79129016506be1b588092252008c3c692750eca1f140d79265242a4f9c8e787eb292e1bcc57d41af86d620240a8815f90f21fc20a8c0231a1502ce011836b25961e343b280b3238a1024bd4874f2b220e7413e83530b724f1436d87c2816702cc3c6975481671e348e793e7016649943f58403242a34b41b592cb02be1adc0a8415f816634b4a9b840306d61d942ae815180465ea425c959109be0e7c3798cc681131e343b287512f9e3614664861f07e2618c2c680890b1a485430f9275041a462c98f844b0ba605444c78cdd02aa1954314415182a2289a044c3f105525ea4063921102da56444c7815f2c42462c044415f804648443b28c7f07ea12ec8aa808995b2362a040c5270ea101fe74d8fa680fb1e343a8407b8ef2538202dc0ab2a1101662e1886480af028c59e95f680ab233c454949b02bd009e4079334804b219c4e4837680473bcc0138a6d004643cc012802714da016402a805710fe53e414e805b0f221cf202dca31004e29b402b8a65078e009443f94f914ea206c5ac91a1140e261c8508247148d015e5188a5d14ca015c5ac86f114b23edc44440578c922222012c05714ea287c518802300b601f403d807f01022994a7c83df078e0094ab1841b23e6144c511845f1431009603f807d004e29b4011808907be015ca7c8763004a466cad5839a811328c402b8a751036287c011805b086a01f403f8a5d06821d64ba3917d14521c341ef8809004e29b403e80250736053456b87690c1a1b8202bc05b10ee008c01390f314d9008e0118057147210340138a6d00fa01ec03f80811462022450f84292ac60ef4a7c805b1f6e119452c881f16b10226518802300ae28e402d9271127e245c0448fb708ca29646738b588113008ca7c805780b6009c536807d00f601fc040846308be109c2128a7516b2287cab191f314c9008e02d8025004643fc53280571432015402d808914ea21dc7734089804e29b450c8089084a651a044c07d00f6015402b807f0102558c1f083cd0ae5016e02d802500463bcc04481af0d5e53e2044c05500ae263c9978a1880b701f403d821300b628640d4932e80b7009c536807d00f6016402a805700fe02040d8805b131e1a04b5d956314ca0f841e68a31088238c477e8f80804f01f403d80250046015402b807f0d3229d40138a5d01122864104844930a6281444b8e4f1452082c4c781af1a5a287c1ad83411531082e34c808908d6009c52e869914ea022450c844930a6281444b8e4f145228244cf807b00fa08243bc875500aa015c10883f307fe082ca3c841f250a287a108c02714ba1a6453a808914321124c298a05112e393c514807b00fa082402a805700fe471450f835b068238f2105c0270d3221044414089841602241088a30841728c4108820b147108460138a5d0d3229d48d48a05112e393c51490bd1412267c3bc875500f6008c1a884130a3a287c8ff8a4705121db4452823d21861c3406497ff0e05082e0138a5d0d3229d48d48a05112e393c5148841238a476c1aa85a3110e0032044c1a91471016e03e807b0411009e013807d00f6016c52686a90415016e013807d00f6187c105805b1461009e0138a1914621aa402dca550d5a290c34c8a7500b629648f68a05217a28244bb8a4d08b227745118a3d313a395c50f97311471016e34c8a7500b60164383878b0e161c34a7c8a6504221fb43fa8a31149a47944f098b3214e46845ac40278d3229d402d805914aa009c52c87070f161c3453282110fea28c452693bb28264792013c69914ea29540d8805500ae47b45028897004e263c21a808923ba28f434a9219279e28a42068413280a28e2044c43514aa1a6453a91ed140a225c85e81b10d72175c044867f060628e49148471143d0c0e34c8a750d1e1d8452191ed141225dc48b877f23862d640699371147a462c52387fb108619bc1814089a19a0e42013ca550d3229d48f68a05112e28244bb89170efe06c4012802300aa06bc3458681004e16643728a4307225f3c5ac80d308ba12f404485770e821eec2cb830307fe1bb474046e5a35e477450f8a3d0d2a270a34cc6af0d4e293403e807b0426) (q (ReplayFast.packedGroup 6 0x1a4c1ac93150fb6164a42bd16d2631213e3c984dc90871e7c1a08378903f08347c54795859e52da2acd0a110661fe45d94391a63e1564651429f8f2a0a7c1c847958f2a605a3ffc80f27b6504c85047db838e1b1a3e7cc9506f11f0e35a82208e9b1d3443a91448f7f2fbc3cf88631112200495347b1820e45422f3c7f50bcd1e963b38572804b1de40124781911224621eec201087612241ee894882731d54209843902720cec19b89491396122c35f982c866f104c19b434988760d223bfc78d19911d0610683d91f091cb620e93cb250242c2394c7d50f9e1044a8e46858ffa1d6c56e45e7878e41242098949304d05860ba924502c1129e3a68749020e42e21bfc18d0bb106b611a8b7104422dcc0d689f3214e61ac5ae423584422dcc11a8b5b06ce2d641bf8b6330e614ac8dc8b5f140e261c2538b570ee2109c5b78c53101e4284aa08b648a570d842078e5a86ff0dfc5b744a784422dcc1b38b590f0e08d45ad841b066657845ae437f84422dcc1b38b590f0e2da4c39886b140e261c11a8b5b101e497c857870d16ce4ef41108b7316d60d9c5ac823516b661cc8cc8a07125a2bcc5ae436786ce08849d7436784420d9c5ab842721e6222421390f305461e44780834d275a2b1c6c3948d046635949cf99032b710d9e5b78769100208d45ad841b04422dcc1518b5d1246281ca7f97c916c508d611a8b5708520d9c1bf834d1ab10dfe11a8b5704425fcc9d7436796d208d45ab8429101208845b98b6d0ef20d9c5ac833b16ba46a4504899f2b0a55245b04367846a2d5c14c89e70852618434f8ae4846b2da41108b7306ce2d8411a8b6d0ef20d04ac289c9214e46a45ae4235844208d49d7822116e62d7440d876323360c645b783c713ee1a147808b58846b08845b9987716ba1d8c11a8809081a10444308b5f16de0c641e395410d0a2d94780964917290d9e1109547275d08d6404823506ce1034aa4823506ce10341bf8b6d0ed214aa1bfc8090ec621845b787f70bcd08d63ac875f16da08d45b04367894e0dfc5b682350ec608845b98b6f0fee2d941b387870efe2d645b59729275e0a8c717436796c208845b98a13142e1a741b3919b16bd08d611a8b650fee2dba1bfc76906fd14ae1108b730f3e2d842958b5f11124cda2f3c69d16c9129e5b187d5101208845b98769094e466c5b78b5f204a53fc1479446894f1da43ea87d10f9e1f4c1108b73107a1a3c34e8b6916ca373c5b7437f8f9e08845b9834106fe1a7c733807a86ff08845b9919b16be129c2958b60835b06b42f3837e835b06b45b0875b10822d6c63099068bcf06b45b088411c12403c8588b6e86ff2d5c20f837f22e906b65b48841035a270c5ab85e7218638245b2900f2881179e4208b5b18c24dfa0d6c22116e61a4c5b2918b033624ec5af80238f62462c0d6911100450886044822116e2107c63087a5201d0226355808886ff1fd45b740898e520224110888b16c62dbc2f3822116e22dbc3fa837f16ae02cc39645e796c21d042f3472996b61a9c394472d96be24745ae472996ce08845b8837f16ae42ec4fc89870e5a2da21bfc7811c120dfa393c0b30e4d0dfe5b78b5b04422dc43fe8781053a1efc4fc898706fe5924394437f8f020a741108b7116b61ff43df837f06be2d723dfc22116e242c4c558b610a2a2db21bfcb6516b60f341108b710ffa27e4492898706fe08943e1870d1fc51e065af8b6f0bce08843c08b7081131aac04447a59c122d5a044cb5d0fb62db41108b7116de1fd43538b670f7e1e943868b6301125c9c4f489b113e260645b547db96ba1e9438687db139a08845b88b6f0fea5eda3edcb6304422dc43d2870d28d62da23e2c33b00191f0eb938b5c8f7f2d842f387bf16c51e965b187a516c21a9c5b387bf96de1d061108b710fea1d023d2d2ab01111d069318b688e7b249c8c5408996d202245b686a716ce2d941108b7111961cf2044c5e716d22d94327822116e21a4c30f874116b6174c84b86a301124fb23a0c22116e22dd44fc89870e5b42bc5b7422184422db443f8b690e5a20945b78b6716ba19541e387410ba64fb482393c307b11d061108e1d16d91cb61108b6d10fe1d8c3a0915b0e591d061108b6d10fe4b92396c22116da21fc40092a716ca08845b68b6f2c922da4400868f10fe1d8c78f86a70cfa2dac5b385d30fe21b3440885cb1bb642da110cb6916de088432a85e78d4e2d9a110c5e710de2da45b7831f0442399c5b087410e5a2dac4cf8ed084432da42f3887304420c7a3a0cb690bce21cc5b7831f1cce2d8439684dd0e7b1aac5b1472d96d2269c4f486c30d1e279c3538b5b215e2d9a394d3a516b908863cf869f30f245ec4f38220863f2dbc5ab831f1ce22d7a18fc31f16de0f8c3948b5b101226a4c14910716b22d743788b6a8e530d043ac831f16de1fe420d88010ed22d7493b892316d6252c4e691071d3218741b8837316b22d8c15183908bcf2dbc3cf85e716ae0d04006835516ba5efc5af982923222d6c41187f924ee2daa2f3c5e710024f422f3c77122b64fb2110c22116b10c7e2f38b6f16b20cec2e88b650d562d8c50a8b6b0f261da418f45e78fde17449f686891d6d0b9e1ec941713ce10a4350979905cd0c7e5b48b6f06760bb43f3879f2c92179c347869110b221845b088891eea177c28d831f0ea2) (ReplayFast.packedGroup 6 0x307c5ff85a1190230945ef8bcb0b3e06943cd8299230e1dc48788803086e0824c3c85bd07fa0884232902f283e0b9c1ec8d73282e1b9c1ba8f0d1bb23b0a1fec1b108760804106851b0b7a0e62125c7631902309412590f085bf177c01b429f887a0a3c2088ca4834b2d644318c2105be06945da8429059e0a7c5f8954321e10a7e5ac886305be06945da82cf17be10e4149883f06761df43ab9585053e272460e86cd137e1aac5ff42cf885224643b8874d22f615ca0d2c86305be0cec3be9511079a2f7c2138bcb0de210fc60e8793059e135c8b7899f12965614bd78bf1044214640d243238eaa27cc72794dd0a3a2ed460683fd1706430c19143fd93e61474606875529ba242c1a0828f057e0894860832397e21a5460d4313a1be49c45c18c2105bf308c61287f505be27e4496898706262f7c5e582092e4e0d8c21b88152fba1c341d9940b18390c4e61182df13f2261c3fa879f17960824bee8c1d1c12208c5da82fd1116417216fc7551c9e578c5da84131c122f7a0d2c463034306840d242cf8676253474c89fb059e308c2098e4f17be38245da42cf878e253419d8e99081a27a440a8ad721421a74606429f8f26208c5ac833b0efa0f8ca88829310722ed461184290ee22f2c10490f10b3a20541b1975d2a860904a8b93430e160a7c97f41a39c12068c6118bdf087a104c1da8c2083472f7c3bc8c1b04660b3c5028bcb133e068c85e8b5924e20cec5c1958513ce1a7c5f842db976a2f2c1198a0905b6308c0d18b59133e1de4431879f0676217caf09585170610345f8877107f90b6e119955714090b3e5048233a3522f2a0d1c1a305be0b3c5f841a3933e00a45e581a304662e0c18986ad17fd08ce4d88c1d12f209044cf951917e225dc014877929962ffc2d097a30f52422c39a8733065e28142ba90bd01a20c8c21a845f17be47fc86a840d1ab22ed20d1cbcb183a205c3668029107a1c3495c9173059e46a45f88a05141a4aac25990bd1136303416d8b83114a08cc5da89d90b921a7c0d190cc86271de42d091f485bf1dbc3bc87970a361a7c3a8855d05120a8c0cd8bdf13be2f2a16dc99f121e292c10b974717be2ed4212978a859f267c3bc85a523ea2e0c3b8899f0b4a25dc4b782ed005206c43bc88010d5a2ffc28784e128b63d62014c863059e0b6c504899f06262fc43ab85a5305a2d6401482de8627320429482cf05b6281c4c38bcb06262e0c213954318425cac3df4313859e11545f8876f05b6283444d81ad10c61e7c5e5845b06260ff634f83fc88ab0b6c504899f0ef2160a189c40d17450b3e61182cf17e21d540d6877910c61124c298a09140a1ae44cf889729ae303434d8eb085bf30943bc81ad2116283444d8a0b113228244cf879f04020b7c5c1877108aa1a3c4f383fd176a10341898bca88ab08fc9078bf10b42532c5ff42dfa3ea0d242d285a117be2fc45ff876908a900a616f82a3184a0b6c504899f0ef21ae40148f7917e21dc42d2902b17050b7e6408c2485b71de484642cf835a29245258b9705971a5476585a50eae1de44d089c913e61b0c36487a70f464ba427b818301f609c49eb421d843a30fc5eb82232a8e2faa10ecbc1187e0f343b288f715ae08742d896d52f5a0b3c54b879526460834c758c192b164d04b248f84843b23dc56b87650e961eb416d821d0a3616ec8e682cb22e50b6e16d82df0a8e60ca3d6cad70f5e1eb4a4782db22e51d2e47b8ad7081a2f0461f83cd171e10ac48a874b0f161e443d787ad291e30d43e691bf22e602dc40883331832089415e8ed52141245647b8ad70856446447b8ad707f2083a167c7650f1e16c4b6a97ad25320b3cc5295eb31862bbc359939f2ca61f1a47bcc3f0d42410a478c34d0532314246dc2fd17ad232e00c95ae90eb2ddc1e68b8a90db17541b987f08b9b17345e985cd079a2eaa42fc81b1ce51f3e60787cf08c24d748548f7507b2338c4128c15195e411a3edc4250d051f3e3cf87ce88ab145c498431f99ea1154b5c42358d4e1aac18f886d046a1f6c69e887f1a711f6e11a886d063e217c43788750f36166c4658d430caa1abc63682010d96269c4d28977125a262c4ee87db17c5232e11a887f063e2f9242fcc3710fe352a18fcbe710ea16943cf823510de14a4445885f11961a9c35786ab05a216f4106831f1f6a1954b24855e863f080418f48cb90be1e7c11a888b230e2eb433f89e68abf2eb45ef855f17b9217e92c88750b4a204c32a885f11831abc0d6487590da0d3c6a3486d8d4e2f7c5f0869510da2f6c35b81ad04024cac5f3486d97c221ac5f347db9a260ede220815920c21f841db43679dce06b211ac6af17ce1f6c92c823506ce344c1e3861f1a8e4d849ac865526a2411a1b3cc6d1a2605646a3831d8c3e19541008fbf26ce3bba11acbe724b24b941b3831d04691f261e386551f1635f47df431d841a1e6c34087c917862f8418e929e8f93187c5f0865504023b9c9b38fbe863b1d8c18e87b10f910d9e1068be724b2187c1b38be517c20b4432a97528fb71f6c92c86ab1a76344430f85291856166c3578c6b02b2080487b8ced253a05b477747db90da496435586af0fb634da436d25917c221ae3fa926290cf05a49b38b3526ad217e10090ad269a1b2a3edd36d13fa22643fa86950caa499c92b8c668b2719543fb8b991026))) (q (ReplayFast.packedGroup 6 0x55415f804b1082086c3cf8155057e0b045c589e7177a155422591870d5e0ff40d642c1a466272c85e912680973dd4420821b081a143c3bd8be71c222e2c91989cb139225b4486897105822b1411292e53066128c53d86910d5e30540d6820d19fe1744100938f07de012c2ba42c197160d04144828b08961e6c160885106062f9a160c79f05820b1a157c50f0ef61d5c4b78977133e26ec29e928f055e1872167c6a918490b0680d828daefe0d54a4e82772b3d0556603815518160a340aa82c118121dc4605880f0f3e07f43c08a071762261c1e690a11112456c5fe41558582302415f87570a521e7c0aa8bc706720b3c5d883d9073210d42308b59305a1bc44e684d718050e662138e170b7a47e40624339978e0f1c1cc82bf16fe40ac1a089d51136300435797af035905561608c09057e14a43cf8bdb06722d6421c8155035a16f4106844f08ce3e7a0aac2c118120ce45ac8bdb057e1d5cc1689c91222386c06889d51136272c85e89cd125a2f1ca888bb108720cec1e383632f7e26e4548848d16fe066c0aa81f73092246219ccbdb057e14a43cf85bd18020ce40d686b508ca2ffc168865520e610dc5e3433997b610ec0d882bf0a521e7c2de833918010e661608c090ef2302c3be844b057e14a43cf8bc7078e0e64c14846107b216f4817844111810e665e3877918160afc294879f17b610dc2de8c010d5e06b419cc20d04020e62160cc07057e30049b6869513fa226456682c085e306b410692a88583290451f8bff0d4e1aa46008c0b035a0b2c85393bb178d0afe2948bec852308cc727428d804a2dfa119c9f3214e07f210bc6a9035907f68d4877903fa06b4224931d31622f2c3528bc683fb1de443286a918f507e60fc8a05052107e622381f903fa085c40c8233035a0a3419c429183fa085c8c0844703f220641199234851b07f444b931b0fa6107c4868e591386393c22381f9042e206411980250eb20d043bc8a09140e28344cf898b113647d4517828d0522487c247429186821d64012844703f207f420f8217103208cc48688971c9e270c72c8a0d11361de4504899f23ea28bc1468a0713164c6c3e98ece851b0a34036826d04e60afc15e848f052214d405e88ad27c50a3627a82f1091e0f544998935126e23d48e98a8f05820af4146822a8467107c1a087790886469ca1a8a9509c228245038a050faa09cc1e2848b121e267c49688972576396411991f4842f07f420f81f90966111c1a087791496292410b91f51796110c8d38a9509c2281413983c50916225c119c2f11385085e25989c9214e08ca0fec4b303fa009461041fd896607e40f39189140a42f4504899f121e1d641a0881900f616840fe81ad0a322d6410b845f0d5a06a422e8bed19fa302210bc1f9035a1ab4520821717b51466156879f10c60bb4444884283fb07e40d68947214e46a40fe8339a30245620fec947214e46a42598bca83f312cc3bc844903f2251c8538c6883f312cc0fc81b10052306a0fcc449103207e4ba381fd083e148c19c851c83fb14640128c3c83f31464223802517aa11243bc98b1140a225c50489b1121e1d641a0881900f613d420f8e4f0916121c72c81f903fa09cc1ea8935135617d48e94523883e407228ec4490ef262c4504890f088e1d641a0881900f613d4012841f3142122c2438e590fa61f540fc81fd04e61474517914e8a3b62c4503892d1032148c95d92308a3300942248779096631ec8bb8a09133e298c4878a05217a085c5f382ad0f3e218c3ed8fa2896712cc01286a5180d13863bc8949128e225c85398b526350ce62248338896700943ac83410d5206b498e8a09133e187461544478eb20d0438189c9214e46a4223931d035a1aa48c08bca888f1d641a087031392429c8d48447089248d2223c75906821c0c45389c884370cfc61640258eb20d04407821b004a45f4221844709662d6210dc4e10a3249ec270870d101e1d641a0877922e6089410d902922ee282448782bf051e2f0a10dc4e10e1e1c344078341055a1e7c431851d24f62f3c3ed917325721734a9c8a1113ee10d4c3b8b5904365604b8c451d89c2146620690f30f3e218c44444e18e1e1c341a082ad0f3e218c4418843001a426c28c84e108860f1c54a977d206a103420f90cb08be0c2c1888c33160606b490895812a7e627a28cc2ad27d649ec81483b517a913861a0879f10c6220c00682ad0a321384865843323c617348164519886a2f5420f83b489c30dac156879f10c6220c421975b081a2f541da98b330ed12cea1e8bd517861d641a0880f22fa10d4c5b87590682203c38189cd130e497c5d544558eee54b2178c0fd05e110462f69474864723240089944862719543fa861f0626103419189f9130e4e945eb432390824fa49b698ff25fa2fea189c84106264ce420e841f178238245c74313908222148348bd71afa3a7a173c1b1087608041068f8d10ee3e62125c127044330ac3108bcc824f306c0938c23179632046128bdf1842179c46041a5824e32045ef8c2308260c8c1898bca824f30846408c250496307c60d8bcb0b3e06948c385211836092c60f8c81184a2f7c5e5859f034a461c21b881521e208241688bff0b42088417386a12546279c093887107b214fc81742e7983e208c60e870f17fe2fc42a4886f12322ed2110cc1b0496) (q (ReplayFast.packedGroup 6 0x3a0a09bc21b238a462c5db868517e504765db8157179903a63c680b717c201ec10d8c2b0fea03a460d8bcd078e2bb45c2811d176e1cb48bd8bf2823b01ec0d8872681d330ac05b8be1104a4c7c2e797e7176e0f3410d87f50f1a01ec2228bcd07b22bb45c28767053a0bb40d886b101d230040698e6f10ee39da05bc21b149e294c05b8c2a81b71abc61740b781b62f3203dcb690d52079a010c697181e1a3c010864d00f617445e688090c261aac6008c2b016e309c1d286a7023a306c0f3886702b21884262844117c23c2c78a88712fcd02de4048823220e5f9c4d486a7049501ee3478697181e00843268c2b176e107485889f9124a2f341e6841d0fea0d7c1c08137100e33fa010c6ab000a30a461587f50eb614a401089e3112e2114c34878d1082615c3d28a6880431fd4c32400580420a340aa877b057e1d5c0028c41187a203c03d85e103f207f45c68a09140e267c492892d0f461e9c38687190e2e0d147f188a5044a2efc5ea8ce90ff20d7c22193c906ca0e0a03dc021051a00146208c3d02aa0afc3ab8c1700f600945c6407b988207f46208c3d0ef62824503899f125a261c3d1870d114a2efc3d1870f18661c343d3880f215a0cec3288bd516b2308c825926c800b0afc177800500f602dc0fe8a09140a267c44b90c9130a1c344528291176502de0fe8a05112e26140128b8080f70014177823318290016177800514c6297c2f08155057e41fc615877b055e480c165400585de001405b807b140a225c55890b0816f001417781550ef60afc05b81ab042200945c34211901e1d5c387954b13921aa485390788357187c40483750bc2209c8fb8a1d0abe113458e953c816f001417787f50ba2008414681550a1e1dec15f875700f628245028977133e225c86487a726da42c4956870f065e103434780b70c5617441b586f3048e46f40d681ab097a2d642b88575097e03441508211006e19bc32484a0816f20a4bf3841880f753fc0aa400585de055415f800529fe28244cf97c52191001617781550ef61d5cb56840d05de203c0aa850f0ef60afc3ab94ff00f62824197896f133e0a445d58005100e1db45d68f59016e2baa177c28d05de30641468c3f0fea05543bd82bf0eae0bc4be189cd130e5c9c5eb42f1987e1fd4b638b8f0e1a201c3b688a51782393c20e89f912462f5a177c28d187e1fd40aa877b057e1d5c2949821130a27ec4b796c909465b1c5c78bd726860b8a119c23313090abe3ab881900f64604504899f219209c4287877b12ee15d407885710982014c4b7853b0d2a016453d86571fdd0a361578021187a0a340aa82bf05de112c3538c2105e225dc4d386af185606b434a90d885e31e6c287877b0ae215d425f84c51862208c26e870b125e269c4fd824117a620843578c2b035a1a5495781590d921f540de83b885df0bbc3538c2085df20ec287877b0eae0bc461889c1098a15c44ba897122d227248b282ef0f4d0bc641d850f0ef61d5c411879309ba27ec2e886af185606b434a92af26e22aa43f987d112e62ef488383db052626a2157c5290f3e16f4146802102aa0afc157844b05e2143c1a48c330dde62521a4c79b1046137410d89a70d4e0b446118655159a4244365868f10ee07dc40385d10d5e2b4430b81ad037654fc78b42f1851a17840aa850f0ef60afc3ab87f505e221ac34a936d24ce3b5c4fd866312de25dcb6485712126579c55342f1857e05543cd850f0fc606b43538c1b0dde309c41184dd125e2634411879b05830edc5e642af918213fc0aa428d804214a43518021057e14a43cf828d182e16f410d8b0d05e20abc35482d0855f086c178908f0c9e1ad4611428d851a0afc294879f0b7a0b046078695055d0b0634b8c2b055f1abc178428d857e055401082af182e0a3460b87f51bde4ab460889fb1046213a157c021057e14a43cf82af0b7a3bd2157c5290d2e2c3410d428d8d2a4c7a010c155057e14a43cf802100960a342de82af10061a747108de10ba23904353886f23f2031416887f1245e33fa157c8410436143c3bd8ad70d1e14e44d38edb055e592436142af8d4e3032146c04b004221040aa850f0ef60afc10d8ad70d1e14e44d390d9035a1a7460a91d10d6a308211fc1f91715012e010879f0d05008640080210096214c347840d1082055415f85290f3e16f410d823f1eea356c34e86a7072108fe61f883d1baa08fa010c04b10a61a3c206884102aa0afc294879f0b7a086c6eb8dd5051a0b040108d5b2c920d249e89901047f07f411f82af14110d2634e8c19067307e45c042c18d1e1a74420821b195e174c6ad428d9082086c429868f081a3dd46ad86552c9204a49e884250f9e0a345da992f079a0f6469a428d904a1ad405585cf274104a63538126809721040aa82bf0a521e7c2de821b009604547ba828d0252384435381270caa1abc0d6820d04023ed2094c1151eea210410d82c1211e59246458b81104a4d4c5d2812907164b3443a9040858304547ba884104361e7c3488b810ba233fc972956b10de1a9c35787f10252322c106838b1abe052a146c1151eea210410d828d10a2210410d923313aa226c1a082ad1eea1e7cc978b4506aa0c0c3578235069206b2146c341055a1e7c42c82c720361d143a4828c80971e7c0258c3f111207e442c87711715012e294879f0b7a) (ReplayFast.packedGroup 6 0x406a40e184be024404680731b3214040358da70da21b3c926816702da4e3c6cb802b022e04b430f8d9301c200f46d68629169e37246d184f700a2050c6868d8f02e3028c44640738a0201ac6d3805d0da21b3c0c48d91039a044412f8d9700e64fcc9a3938f0c3e00ac08b812d1b2600f40708dad0c522d3c6e48da309ee01440a18d8f01e2028c89b41438da229e44848dc081c3364c015825f0d9a050c6e482810aca36746d1837b07da0bb417a80e11b1d050e6c9802b0c3e1b3c36684f7033e26cc4da896111ea132c1088dc11b3a1b7c6d04073839a365c12f818900d6369c36886cd03ae07546de8d8f01e20bdccc188bb120625941268da304f235846d6819f1b9101ae36886cd00e6140408981631b5a050c6cc81891b2211c49c2825f04fa37246d18d9d00d637140cf89b3136a22a447a824f04220e9c6c98f891b7901ae0359734828701cc0b18dad028654fc6c981f71b8a0dfc973825f04fa365c0b88d9c83ef01cc0fb811c828701cc0b18dad0a0201ac6e2814303ef1af46e38dcb0a963382035c113031a0dfc238938504be09f46e48da300d636720b1c2830449050e039861f03ee08c427b8dc908e205940b1814284630174c94414389d2050a0fbc64d00e614041208d930c3e266447d8953033e3724238816303ee01d412541f79b2607dc118806d0497084436d8d9c8483187c089805d030e1b9c2388097270a36b46e4825f04fa368c6ce806b1b8a029641684f71cba067a039cdc3014a36640398dc504671b0408e42319b8a366402e86cf0d9a64a440e89910362258426581439dda3702004c03d0bda3f6c9298993132e002446291d30796050a0b5c1b5035901ce0528d99323236b46e1805d0da21b3c0c6850300e637241428eeb08b2363c085804d1b1a00ec04d863502d654fc08b8d931196178433b4073831a03f402e86d10d9e09cc27a82311b3a09f404b8d450216363c6c6804d007652f404d8073200a2232118c273007e01cc973953f1b2e364c0b8d98504210296c8c8dad0d9a02946e285030b860d5c0b88dc91e8a09f46d18d9d00d64d9ca9f81d703aa364c6de8d8f06f60bec1f6406b807e1b34035807332de25a2052c10f031264646d68dc300ba1b4436684f304624e1404b8da304be0a1413e80511b9236740cf803f1366266c4a9807711522a3c079824d1b1a363c17680a503aa0382118c4f303121b3c366850509f237246e0819f13662584b2384ca844b14040898044844323d491f8f532c86363429482c2843713bc0bf42118da20dec115419f8d9a20b413984f70e3905fe36785ef095905f6283867282e309dc1ab40738c723704029805d00d613acb3b407181fa03ec6e18da704ee1762035c6cf0d9a187c31c8dc109d6132a032c26304ce369c2e18dc880bb01746cc81751b2a05ec6c98123030236b40c18dc500e605c436786cd2a7e067c594861f0bc218246e0965b1b7d017603980710d9e01740e68d9502e605dc6c98dad2e66086c2f088fd128a088202ec05d1b5a06140be81771b8a364c79b8d9480bb365c1088d9307b205cc6ca817f1b8a046c035806500ba01c436886cf06ea202417581b103ae07546de8d8f0146223c44a88b911f6660cafd822b05da368ca3b8d9c842301cc36786cd044a258c1088d952a7e1bfc30f8809070e132c3208dc08423019402e807300e205c436886cf02f2047c6e29613042223cc47e888d128a028c04e8d8f1b1a040cb158529095636fc3048503296a2c9404b422580e601c436788f511fe084437f94a11b2a1784110c179095a37143048dbe84231b441ba83930421086e36886e3136e0dd4108c22b1b3906f670f8ea8835735b47698fc30b0e15441c44157806657520aac47f036e06f471f4137b0ba413208ec11d0d4e036a08ec21b1836034c1108be081b7034c65f402181a62f8406d8b59176e0d8410d87fd067e50ec0108c290eaa10e415840db81b62e140108c29023a61e45f986ab0009047610d8bb70ffa034c19f943b17c2047461740db81a62f845db821b0ffa0cfca1d802118521d5414780db035a48145e640db81b6034c5f0821b176e1ff419f943b023b57145e640e9a38a1a24bf340d3979a0084614833f043630ac3fa888b078e034c5c28e09176e0bf4727829116b227e4617898708c25f7490a8c2681a70f1c10d87f5004230a40fc92772a1a30bc3db8c26816f215c584402180f6086c0698be10876008461780b7170a18bc60086a5183627b48f740b7804230bc069821b14d202dc5ac8299313a472c5f98c010eb61e1411840218436034c5f080b716b201ec074989d17e630ac0108a35179903a65c2821b0eba034c5f0807b18561fd4c288bcc81a702dc5ac80d30a421d8449840d3843602dc5ac82a330222fcc3ad833f180203a4617878501a6615c11840e9980203a405b8b59054660445f9807b0362083419f821b08c2008408e97fb0ece0c0a08ed2b52566505c340857a81d302dc5ac82a30f2201ec10d80e908c21a9c911832d183630ac5c28241161227ec4fc89b1125a262c8b28c2710460b02074c07b043630bc22491b9140a225c06985b51709034e05b8b59054660443c8807b04361d9c2b9811c816f01ec0d8833f04360bb422280b717c203a46178787263e30ac44287f5101e623c5c291af1802034c09b92c708de))))) (q (q (q (ReplayFast.packedGroup 6 0x37246e0806b1b4e01c46c98079020e04346c78d8d03722c14b1a82ed05ea15ac26d8da280e3233c0218d95009e1b44367811900e222340d881b9013229e46c740798086365436886cd0326162466d8dad318a368a038c0431b2a56cc5078375077a55c46d6406b807213946e084f11b9213b46e1811309a500e60328d9912aa233c4ae88fb128a01040218d9500d6371402380391b26064c0b880eb01f603f403880791b4e370c6d18d970e46037c6d641718072364c020894500d637140218d95009e017403b81711b4e09bc131827104d236b46d18dc91b3a2d341c9958a82e3010c6ca804f00ba2514020807704be01ac6e280391b26064c47f85d91b8605c46c78d450a163724c8a826d1b463674186947682e301ac6e280391b26064c4ac88af12aa2584020806d1b8205c40858d8d013658f2036c6cf0d9a076a01cc041128a01946cc804700d637144aa88cf12c2010c6ca804f00ba1b4436786cd0232223404c89cf0c3e01b403b81d700e6363c6d3809b1b1a042c01c8dad0e46137c6e184fd1b82076e2b784c88073010c6ca826b04ca00e46ce8da31bfe36f2036c0651b322514466895d11f6010c6ca805d00da03ec07a80fd1b4e36346e18723141e2ea46d683751b8e08442a98d3f1b39075e0218d95008e273c30f95b3119a013c02e807700e6369c0eb8dbd25b6365cc88960506ea0efc2f092b71b59075e08280431b2a56cc08c8b2b076236b46d1830d169a51dc6e4826d1b3901ce137826304e209a46d68da31b923674ab882190db259342b6838504161fc2023c0431b2a013c02e81b3037206ec6cb8d8f1b7a4b6c6d380fb00ee098c13882691b4637240238d9c80d701946cc8945119a010c6ca806b1b2604642f7973680d71b340218d9512aa25840bf8dc1008225140328d9900d6365c46788b712ba254c47d804f00ba01cc04581911b5a067c6e4807900ee09ac132826f1b3a368c6d382190dfa3a744e282ed061a36f46c781bb1656003c06a417f8c46380a03cc6d100da03ec07a8da71b1a5abc49082ad04523672039c04112aa25140328d9900d601cc6cb80791b8e01944a280411b322554035816b8d02365a072c6650c3e079a03cc64d09461a3c2e8966880e752246cb406b919e010c6ca804f00ba1b4436786070366047c30f8623111a370404c80a3013a363c6c685910202513c07281f31b7a398c6d1830d227a369c6e480fb04e201da032c95d120e01040a1806b0bc201946e285ef1b26063ca44958700f2365a032c95d120e050c4ac88af128a255402080431b2a013c02e86d10d9e05ac6e1807301d6043c081810900ee369c6c78d8d00ca09bc13480bf0136368c6d68d9d055a223404281191b2501ce4aa804100e660f20b8c94512ba010c6ca804f00ba1b3427e8db504be01dc07980ff1b1e369c775938509be09f46e48da31b5a65bc6ce416b832e2574483814300d6052e2f08db68287010c6ca86cd09de13b427884e51b8a370c6e48dc1032e04442b287072c4e368c6d694531b3901ae4a288cd0086365403594751b2501ae4aa80410086365402786d10d9e01ac08b8125111a365c051809d1b1e363403994cc80f30dd44aa88cf12ba23ec0218d95009e017436886cf023e2234051809d1b1e3634af594cd055a06c40ed822d02b636f46ce83a9072636b2035c041031e25144aa814b00d601ce0218d95009e1b4436781d303ba365c6c7811f02e101ae0218d95009e0174b5f8b4301d6369c03b826f04d236b41c98d9c808701ac0c480431b7e1b340ec8ff9271e4fcc5718dc11b26187c6e284e92126579c0bf406b808636fc02086d10d9e366403581b100e6364c0f781f103ca363c6de8d97009a03bc051811b2426223c45c84392b7d01ce03581b11b32010c6df86cf0d9a048ca9f861f0c6a07bc0f881e51c8e18fc3228dc51b1e36f46cb8dc109de03bc051909312c6254447f88bb095a56fc6f395fb0bc20bb46d38da321ca582c580406b9b3201ac039938f1b26010c6df805d09de17bc0bf88ff128a264c46686652c0a187c8d68d9680e74e3c6c980431b7e1b340398dc509de17bc0bf8955128a258446696052e6e365c08b91ad1dda187c8498dc080e74e3c6c980791b86010c6df805d031a141c8a393670c72045c6e099250195010e0398dc3028604740218d9900f31b04035cae31b89010e0218d9702864e3c6c9806b1b4e06249a381ed1b9201e40eb8dad11f21b6c464816a83db050c9f9861f031201ac6d380731b861b3c366827109ea1e8438d89b312c2132c7fc8dc083af364c03c8dad04de092a0b5d5dd1b3901e6b1186db00f1010e0a1938f1b2600f40358da700e6370c07f805d039a4b5489d91ad1b3236b46e2861f0d8209bc27982311332265c47d8953106a474c108819f1b8201446ce8dc90086368a0a1c06b1b4e07640eb40e18286369a039c0731b8a140493080730c6a3712039c50100d6369c0398d9901c207b40b5818b03a907de36786cd09d21b5a0b5cd99012e49340838d9702d6363a0ebc1d71b3107b60398d9900d6369c0ebc1f1028504b624b85810da6595c37e821f21c21d42070c06b1b4e01cc6cc80e1025a372414381d4825b097c27b812d1b4609e40eac4851b5904b60d880fb00ba04b46c781ed028711f46de412d80a21b4436682f5049a22a448188931176) (q (ReplayFast.packedGroup 6 0x10c6ca81b304a1011e01c8dbf000237142818dc300863654027805d0da21b3c0cb80471b2e047c0368d8d007603e404e888f111a230c45580871b1e040c04b825f00f2227c6c984e72c7651fc8418dc0810f010c6ca811f037e05fa03cc6cf0da2010c6ca80471b2e047c0368d8d0076013c04e888f1202370c07c80391b7e00046e2850300ba023412f889f00f213d46e4406d80023e946e24047808e01b46c640478002371401c8dbf010e18046e385e1008636540238d930232065c2818dc3009e017436886cd01f2098409f8d8f1186040c0e788a9012e0bb412f824d2976368c27a8d611b9101b60008dc5007236fc0238d93007a140c6e180431b2a013c02e85d72cbe097c6c780f32cde3704273967700d9021e01c8dbf000237140cb988c808f1824b994001808e366474a80471b32370c01c8dbf00863654027805d0da21b3c0648d930002650c30684a5298e365c6c6811700760274447817f11a2363c0a6815c8003011c6cc8dc3008636546e386bb0002047c6cb81d316d100066e18dc70d76011c6cc80c91b26063c27980391b7e010c6ca804f00ba021c6c78103029a0124987817111aa233c2f0800112ce5ccc0328d971b82027499f8d8d04be054cb898b2507ca369a0b8c18f007236fc0218d95009e1b443678049261e234446a85e1111e259c01f803b00ca36740dc8d8c810f370c6e386bb008e36640648d93031e13cc01c8dbf008636540b8817f007e00ec6ce8d8d0212021c024930f11aa178426381b9846e13e46e04087808e366401d8d8d0c3e021a0bfc0f3007236fc0218d95009e017436886cf111e05f4468856b0ade05746e0861f25fd05c66e386bb0192364c279864d007236fc0218d950132026c0518d8d1b2e5ccc0928d0f2d62178430886e50a5212dc258855b261e2c8c14d861f093a3702064c0391b7e010c6ca804f007a0464064861f0c4605346e08d8f25fe03cc2b5817d014605c46cb8dc703a61aec5b4417d8da21b3cc684171807236fc04c809b2ca23632064c0431b2a046401e84f3007236fc02786d10d9e1b344e7966b11a223646e0888f1302026411886bb1b8e59446c6809b013a363c7e88d96808f370c0218d95019206cc0dc8d971b1e1a046e3962d1b1a011c0a6c0391b7e010c6ca861f0c46050eae38dc0808f010c6ca81bb1b7a06cc6cb81b91b1e4b6c6d386c101fa13cc02e87d70e6e1cec3e8803b0a6a011c242896b12ae26042d58e9300ca19a42bc8831130e25d2064c1431b85019636786cd0c46132a01cc0431b2a1b3c01c80651b8a13bc10d84ab095a364c29485e10192370c2998d8d2c5653ac6c78d990372050e360807a819300e40328dc50436364c0218d950d9a03240c78d9900d605346cb811f0286037c6e0414d807201946e286cf09de12b42f5814b8d02371a0a1c03900ca371406486cf09de12ac294857f19d903260328dc50d9e00e427784ad0bc2086c6c980431b2a1b34a448d97023e5bb46cc806b01be03246e040dfabbe52b40bf40c9819200e40328dc50436364c36784ef095614a425685e10bd6371cb768d9900d6010c6ca94891b2e047c020804f00ba1b4475c84fb1f56363c2df8d8d1bbe028c089888f111a369c45c889f1156649c1988b04819300e40328dc50436364c36784ef095a1784b768d9900d6010c6ca94891b2e047c36680718ad613342bf8dc080cb00e436780711b86141c0648d99032e0194c9284ac80cb01c46e18507019236640cb8111012e097c0328d9309e213940a18dc91b822404383962711ea36b41088d9c819301c46e180c900d7010c0358d94819301946c980711b86141c0218d95019236b4066c19924fd03260328d930072010c6ca86cf0192371c2f884ad154e56c493e84f11b820eac30f8dc9227a368a064c0711b8600e436780c90a5215442a084ab09e23724242847b1b4e36f418386f6819301c46e184850296369a038c6cf007213b425585331b1a01c47d28d9880e31b3c01c84ed095614cc6c680651b2642542f080410a52010c6ca8119009e017436886cf2c56363c0dc93410192026444788eb11723922032c03900ba1b3c0c980651b9213c425584ad0a5217840388d9901be36b46db8dc30a6603f46c6814d27fa2c6c066803100560dd41c982ad0192438c6ce8b15011a209c12c8da2829719846e540df80ca372413980711b321b3c01c84f1095a17842558529032601040218d95009e1b44819814d1b2e045c6db8dc30a662a2c6c6888f2c56028c6c740718d9e00e40328dc909e212b42f084ab0a52064ca758d8d0a66370cb0886a502f901960c9806500e2370c3678039029612b2038c0711b821b3c01c8065095a178425585290326010c6ca85331b1a53aca448d991b2e58ac0d98d8f1fbe592a038c6cf0072019425685e10326520c58d40658a16064c368807509da13946e18dc108e2369c0328d990286044448080972c4e23d46ce822b04520dd415682b72ade3632032c0431b2a0194035c1b30372365cb7e8d8e80cb064c2388da700ca363c8e081d480cb064c2388da70a16010c6ca80650b12336c6d689051b45019636886cd021a36340328da305ea22fc12640658dfa01942db89ae80cb5bfc01a9656807301040218d9512ba25544a28907116e23340328d990072138c03a84ef09da13c42728dc51b86) (ReplayFast.packedGroup 6 0x3464b7b966311766244a16856b23d100268168ec120d213a47cc81830c3e002483698e50161032601580788163494c08d86811e8100ae0528ec10c6a41a4322905f09d23e640c1861f014e00ac0d881e503e23d0482c881d023611f494b900902c6416cc4880ca805718d47cc80b1252e4b547a081ad036a4b4c73e802b2ce102c656488090041029631a90690c8a417c323863f0c3e3e6409180a52c1602c470980c915921844569905b20da124c29b8fce8193048c31f86471f32029c30f863520d2191482f84e9014a582c2f081b103e2265482c92970d7a41b423e8ad320121fc408986e7070e5622058c1230c7e191c7cc80a70c3e18d4834864520be13a4052960b0bc24e3c0d881f1132a416494b86bd20da2b4c18d80c2814f03f407a80ef20ca384cab38e7c814b061c091807902cd021e4be8e7c80f307c46f44075aa7e3b02039c4f300ba51748324071a1e61a8a037c1790c46416c83784eb0076013c0379009154e2cc44aa894512c2380c58586eb0dda1c542b58fed00ee101c0768e7c80df13ac01d80f704e23fba035c0fd01f603bc83290091cfa58acaf587730a860b242be83092b1d01a681682730db641ba033c05300c2571c82f406581f203b48328e7d03ba25f2031c6f70b7217e4a658e2680bb13a4277905f092e416a000d06f0ada086436c827b022e04cca678f411e12017400087f1231e55c4b2b86eb21d241a482f80df032a06cc7cc4001843241bc02e856d0db2533c784948b1d8200ac2518dcd000217243f785d506ee59344eb90693122417c2d9862316622adc67c405d8ada522c76086d9299e3c240b98117005608642518375070a0e542ea83772c9a275c834989120be3d1c7ec84931192256c2564047a78251fa021c49309ca12a201cc1990cf1006631d89888003000400c806b1b3208340d88019808636540318d93023201746e280470092234400086cd00e21b3c36880431b2a018c6c981190032013c44788c500ba371401c8dbf000214048f48d8d0822026c6e38d8f0a965b5a02ec0391b7e0004280805d1b1e01942d4800100ce3664032805d1b1e42146e581f30f820382033c06500ba363c01c8dbf000214040ee85a880cb000402e85871b1d017636786d1008636540318d930232006402780651b1a026c44788d1117222340338dc100020174034806f139e56cc582861f09820bb4543825f0486368c12a9477005a3674039826b1b4e1c8c6d6406f800206c403594f51b3101a636786d1008636540318d930232006402780651b1a026c447896301da019c6e080010d9a05f4267806b0c3e5cd46cc4067800200e4b6e8dbe80cb00e46df8adb0001018e01c8dbf00c618240c98db70001018e00080391b7e010c6ca8dc5008e018c0348d8d00ce371cb6d95c11b8200cc2748065298e255c6cc88d90c0e05aa034c063008e000401c8dbf008636542a78f5329d6180c6e08d991b2e13a4117806480cf018c0338d9d00d2019c6ce80391b7e36b403a806f00c6011c02e80a50d7a531c6cc4075803200e46df80431b2a013c36886cf022e049436d8d971b920274a81819e80df1b6c6e4406987265282033c0391b7e0004280806704d209ac6d38dad02261b9a033c06300ce1af46cc973300d2365a036c1b112f9019e023805d00ce372427b80a51b5a01b44cb992880db006401c8dbf000214040218d95009e01748e98fd701d61b9c6d3406780c6006400080391b7e010c6ca804f0da21b3c36680671b5a01b46cc8111031e5ccc6b08d971b46047c04e97d928a501b60238019000200e46df80431b2a013c02e806b01ea07dc0b08dc1075604b46d1406780c6011c00c80391b7e000428080431b2a013c02e81910e0e16242388d9901d6369c03581f7040e370411088ea80c7011c00080391b7e010c6ca805d0da21b342f0860d1b8e019c6c6806d1b3201ac35e80f500c626541038dc100ea13dc47488eb1b9204b445488f50db6368c6ce9453045636b41ba8cfa80db019c6c680691b2e64e40004069808e006401c8dbf000214040218d95009e1b44367811f013a223c4688049036206fc4be8d8e80cf00e46df860d1b8e17840238019000214040218d95009e1b44367854f0c06365c08f80671b32063c11c84b92cea4fd46ce825f01320ab462140478c3e011a033c6bd2c6e01bccaa406389d213440324047800200e46df804300da365200cc001007236fc0218d95007a00fc01d806700d2018c6c98d9d1b1a08e46cc806b0032371402385e10c1a371c35e80030c3e01b631180a71b81011e01c8dbf000200f46c9803f1b3a00ec6c680191b8a04342a786cd14ae14040218d951ea62c9c24d86db1b8206bc1e48dc90c4636b44168b3a8033043428081930c122c9c04b4001807236fc36680011b8a140c00c803d14ae364c0c986091636209c33b40198032052c0238d991b861afc08e4019808e36646e180431b2a365c08f81b30032363c051817e8033011c6cc80431b2a365c0d98dc301fa00e46df8019013202746c6810100da1afcb1b95d90c3e050c6e180471b3201749f188e912c203f401c8dbf0002371428180431b2a013c36786cd09ce02c4264825f00e615ac80b8da72b1e0664188830d1de101b601c80791b7d00660218d95023e013c36886cf003223840364079ac9e371a036c0471b32))) (q (ReplayFast.packedGroup 6 0x10c27884e520de2a1482f4043800641a40c980731f32019c302906d00ea1afc832810d0a0e025c12f860920b6010401885e100123c240ba804f114601dc45d8945014a14a402184a920be1244a2a40a5800641a47cc80670c0a41b403a86bf20ca141c018807300123c24b158603222e39f41598f4080eb02140f34003810a3e64018807300ce1784326800120b6183483680d90d7a01d45b480030d6e13cc8f49064810b01cc7cc80091e1206cca3c962d1e81000e0048f0916d2000c35b862325fe417a03ac00120b601cc034808500ea41ba042c27104da099c8048fd51fda0b4c04240758002416c0348f9900ce183483686bd00e600242828e6128f2079a000c64d1f3200c403980670bc200247848175094613bc0009009021601d4052902d0322029c5a5858d20be4a5c311849332aa59747a0852928e5029e837826d04ce3f547f68393167d0296039810b04e609ac132906f1faa3fb41698219061e3352000cf9901f601d41378001205901d6326807300ce17840048f091f3205d402795c311aa01d435e929720da5ba47a08daf023e06cc27d95df20bd01d60048f091f3205d402795c3132e13bc0208b4901ca417c0d88a5b28f10006138826904c63f547f6839300024b32039c06700123c247cc8175009e384c07a80730c0a1834834905b09de047494b80751e82047c0d9809d014a029c0068485205a0644058905f2bbe234446a923f2b860cf405d40b1801a5c2c2bf84fb016209c4131906f0dfa3fb2058c0091e1205d40278ab90a5264742df40a7814a019c0398605023a4a5c834860d20b613bc7cc8e1301ea17840048f0902ea013c08980a70c46417c2bf84fb1c4e136437385bf20de1244816852904e6491a053c0a51c2601d47a0809d1f32002478481b3023e181c46888dd033a0f8c09340a59c2601d47a08f9900123c2403380730c0a41a4306905b09de03d42f08175009e187c30388d511b2570c4c0825f0cce0f44aca902c80eb1a04039cf9920da01cc033906d0bc23e6400481930c12416c08e86bf20ca141c03a81b112fa51e203acf9920da1afc8328e130a6e002478480751e82047c04e94510bd101d6b7e8e7d2d2622bc4ac80431896417a035c4ed0952491c47f825f12f6025c2d7810b06860032033c0751e82019c8348f9900123c24039906d023a4a5c0358e1300f2187c1c84079836605d40f4407380e641a203ac06720d23e64340906d00e71af408e406bb26664ac48c80c280cf174c030c6331635017e7cc85290a9e52a4709403181ea01ac7094021ad4604fa004c00903b22b8c00481d9004200c470980f931e64192010c0211c2600c60188008804300848169069030a017c7a0800903120764030905f0c8a01ccb4f8f190066045c760945d20ca01d4023853320b6019c03494ba80eb00ec8169069030a1784c4880672b8e01a4b218e7d113e14a4b75406180be3d0401d8021205a41a40c2800903b2014c27480611632474c45088af1192254cad282ad00ea4e3c76098912bba5f847ea83750db654e4b24906f1fda1bb438e4075804240b4834818509d200ec029806123a6232402f8f4100120764a3f938f1d81018602f8f41013a00848168009031207641378273271e01a4804906f002611c4832405f839a0022018c109161d00ae56488090fca09e49698ff92c4600c4b2c402180120764a0e808d21f5004e82d98911ff900267cc800900263fdc82c818b08fa5644804401380f206b47cc820100123e64053802120be004cc5d8f4132c200ac0588e7d00be05ec03a405f840e23a445b80c880573e64004801331763d04cb08ff720b2029c8348183040e23a445b802b1cfa028c5598de72bf60bb48048fed050655146bf402b83de06b2009c02120be00247cc80a7205a0604052906900e601842c881ef2b8e3554a27816920b662448328e130056017c00940618042417c052906900e63e6400480a700c254fc01540a59f3240b40c0802120be002405396191e82029410388e9116e02c473e80c9a85a15acc6940b189fa07bcaea8033228d0296b0c8f4109fa00247cc81b1036a451c0ab8e7c80430084c8d80b1205a0084b0c8f41014a3b0408d8f9902f60634053955d040e452494188e911da178445b920b2bfe41bc832850b05025a1404b84851cfa041480440b1804258647a080a51d82046c7cc817b007a063400480a732c2081c8a488e911de178445b95ff2c9a41948379685106a3d9c1388e7d04be3fb48048d45061a5c22052c0092a7d0086004953f20d213a47cc80530012029c760802b31763d04cb0955d06ea0082015cec120d200acc4880a500d340b41358068814b41a4760803d1f32060cb3981b128720e7c010402b9f3200f481684852012060c01591d324622324538402ba05a09941358fed1faa08648a58de880133e64053861f0c6a1914834905f0306014c27480a51d8200f4015902d0192002470980b131ca19ac33289930796565a034c0691fa902c683484e900a63e640c192970d7a41b485181ab016239f4294854b2d26416cc4888af12b2010a058d02d1d8200f483485f9022641bc68c827311424f5c4a9989108a21e7c38f4009805640b40528ec1007a18d4834864520be13a40298f990c3e029c00492970d7a559c8368e7d0aa65ba47a0811b036a121480485f920de) (q (ReplayFast.packedGroup 6 0x41c27d967d0b7e1244294825680830714010d51520b1000e02f8041000641940048f0900023b040b98021032e312c82f92391cfa15bc10681b103a601747a080632945008602f8f990042000476080091e12018493e95b10c3e018e1e18d7d20590186100811c80bf0104010800320ca002478480011d8204640b9804f2976138c27384ed20be416c31895c70ba65194a3c86011f3241b435f91488083000c83280fd1f32000c83280eb01e660f40ee8e7c80430024784802100be3e640d98f4100060104832405f9d2a00862f0800300123c240008ec10042024c04a84fd0a16417c02f8215139d017e837906500123c240008ec102e600f446888d5118a017c28f902d2456283a02fc0fd01f203cc7cc8e1300c239f2010c5e10042065c33d405d80123c240008ec1023205cc30f863102ba417c46a84e7098d00862f080208083047435f80358d0241b2010cf9900023b04001906500123c2408c8173007a174c30f815d1bb223541ba863120be20d41e592d08007000cb718f988007000c7a08507006a36bc709809d00123c240008ec1023205cc0d980410bc20082020c50700063d040048f09006a36bc709821500f100d628380031e82002478480011d8241b401a8f99036604740d68031008240b423d81f520b207cc73e80a300ba17c4348905b1a0258ec02f856b222e384a02ec0031e8200d47cc800100123c240d981ad008240b423d905903e639f40518ec102e6216c1de8d40808300d47cc8507000600047a080091e1206cc0668ec0806b53d40cb850700123c240008ec1036249fa001d93f0006187c0008ec100123c2401a927d0082017470996e90a9e41b42f8905a80bb14a40048f0900023b0408c817302ba234491f969300c50106001861f00123c240008ec1023205cc01a815d11aa22f4468923f1f32141c02e8e1301ea0104031d6fd1cf9017635291168083026cb1a8b05017615ac19998130226402201ac0092dfa51e200ec0632145000eb7e8507001264fc7cc9479035a07ac82c80030bc23c0c2b34003a0b2002478480011d8256c41d4902d0e4634a2000c00100ba000c00080091e1200747a0804101d6043c0818109001a39f470981bf00760194834817909e601ac2b5856f20be4bfc82d803511a2235491f88bd2afe02fc19895be806b000c00e8f41008203ac000810f001a040c73e81091c2600ec032906909e601ac2b5808f0ade417c26c803500123c240df808d023e012403995bf2bee0bb412a8fec80e7000402081091c26000c00e8f4101d6043c00681031cfa00ec032906909e601ac2b5856f20be4bfc82d8533011e136424880091e1206fc45d895904ae193c0f3406b80123c240df811f2be622ec46997072bbe09c4131905f00cf41bc89e8fec80cb00747a080010082040c0848d751c2639f404785990006002478491b71e9a1784302905b0fd253542b5856f116a417c248962e80c30774a664043a2be41ba020c001031e084a00ed1f90001000e000820d0002074c7a0804120be0194321806100123c2408f800320b6007483484ef0c3e0004021930f2dda3e52032c6430c7a0024784811f0006416c00e906909de187c000818f0c1e010c404838d009244547ea88d5070e40b4cb9862c80c30074834800320b600040c785e10bd641b4b0d860e808300247848f41023e000c82d801d20d213bc30f84930082592402180491f9a234446a88ff12ce2c2c25580010b360176b7690648083000c82d849300123c2408f801d20d213bc30f80432ae6012200ec00320b618c482f849300c2182c8a186330c0a17840048f091d2e37d41c38fd5205a05dc13586e100020024784804f03a664e49af9065003a384a001c00100061824281818f0cf5000e03280031c2641a430f80010082047402e806732723d02033c00100123c240c7811f013a012446a88bd00ce4a7202ed06920ca3e54279860d00b9019e000818f03ba077c73e905901da2c14afd82f71fda402408782771c524cfc280905f2bf24192020d06900123c240d8806700d601047a0406b8076002478481790002013c371993920ca2d0c07c8f27001a01a413483931fa9019e00080431e8264e4ca18f9480cb000c709803b00123c2483481790c3e00040c7804f0bc25ccc7a0811f31ca196c02e81110a02025c032825f1126233c02481b1037e021a02ec0091e120004b998f41023e00ec83481790c3e063c027906501f2010c02488d523a6097c1ef8068808700040048f09036206fcb5f81031cf901060df8e7d028a0002001d06900021294001804300821784b99852f29d50106020861f0002063c0048f09329e3d040e9993c80870004252818f1f2a4a7435991e88083000408481b12d7d000e0008109031e138c27984f709d2017404b906520de417c716872528d10006033808500060104000905b0c124a5c3548b688003010483280031f3200c403980670bc200247848175009e000483481930c0a18c4336906d20be1afc298849300d50106001861f1f3200c403980670bc200247848175009e043403a905b008200040219069032618c4336809720be097c54188930a52233c3018efa80eb000c042807300ce3e64304860d23d241a483686b30d7a2da2021c4ef09ca41a4318905e8007019c7cc800320d2064c304860520b641b403a86bf20ca) (ReplayFast.packedGroup 6 0x11045d540758d4e2ed42e585e1011e04743279007175a2ef42e988130fee01d45dd887f177e20ec34986af041a271c9f28d9b1f7a26944ed8fe50d020d7203ac6a7011e218c5de8bb5023a193c3cf8075111601dc5dc86ab00f1023e3578bbd175606b43538bb502b20474106831c810f271c0e440858fea2ef203fc6ad035901e641187930ed20d3c4008bb1000a1dec2d08baf0a3655243538751081a2ed414491250bc627a44e687dd0f522ddc19d911b16b101de3fb8777159e5dc44f48b77122e26c44cf8d21206e12fc5d7807717624b843538bb480ef1e648ca94cb0ad2145c5d68b59051210e419d82ff22e21ea203acbbd0e1a1c3c5dc807516b22eac03b8bad10165efc5d98b7725560a643b68baf1ef2001203ac70d17822ef43878bb910461e4c382879f00e901de3868bc1177a1c3c5dc88230f261e7c03b9841111501de5e08bbd0e1e2ee4151870d30121e4c3cf92170b1600145d78513111501d6176947722e6222a039c41d081e0f3c4308be880e33e8477186231f3901be5fc8005187101ae035880910b21d8c42e8425100a279c037846b004a1f7c356800480df01ac4f3880910b21d8c0368465041a047442e880500de1ac42de82c71eea0dbc8a1406f841a0474a8582c70656033c106811d1eea2ce45fa956d28f901b61aa806d001900965fb8bf516fa00945fd406d96b2168c2e3406b90ba279c4028425101221643b1806d01b601c4035806e80e301c4106406b8fbe036c03586b300e501be3ef80db00de01ac0398d4d058e47f400691830b4501ce06d85bd000a463403f406d901221643b1874510ba1034402887d0d5e2094106806d235a047404486ab165a16f469996fa80e31aa4357880910b21d8c42e842513ce01be742949d29264d443ef800d28120d04645406d901221643b18745100a0834036887d104a06b408e93ab02da4d9c81d82c680db083442e8425023a01ae0d682011cea3e9a034c0e70f1e42e2033c5dd0941019620783dc80c70d2c2e2405f90c6409a01ac3f1006900be2ca802e80bb1fe455540478e9e1be2021c3c70bf5010622f8cf6806b0ffc09a403183220b82017c105271500861668c8c8037390c729401995f20002009c16705f205b2004c80f08a6317c6674003ab420064a9f40018002000c0188f988007000407599711cfa03cc07680f120ca384c8048003001252442c24009991a2944164863680071eccc65854305b10006010902d023a000c834801b0c9e00bc94b80131cfa002478480011d8204648a6800d006a06c40e981df00923d0482c88d501460bdc6934035823a000c017820d252d008600080030036624408e90690c9e00bc83284f3252e00247848ec1023200f41dd8069153e008200dc0091e120004760811902e604fc001906900123c2401a862320be187c017906509e600047608173007a013c46491d3008240b4174826504de09cc7ea8fed201241bc10c86fd1d3a006c36a9133060a1d42020c0091e12013c0008ec1007a05cc0019069005e419427988c923a600d4311905f0c3e047494b914d001a09c41318066806b000c834811d005e4a5c0098e7d00123c240008ec1023200d446188cf0082012201ac0091e120004a3a8ec0805f00bc82f84fb006a004c08e800320d2002478480011d820464021805d1f32011cb9b861f0ca6232497f84d912b6416c24884ac80bb047401a8043005e417c27d800320d2002478480011d8204640b9804f02223ec42df87650a52017430f865325fe1364b85913920b612443c5837d248e12a43a88097128a0654466902d028209bc13983752506402483782c51e1d017602180091e1200047608e9524f900be009800320d2002478480011d8204640b9804f09d2188c02194bb008e0444017905b00123c240008ec1023205cc065404780023b040048f0928f249f2021c00320d2000476085e1312217b4836854b00e100d60098e7d000641a40048f0900023b042b580430afe417c3118c97037e3d0402385ed0069011e0098009000641a4784857f20be188c2b58e7d00023b040218c9728f2044408c8173009e52ec017905b161652e44b14043800641a4274857f20bd00be280806480270474001906900023b040048f090026138c27986530cb64194036927c80270474001804320be0174832929703ba47e40818f41002615aca668e1300be011c08e800320d2000476080091e12019408c8173007a013c04e94bb00c6124451640138206000c83480091e120004760813b289e00bc04c8e130026017c031806584be01a40ca809680c704640b9803d009e5c1c927405f820646ea02ec00320d20024784862300025bf408385871e8201740ee944f12fa384c2808509312201ba02ec00320d2000476080091e123e6435e81b320da49f4c48854b1f21010e08e800320d2000476080091e12164402e80431f324a5c35e96fd020e13ec2df906d1e82152c0d9989124f9010e2c881032cf607747e8813b2bae384c9f88f41015e010c27d897c8087047400180091e120004760811902e6013c8328f95008e1e743a885572c86178436986dd008652ea023c00300123c240008ec102e6416cc488533008d01762c8800320d2002478480011d8204640b9861f0c9e571c82d813f119222c44ad805d20ca4a5cb3d81dd0276384c04c963c80bb)))) (q (q (ReplayFast.packedGroup 6 0xd601a8681238900d61b590c5003a4f0c1b5839d00b200d40108809054641f47e295250db60fd40a887f107fe1a8c0a380f30c86525c7a586ad06cd01663409388806b0dac0768105281a38d48a2402180420dac965803501da0e7c02c91451012426202cd4171c6900d61b5839f01da4714bd0402186d60e7c0768021238a102415197a080430dac1cf80ed004234b4bad97a0804300744048021006a1a049a982c7263d00d61b5839f01da5952010c36b073e03b4b2a83ff06d6469402c401d86d600743d987b9006a4484204401d80ae022c00e836b1012330c414802080b31a0410680d880af022c00e888506d602d402c80d51f92015a02cced90721015e05a808b110a02443e0801d01ea166406a80571dee3ba42418f0680af0dac20281f3189e0364347837500ae028c02c8e69090639e206ac1a90169028e79f84831e6501660ba81b107c6047c051819d11be238446e88c711a622f447599110c0e056c06b80d5040e20843c486c300b2269476c8c191d0e30fa02bc36b234a0a9cbc581b107c63ddc7c984751f4207cc0f598a91caa3cb402b8f68816b022c07a8091003a03641b590e680d34a5408391c300d102be23a8f9281230dac08896ed29320e7a045c06710f2019c059836b10461fac00e914527121d3c01a85db10de63a4355970b1ad6128404686db2261019e1b58809004305443f8401d86d6202489480210d52019c3a3836b003a10248a28b412245019e00e8e8b06d610248a28b4108de1d44b7e80af01e202d48984021803a0dac20487b50b2e20248d58884803b00d435482a308de1aa400e808b012a023400e86a9253a4e2492682a3094e1d2401080670359022e94e83df214611e4442844f035900869c4954100422b2a033c885165900d61b5811301da38d2010c23b012d00761b588090122022c01080e30e9e0aa4153835b06ee019c0b280eb226238d4c7486db003a06440778034803b0a7400e40eb86d620241ad82a9054e0ddc151829d0e9e068407e839d01d603e207ec74f0116024440494252f3603e6c7486db01df190c250406786d6202407182a3053a0084045809101f24e2407794252f3663a436d836b10120d6c3a785db0c86019a077c0e305460dac14e802116060e740c780ee81f348b4071c36b081206a499d836b081200840489131016a1e44b7e83270d163a2a05ad1450616330c87c402181160dac40487af0f821eec3da802103220e8c35280f9228a102405a94e92f16038c193821921f20ddc9cb40f981220a74153939519da22142a58860804302441b5839d00421a9467640218f6a1ebc01087bb0f82202444288611e36388c2a582a7272903d61b594a506d620248a1993081e71d3c15482a70d3103c613c8275073903be07590a281db0a0c75e401d86d60e7422f80eb29ce1024036836b073a03ac58198e92dda0072075c1132a75039e44293eb000103962218bd081c310c400040df813a2fea067d161088640a2066cb59193e10fc5eb403d809e00f466f40cb98ae05ba064c09d171a1a545be405b8d3a016a061c9f9140e4c4a05fc98312be429c4fc931281770e8457383f702621d8c66240b1854a3334b808328815f1d1456040a785563312052d08117f5027634d809b8ba23b143b58b9281330d54884409383fa45b4a6e407580ea01e45de808f10821fd408e809317761a945da8099140e28144c3889723ca4db43868713175d026603a8bc100f21ab40d693bb1755024e03c86a5023a2ef404787f500ea2f045da8aa315fa1a545d992fd175d023e5df8087977a01d45e080870d3a2ecc08e865d0d1e203c0478078810f2ef403c852100ea2f040438bbb0f1e1d8c3a88289012642d435690a503360fe40d6840d175a0fac98c409380f2021c5dd8075178204743528bb5177a19544078bb3011e1a447128bae811f4cd403f408780ea0452042c45b035901e65de802380ea2f04ca48079175e00145dd8023177e2ec403a8bc1023a15345d994ff141622642cd8085176a195436589c70d3a1d8c852840d141a226c2138e4516ee2eac2e6935516b1021608e8bb100f22ebc03a8bc100462efc2a68bb30d3a00145dd8763214a103435481ad092a2eaa03cc11d177a01d45e0994900f22ed432a8bb100ea2f04a7f8a07130e203c0118bbf0d3e146c0428f0116b2021c0d694e30b9a1562043c1b104025ad40cd81c880f301d45e0880f00462efc34f851b17621aa429781ad033601e40428f01010e2d62042c075029d01e603a8cd880472ec403c8bb5010a1aa408e807517822ef4a7f8a07130e2eac011972b1765008e011807532962f02042cbbd175e01d45e08bb1105e047203ccbb1023a01e45d7886b177901e6042807517822ec408e918114162264503898b1412245c40c861f00f21e1441e808f0e6a1cbc3ae8b77313a2d6497e8bb321a6172c0d3867513b615bc5d583ad075d023e03a8bc1176204748c08a05112e187c3c294d72e422ecc35c94e30a1901e65dd8005175e047403c8bb30ba21a6c8c592c129ca537a03cc07517821fec3499529157d01de4208887085e14340004075977a01dc5dd808f023a21fc5df86a7176a1aac5d887f50caa499c5d787650f1a01d45d9918b0ba2201c88c886f124e10043f84077823a1a9c5da86550d5e023c35382d1035a08344e388771f42) (q (ReplayFast.packedGroup 6 0x24b485e8be718622f4c93880ad085255247c68d0501fa2d62043d0ed0d020c62038c76308d62d04891831880bf21dc5688d7d0189007e04b804700be01c43f584350fce19f400f88510d121a1c439855d010d01c604b8017035a02ec03c8809089a1fc443792a700e102ee021843b17cd025e02f8841084a023c04b81ac80e310ec038405f817610d407786812d76017a077c0bb086a4e2402fc0bb101255240d6805f08762fac038cbd9046a01c205dc017035a01e404bc04308822f4a043c1ad00e311145ac4017802e01c442986ad041a1aac34e80971082021c35285d3011e06b41c884251f7e3d4423581b720f5021e340801680e3005c34086ad0d56021c18c80170d3a1a942e980712b421ab410686ab035a0e4423581c0810f025c043407180e2005c34e80971082023cc7e839a814f307c0808c2480e301c400b86ad041a1aac04b8841011e06b41cd88090d022b242c3898f063211aa038c6a5014e005c356820d0d56025c420808f023a2b7c0d686810b22501423580cf024e070455686c100e1029e00b86ad041a1aac04b88410d02029c2359405010d029e04781ad15be263a00bc0970d56005c01c40479622317421d83d6807322240358086802f1ab408586ab0d4a025c29088410ec61e3c047803913ce005a01cc1ad1cea02e402d855d0ba60e4407740178d56210404b86ad041a148408587630f1e023c544840d101202e43529163035a39d43a8828900c2066c66280a718e21a2408b812b008e178404e8c930c2e186cc05864d007202ec24f86db021a1b2c2cc90451aae0c2418281bd002e37747158e152975043673a89a3134242f485397d710d22faa023c841012e1ab4106852102161d8c3c7808f10123314099875118e2029c35581ad1cea5acc03086a5095e174c1c8980b1f7a3ab46fb8fa1113a355c2e08fa92a26011a085c6ab012e43b404340ef88da08047d096b7304a070a04bc0430216025c2078be6812f042c35286ab012e1d8c3568061041a0dd429080ef08da53c421595410ba60e447c940ef82161a9435580970d5a0184106804306ea14840778f8d187e2f9c8b1842b11025d045ac410b8d4a1aac29080970d5a01840218f01235e2d6461f91631716106c74840978d56042c35680970d4a307a04bcc3b035a112440c8869140e24b404b410b8d5a018410686ab0f3e010c4448c3f047e1a943b8915b02130e4479040ef821203bc62d843b19e10426021842c820f03348ed80ce820b450c67f40fd86c609243c1916a812b1ff49578bf680e72cb496393aa8087010c3578072808704741ba80950086410c03986a9101e01cc1e683750ba632bc85689e1214e3994a7f8b5908be0f64356903108862f1a021c073012a06a408e83cd0ff23b64877840d10a2109c35488891c8a2d6406680430f0e47cc6458f6e80872e3c6128bd70caa010a04ac11d012a640434e80730d5a200c1908bdb29fe281c4c390af01e71aa46404095823a1fe42fe8095195e17945cc8bc2812b1aa4039c0b9020a06b404a83cd040203cc1ba807305a219543a040f3835a08041e6809500e60b441ba80f30ee208340d2842707b255046578f8481e706b410083cd012a01cc0798815179503ce3fc837517060d043ac80fd01e6252c60e89870f26208c859984081fb106c1a0848e812b01cc04a8e1d01fa0416353807281fb06b460f90af13c224a404bd3cb17a10256b3c8073012a21fc0d68201079a0834609964928c63e1204ac1ad04020f3440f407380c201cc1ba8095081a03f45c787712a8201cc1ba9042812b02540398375041a06b41e683d91efe3e2c4448a21043a2fec3488c1900b60fccbfe8f80812b0dd41ec807317d60414100840f020a025c1068073079a12647c5809516b22224510819b313a016c2d6410580e631bc0398c64812f0dd41e68061041a2be42158f10812b10ec8824073879a01cc0d68449020a1ffc083974480e706b40308449020a1ffc98c8a07130e203c0398a0d11361234197925f0e1a103478d8801041a0a749e888891b0e025c04a846e80e710341ba940f0ee201cc34e8d2481db1a7402d80ed07d1041e1e68803020a1034b8e4105835a0184a6c4103982600145f7401988560062080c1f9170503f620d807481f311ac89a40f586aa1f12079c70f08a903c60028bf681df10f42248c5481db1034c0d8af880c301840d640eb851a2fda070d3eb01c1038e22183c71edd018e031800c81af104c3fa883f0e6243acaf140d5846a2d6205ac3bb081a120423c40a388fe055479c81b51cdd028623c8ff308ee11f47f840979a5a4f4a04ac7910ec21f1a048c123014254fa046c09d1701012e0258c04806b1ba408e4021803a0dac01087cb006a023404881490746025436d8614812b00740108f4f218d024601a836b003a00847a78409263e1a04163408d86d6007401087cb1f720254046808b207100d61b5801d00421f2c2b080350326022c04696550042428a045c0970b123faa01ec173007900d61b5801d00421f2c81c9655073d008601a836b1012450c0458021006a064c1b580ed003a20242e9832b0f5617fc71a8db51bc61fc48a292db2c52469443c86b8811700d4010836b003a101455d95250c6621e44144035803a00d416380d280b30dac40484050cfa057a01ac02106d603b401a90632261) (ReplayFast.packedGroup 6 0x5c48c80790086301a01cc03f0046218c444801f002e00e43b8891922b601e40218c1528021dd40354039807e008c43180170032017c01c80430069017e011803f023a017c5998019002e1a74081405f807e006401188630049006601f802310c6222400f876f0d3e146cc37894f0352006201fc07d0ec601c4aa0840d00be008c21e811d07c6218c00b80871902458c01f8869096a19545038977180e24b43c2829f27662e2c311986100f24f245e9403f80fa1d8c0389541081a017c011843d023a007c00b881910d212d45028a0b12ee42f444c803f30c201e4021852b259243546038a5f14c62d6439c8297052a166c4ee928f2766130cba0834d0d9630c40688b070a4e149415088bb006e045c448403f903210f44348a0d1136282c44c8a07130e262c20684b5121e218c0d8808f0fc23c9401f8c07053e2e2a01fc7e10c4a189c1b487d5044600fc8f2883302b61b2c13988d50b4e166c51f92c2811f20644348a05217a0f8c1f3828f2a7900fe10182050fc21f5431386251066023c242803f00760af450d408f8faa0da48f2883302b6147c46a407d80e2017c01183e310c60274052407180be008c21e811d07c6218c00f81b1010e01c41ba807d011e203c11187f71902172c9ed87ff173a281c1e9895f131619d40d393ef09d61c442fb868f0d22124c544840d213a0da40ad92f111a1023e03e802300e2021c02f811d07c6005c047809713cd023e03e8023010e017c08e83e3002e023c04bc69f17ee2e84640408f8046218c038805f151210345c5976b17a501f660a80870722008c038808700be0f8c0478c8113ce01f45c0408f811e0474011868f0d3e18645f7407d80be008c21e811d011e46e450290bd140e261c4c58785010e35dc00b828f053e1ca4a93933d17de47943f0819b0d3e1c3431290cd097e01f4cac408f802e2ff2038c08700be008c038801700f2010c60a407180e2010c03a407d8fd65a9a038c43d07c62ef420790891901017e02f807100ea010c00f87631c8a2d6401191df140e28344c5889b010e01f434e882b2a822e2c20685cd26aa2f4a043c6a9003d01f603880750086305400b8c070046007c0d4811d072230845998af717ee30c434f851b041e1bea038c01f0ec639140d4802310c620248cd842506d61a7c34e94c902a21aa4c5497e7154a20a202fc7630f3e0474011801f002e017c0358bdb17b22f9c3c2850f0b361534a7f8bdd14126184aa0897716f610349d980f329fe283444d8a0b1132281c4c38a3714661cfc32a84c10d9608141018bc3078e2bc441b833d261501ae00b807117cd017e00f86a9023a008c00b8bdb19022f9c04e87850caa2f743fb80e31785008e19f806b0d3a017c011809b17f5008e02f801700d61a740028c3b0ec630fc0218ccb004501ae02f885500be01ac5eb40718086008a035c01f0352017c60c806b171e4714038406b80be005c605801f00d62fec0028c3b0ec639145ac87890a1e166c60c875f051601f421293c30d52015c61283970ba6374c6e8874323a101f602f8c1900e30b8c61f406b80be1a7c3b78017187e010c011919b10a9017e357801e806b03c461b401f803e005c4208035041a0184047804300be01ac03886a710ee21fc61b845d01d60b4434f90cd1f4263041c8407180d6222400b86b900be210401a808f008601840d6801f180e30fc83b8a09141625dc44c88e500e22fdc34f851b0a5e5f3c0cd90f516b101c64208035011e010c00b8c070ec6017c08e81ad21b24dc43488b59182a0a8c3c89121015501ae4208035011e010c030820d002e01ac3538071186e03ac1688fbf25460e42038ce1d0ba60e441ec85cd1f0901ae4208035011e010c00b8c0700be0474030820d035a007c35c8c3f20ee3e9c505889900d62fdc07890d9186e1a443b1915b182901ae34f852f07e655e202fc841006a023c021811d00c2083400b805f00d6291460a8c0717ce0d8420780710d7230fc3c28fc11bd61a440cd852f17ed01c652286a7021101ae4208035011e010c030820d003e005c5f3840f00e221dc43f886f10e63e3461b884d10a203ac39e806a80e3210401a808f00862f9c1b08017180e047403081ad003e30fc44490770a561e145028b59063e42f43c88b8b01da446c60a8bf70d2201c202fc841006a023c021811d00c2083400f80170d1e1a7c34e805f00d601c66038bf7062a30fa035c87700e1017e33f869d0d3e1a3c4208035011e010c08e8061003e005c03585990b7a1d8c02f86b900fa2f9c1c882890d8a616c86a405f80d616643478841006a023c021811d00c2007c00b86a700be301a035c69f108200d40478043023a01841068017180e4f545fb405f9ad230fa02dcc0b186a1314612403580b6007c01a808711120834030911c806b083403586a700b6202400f8017017201847d3887310de01c42e8869d0aee5f9c34689270ede214401a85bd00bd01c635385d307223e82035c6a700b606b400b887710f261bc03585bd0d3a1a0410680b900c2174c6c08d4f25b2192c7df405b901206b400f879f00b638743539379263e174c33e8201041a0e441b7815f1f41016e3cf8809003e005c35c820d017201841b794db23ee450c40680711f4e3e84043809700b61a74082868b15a231c42cb4097901221544348bc91412281c5029649122e))) (q (ReplayFast.packedGroup 6 0x104c3cf80e300021d5421a925505ae00340a38afd1272304471b8bfc80bf06c402f401b8172008c61b801b17a102e605c80230362010c06180e300bf11ac02f40c3b0f2421c5fa869529ba27f444c90d90d56301205cc1b1017102fe1008413066e252485f40b980462d6421c846700fa03ac02440b1821201f2032c0750b9a019203ec04300fa03943b3878d008e0d34ba0989d144a02c42928d050ea6094c0478823024901f601186af035a10ec02440098086008c209813b01d6088c067808f17ae0ed440787df00fe01240448b590f0e0024be6934300fa12ec84f40898ece0a64c0881451c325f2406e407f81d611a411e814e80bf06c473a8048808f008c5ac8439008e1abc024c20d00c23e9a023c78d0046010c3b384130d4e1abc0d6820d05ce023c40486ab10de3b7c4938d81131d010e024804700850126075805e808f038402380e680370f1c310801a808f21dc02f404381c2008c35781ad041a0184081402d802e1a4c5c04023823a008c5f586ab17ce2f6c0118beb017200b45ec886b01aa049c70387c2805b010c01692fd0ba604345ee81270caa02e40118beb079e01841068f21265a3ef443781190cfa26a43f84043804648f2016c0230d4e2faa011c0b917ce008c5ed802d105e2f62011cbe7017200b45ec936d13e6429c5f3802310c64f6c023812700862f9c32a880f01721fd49b6869513f24c544c3852c808f1acc0234043813a2f62016c09d004702e45ee810d0ff665ec01681271546172c3279315017e434c0618be50be616644c584a3034e12fc0218bd90eca146c011856316f657ac9c9962913e65a945ed404397ba00b4093997b01721fec08680c3131619d498a8a7f0eb647449cd8bdb037601fa016cbe701722f743fd810d0d4a2f6c41794ff17b22814011889727262dea011cbe7005a203c05c87f50086281c5028987112e008c9f4868f03f5010e021950117c9010ea7f8bdb10c6627435686a5188a3212016c80f01722f7408687f50ee60f3c0168bdb0186345c3528126805b592440787f51a56071c64e40238046430c03a402386ea04b200dd889102a1fd4209843706c6412448e80d71256252454883b30912121c0908049040a1af413188d72e46247a00cc0d30046006c00c86af041a2f4c030865510de3efa011c01b018a006c41285d300321aac5e9809d178e21ac5e2401b803621e435786810085006e43780d1003220943f580cb081a006c01686950d262fbcc3f820d0112008c60a402d8ba60e4484b401b819610344378879104620943f681111d6e47e407e8d7d1f060cac973801b04b200b4357998d165a0222088c879006e21bc43c8823104a47e407e8d7d1f064b9c09f40fd90de21e44129495058e54fcb7e8b2d1181032e4378879104620943f692cb2662100c20281e304ba006c1ec91f9004201b2021c86f00321fb43f28eb7035a2d640ac86ab08ae010c789831701950346357886f10f20064412820d01de03f43e4844101a1010e09892c7081500660698825017623040d8801907b22094672820102a211041068f8b10e23e0200cc151104620943f6815325960db40218d2d003221c40888c1d00c208347b640438fda054c9658825008602cc5f8869502ae107c0aa89c282af20945c14153904a10342118153008602cc5f88695194e05564ff889b02222e0c104935482a7208c41287ed2596054c03880b302a22e0c6108c1d1d42307a0a9c7ed25960544206882517e21a5465389ff11360824c1388c0808703940214151904a2f2a0a6c071023e0002085c0a7187e1fd45c7931b13fe226c075841f0002017c1b58b59029a042c0a898231f15054600083bb071e123c1978f5f2bd6639a0a7c7910ece0a6470c8d1f11e10536151840b086a2a845eb414ba636107c19992788293108c03a4147814e30643fd85cb219d0516744805e8287203c4fc8a072622578a0a0c35f2fdd04fe12d801a827703ac0004135814e0c4c61f413381562fd460f886b180903c6078837882630a8c993412d8236107405c412585be163a064c1f9018d005e00b80c8823f005c92d40e7802e039a037c01700dd046e00b87bc8233005c2884115802e1caa089c01705c9044600b8ba6821f005cc2b410d802e55a2085c01718e5042600b8fe4820b005c2104103802e212a080c01731fd03f600b8a9281e7005c4d640f1802e326a077c017250d03b600b8a6681d7005c44240e5802e222a071c017110d038600b843081b7005c61e40d1802e3242063c0171719031600b8bd48177005c61140b9802e2fa205ac017182d02be00b8c32815b005c60440ab802e30e2054c01714d5029e00b8c40814b005c35140a1802e311a04dc0171965025e07b9250811f005c2174037841e629c37a840b0a4a149c1b98036810f005c03a87bd24b64fec7d6407d802e036c3958695014901e600b80c705aa02a46f24071802e10ca035cd2d238a108c0e8802080c7018c0358e01056a37ea035c2bb05723f1a031cfd320020adc707405f802e0382025c6633089010e1aa8062807f318c23e80ae8073039461d4025811a2df2011c1590639007e23c80a1016a11ec68e401988c64cc200bc019002e00fc08e802310c6021c16d81a3014d006600b803f09aa007a00bc0390086006401f802310c6005c0258024808700fc01188631112) (q (ReplayFast.packedGroup 6 0x4e24043400f8032118c932400d805e4152005d1811a35001e00b80c68007002c0038003003e507ca0b800d032200c400a8b4f00223b8420a800f1ec9004623a8ded1dba3d5c7b082bb001f0ec45bc400d800a007c1ec83750016001c00184032eb60dacc5494a5007e33440068df11ee23b847538f6501ee283c17982630762230c01e8cbd0cb20152006c01708ea03cc76e8ea31ec206c4944400b801604ac00f818b03ca059a005c00b001e021a005c003003e002c008844d07b1002e00180071ee20004072801f001637c4095801d25d60034726876703c22d1a00ec007003e3dc46f8818b056e4b5c7ad401584fe35e2006d2eb1c9a078401280a0801706c400080e51be2062c564802b0fca20247b296232b120f847cb80232d4e09fc0058f8f1eb61bb415b80250135001e006800680231014002400fa7120012006c00308ee0004072847d003e0014bad801d228a2d648018d49088a01ec5a986c1007d000e001800787b2007a001c05b003e000c006800701ca1eec8058b5304664032003c003001a001c0728d49228a0012003c003001a039402b800480070dd402d801f090603ec707800100063c14003800f00c63f4c00883871d7e027c1918a0e8023505c1d1819109c62024045969701c9003e13f800f01ca59543dd805e801f09fc82884f32caa414a003c175009e120c0008e0f01f60dd40038393001e3afc138833d141e415c46488b101ca03043dd86db21b5001e70780631fa609a4008400380b6120c70780fb1012007c01d801500c601140038ebf02460e1c001905303060044029904f0c8235fa001c3870005001e07d837502f6001c0084045808a0dac002404589c6062c40483a3282e022c82b809100a1005600f805b090600ec4048385002a0114007403b831609c401d404584fe138ca0b804480bf415c028c4f720a500eea7e9056801f120c1c98ebf02f6383c07d80110666003a00ac05300a2413c7f4864104322cdc3808d72801f03ec1ba83931d7e00f4782817b04fe383c01d880926d234347eb88a30bc222a446488af027a045c0078015017a14a4b2a9053026e1b6cb219057209e53147f48219166e35fc36e8708802300ec1ba8097114247ac00888fb1d7e089c1c98fd280b73e347b98df30572005c0638aeb0009013600b997c806b005c0004025806a005c012805f009a17445c04025901a06b402d8449009a21a45028897002e00948588b8a80bf011c09d404d802e0134a20811c80b700d45c7404d806a2e3c4f990a7035a11248dc91ef009a017c655404d889227fc44d89fd113227cc47190a713f2257c3fd801704021a4c1ac8f43276e016c244848b0cbe196c43480ff04de1f641a397df12360134a55405f8d4a32a202dc2010d261b22026d707009a072a023c0e12fce01c2021c0172e9d00d60028017041a018401a837500e22de41de8f10806b01d408e80610032005cbf385d1006a4cb45c0403586d620248948b82806701c40004027841a01847e04017800a005c20e8e0900e9005e20e800500ea107c2068033021e009c37981ad041a018400b8b83005a00d200bc10f083e2e3c206861f103229fc06c8b810c9a005c99a4027821e107c002841d00ea00cc5c7868f004e2e042e897e7101a00d420f8b831716322c3fa81c7262a4c5a01ac41f004e023483a8005083a01d420989a900662e3c4048b7923ee110c5c3919d1715009e087841f000a107403a8033171e00d45c186a9171606b4b248026806b043c20f8005083a01d40198b8f0b262e2a019c40d0032019a011c6452d3e00cc459401ba38a103408e801b004606c4c3b803517022de49379440806b1d7405b8bd3182a1fecb9f4023823a031424a80da803704740d8820d06d64714404801b014e03bc06380b500321a9c75b80bb16b2193c19980c51e3a05647748edd2682455c1a9401b823a06c4106836b238a103400d82ed1d6e2f5c60c8b8f040211043fd8cc1021630ea00dc11d036208348e28b5900361a3c00986930d2a00dc0308b8117de0ccc0598098803704748e281b1236a2e3c5c080610d4e4cb45c14013820a037c08040058012008c08e8005011e046c17388c0800b0024094811d0012001406d8013015a010c32a801b015e208c3c9861f10121db445293430e420394055806f05a2168449390910a9614fc1a8401b9026229438689f1215626c43e9982e80271aac004c115000b047401184130026002461f800516b20a4c3c3894317a500160098023082604ec04780eb000a006c02180f900fe0222009c043000a006c01a834d05321e343b382ad0046104c35781ad041a018403288092232472c058807d19420004353800d1c32044c6fc81270f6233b407b932d0026250201ac00500361abc2338046800b008c3aa8005006a2d6421c833b0efa0cdc05f8913139606b4180861d0d6e28fc09c4035800a1e7c357820d035a010cc3c80230826039400086a71eea1aac09397530caa00d2002c7550086008c209807716b2016c002843d076a024c34a8bf6800b2fec002852118b1016e011807716b21e7c071805f042e016a03bc75508260cd45378a730271016e01180430f3e038c03b805f2996049c05c94f30ee6202406780c300b6051c838869b05b9030e2098a7d15fa24ec347819b13ca462ccac9070817353cc6b881ad0a36) (ReplayFast.packedGroup 6 0x2036c0028003035a0054053800f023a03ac10680230042031420684948007001400080c500020054053800306d662cc5ac802f018e477c506889b0666036c075800915e1000e017807100ea000c5ac81a92fe1000e0008015014e00bc063885f0189000600b8003000e000443186b90002001c08e800b0eba0014431800f001a61ec5028897108a63d49fc87f50d1e03ac0278bf6801b00040018c7a8017001c017802a800f0014000800d0016006c0038b8b0d5a34ac5bf400b8eba002c3fa80170ff6305408e8001000631ec356809d180e2fdc34a801e80170004001800510c603ac011836b18f662cc5ac8787228200260d4800f081a00440ef802080071aa4002800d005600040d68449002e218c007800b023a018409d80490d4a0fc423780b700a6301c2a28bf68003000400a8003002603ac0134003800200540d6811d002e1a3c5eb8c3f27d20f1c8d84001800a003c001800101d5000e002800f0012000c3fa8c3e800700140078009000601945c78bd706d606a4c59810716b264140a54003805e003c0018071002e04ea007c00500860064007845f001a016a007c005001e010c018801d16b2016c6968032803b007400c98b300090076002804306d6008a00cc019000a003c01280a703fa281c49681ad01760074002800f004a029c70480c8804b0064002800f023a00940148c24804b00b40218024805b00dc08e81ad0eaa0064002800f0086080400b804d006a30641f9950923161a3c0168bfa806f06b4002800f008600dcbfe8048806f00148c48a05112e00dc6968e4f00e900de0fc802a806701d414888da80330064018c06d014e0324017c00d00090066021802f006a1aa400c402f805e010c002800f004630fc0068a1d0fea2e3c5eb9277186900be3aa811d00da00bc60c94d713f2261c08e8bd72e5630fa017c0050eaa047402181fd140a225ca6b83390522052401a4025803200d200ec0752796031200cc00503f20a4403a8423004900560368002801703ac0218003800a000601886af00161a2400c97e7041a00fc3458057023e01c4340811d08e6000401c8c8d10ee000a005c02f000a002c43b8037002a00f405240158d5e0834019400b8d5e06b4002800b00761aac3538031005e007498f85cd002a00cc9f99348802b00547e18d34807b1aac35780630262001201dc6af035a001400583d880671abc0d6803310ee0014005802280671abc35381ad006200bc1c88cdc8063518c017c02f00320012017c5d1007e00ec01786a70d561abc10681ad000a5f9c181800d07b2173408f8edf008e4dd4736402f807e00142e888070fe200ecbf3800d10da0dc41fd808100a9008e0118004805700940634023829a003614e800d0046003c0284023801a38242e683d90d5a01aa006c00d00461abc0754023801a38241ec85cd055a00cc0158f8b03a6077c0ee8e8527f63cf481a8e77019a0bb4020841700463832015c00d006638241ec85cd1b7236ec08e803d0b9a01d45e380ad148201bc6058c0708860d7c40a80310056080c102952f005e2e6449289871192198c02e8083225d00f60198e0907b217346dc8dbb023a00f409a82ce807b081410181b100ea41fc3c28865140e28144968987112e00f406280ed01b602a41af8f2f24da2a343fc8ab507823b340908267009500f603a803116ea005c42386bd215a0254a718c148067003c004400d9c120f642e6820d00d2083470483d90b9a0a7402180eb021200f401f806700e653340068edf00be01641928033008a43e2039c1ad0d16028a037c017015901b6007800480d703ac106806980c23e2a016c5a51091003e3cf802c8013003c00440678efe0022032c06b0011018e28a800880430084004405f80d2002202dc79f00d90166478800880af3324004405583fe0022029d811001101468e58008809f2bd400440458e420022021c79f01c900fe3c68008807b1d9c004403b8ec2002201cc7c1001100ce3e3800880631fd43fe8bbc805f24b4492881b279251d40a0402d805a039400e402d96b20394017401b823a00b4063400b80325f9c00585d1003500be357811d0d5600c401780090d4e0b4417681ad00661a2c340820d058e16f46818773025e3124039403380120b44019820d00e63b9c43d876d1dbd00ce1ec816d27e6340c2e68d34806300bc176803101e100be004802f003203a2018cab1006500be17680f48057005c0a1402398ee01e2005c059048d0026005809d0046002408e802b015630dc3fa8bd118762fd434a8085280d002608e86ab186e002409940238d5a1abc0118c36805702ac843809d001500260048bd08017002c609402381562fd461d811d105e3012004c6a7001202ac01186a9005e1a948c5802b086a30dc2de80e300c2083402182451f7500be07180ab002e00049998039009100ae473803680471aa40058c7d0d4e02ac0058c0f002e35ec24a8c36803f1e14338400b8156005c005802b003e02ac011811c80571abc005c0ab023a1a4c3fd884713e600ac35486ad187602ac08e86930ff6211c4f990a730d6002c691402b803e40f464740238d4e320cab6932c803f047410080ab0d261fec00b884713fa2264363865d186d007600c9190802b07749f84011881a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41509 : (runProg 6 (evenMask 217) (s41509,get4 s41509 0) p41509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h109 h111 h112 h114 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u114 Z2977 114) 121),Z7643,(R u1 Z4 1)⟩,⟨(R u32 Z768 32),Z3880,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1490,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1490,Z1490⟩,⟨Z2173,Z6820,Z2173,Z2173⟩⟩,⟨⟨(R u68 Z163 68),(R (R Z3311 u112 112) u124 124),(R Z7807 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),Z4080,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u32 Z1618 32),(R Z5022 u112 112),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z7007,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩⟩,⟨⟨(R u68 Z361 68),Z3500,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1154,(R Z4410 u124 124),Z1154,Z1154⟩,⟨(R u68 Z1857 68),Z5388,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z7243,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z563 4),Z3696,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1311,(R (R Z4758 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2009,(R Z5800 u112 112),Z2009,Z2009⟩,⟨(R u53 Z2818 53),Z7435,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z3015 57),(R Z7684 u64 64),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z3982 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1518,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1518,Z1518⟩,⟨Z2193,Z6890,Z2193,Z2193⟩⟩,⟨⟨(R u1 Z182 1),Z3352,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1062 117),(R Z4163 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1706 u113 113),(R (R Z5095 u91 91) u112 112),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2391,(R Z7067 u64 64),Z2391,Z2391⟩⟩,⟨⟨(R u1 Z402 1),Z3563,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1175,Z4546,Z1175,Z1175⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5474 u91 91) u112 112),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u114 Z2693 114),(R Z7289 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z637,Z3758,Z637,Z637⟩,⟨Z1338,(R (R Z4779 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2038,Z6379,Z2038,Z2038⟩,⟨Z2878,Z7456,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3158,Z7719,(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R (R Z4007 u14 14) u78 78),Z917,Z917⟩,⟨(R u32 Z1559 32),(R (R Z4903 u14 14) u78 78),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2230,Z6923,Z2230,Z2230⟩⟩,⟨⟨(R Z254 u14 14),Z3390,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1100,Z4258,Z1100,Z1100⟩,⟨Z1770,(R Z5221 u91 91),Z1770,Z1770⟩,⟨Z2472,(R Z7136 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z464,Z3595,Z464,Z464⟩,⟨(R u32 Z1197 32),(R Z4658 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1952,(R Z5552 u112 112),Z1952,Z1952⟩,⟨(R u53 Z2735 53),(R Z7361 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z717,Z3803,Z717,Z717⟩,⟨Z1398,(R (R Z4798 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2079,Z6541,Z2079,Z2079⟩,⟨Z2905,(R Z7485 u64 64),Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3209 u125 125),Z7754,(R u4 Z147 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1594,(R (R Z4963 u91 91) u124 124),Z1594,Z1594⟩,⟨Z2258,Z6967,Z2258,Z2258⟩⟩,⟨⟨Z328,Z3446,Z328,Z328⟩,⟨Z1123,(R Z4322 u91 91),Z1123,Z1123⟩,⟨Z1817,(R Z5316 u91 91),Z1817,Z1817⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7192,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z518,Z3642,Z518,Z518⟩,⟨(R u57 Z1242 57),(R (R Z4739 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1972,(R Z5692 u112 112),Z1972,Z1972⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7411,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z742,Z3858,Z742,Z742⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z4819 u14 14) u78 78) u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2136,Z6725,Z2136,Z2136⟩,⟨(R u57 Z2928 57),(R Z7577 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u114 Z2981 114) 121),(R Z7651 u64 64),(R u1 Z9 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z3884,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1498 u125 125),(R (R Z4857 u14 14) u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2177,Z6831,Z2177,Z2177⟩⟩,⟨⟨(R u68 Z167 68),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7826 u64 64),(R u68 Z167 68)⟩,⟨Z1023,(R Z4112 u124 124),Z1023,Z1023⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5038 u112 112),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z7021 u64 64),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩⟩,⟨⟨(R u68 Z371 68),Z3506,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1158,Z4474,Z1158,Z1158⟩,⟨(R u68 Z1863 68),(R Z5415 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2663 u113 113),(R Z7256 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z577 68),Z3716,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1319,(R (R Z4764 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2013,(R (R Z5851 u112 112) u124 124),Z2013,Z2013⟩,⟨(R u53 Z2822 53),Z7442,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3050 u91 91) u124 124),Z7692,(R u65 Z27 65)⟩,⟨(R Z887 u50 50),(R (R Z3988 u14 14) u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1544,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1544,Z1544⟩,⟨(R Z2215 u47 47),Z6901,(R Z2215 u47 47),(R Z2215 u47 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3359,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R Z4178 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1734,(R Z5141 u112 112),Z1734,Z1734⟩,⟨(R u111 (R u109 Z2440 109) 111),Z7073,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩⟩,⟨⟨(R u65 Z422 65),Z3572,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,(R Z4563 u112 112),Z1179,Z1179⟩,⟨Z1924,(R (R Z5492 u91 91) u112 112),Z1924,Z1924⟩,⟨(R u114 Z2705 114),Z7298,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u109 Z641 109),Z3762,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1347,(R (R Z4783 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2047,(R Z6489 u64 64),Z2047,Z2047⟩,⟨(R Z2884 u64 64),Z7463,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3182 u64 64),Z7728,(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,(R (R Z4013 u14 14) u78 78),Z935,Z935⟩,⟨(R u32 Z1563 32),Z4925,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2235,Z6934,Z2235,Z2235⟩⟩,⟨⟨(R Z276 u78 78),Z3417,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1105,Z4274,Z1105,Z1105⟩,⟨Z1788,Z5234,Z1788,Z1788⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7162 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩,⟨⟨Z482,Z3615,Z482,Z482⟩,⟨Z1209,(R Z4670 u112 112),Z1209,Z1209⟩,⟨Z1959,(R Z5571 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R Z7369 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z729 u47 47),Z3826,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1404,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1404,Z1404⟩,⟨Z2083,Z6561,Z2083,Z2083⟩,⟨Z2909,Z7506,Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z3234 u47 47) u64 64),(R Z7762 u64 64),(R u4 Z151 4)⟩,⟨(R u4 Z982 4),(R (R Z4042 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z4972 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2267,Z6977,Z2267,Z2267⟩⟩,⟨⟨Z333,Z3469,Z333,Z333⟩,⟨Z1127,(R Z4332 u91 91),Z1127,Z1127⟩,⟨(R u4 Z1827 4),(R Z5325 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7197,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨Z541,Z3649,Z541,Z541⟩,⟨(R u57 Z1254 57),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1976,Z5721,Z1976,Z1976⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7418,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u111 Z746 111),Z3862,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1470,(R (R Z4824 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2145,(R Z6747 u64 64),Z2145,Z2145⟩,⟨(R u121 Z2934 121),Z7588,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3001 57),(R Z7659 u64 64),(R u1 Z13 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z3963 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1502 32),(R (R Z4863 u14 14) u78 78),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2182,Z6844,Z2182,Z2182⟩⟩,⟨⟨(R u68 Z171 68),Z3321,(R Z7836 u64 64),(R u68 Z171 68)⟩,⟨(R u53 Z1033 53),Z4125,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1659,(R Z5054 u124 124),Z1659,Z1659⟩,⟨Z2359,(R Z7030 u64 64),Z2359,Z2359⟩⟩,⟨⟨(R u68 Z378 68),Z3536,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1163,Z4506,Z1163,Z1163⟩,⟨(R u53 Z1877 53),(R (R Z5428 u91 91) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2672,Z7261,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z586 68),Z3725,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1326,(R (R Z4768 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u111 Z2021 111),Z6077,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2836 117),Z7447,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3074 u64 64),Z7700,(R u65 Z31 65)⟩,⟨Z895,(R (R (R Z3992 u14 14) u78 78) u91 91),Z895,Z895⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z4895 u14 14) u78 78) u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2220 111),Z6908,(R u111 Z2220 111),(R u111 Z2220 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3376,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1082,Z4206,Z1082,Z1082⟩,⟨Z1743,(R Z5177 u112 112),Z1743,Z1743⟩,⟨(R u111 Z2444 111),(R Z7081 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u65 Z430 65),Z3579,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1183,(R Z4579 u124 124),Z1183,Z1183⟩,⟨Z1935,Z5521,Z1935,Z1935⟩,⟨(R u53 Z2723 53),(R Z7306 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z705,Z3789,Z705,Z705⟩,⟨Z1358,(R (R Z4788 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2059,Z6497,Z2059,Z2059⟩,⟨Z2894,Z7472,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3199,Z7735,(R u4 (R u1 Z91 1) 4)⟩,⟨Z942,(R (R (R Z4022 u14 14) u78 78) u112 112),Z942,Z942⟩,⟨Z1567,Z4936,Z1567,Z1567⟩,⟨Z2245,Z6939,Z2245,Z2245⟩⟩,⟨⟨Z281,Z3424,Z281,Z281⟩,⟨Z1113,Z4297,Z1113,Z1113⟩,⟨Z1799,(R Z5261 u112 112),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7177,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z491 u78 78),Z3620,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1224,(R Z4722 u124 124),Z1224,Z1224⟩,⟨Z1964,(R Z5656 u112 112),Z1964,Z1964⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7391 u64 64),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z734,Z3830,Z734,Z734⟩,⟨(R u32 Z1412 32),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6653,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2916 57),(R Z7521 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3244,(R Z7781 u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z989 4),(R (R Z4046 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1605 u91 91),Z4991,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6986,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3475,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1132,(R Z4350 u91 91),Z1132,Z1132⟩,⟨(R u4 Z1834 4),Z5339,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z7217,Z2635,Z2635⟩⟩,⟨⟨Z546,Z3680,Z546,Z546⟩,⟨(R u121 Z1279 121),(R (R Z4749 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1998 u47 47),Z5746,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2788 117),Z7424,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u111 Z750 111),Z3868,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1475,(R (R Z4840 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2154,Z6783,Z2154,Z2154⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),Z7633,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3011 57),Z7674,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z3976 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,(R (R Z4867 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2186,(R Z6873 u64 64),Z2186,Z2186⟩⟩,⟨⟨Z175,Z3337,(R Z7851 u64 64),Z175⟩,⟨(R u117 Z1053 117),Z4142,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u65 Z1692 65),(R Z5066 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2374 u14 14),Z7042,(R Z2374 u14 14),(R Z2374 u14 14)⟩⟩,⟨⟨(R u1 Z389 1),Z3545,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1167,(R Z4526 u112 112),Z1167,Z1167⟩,⟨(R u117 Z1903 117),(R (R Z5457 u91 91) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2684,Z7279,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z592 68),Z3730,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1331,(R (R Z4773 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2030,Z6309,Z2030,Z2030⟩,⟨(R u117 Z2846 117),(R Z7452 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨Z35,(R Z3078 u64 64),(R Z7711 u64 64),Z35⟩,⟨(R u114 Z903 114),(R (R Z3996 u14 14) u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u32 Z1555 32),(R (R Z4899 u14 14) u78 78),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2224,(R Z6916 u64 64),Z2224,Z2224⟩⟩,⟨⟨Z244,Z3384,Z244,Z244⟩,⟨Z1090,Z4238,Z1090,Z1090⟩,⟨(R u114 Z1750 114),(R Z5210 u91 91),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R u111 Z2452 111) u112 112),Z7119,(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨(R u32 Z1190 32),(R Z4596 u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1945,Z5538,Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z7344,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z710,Z3797,Z710,Z710⟩,⟨Z1367,(R (R Z4794 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2068,(R Z6529 u64 64),Z2068,Z2068⟩,⟨Z2901,Z7477,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3205 u125 125),(R Z7740 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4032 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1571,Z4950,Z1571,Z1571⟩,⟨Z2250,Z6953,Z2250,Z2250⟩⟩,⟨⟨Z304,Z3430,Z304,Z304⟩,⟨Z1118,Z4306,Z1118,Z1118⟩,⟨Z1813,(R Z5282 u124 124),Z1813,Z1813⟩,⟨(R u114 Z2601 114),Z7184,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨(R Z1233 u96 96),(R (R Z4734 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1968,(R Z5673 u112 112),Z1968,Z1968⟩,⟨(R u53 Z2757 53),Z7400,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u111 Z738 111),Z3835,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4814 u14 14) u78 78),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u121 Z2123 121),(R Z6685 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z7540,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u111 Z3256 111),Z7787,(R u68 Z159 68)⟩,⟨(R u68 Z1004 68),(R Z4062 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u32 Z1611 32),Z5012,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6996,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3493,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1143,(R Z4364 u91 91),Z1143,Z1143⟩,⟨(R u68 Z1848 68),Z5373,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,(R Z7237 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z555 4),Z3686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1300,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1300,Z1300⟩,⟨(R Z2003 u47 47),Z5760,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z7430,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u32 Z764 32),Z3876,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1481,(R (R Z4847 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2161,(R Z6792 u64 64),Z2161,Z2161⟩,⟨(R u57 Z2950 57),Z7638,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2978 121),Z7646,(R u1 Z5 1)⟩,⟨(R u32 Z777 32),Z3881,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1495 u125 125),(R (R Z4854 u14 14) u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2174,Z6823,Z2174,Z2174⟩⟩,⟨⟨(R u68 Z164 68),(R (R Z3312 u96 96) u124 124),(R Z7814 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),Z4084,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u32 Z1620 32),Z5025,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u109 Z2328 109),(R Z7008 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u68 Z365 68),Z3501,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1155,Z4414,Z1155,Z1155⟩,⟨(R u68 Z1859 68),(R Z5401 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2660 u113 113),(R Z7247 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u4 Z564 4),Z3707,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1312,(R (R Z4759 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2010,(R Z5801 u112 112),Z2010,Z2010⟩,⟨(R u53 Z2819 53),Z7438,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z3036 121),(R Z7687 u64 64),(R u65 Z24 65)⟩,⟨(R Z859 u113 113),(R (R Z3984 u14 14) u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1531,(R (R Z4874 u14 14) u78 78),Z1531,Z1531⟩,⟨Z2198,Z6892,Z2198,Z2198⟩⟩,⟨⟨(R u1 Z186 1),Z3353,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),Z4170,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1712,(R Z5108 u112 112),Z1712,Z1712⟩,⟨(R (R Z2400 u78 78) u112 112),Z7070,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,Z4548,Z1176,Z1176⟩,⟨(R u117 Z1913 117),(R Z5477 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u114 Z2696 114),(R Z7292 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u109 Z638 109),Z3759,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1339,(R (R Z4780 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2039,Z6409,Z2039,Z2039⟩,⟨(R Z2880 u64 64),Z7457,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3179 u64 64),(R Z7722 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z922,(R (R Z4008 u14 14) u78 78),Z922,Z922⟩,⟨(R u32 Z1560 32),Z4905,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2232 111),Z6926,(R u111 Z2232 111),(R u111 Z2232 111)⟩⟩,⟨⟨Z264,Z3412,Z264,Z264⟩,⟨Z1102,Z4266,Z1102,Z1102⟩,⟨Z1776,Z5223,Z1776,Z1776⟩,⟨(R (R Z2475 u47 47) u64 64),Z7139,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z3596,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1200 32),(R (R Z4662 u112 112) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1954,Z5557,Z1954,Z1954⟩,⟨(R u53 Z2736 53),Z7364,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z719,Z3806,Z719,Z719⟩,⟨(R u32 Z1399 32),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2080 u112 112),Z6545,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2906,(R Z7488 u64 64),Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3211,Z7755,(R u4 Z148 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1595,(R Z4964 u91 91),Z1595,Z1595⟩,⟨Z2259,(R Z6970 u64 64),Z2259,Z2259⟩⟩,⟨⟨Z329,Z3460,Z329,Z329⟩,⟨Z1124,(R Z4326 u91 91),Z1124,Z1124⟩,⟨Z1818,(R Z5317 u91 91),Z1818,Z1818⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7193,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z523,Z3644,Z523,Z523⟩,⟨(R u57 Z1248 57),(R (R Z4740 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1973,Z5704,Z1973,Z1973⟩,⟨(R u117 Z2781 117),Z7412,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z743,Z3859,Z743,Z743⟩,⟨Z1447,(R (R Z4821 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2137,(R Z6730 u64 64),Z2137,Z2137⟩,⟨(R u57 Z2929 57),Z7578,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2982 121),Z7654,(R u1 Z10 1)⟩,⟨(R (R Z806 u78 78) u112 112),Z3885,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1499 u125 125),(R (R Z4858 u14 14) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2178,Z6833,Z2178,Z2178⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7829 u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),Z4114,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5040 u112 112),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z7022,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩⟩,⟨⟨(R u68 Z372 68),Z3527,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1160,(R Z4486 u112 112),Z1160,Z1160⟩,⟨(R u68 Z1864 68),(R Z5416 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2665 u113 113),Z7258,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z580 68),Z3719,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1320,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1320,Z1320⟩,⟨(R u111 Z2014 111),(R Z5852 u112 112),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2833 117),(R Z7443 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3066,Z7693,(R u65 Z28 65)⟩,⟨(R Z888 u50 50),(R (R (R Z3989 u14 14) u78 78) u91 91),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2216 111),Z6902,(R u111 Z2216 111),(R u111 Z2216 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3372,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1070,Z4182,Z1070,Z1070⟩,⟨(R Z1735 u50 50),(R Z5158 u112 112),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7076,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩⟩,⟨⟨(R u65 Z424 65),Z3574,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,Z4570,Z1180,Z1180⟩,⟨Z1928,(R (R Z5493 u91 91) u112 112),Z1928,Z1928⟩,⟨(R Z2717 u124 124),Z7301,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u109 Z644 109),Z3763,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1349,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1349,Z1349⟩,⟨Z2052,(R Z6491 u64 64),Z2052,Z2052⟩,⟨(R Z2885 u64 64),(R Z7467 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3183,(R Z7729 u64 64),Z88⟩,⟨Z938,(R (R Z4015 u14 14) u78 78),Z938,Z938⟩,⟨Z1564,Z4926,Z1564,Z1564⟩,⟨Z2239,Z6935,Z2239,Z2239⟩⟩,⟨⟨Z277,Z3418,Z277,Z277⟩,⟨Z1107,Z4276,Z1107,Z1107⟩,⟨Z1789,Z5247,Z1789,Z1789⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7172 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z3616,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1211,Z4704,Z1211,Z1211⟩,⟨Z1961,(R Z5584 u124 124),Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R Z7382 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z730 u47 47),Z3827,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1405 32),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u57 Z2086 57),(R Z6565 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2910,(R Z7511 u64 64),Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3235 u47 47) u64 64),Z7764,(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R (R Z4043 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z4976 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2268,(R Z6981 u64 64),Z2268,Z2268⟩⟩,⟨⟨Z334,Z3470,Z334,Z334⟩,⟨Z1128,(R Z4334 u91 91),Z1128,Z1128⟩,⟨(R u4 Z1828 4),(R Z5326 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z7198,Z2613,Z2613⟩⟩,⟨⟨(R Z543 u91 91),Z3651,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z4746 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1977,(R Z5733 u112 112),Z1977,Z1977⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7421,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u111 Z747 111),Z3863,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1471,(R (R Z4825 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2147,(R Z6763 u64 64),Z2147,Z2147⟩,⟨(R u121 Z2937 121),Z7595,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3002 57),(R Z7666 u64 64),(R u1 Z14 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z3973 u14 14) u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1504 32),(R (R Z4864 u14 14) u78 78),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2183,(R Z6847 u64 64),Z2183,Z2183⟩⟩,⟨⟨(R u68 Z172 68),Z3323,(R Z7839 u64 64),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),Z4127,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u1 Z1663 1),Z5057,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2360,(R Z7033 u64 64),Z2360,Z2360⟩⟩,⟨⟨(R u68 Z379 68),Z3538,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1164,Z4510,Z1164,Z1164⟩,⟨(R u53 Z1881 53),(R Z5429 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2674,(R Z7264 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z587 68),Z3726,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1328,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1328,Z1328⟩,⟨Z2022,Z6129,Z2022,Z2022⟩,⟨(R u117 Z2843 117),Z7448,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3075 u64 64),Z7701,(R u65 Z32 65)⟩,⟨(R u114 Z897 114),(R (R Z3993 u14 14) u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z4896 u14 14) u78 78),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2221 111),Z6911,(R u111 Z2221 111),(R u111 Z2221 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3378,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1084,Z4210,Z1084,Z1084⟩,⟨(R u114 Z1744 114),Z5185,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u111 Z2445 111),Z7112,(R u111 Z2445 111),(R u111 Z2445 111)⟩⟩,⟨⟨(R u65 Z431 65),Z3582,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1184 32),Z4582,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1937,(R Z5525 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z7338,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z706,Z3793,Z706,Z706⟩,⟨Z1363,(R (R Z4789 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2060,Z6513,Z2060,Z2060⟩,⟨Z2895,(R Z7473 u64 64),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3200,Z7736,(R u4 (R u1 Z92 1) 4)⟩,⟨Z956,(R (R (R Z4023 u14 14) u78 78) u112 112),Z956,Z956⟩,⟨Z1568,(R Z4937 u91 91),Z1568,Z1568⟩,⟨Z2247,Z6940,Z2247,Z2247⟩⟩,⟨⟨Z301,Z3425,Z301,Z301⟩,⟨Z1114,Z4298,Z1114,Z1114⟩,⟨Z1802,(R Z5270 u112 112),Z1802,Z1802⟩,⟨(R u114 Z2598 114),Z7179,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R Z492 u78 78),Z3625,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1229 u96 96),(R Z4726 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1965,(R Z5660 u124 124),Z1965,Z1965⟩,⟨Z2753,(R Z7394 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u111 Z735 111),Z3831,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u32 Z1413 32),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u121 Z2117 121),Z6655,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2917 57),Z7522,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u111 Z3245 111),Z7782,(R u4 Z156 4)⟩,⟨(R u4 Z990 4),(R (R Z4047 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1607 32),(R Z4995 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2290 u112 112),Z6987,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3488,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1134,(R Z4354 u91 91),Z1134,Z1134⟩,⟨(R u4 Z1836 4),Z5362,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z7226 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z548 4),Z3682,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1280 121),(R (R Z4750 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2000,(R Z5747 u124 124),Z2000,Z2000⟩,⟨(R u117 Z2789 117),Z7425,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u111 Z751 111),Z3873,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1476,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1476,Z1476⟩,⟨Z2157,Z6784,Z2157,Z2157⟩,⟨Z2946,Z7634,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3012 57),(R Z7677 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z3977 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1511 32),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2187,(R Z6880 u64 64),Z2187,Z2187⟩⟩,⟨⟨(R u1 Z176 1),Z3339,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),Z4150,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1694 65),Z5071,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2379 109),Z7044,(R u109 Z2379 109),(R u109 Z2379 109)⟩⟩,⟨⟨(R u1 Z392 1),Z3547,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1169,Z4538,Z1169,Z1169⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5460 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2689 u50 50),(R Z7282 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z599,Z3732,Z599,Z599⟩,⟨Z1335,(R (R Z4774 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2032,Z6329,Z2032,Z2032⟩,⟨(R u117 Z2847 117),Z7453,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 (R u53 Z3110 53) 57),Z7712,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u114 Z905 114),(R (R Z4002 u14 14) u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u32 Z1556 32),(R (R Z4900 u14 14) u78 78),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2225,Z6917,Z2225,Z2225⟩⟩,⟨⟨(R Z249 u14 14),Z3385,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1093,Z4246,Z1093,Z1093⟩,⟨(R u114 Z1755 114),(R (R Z5215 u91 91) u112 112),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2465,Z7122,Z2465,Z2465⟩⟩,⟨⟨Z456,Z3591,Z456,Z456⟩,⟨(R u32 Z1191 32),(R Z4609 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1947,(R Z5539 u124 124),Z1947,Z1947⟩,⟨(R u53 Z2731 53),Z7347,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z711,Z3799,Z711,Z711⟩,⟨Z1394,(R (R Z4795 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2072,(R Z6531 u64 64),Z2072,Z2072⟩,⟨Z2902,(R Z7478 u64 64),Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3206 u125 125),(R Z7747 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z4034 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1572,Z4951,Z1572,Z1572⟩,⟨Z2253,(R Z6958 u64 64),Z2253,Z2253⟩⟩,⟨⟨Z306,Z3441,Z306,Z306⟩,⟨Z1119,Z4308,Z1119,Z1119⟩,⟨Z1814,(R Z5294 u112 112),Z1814,Z1814⟩,⟨(R u114 Z2602 114),(R Z7187 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z514,Z3637,Z514,Z514⟩,⟨(R Z1234 u96 96),(R (R Z4735 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1969,Z5676,Z1969,Z1969⟩,⟨(R u53 Z2761 53),Z7401,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z4815 u14 14) u78 78),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u121 Z2125 121),(R Z6687 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z7556 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u111 Z3257 111),(R Z7790 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z4064 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u32 Z1612 32),(R Z5014 u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6997,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3495,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1146,(R Z4366 u91 91),Z1146,Z1146⟩,⟨(R u68 Z1851 68),(R Z5379 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z7238,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z557 4),Z3690,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1302,(R (R Z4754 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2004,Z5785,Z2004,Z2004⟩,⟨(R u53 Z2809 53),Z7432,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z765,Z3877,Z765,Z765⟩,⟨Z1484,(R (R Z4848 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2163,Z6797,Z2163,Z2163⟩,⟨(R u57 Z2952 57),Z7639,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2979 121),Z7647,(R u1 Z6 1)⟩,⟨(R u32 Z778 32),Z3882,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1496 u125 125),(R (R Z4855 u14 14) u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2175,(R Z6828 u64 64),Z2175,Z2175⟩⟩,⟨⟨(R u68 Z165 68),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7817 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),Z4088,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u32 Z1623 32),(R Z5026 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u109 Z2330 109),(R Z7015 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨(R u68 Z366 68),Z3503,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1156,Z4418,Z1156,Z1156⟩,⟨(R u68 Z1860 68),(R Z5402 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2661 u113 113),Z7248,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u4 Z566 4),Z3708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1316,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨(R u111 Z2011 111),(R Z5815 u124 124),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2820 53),Z7439,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3037 121),Z7688,(R u65 Z25 65)⟩,⟨Z864,(R (R Z3985 u14 14) u78 78),Z864,Z864⟩,⟨Z1533,(R (R Z4875 u14 14) u78 78),Z1533,Z1533⟩,⟨(R Z2210 u47 47),Z6897,(R Z2210 u47 47),(R Z2210 u47 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3355,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),Z4173,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1713,(R Z5131 u112 112),Z1713,Z1713⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7071,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩⟩,⟨⟨(R u65 Z418 65),Z3566,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z4554,Z1177,Z1177⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5478 u91 91) u124 124),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2699,Z7295,Z2699,Z2699⟩⟩,⟨⟨Z639,Z3760,Z639,Z639⟩,⟨Z1340,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1340,Z1340⟩,⟨Z2044,Z6425,Z2044,Z2044⟩,⟨(R Z2881 u64 64),Z7459,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3180 u64 64),Z7723,(R u68 (R u65 Z63 65) 68)⟩,⟨Z924,(R (R Z4010 u14 14) u78 78),Z924,Z924⟩,⟨(R u32 Z1561 32),(R Z4914 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 Z2233 111),Z6927,(R u111 Z2233 111),(R u111 Z2233 111)⟩⟩,⟨⟨Z270,Z3413,Z270,Z270⟩,⟨Z1103,Z4268,Z1103,Z1103⟩,⟨Z1782,(R Z5228 u112 112),Z1782,Z1782⟩,⟨(R Z2476 u47 47),Z7146,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨Z470,Z3613,Z470,Z470⟩,⟨(R u32 Z1202 32),(R (R Z4663 u112 112) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1955,(R Z5568 u112 112),Z1955,Z1955⟩,⟨(R u117 Z2737 117),Z7365,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z722,Z3808,Z722,Z722⟩,⟨(R u32 Z1400 32),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2081 u112 112),Z6549,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2907,Z7495,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3232 u47 47) u64 64),(R Z7758 u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1599,(R Z4965 u91 91),Z1599,Z1599⟩,⟨Z2264,Z6973,Z2264,Z2264⟩⟩,⟨⟨Z330,Z3465,Z330,Z330⟩,⟨Z1125,(R Z4328 u91 91),Z1125,Z1125⟩,⟨(R u4 Z1822 4),(R Z5318 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7195,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z526,Z3645,Z526,Z526⟩,⟨(R u57 Z1250 57),(R (R Z4741 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1974,(R Z5710 u112 112),Z1974,Z1974⟩,⟨(R u117 Z2782 117),Z7413,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u111 Z744 111),Z3860,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1464,(R (R Z4822 u14 14) u78 78),Z1464,Z1464⟩,⟨Z2140,Z6733,Z2140,Z2140⟩,⟨(R u121 Z2930 121),Z7586,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2999,Z7655,(R u1 Z11 1)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z3886,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1500,(R (R Z4859 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2180,(R Z6838 u64 64),Z2180,Z2180⟩⟩,⟨⟨(R u68 Z169 68),Z3317,(R Z7832 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1030 53),Z4116,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5041 u112 112),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7023,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨(R u68 Z373 68),Z3528,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1161,Z4498,Z1161,Z1161⟩,⟨Z1871,Z5417,Z1871,Z1871⟩,⟨Z2666,Z7259,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z581 68),Z3721,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1322,(R (R Z4766 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u111 Z2018 111),Z5989,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2834 117),Z7444,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3072,(R Z7696 u64 64),(R u65 Z29 65)⟩,⟨(R Z889 u50 50),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R Z1548 u96 96),(R (R (R Z4887 u14 14) u78 78) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2217,Z6905,Z2217,Z2217⟩⟩,⟨⟨(R u65 Z212 65),Z3373,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1076,(R Z4194 u91 91),Z1076,Z1076⟩,⟨(R Z1736 u50 50),Z5161,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z7077,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩⟩,⟨⟨(R u65 Z427 65),Z3575,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,Z4574,Z1181,Z1181⟩,⟨Z1931,(R (R Z5506 u91 91) u124 124),Z1931,Z1931⟩,⟨(R u53 Z2721 53),Z7302,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u109 Z645 109),Z3784,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1353,(R (R Z4785 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2053,Z6493,Z2053,Z2053⟩,⟨Z2890,Z7468,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3197,Z7733,(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R (R Z4016 u14 14) u78 78),Z940,Z940⟩,⟨Z1565,(R Z4930 u112 112),Z1565,Z1565⟩,⟨Z2242,Z6936,Z2242,Z2242⟩⟩,⟨⟨(R Z279 u78 78),Z3420,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1108,(R Z4285 u112 112),Z1108,Z1108⟩,⟨Z1790,(R Z5251 u112 112),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7173,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z488 u78 78),Z3617,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1212,Z4714,Z1212,Z1212⟩,⟨Z1962,(R Z5585 u124 124),Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z7383,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z732,Z3828,Z732,Z732⟩,⟨(R u32 Z1407 32),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u57 Z2097 57),(R Z6567 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2911,Z7513,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3237 u47 47),(R Z7765 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R (R Z4044 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1603 u96 96),Z4977,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2270,Z6982,Z2270,Z2270⟩⟩,⟨⟨(R u4 Z335 4),Z3471,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,(R (R Z4343 u91 91) u112 112),Z1129,Z1129⟩,⟨(R u4 Z1831 4),(R Z5333 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z7200,Z2623,Z2623⟩⟩,⟨⟨(R Z544 u91 91),Z3672,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1270 121),(R (R Z4747 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1981,(R Z5734 u112 112),Z1981,Z1981⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7422 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z748,Z3864,Z748,Z748⟩,⟨Z1473,(R (R Z4838 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2149,Z6781,Z2149,Z2149⟩,⟨(R u121 Z2938 121),(R Z7596 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3003 57),(R Z7672 u64 64),(R u1 Z15 1)⟩,⟨Z811,(R (R Z3974 u14 14) u78 78),Z811,Z811⟩,⟨Z1505,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1505,Z1505⟩,⟨Z2184,(R Z6862 u64 64),Z2184,Z2184⟩⟩,⟨⟨(R u68 Z173 68),Z3325,(R Z7842 u64 64),(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),(R Z4130 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1680,Z5063,Z1680,Z1680⟩,⟨Z2362,(R Z7036 u64 64),Z2362,Z2362⟩⟩,⟨⟨Z384,Z3539,Z384,Z384⟩,⟨Z1165,Z4516,Z1165,Z1165⟩,⟨(R u53 Z1883 53),(R Z5430 u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2675,(R Z7277 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z589 68),Z3727,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1329,(R (R Z4770 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u111 Z2023 111),Z6193,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2844 117),Z7449,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3076,(R Z7704 u64 64),(R u65 Z33 65)⟩,⟨(R u114 Z899 114),(R (R Z3994 u14 14) u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1553,(R (R Z4897 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u111 Z2222 111),Z6912,(R u111 Z2222 111),(R u111 Z2222 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3380,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1087,Z4214,Z1087,Z1087⟩,⟨(R u114 Z1746 114),Z5188,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u111 Z2446 111),(R Z7117 u64 64),(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨Z436,Z3585,Z436,Z436⟩,⟨Z1186,Z4586,Z1186,Z1186⟩,⟨Z1939,Z5528,Z1939,Z1939⟩,⟨(R u53 Z2725 53),(R Z7342 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z707,Z3794,Z707,Z707⟩,⟨Z1364,(R (R Z4790 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2062,Z6515,Z2062,Z2062⟩,⟨Z2899,Z7474,Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3203,Z7737,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R Z4024 u14 14) u78 78) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1569,Z4938,Z1569,Z1569⟩,⟨Z2248,Z6941,Z2248,Z2248⟩⟩,⟨⟨Z302,Z3427,Z302,Z302⟩,⟨Z1116,(R Z4302 u124 124),Z1116,Z1116⟩,⟨Z1803,(R Z5278 u112 112),Z1803,Z1803⟩,⟨(R u114 Z2599 114),Z7182,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z493,Z3632,Z493,Z493⟩,⟨(R Z1230 u96 96),Z4730,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1966,Z5662,Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z7397 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z736,Z3832,Z736,Z736⟩,⟨Z1418,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1418,Z1418⟩,⟨(R u121 Z2119 121),(R Z6669 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2918 57),(R Z7530 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3246,Z7783,(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R (R Z4048 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 Z1608 32),(R Z5005 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6988,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3489,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1135,(R (R Z4358 u91 91) u124 124),Z1135,Z1135⟩,⟨(R u4 Z1837 4),(R Z5366 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z7229,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z551 4),Z3683,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1288,(R (R Z4751 u14 14) u78 78),Z1288,Z1288⟩,⟨(R Z2001 u47 47),Z5749,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,Z7428,Z2806,Z2806⟩⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,⟨Z1478,(R (R Z4845 u14 14) u78 78),Z1478,Z1478⟩,⟨Z2159,Z6787,Z2159,Z2159⟩,⟨(R u57 Z2947 57),Z7635,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3013 57),Z7678,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z3978 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1513 32),(R (R Z4871 u14 14) u78 78),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2188,(R Z6883 u64 64),Z2188,Z2188⟩⟩,⟨⟨(R u1 Z180 1),Z3341,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),(R Z4161 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1698 65),Z5077,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2380 109),Z7048,(R u109 Z2380 109),(R u109 Z2380 109)⟩⟩,⟨⟨(R u1 Z396 1),Z3548,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1172,(R Z4542 u124 124),Z1172,Z1172⟩,⟨(R u117 Z1907 117),(R (R Z5461 u91 91) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2690 u50 50),Z7283,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z620 u14 14),Z3745,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1336,(R (R Z4775 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2033,Z6361,Z2033,Z2033⟩,⟨(R u117 Z2848 117),Z7454,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z3116 53) 57),Z7714,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u114 Z908 114),(R (R Z4004 u14 14) u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u32 Z1557 32),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2226 111),Z6920,(R u111 Z2226 111),(R u111 Z2226 111)⟩⟩,⟨⟨(R Z250 u14 14),Z3386,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1097,Z4250,Z1097,Z1097⟩,⟨Z1760,(R (R Z5219 u91 91) u124 124),Z1760,Z1760⟩,⟨Z2467,(R Z7127 u64 64),Z2467,Z2467⟩⟩,⟨⟨(R Z461 u14 14),Z3593,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1193 32),(R Z4610 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1948,Z5540,Z1948,Z1948⟩,⟨(R u53 Z2732 53),(R Z7352 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z713,Z3800,Z713,Z713⟩,⟨(R u32 Z1395 32),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2077 u112 112),Z6533,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2903,Z7479,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3207 u125 125),Z7750,(R u4 Z145 4)⟩,⟨(R Z969 u91 91),(R (R Z4036 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1573,(R Z4952 u91 91),Z1573,Z1573⟩,⟨Z2254,Z6962,Z2254,Z2254⟩⟩,⟨⟨Z315,Z3443,Z315,Z315⟩,⟨Z1120,(R Z4314 u91 91),Z1120,Z1120⟩,⟨Z1815,(R Z5296 u112 112),Z1815,Z1815⟩,⟨(R u114 Z2605 114),Z7190,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z515,Z3639,Z515,Z515⟩,⟨Z1235,(R (R (R Z4736 u14 14) u78 78) u91 91),Z1235,Z1235⟩,⟨Z1970,(R Z5688 u112 112),Z1970,Z1970⟩,⟨(R u53 Z2762 53),Z7402,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u111 Z740 111),Z3841,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4816 u14 14) u78 78),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6716,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2926 57),Z7567,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3259 u125 125),(R Z7793 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),Z4066,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u32 Z1614 32),Z5017,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z7000 u64 64),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩⟩,⟨⟨(R u4 Z352 4),Z3496,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1151,Z4382,Z1151,Z1151⟩,⟨(R u68 Z1853 68),(R Z5383 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z7239,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z560 4),Z3691,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1305,(R (R Z4756 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2007,(R Z5787 u124 124),Z2007,Z2007⟩,⟨(R u53 Z2810 53),(R Z7433 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u32 Z766 32),Z3878,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1485,(R (R Z4849 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2164,Z6800,Z2164,Z2164⟩,⟨(R u57 Z2953 57),Z7641,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u114 Z2980 114) 121),Z7648,(R u1 Z8 1)⟩,⟨(R Z780 u14 14),Z3883,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1497 u125 125),(R (R (R Z4856 u14 14) u78 78) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2176,Z6829,Z2176,Z2176⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z3314 u96 96) u112 112),(R Z7822 u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4110 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5027,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z7018,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩⟩,⟨⟨(R u68 Z367 68),Z3505,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1157,Z4470,Z1157,Z1157⟩,⟨(R u68 Z1862 68),(R Z5412 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2662 u113 113),Z7252,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z574 68),Z3710,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1317,(R (R Z4763 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u111 Z2012 111),(R Z5849 u112 112),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2821 53),Z7440,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3039 121),Z7691,(R u65 Z26 65)⟩,⟨Z885,(R (R Z3986 u14 14) u78 78),Z885,Z885⟩,⟨Z1535,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1535,Z1535⟩,⟨(R Z2212 u47 47),(R Z6900 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩⟩,⟨⟨(R u65 Z206 65),Z3357,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),Z4174,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1723,(R Z5135 u124 124),Z1723,Z1723⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7072,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩⟩,⟨⟨(R u65 Z421 65),Z3570,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,(R Z4562 u112 112),Z1178,Z1178⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5490 u91 91) u112 112),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u114 Z2704 114),Z7296,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u109 Z640 109),Z3761,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1346,(R (R Z4782 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2045,Z6453,Z2045,Z2045⟩,⟨(R Z2883 u64 64),(R Z7460 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3181 u64 64),(R Z7726 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z928,(R (R Z4012 u14 14) u78 78),Z928,Z928⟩,⟨(R u32 Z1562 32),Z4919,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2234 111),(R Z6931 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3415,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1104,Z4272,Z1104,Z1104⟩,⟨Z1787,Z5233,Z1787,Z1787⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7151 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨Z476,Z3614,Z476,Z476⟩,⟨Z1205,(R Z4666 u112 112),Z1205,Z1205⟩,⟨Z1957,(R Z5570 u112 112),Z1957,Z1957⟩,⟨(R u117 Z2740 117),Z7366,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z728 u47 47),Z3823,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1401 32),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2082 u112 112),Z6553,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2908,Z7503,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3233 u64 64),Z7759,(R u4 Z150 4)⟩,⟨(R u4 Z980 4),(R (R Z4041 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z4968,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2266,Z6976,Z2266,Z2266⟩⟩,⟨⟨Z332,Z3467,Z332,Z332⟩,⟨Z1126,(R Z4330 u91 91),Z1126,Z1126⟩,⟨(R u4 Z1825 4),(R (R Z5320 u91 91) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7196,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z540 u91 91),Z3647,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1253 57),(R (R Z4742 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1975,(R Z5718 u112 112),Z1975,Z1975⟩,⟨(R u117 Z2783 117),Z7414,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z745,Z3861,Z745,Z745⟩,⟨Z1469,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1469,Z1469⟩,⟨Z2143,Z6742,Z2143,Z2143⟩,⟨(R u121 Z2933 121),(R Z7587 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3000 57),Z7656,(R u1 Z12 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z3894 u14 14) u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1501 32),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2181,Z6839,Z2181,Z2181⟩⟩,⟨⟨(R u68 Z170 68),Z3319,Z7833,(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),Z4122,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5053,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2348,(R Z7026 u64 64),Z2348,Z2348⟩⟩,⟨⟨(R u68 Z377 68),Z3531,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1162,(R Z4502 u124 124),Z1162,Z1162⟩,⟨(R u53 Z1874 53),(R (R Z5424 u91 91) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,Z7260,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z583 68),Z3724,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1325,(R (R Z4767 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u111 Z2020 111),Z6061,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2835 117),Z7446,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3073 u64 64),Z7699,(R u65 Z30 65)⟩,⟨(R Z890 u50 50),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z4888 u14 14) u78 78) u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2219,Z6906,Z2219,Z2219⟩⟩,⟨⟨(R u65 Z213 65),Z3375,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1079,(R Z4196 u91 91),Z1079,Z1079⟩,⟨(R Z1737 u50 50),(R Z5176 u112 112),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z7080,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩⟩,⟨⟨(R u65 Z428 65),Z3577,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z4578 u124 124),Z1182,Z1182⟩,⟨Z1933,(R (R Z5507 u91 91) u124 124),Z1933,Z1933⟩,⟨(R u53 Z2722 53),Z7303,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z646 u78 78),Z3787,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1355,(R (R Z4787 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2056,Z6495,Z2056,Z2056⟩,⟨Z2893,Z7470,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3198,Z7734,(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,(R (R (R Z4021 u14 14) u78 78) u112 112),Z941,Z941⟩,⟨Z1566,Z4935,Z1566,Z1566⟩,⟨Z2243,Z6937,Z2243,Z2243⟩⟩,⟨⟨(R Z280 u78 78),Z3422,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1110,(R Z4287 u112 112),Z1110,Z1110⟩,⟨Z1791,Z5254,Z1791,Z1791⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7176,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z490,Z3619,Z490,Z490⟩,⟨Z1221,Z4718,Z1221,Z1221⟩,⟨Z1963,Z5654,Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R Z7387 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z733,Z3829,Z733,Z733⟩,⟨Z1410,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1410,Z1410⟩,⟨(R u121 Z2112 121),Z6581,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2914 57),Z7514,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u111 Z3243 111),(R Z7768 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R Z4045 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1604 u91 91) u96 96),Z4978,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2272,Z6983,Z2272,Z2272⟩⟩,⟨⟨(R u4 Z339 4),Z3472,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1130,(R (R Z4344 u91 91) u112 112),Z1130,Z1130⟩,⟨(R u4 Z1833 4),(R Z5337 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,(R Z7201 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z545 u91 91),Z3675,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1271 121),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1984,(R Z5737 u112 112),Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z7423,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u111 Z749 111),Z3866,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1474,(R (R Z4839 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2151,Z6782,Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R Z7604 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3010 57),Z7673,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z3975 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,(R (R Z4866 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2185,(R Z6868 u64 64),Z2185,Z2185⟩⟩,⟨⟨(R u68 Z174 68),Z3331,(R Z7845 u64 64),(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),Z4134,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u65 Z1689 65),Z5064,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2365,Z7038,Z2365,Z2365⟩⟩,⟨⟨Z387,Z3540,Z387,Z387⟩,⟨Z1166,Z4520,Z1166,Z1166⟩,⟨(R u117 Z1900 117),(R (R Z5447 u91 91) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2683,Z7278,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z590 68),Z3729,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1330,(R (R Z4772 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2026,Z6253,Z2026,Z2026⟩,⟨(R u117 Z2845 117),Z7451,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3077 u64 64),Z7706,(R u65 Z34 65)⟩,⟨Z901,(R (R Z3995 u14 14) u78 78),Z901,Z901⟩,⟨(R u32 Z1554 32),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2223,Z6913,Z2223,Z2223⟩⟩,⟨⟨Z228,Z3382,Z228,Z228⟩,⟨Z1088,(R Z4228 u112 112),Z1088,Z1088⟩,⟨Z1749,(R Z5208 u91 91),Z1749,Z1749⟩,⟨(R u111 Z2447 111),Z7118,(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨Z440,Z3586,Z440,Z440⟩,⟨(R u32 Z1187 32),(R Z4595 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1942,(R Z5535 u112 112),Z1942,Z1942⟩,⟨(R u53 Z2726 53),Z7343,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z708,Z3795,Z708,Z708⟩,⟨Z1366,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1366,Z1366⟩,⟨Z2066,Z6517,Z2066,Z2066⟩,⟨Z2900,Z7475,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3204,Z7739,(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,(R (R Z4029 u14 14) u78 78),Z966,Z966⟩,⟨Z1570,(R Z4949 u124 124),Z1570,Z1570⟩,⟨Z2249,(R Z6945 u64 64),Z2249,Z2249⟩⟩,⟨⟨Z303,Z3428,Z303,Z303⟩,⟨Z1117,(R Z4303 u124 124),Z1117,Z1117⟩,⟨Z1808,Z5281,Z1808,Z1808⟩,⟨(R u114 Z2600 114),Z7183,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z505,Z3633,Z505,Z505⟩,⟨(R Z1232 u96 96),(R (R Z4733 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1967,(R Z5665 u112 112),Z1967,Z1967⟩,⟨(R u53 Z2756 53),Z7399,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z737,Z3833,Z737,Z737⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4812 u14 14) u78 78) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6671 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2920 57),Z7533,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u111 Z3247 111),(R Z7786 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),Z4060,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u32 Z1609 32),Z5011,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2292 u124 124),(R Z6991 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3491,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1137,(R Z4362 u91 91),Z1137,Z1137⟩,⟨(R u4 Z1838 4),(R Z5370 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z7233,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z554 4),Z3684,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1296,(R (R Z4752 u14 14) u78 78),Z1296,Z1296⟩,⟨(R Z2002 u47 47),(R Z5758 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2807 53),Z7429,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,⟨Z1479,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1479,Z1479⟩,⟨Z2160,Z6788,Z2160,Z2160⟩,⟨(R u57 Z2949 57),Z7637,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3014 57),(R Z7681 u64 64),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z3980 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1515 32),(R (R Z4872 u14 14) u78 78),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2189,Z6884,Z2189,Z2189⟩⟩,⟨⟨(R u1 Z181 1),Z3351,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1059 117),(R Z4162 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1700 65),(R Z5081 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u109 Z2382 109),(R Z7052 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩⟩,⟨⟨(R u1 Z398 1),Z3550,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1174,(R Z4544 u124 124),Z1174,Z1174⟩,⟨(R u117 Z1909 117),(R (R Z5470 u91 91) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2692 u50 50),(R Z7286 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z3756,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1337,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1337,Z1337⟩,⟨Z2035,Z6377,Z2035,Z2035⟩,⟨Z2859,Z7455,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z3123 53) 57),Z7718,(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R (R Z4005 u14 14) u78 78),Z911,Z911⟩,⟨(R u32 Z1558 32),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2228 111),Z6921,(R u111 Z2228 111),(R u111 Z2228 111)⟩⟩,⟨⟨Z251,Z3388,Z251,Z251⟩,⟨Z1098,(R Z4254 u91 91),Z1098,Z1098⟩,⟨Z1765,(R Z5220 u91 91),Z1765,Z1765⟩,⟨Z2469,Z7128,Z2469,Z2469⟩⟩,⟨⟨(R Z462 u14 14),Z3594,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1196 32),(R Z4611 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1951,(R Z5544 u112 112),Z1951,Z1951⟩,⟨(R u53 Z2734 53),Z7357,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z716,Z3801,Z716,Z716⟩,⟨Z1396,(R (R Z4797 u14 14) u78 78),Z1396,Z1396⟩,⟨(R Z2078 u112 112),Z6537,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2904,(R Z7482 u64 64),Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3208 u125 125),(R Z7753 u64 64),(R u4 Z146 4)⟩,⟨Z970,(R (R (R Z4037 u14 14) u78 78) u124 124),Z970,Z970⟩,⟨Z1593,(R (R Z4959 u91 91) u112 112),Z1593,Z1593⟩,⟨Z2255,Z6965,Z2255,Z2255⟩⟩,⟨⟨Z327,Z3445,Z327,Z327⟩,⟨Z1122,(R Z4316 u91 91),Z1122,Z1122⟩,⟨Z1816,Z5308,Z1816,Z1816⟩,⟨(R u114 Z2606 114),Z7191,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z517,Z3641,Z517,Z517⟩,⟨(R u57 Z1239 57),(R (R Z4737 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1971,(R Z5691 u112 112),Z1971,Z1971⟩,⟨(R u53 Z2763 53),(R Z7410 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u111 Z741 111),Z3854,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4817 u14 14) u78 78),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6721,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2927 57),Z7576,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3292,(R Z7802 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),Z4068,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u32 Z1617 32),(R Z5018 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7004,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩⟩,⟨⟨(R u4 Z353 4),Z3498,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1153,Z4386,Z1153,Z1153⟩,⟨(R u68 Z1854 68),(R Z5387 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z7242,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z561 4),Z3692,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1310,(R (R Z4757 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u111 Z2008 111),(R Z5798 u112 112),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2817 53),Z7434,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z767,Z3879,Z767,Z767⟩,⟨Z1487,(R (R Z4850 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2166,(R Z6805 u64 64),Z2166,Z2166⟩,⟨(R u57 Z2956 57),(R Z7642 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41509 ok41509)
