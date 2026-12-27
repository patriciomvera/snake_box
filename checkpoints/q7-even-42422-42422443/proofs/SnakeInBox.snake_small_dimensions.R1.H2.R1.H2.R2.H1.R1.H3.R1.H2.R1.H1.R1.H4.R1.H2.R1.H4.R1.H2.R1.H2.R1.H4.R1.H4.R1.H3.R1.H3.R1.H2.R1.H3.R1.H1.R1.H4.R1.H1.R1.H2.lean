import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s13586 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 10066821142) (lf 155659) (lf 155659)) (lf 15638143177) (lf 16712130775) (lf 138546787516460)) (node (lf 1812111379) (lf 12691900403601495359512) (lf 3277079) (lf 9298140900131284402234)) (node (lf 14899429526) (lf 1876069) (lf 3375473) (lf 1026940569324912730)) (node (lf 34638307581975) (lf 8389501029) (lf 15301910628) (lf 1022438072832983078))) (node (node (node (lf 106501) (lf 14764703776) (lf 106501) (lf 106501)) (lf 8707800064226900869260) (lf 1040507) (lf 136351522422836)) (node (lf 810731505810817156) (lf 9224371956933029675210) (lf 3309863) (lf 14362001486)) (node (lf 1026919682161262724) (lf 9076870068535266394310) (lf 3187075) (lf 124803965485068)) (node (lf 137451504287914) (lf 2089199) (lf 1117012563415990362) (lf 127558583386174))) (node (node (node (lf 1630343) (lf 15570108476) (lf 1630343) (lf 1630343)) (lf 1728595) (lf 139105000063196) (lf 112162400469046)) (node (lf 1253525) (lf 6376087631) (lf 3195205) (lf 125358687682646)) (node (lf 1400971) (lf 1117020816129425608) (lf 9060335660) (lf 15234924564)) (node (lf 11953832472922519257092) (lf 2023635) (lf 1135007169977434156) (lf 15235514460))) (node (node (lf 10403029131) (lf 122610110881943) (lf 3383707) (lf 102262098214970)) (node (lf 14698111123) (lf 6376103969) (lf 3473755) (lf 15435956326)) (node (lf 12148170899) (lf 2056429) (lf 102263507779642) (lf 124809334456352)) (node (lf 8486466154191170060422) (lf 16980549861) (lf 14362001452) (lf 91268994875406)))) (node (node (node (node (lf 1138821) (lf 10335027226) (lf 1138821) (lf 1138821)) (lf 14698520779) (lf 16577781975) (lf 100067638165556)) (node (lf 12013707411) (lf 119311374549144) (lf 3195163) (lf 9372080998813587701818)) (node (lf 158331889188880) (lf 128108474179749) (lf 3482023) (lf 9371981942711529554020)) (node (lf 12282290327) (lf 7315497005) (lf 15436144742) (lf 124807857881148))) (node (node (node (lf 1155205) (lf 11006361636) (lf 1155205) (lf 1155205)) (lf 100949364644900102929465414) (lf 2089211) (lf 9371909858729212428340)) (node (lf 14429642899) (lf 9224371956382669815962) (lf 3424565) (lf 16643981390)) (node (lf 10847144904496058220550) (lf 1908841) (lf 3416479) (lf 1022435872064864268)) (node (lf 1126002723126591642) (lf 974965) (lf 1135033558995271782) (lf 1022435876628267088))) (node (node (node (lf 598033) (lf 14764703806) (lf 598033) (lf 598033)) (lf 14698569923) (lf 14093884496544902529086) (lf 119858981978166)) (node (lf 50031738707979) (lf 8523604047) (lf 3342663) (lf 139652339056726)) (node (lf 11068532865973856059428) (lf 893027) (lf 837768495663366196) (lf 1022425977131155478)) (node (lf 125907840344261) (lf 1728691) (lf 1144016568389681196) (lf 78074720927756))) (node (node (lf 9887797121270329483268) (lf 122609976533143) (lf 3326217) (lf 119859250413626)) (node (lf 14832328853) (lf 6241853521) (lf 3473761) (lf 16643981424)) (node (lf 12550824099) (lf 1958091) (lf 1089614) (lf 1022408385884373028)) (node (lf 5973286983) (lf 8523817079) (lf 16643981356) (lf 114358739402766)))) (node (node (node (node (lf 1204359) (lf 936838887815544864) (lf 1204359) (lf 1204359)) (lf 44535388872717) (lf 13872496543863466164312) (lf 9371783757939645825076)) (node (lf 14161207443) (lf 1794139) (lf 3277089) (lf 119860458373196)) (node (lf 55528894308389) (lf 9003056068993060733092) (lf 3473779) (lf 9372063008604333998182)) (node (lf 2039989) (lf 7584211047) (lf 16644104312) (lf 124809468690492))) (node (node (node (lf 1105927) (lf 114360350015526) (lf 1105927) (lf 1105927)) (lf 7583965263) (lf 68726792364093) (lf 1026919678603984948)) (node (lf 2214797335) (lf 8389369933) (lf 3391803) (lf 1026938369496236110)) (node (lf 2751782949) (lf 66528037642341) (lf 3359103) (lf 1022431474152505358)) (node (lf 68723570810925) (lf 974931) (lf 918833285130780716) (lf 15235416144))) (node (node (node (lf 1253509) (lf 8191327260602071187536) (lf 1253509) (lf 1253509)) (lf 48934106488855) (lf 1148555360443678942) (lf 138550679928886)) (node (lf 1270064576834265098) (lf 69825364418639) (lf 3457359) (lf 136354072559706)) (node (lf 130853293572238) (lf 1007727) (lf 12214902838) (lf 1022408385213284378)) (node (lf 1026932878448541828) (lf 8121131109) (lf 1035940071326973996) (lf 9395732492))) (node (node (lf 9961593089371192508422) (lf 9076798002144061571222) (lf 3211535) (lf 136351925076026)) (node (lf 14765211796) (lf 1585318752055656528) (lf 3424613) (lf 139654620758136)) (node (lf 33538661720085) (lf 2056395) (lf 9060614222) (lf 1022438072698765348)) (node (lf 14027399367) (lf 8523800679) (lf 1135024762163740716) (lf 127552879132686)))) (node (node (node (node (lf 1335443) (lf 13153894432) (lf 1335443) (lf 1335443)) (lf 121510062301381) (lf 16712114393) (lf 1135006070466002996)) (node (lf 1243006692703223812) (lf 104576584825608357357961290) (lf 3260709) (lf 136353133035596)) (node (lf 88255274414891845003001860) (lf 108203214782563847118798886) (lf 3408249) (lf 1022399588180606988)) (node (lf 34638710399003) (lf 7449927759) (lf 17046741118) (lf 124807857881150))) (node (node (node (lf 581639) (lf 13959299132) (lf 581639) (lf 581639)) (lf 7583965201) (lf 114852565098911132447113276) (lf 7527109351664846848054)) (node (lf 5972959257) (lf 16980353229) (lf 3522875) (lf 1144034160575987790)) (node (lf 3959791659) (lf 136904835916005) (lf 3473791) (lf 1022408384810631188)) (node (lf 5570601027) (lf 2007267) (lf 1144013269854748716) (lf 14496325720))) (node (node (node (lf 1006739467) (lf 127557308317776) (lf 1006739467) (lf 1006739467)) (lf 122610110882003) (lf 1148555360443678942) (lf 8412697182392592056374)) (node (lf 1794203) (lf 17114587351) (lf 3211609) (lf 15301738596)) (node (lf 3959873587) (lf 614443) (lf 102263507501114) (lf 124807723647008)) (node (lf 98530627489893313900199942) (lf 7852564533) (lf 117653516173356) (lf 84671925010446))) (node (node (lf 2214731789) (lf 5973401673) (lf 3326229) (lf 963872582355566650)) (node (lf 14966546583) (lf 1876195) (lf 3309929) (lf 9371927891819419615318)) (node (lf 16443154597) (lf 7584194661) (lf 14362386518) (lf 124805710331942)) (node (lf 14564270277) (lf 7986798647) (lf 1135026961187029036) (lf 8191237155624174780436))))) (node (node (node (node (node (lf 286731) (lf 10066837526) (lf 286731) (lf 286731)) (lf 5302231115) (lf 17114783975) (lf 139646433361964)) (node (lf 1812127763) (lf 136903762043081) (lf 3293463) (lf 9371927876426256826426)) (node (lf 14899429518) (lf 57731139018789) (lf 3408241) (lf 9371972930014716657754)) (node (lf 11437512784544503578662) (lf 7315693613) (lf 15301640199) (lf 1022439172344627238))) (node (node (node (lf 172037) (lf 14898937888) (lf 172037) (lf 172037)) (lf 8707854107422429315212) (lf 1007707) (lf 138550545711156)) (node (lf 1237015) (lf 9224371956933029675162) (lf 3440941) (lf 14630469710)) (node (lf 125356406513796) (lf 9076870068535266394278) (lf 3219847) (lf 124803965501452)) (node (lf 137451504287898) (lf 13577312605488510992464) (lf 1035953267547095140) (lf 15235317828))) (node (node (node (lf 139271) (lf 13288128574) (lf 139271) (lf 139271)) (lf 6107619411) (lf 1139548161054703836) (lf 12214452278)) (node (lf 14563877013) (lf 8523604059) (lf 3260741) (lf 14362214486)) (node (lf 12550758563) (lf 136355080093896) (lf 1089580) (lf 1022401787874983958)) (node (lf 97926681079912863791333380) (lf 2023603) (lf 918836583665713196) (lf 15235530846))) (node (node (lf 10403045515) (lf 119311441649815) (lf 3211529) (lf 1135009369000886330)) (node (lf 14698111115) (lf 6376071249) (lf 3490139) (lf 136354877866086)) (node (lf 12550856883) (lf 1941707) (lf 102263641997370) (lf 124809468690464)) (node (lf 1646665) (lf 16980549813) (lf 14630469676) (lf 9529950222)))) (node (node (node (node (lf 1204357) (lf 10335256602) (lf 1204357) (lf 1204357)) (lf 14698504387) (lf 16577781943) (lf 9297978767246163886132)) (node (lf 14161191059) (lf 136354006220952) (lf 3244315) (lf 13690847308)) (node (lf 2617548835) (lf 9003074085041039229124) (lf 3359091) (lf 1144039658134306916)) (node (lf 1107986125593821334) (lf 16980484325) (lf 1089648) (lf 124808529051708))) (node (node (node (lf 1220741) (lf 122056797306916) (lf 1220741) (lf 1220741)) (lf 1712209) (lf 2056411) (lf 9298140896832749518900)) (node (lf 14429905047) (lf 1810525) (lf 3473717) (lf 16912449614)) (node (lf 15503515811) (lf 62129454243941) (lf 3441021) (lf 1022439170599796748)) (node (lf 33539064504365) (lf 958563) (lf 138547525812336) (lf 1022438075651555408))) (node (node (node (lf 79791760605869320014184452) (lf 15570108478) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 14698569875) (lf 14093884496544902398014) (lf 125356540198966)) (node (lf 1270046982567772170) (lf 52232909938767) (lf 3457357) (lf 125358956118106)) (node (lf 1400975) (lf 893003) (lf 98965106835508) (lf 1022431474689376278)) (node (lf 918844288368394372) (lf 9224480056518695862450) (lf 13690830892) (lf 8191020978444014092300))) (node (node (lf 13758472331) (lf 135804653068439) (lf 3195149) (lf 125356808634426)) (node (lf 14832328845) (lf 6241853473) (lf 3490145) (lf 16912449648)) (node (lf 12550824083) (lf 1958059) (lf 117656804573262) (lf 124805576097828)) (node (lf 7047028807) (lf 8121147495) (lf 16912449580) (lf 118756785979406)))) (node (node (node (node (lf 1335431) (lf 114354578489376) (lf 1335431) (lf 1335431)) (lf 51132458639373) (lf 1693419988264583272) (lf 918833285265195060)) (node (lf 12013756563) (lf 51133398278171) (lf 3178789) (lf 125358016593996)) (node (lf 55528894341157) (lf 9003074083391570215076) (lf 3506547) (lf 9372081023002843512934)) (node (lf 2039961) (lf 8523751535) (lf 16912449541) (lf 811068))) (node (node (node (lf 122887) (lf 507964) (lf 122887) (lf 122887)) (lf 5436465169) (lf 14020088513050675347548) (lf 9150611980239078457396)) (node (lf 5972893719) (lf 139103053766861) (lf 3440955) (lf 1135024762163740750)) (node (lf 7046766631) (lf 66527500738601) (lf 3383707) (lf 15234875406)) (node (lf 69823216705591) (lf 811091) (lf 98961281417260) (lf 1022438076188426328))) (node (node (node (lf 1646725) (lf 118761215164496) (lf 1646725) (lf 1646725)) (lf 52232641372183) (lf 140204511772910) (lf 139650191573046)) (node (lf 1269907) (lf 140202699612375) (lf 3424599) (lf 138553095848026)) (node (lf 1466419) (lf 909387) (lf 1035927978913873974) (lf 124805575901216)) (node (lf 1026932878649892996) (lf 8121131061) (lf 112157702848556) (lf 9395748876))) (node (node (lf 1171595) (lf 9076798002144061472918) (lf 3178773) (lf 138550948364346)) (node (lf 14765211788) (lf 1585318752055656480) (lf 3457381) (lf 139654889193596)) (node (lf 11363716799950764785700) (lf 1663147) (lf 136348502523982) (lf 1044959919126413348)) (node (lf 14564270279) (lf 8523800663) (lf 1144031961552699436) (lf 738671706776043540)))) (node (node (node (node (lf 1597587) (lf 13288128544) (lf 1597587) (lf 1597587)) (lf 114912724033677) (lf 16712016089) (lf 119858847760436)) (node (lf 10182836929063844724740) (lf 104576584825608357357961242) (lf 3162407) (lf 138552156323916)) (node (lf 125906229436579) (lf 108203214782563297027211302) (lf 3424633) (lf 1022401787203895308)) (node (lf 94905178124558541550665770) (lf 8523735119) (lf 1117010364392734806) (lf 124808529051710))) (node (node (node (lf 1171591) (lf 14496235580) (lf 1171591) (lf 1171591)) (lf 1712332) (lf 1139548161054703836) (lf 102266795671606)) (node (lf 10268893333) (lf 138553297944780) (lf 3309887) (lf 138546787516494)) (node (lf 3959775243) (lf 136904835899593) (lf 3506559) (lf 1022425976996937748)) (node (lf 13356277955) (lf 2007251) (lf 837769590141796396) (lf 15235481688))) (node (node (node (lf 1812045835) (lf 120960775323736) (lf 1812045835) (lf 1812045835)) (lf 119311441748167) (lf 3195139) (lf 112162668904506)) (node (lf 12550627475) (lf 139652943790294) (lf 3359067) (lf 136354743648356)) (node (lf 12282405043) (lf 109412288176133264657432618) (lf 102263641718842) (lf 124807857881120)) (node (lf 98531217821732469624815622) (lf 16980582645) (lf 119852807864364) (lf 936826793187606542))) (node (node (lf 5436088337) (lf 8120901719) (lf 3162391) (lf 9371909862027747311674)) (node (lf 14966546575) (lf 1892579) (lf 3359083) (lf 1144031961552912470)) (node (lf 16443154581) (lf 8389533805) (lf 14362001415) (lf 1022425978204897318)) (node (lf 15638012101) (lf 7986667575) (lf 1144034160575987756) (lf 8560289130689348747284))))) (node (node (node (node (node (lf 548875) (lf 108861718052886) (lf 548875) (lf 548875)) (lf 6107537483) (lf 17114783959) (lf 1144052852273938476)) (node (lf 10134659219) (lf 136903762043033) (lf 3326231) (lf 9298185936127558189114)) (node (lf 14899396750) (lf 107598678076773038304280644) (lf 3441009) (lf 1144034160576168026)) (node (lf 11437512784544503578646) (lf 8389501005) (lf 15301927012) (lf 1044959919260631078))) (node (node (node (lf 303109) (lf 999889283538452516) (lf 303109) (lf 303109)) (lf 44535523106831) (lf 1007675) (lf 139650057355316)) (node (lf 10256632912558071889926) (lf 9224371956933029609626) (lf 3457325) (lf 15301640270)) (node (lf 1368103) (lf 9076843046387410583718) (lf 3375485) (lf 1022425976460066828)) (node (lf 137451504222362) (lf 1657386792662171752) (lf 1035953267681312868) (lf 1044959921408114758))) (node (node (node (lf 204817) (lf 13959299134) (lf 204817) (lf 204817)) (lf 14698602707) (lf 2089087) (lf 1135007169977630774)) (node (lf 1777817) (lf 6376054863) (lf 3342661) (lf 136353804124246)) (node (lf 12550758539) (lf 136355080077512) (lf 1105964) (lf 1022407285433204758)) (node (lf 11953940559313576148996) (lf 1859795) (lf 12482723884) (lf 16846143582))) (node (node (lf 9887652990688889487364) (lf 135804250415255) (lf 3260681) (lf 1144016568389845050)) (node (lf 14698373275) (lf 6376071201) (lf 3318163) (lf 138553901154406)) (node (lf 12282388643) (lf 1941675) (lf 1116994971229945914) (lf 127558583386144)) (node (lf 4899528773) (lf 16443547829) (lf 15301640236) (lf 107761669537806)))) (node (node (node (node (lf 1597573) (lf 114359544709146) (lf 1597573) (lf 1597573)) (lf 14698504331) (lf 16577650871) (lf 102266661453876)) (node (lf 10403111059) (lf 1117012018962432152) (lf 3178785) (lf 1026932871938031692)) (node (lf 11208532131) (lf 9003074085041039229092) (lf 3391859) (lf 9372063007504822370404)) (node (lf 1499317) (lf 15906676941) (lf 16644087928) (lf 124809065988156))) (node (node (node (lf 1351813) (lf 11140562982) (lf 1351813) (lf 1351813)) (lf 5436465229) (lf 2056379) (lf 9371927873127721943092)) (node (lf 7896026202252887867526) (lf 6241869901) (lf 3424567) (lf 17046683726)) (node (lf 15503646887) (lf 66527500755045) (lf 3473789) (lf 1044959917515800588)) (node (lf 68723570860085) (lf 958547) (lf 1135043454599921784) (lf 1022439175163199568))) (node (node (node (lf 1253511) (lf 118760544075846) (lf 1253511) (lf 1253511)) (lf 1761367) (lf 14093884496544365527102) (lf 12214730806)) (node (lf 1270064574753816586) (lf 69825364451415) (lf 3408207) (lf 126458467762266)) (node (lf 1368207) (lf 892971) (lf 12080685108) (lf 1044959918186889238)) (node (lf 8412634141899923931268) (lf 2007157) (lf 981896874993221676) (lf 936825693675978764))) (node (node (lf 112159649513604) (lf 9076798002144061571270) (lf 3244301) (lf 126456320278586)) (node (lf 14832279693) (lf 6241787937) (lf 3514795) (lf 17046683760)) (node (lf 6863008549520194945170) (lf 1859787) (lf 126452897726542) (lf 124805576114212)) (node (lf 7047028805) (lf 8121147479) (lf 17046683692) (lf 120955809267726)))) (node (node (node (node (lf 1597575) (lf 491552) (lf 1597575) (lf 1597575)) (lf 100344827939109294114947140) (lf 1693419988264583256) (lf 112162266251316)) (node (lf 14161240211) (lf 52232909905947) (lf 3195173) (lf 126457528238156)) (node (lf 88253503491431971867082756) (lf 57731273252903) (lf 3252619) (lf 1022395190134030348)) (node (lf 136351657132184) (lf 7584211023) (lf 16912523388) (lf 1859644))) (node (node (node (lf 188423) (lf 13153894460) (lf 188423) (lf 188423)) (lf 7583965261) (lf 14020088513050675347516) (lf 1144013269855240244)) (node (lf 2214797333) (lf 14832853197) (lf 3473723) (lf 1144031961552699470)) (node (lf 7046766629) (lf 66528037642281) (lf 3408255) (lf 16845488142)) (node (lf 174826577150006) (lf 111830139851395718072385586) (lf 12080021548) (lf 1022439175700070488))) (node (node (node (lf 1646745) (lf 120960238452816) (lf 1646745) (lf 1646745)) (lf 103367511432038939215151174) (lf 140204511772894) (lf 8486466144289054965814)) (node (lf 1269899) (lf 14967070935) (lf 3473751) (lf 139652607492186)) (node (lf 3691421747) (lf 909355) (lf 100064618741814) (lf 124805710135328)) (node (lf 1630279) (lf 8389566565) (lf 1135019264605519916) (lf 81373390077966))) (node (node (lf 1140973581) (lf 9076798001593970114710) (lf 3195157) (lf 139650460008506)) (node (lf 14765162636) (lf 827491) (lf 3359079) (lf 981902374027870294)) (node (lf 12148170901) (lf 9224444023323630321834) (lf 138547525812302) (lf 15235055652)) (node (lf 15638012103) (lf 8523800631) (lf 1035947767908483116) (lf 9932603412)))) (node (node (node (node (lf 1597603) (lf 13959299104) (lf 1597603) (lf 1597603)) (lf 130306155323533) (lf 1121531563521933528) (lf 125356405981236)) (node (lf 10268876947) (lf 104576584825608357357895706) (lf 3211559) (lf 139651667968076)) (node (lf 98967120789636) (lf 128108608413863) (lf 3449251) (lf 1022407284762116108)) (node (lf 94905178115550791936065562) (lf 17114718439) (lf 1135024762902249558) (lf 124809065988158))) (node (node (node (lf 1237127) (lf 14764703804) (lf 1237127) (lf 1237127)) (lf 1712328) (lf 139105000128748) (lf 8043618185729653817398)) (node (lf 1253527) (lf 1826911) (lf 3350935) (lf 1144052852273938510)) (node (lf 1400995) (lf 136355080093924) (lf 3539327) (lf 1022431474555158548)) (node (lf 14161584323) (lf 2007219) (lf 918834384642424876) (lf 1022439175968505948))) (node (node (node (lf 1812062219) (lf 122060286967896) (lf 1812062219) (lf 1812062219)) (lf 122610110881991) (lf 3416479) (lf 12482887738)) (node (lf 12550627467) (lf 6376104025) (lf 3391835) (lf 138553766936676)) (node (lf 12550840499) (lf 1958125) (lf 12483338298) (lf 124808529051680)) (node (lf 127008023044291) (lf 16712114405) (lf 126450682937388) (lf 9529720846))) (node (node (lf 1204243) (lf 5973401625) (lf 3211543) (lf 8412697184591615311930)) (node (lf 14966513807) (lf 1859779) (lf 3457387) (lf 9372081014206750490710)) (node (lf 1098977826827436180) (lf 7584194637) (lf 14630821978) (lf 1022431475763118118)) (node (lf 14564335817) (lf 17114800375) (lf 1135032458745249836) (lf 10066591766))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 114359276273686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 6107553867) (lf 17114783927) (lf 6863008549512073887796)) (node (lf 10403094675) (lf 136354006221000) (lf 3162395) (lf 1144016568390123578)) (node (lf 122056126677134) (lf 107598678076773038304280612) (lf 3457393) (lf 9372081016405773746266)) (node (lf 11437512780695877238806) (lf 8389500973) (lf 15436128358) (lf 15235072038))) (node (node (node (lf 565253) (lf 11006345252) (lf 565253) (lf 565253)) (lf 52232238784527) (lf 2072827) (lf 8043744285419708792884)) (node (lf 10256777027746147745798) (lf 9224362949183415074970) (lf 3375413) (lf 917582)) (node (lf 10846928731713944436742) (lf 9076870067985174806694) (lf 3391869) (lf 1022431474018287628)) (node (lf 1126002723126591642) (lf 1657386792662171728) (lf 1117019160485757030) (lf 15235334214))) (node (node (node (lf 335889) (lf 14496235582) (lf 335889) (lf 335889)) (lf 14430134467) (lf 14093884496544902529118) (lf 117659958689846)) (node (lf 1269787) (lf 8523604055) (lf 3260743) (lf 138552827412566)) (node (lf 33538124849165) (lf 909421) (lf 9060614188) (lf 1022408384944848918)) (node (lf 125907840311491) (lf 1859763) (lf 981886979388424236) (lf 15571116136))) (node (node (lf 9887797105876965343236) (lf 122609976631447) (lf 3293449) (lf 117660227125306)) (node (lf 10403094669) (lf 6376005665) (lf 3375457) (lf 139653412798566)) (node (lf 12282388627) (lf 1958115) (lf 13691297868) (lf 1859616)) (node (lf 5436416071) (lf 2023543) (lf 917548) (lf 108861181181966)))) (node (node (node (node (lf 1138823) (lf 118757591285786) (lf 1138823) (lf 1138823)) (lf 1679437) (lf 2039929) (lf 8043618184630142189620)) (node (lf 12013723795) (lf 136354006106264) (lf 3211553) (lf 117661435084876)) (node (lf 12013854883) (lf 8707908163813707907236) (lf 3424627) (lf 9372081021903331885156)) (node (lf 2039991) (lf 16980484301) (lf 16643981319) (lf 124809334456380))) (node (node (node (lf 1613957) (lf 108862791794726) (lf 1613957) (lf 1613957)) (lf 62127843434573) (lf 2072701) (lf 8486529193584326639668)) (node (lf 1677910037) (lf 8389369947) (lf 3359035) (lf 981902372551442510)) (node (lf 1035927981061849222) (lf 66528037642343) (lf 3506557) (lf 15234859020)) (node (lf 68723570860077) (lf 958515) (lf 819754091852234796) (lf 1044959922079203408))) (node (node (node (lf 1646727) (lf 127556637229126) (lf 1646727) (lf 1646727)) (lf 52232775720983) (lf 115457101795695841518534718) (lf 136351656640566)) (node (lf 1270064576834265106) (lf 69825364451407) (lf 3440975) (lf 14630649946)) (node (lf 1958031) (lf 909411) (lf 100064618463286) (lf 1022407285701640218)) (node (lf 1026930679425286276) (lf 8389599349) (lf 1026932871938015276) (lf 9395503116))) (node (node (lf 1215980696489771014) (lf 8191327264458147414166) (lf 3162383) (lf 12483166266)) (node (lf 10335977612) (lf 5973352481) (lf 3391845) (lf 138555109113976)) (node (lf 1482805) (lf 1859755) (lf 8926396494) (lf 1022431475628900388)) (node (lf 13490512069) (lf 8121147447) (lf 981902372551442476) (lf 122055320911886)))) (node (node (node (node (lf 1204363) (lf 507936) (lf 1204363) (lf 1204363)) (lf 114912724082829) (lf 16712130777) (lf 12080234548)) (node (lf 7748434236364146507923) (lf 50033349713947) (lf 3227941) (lf 13691125836)) (node (lf 88255274378863047984037892) (lf 108203214782563847118798918) (lf 3375481) (lf 1022398488668962828)) (node (lf 1531963) (lf 8523735143) (lf 16912539772) (lf 2056252))) (node (node (node (lf 319495) (lf 13288128572) (lf 319495) (lf 319495)) (lf 7583965257) (lf 14020088513050138345532) (lf 9372080995515052818484)) (node (lf 5972893717) (lf 16980353243) (lf 3506491) (lf 1135026961187029070)) (node (lf 1400875) (lf 108807751488355205353373736) (lf 3441023) (lf 1022399588717477908)) (node (lf 4765294659) (lf 2023669) (lf 981883680853491756) (lf 1044959922616074328))) (node (node (node (lf 109961364422788) (lf 122059750096976) (lf 109961364422788) (lf 109961364422788)) (lf 103367511432038939215151126) (lf 140204511707358) (lf 9298122883533751631926)) (node (lf 1532059) (lf 17114587355) (lf 3490135) (lf 126459138850916)) (node (lf 3959857203) (lf 811083) (lf 918836587491065914) (lf 15234203680)) (node (lf 56630687948871) (lf 8389566517) (lf 639020) (lf 82472901722126))) (node (node (lf 2214731791) (lf 1777753) (lf 3277077) (lf 8043744288718243676218)) (node (lf 10403111055) (lf 843875) (lf 3457383) (lf 9298140915524447191126)) (node (lf 12148056213) (lf 1941613) (lf 139647037456462) (lf 124805710315558)) (node (lf 14027399365) (lf 7986798679) (lf 119854284357676) (lf 9932619796)))) (node (node (node (node (lf 7158066364012550996100) (lf 14496235552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8707854109071898132676) (lf 1024123) (lf 12080513076)) (node (lf 12147925139) (lf 122610379350171) (lf 3260711) (lf 1135019264605814860)) (node (lf 125355399856260) (lf 135805189808295) (lf 3473785) (lf 1022408384273760268)) (node (lf 94905178124557991190806554) (lf 1958119) (lf 119855828041818) (lf 124809334456382))) (node (node (node (lf 1368199) (lf 14898937916) (lf 1368199) (lf 1368199)) (lf 14027423944) (lf 139105000128732) (lf 9297996782744185028662)) (node (lf 14563877015) (lf 6376087639) (lf 3547567) (lf 119861129461846)) (node (lf 1532075) (lf 128108541542600) (lf 9060614149) (lf 1022439171136667668)) (node (lf 1613893) (lf 2023651) (lf 12214255660) (lf 1044959922884509788))) (node (node (node (lf 9597722763) (lf 122060555403356) (lf 9597722763) (lf 9597722763)) (lf 135804653084887) (lf 3514795) (lf 963872580610670650)) (node (lf 14698373275) (lf 6376104017) (lf 3440987) (lf 139653278580836)) (node (lf 12148170915) (lf 1941731) (lf 963872583899070522) (lf 124809065988128)) (node (lf 1035937878814244998) (lf 16712114357) (lf 138546787237932) (lf 90169483231246))) (node (node (lf 1543675923) (lf 8120901657) (lf 3227927) (lf 981886980865081402)) (node (lf 10335993998) (lf 1859747) (lf 3285391) (lf 8486529214475047567450)) (node (lf 1499191) (lf 7584194605) (lf 14630469639) (lf 1022435873809694758)) (node (lf 15638077641) (lf 16712130791) (lf 1135033558256893996) (lf 738672806287671318))))))
set_option maxRecDepth 524288 in
private def p13586 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1426215886289a70fdc43244298852134a216c1b310fd0c6617b8318835310b40d44507806a1ae227fc4210f0913d621188c289d71084275430585ea0c1208bc025022d04660128118822b009408a41c3804e070a0e0c0270381071601381c480cb008403240678042019a034c02100d1029e01a80a6814b00d4052409b8046026a037c03300dd01c60198070825300dc0944127806e049a04cc0230131076e01c81da83b300e40ec444b8842112a277c52909dd119e299846689db14cc27a44c389fe130a24fc4ff093d126627f8498898f13fc263447f8a2a11fa26bc4ed09ad13f628484fc89f3142428344c58a3a146a254c51d095112f625e84c4899312f426444e589ca13e225dc4e50975128627284a0800f148c00344c18a461302244c5230911126e290849a876b144c1da44698a220ed2233c50b0769012e234804a88c7119c025445b88c6012a003c45b000d14c62108530833710940cd419f884a067a0cec425033910ce20f84328873107c21c4437883e10da227c421089d0a76211829c8533108c14c429b88460a6a183c2f5060d11462148450911b00ac44648a587362292445c42b114d033e21580ce910710b444544598852220a097c03f025d078602081e083bf01040ef445588521152229c42908a5115e2148456888710a422c411f805a047a152c42b05490a8e21582a2855310ac15442a188560a82153c42b054d0ace1598442887f109c21f432785f60c9a056c03d015901b6014806c814300ac050430d85f20c32188c2f906210c9617d832486470bec191432185f60c8208ec02d0239048e0168122824300b409041cd805e07320e5c02f0395074601781d0839f00bc0e741d3805e074a0d0c42d0341068e21681a2834f10b40d34871883e21c2187c2f9061d0c4e17c83128883109c220443d884e10f221dc4270875219e215886690d700bc435484f83ae213a07ac81510720bbc41d406181ea03c4030806c86330e5c18c48c98706052608981488d670b2416386b28d6f0b2416186b6894f129c0b948c787aa0e0421ac41f086912ae25584a58a1212923c2c243059a0a6a268c50909a113c61668446894713c428e84a28df304c43c241a9829606a2273c04b0df201a226dc4db0a66139c17844f38a1213ca24ac04b092a0452458c0bd00ad11ee290847a913313dc270450d8a5214341da45c9855e21d2232c465009511d629184748b7316e40d685c88df311ac23146b980fe029a35ac2bf05820b0c35a46af8d5e1be416286b88d5f0b1c16486ae8e0f1b4c156869a895b147425646f787b2143e28e850f076911be290846e8d7b1bdc38386bd05961bf218bc3f704aa226418b446b8a4611aa37bc6f7059a22c237bc6f705a21ada358c2cd059e1ac224ac49508c51196232809909fe11da24bc515092d2316062805691630b3c359489d8852100c1ce845289f710940d984ea89a722c422944bf8a3a134a1adc35b0746227427d44b9897e12e227bc50909ed225621281b31129230e12182bf0531137606f84dc86370bdc18d48b387e20e5c223486786da0f14153486583ae0c5a0d2c42d034905ae2168865034e219c0b4816b116521ee216843f08820ef443d44878a42121a248c49101a303440254865885a0dcc0a1814510c9230606b84dc84af090c12b48b187860682455c393088d13f627e835a88a310142284527885a0f240b4816b11620aa222ec45d0a4d1376216813f0349118621184dd08c222aa45fc0d70515118626d844708c20ea42928432917b14cc26d48ab88460a7414d835311551136210844c8a630e6c22644eb87ea112a26ec41f0a6214d4230845d0a4a137445e445f88be13aa45ec29d05360d2c1d6843291770e4c1fa8446851710b40b181a2850f0a1c02a828a917310b407288a684e71034055818a84df09cc1e0826e88931084219888f08420fc41cb8448916f118427d835a89c7117c2714875859e108445b84330a4a118426d853110e922de1678207073610841d483ad088e21f414c48b58a521372459c20d1163082c00f487d90fa1372457c231074d22b611883a291570ec422348a985fa0bfc00f48a7848a0b5415448a587e60b4422344cb8a12132a451c539088d228629385290a05227e4348500913b14cc280489b88421122447c88f0a610c6e0eb831a913313dc28484d4845708ac1d3489786b6138428484fc912b05640cd4893848a103416a80ab04e9111e21084469123136c447c5330a49223604280a081a313fc23240cf848a0a8a045c0d10002033a044c08b01120f2a445c15d03412186205886084bf096412f83ca863b00ac0608056803b0c740fa803f0039222601f8056803b04bc00e81e0910f07c411e44958a461252086c03f021a04ba442c42907fa220e1d084529103109c1c583e10879038e0ff805681c30384071801e895f14cc257487f884205641fa819f10de1122439c87305e121f622e853490c7218c154487b86ca0682185c2f9061521e62158209054d21de055810090eb10841cd8207088e0ec414c4443884e0e3c104844307760a9a439c86909cd21c61eb8387036210d2437c535096314a4258486d8842136c26e846108ba149429a8433068e111a435c1bb03de0f740e748698a6614c2433c2a70792069a432c2a710c70924125801e90c30bec1cf812d064d) (ReplayFast.packedGroup 6 0x18ca48bc3ef082505861bd816085030dec48b40b7816e0a020bac0c102e9243e160892c90cb0fdc43248d987ea236200dc2c3003523ce1cd892e833705640cd40b383ee23ca053c0b3014d1ea609887a8921304cc487478587d61e123f7c4030fdd099605f8264822b04c408a430586f20c12283c0c11211134e1cc84d286330fc418c4033815e141a00cc033003124c60fc821891b306cc4988894833704e40d9819a82c3236449c415f82c2057a48bc8cd1271243615b887e920b082415a82a491eb0a7443e844e91e30d1c1a688f08fdf0b64482426584ca02b20e7c1cb0fde073a479c02f0436015c00a81cc84eb100413a415f82be007a06ec2b911f1036e06e80db115122360f881de800300040524887848a0b4c150486b86f6246a203c07f080d025610d806c8127025404947ef871a0c323f5c10b024d002e008800b01861ece0fe80568f6307cc02b47ad873e0dd201ac0b100691eae20b8419011118c610781ca89b312140ed4281850223cc26c4583818a106c100828c891f160c084448b83f20a22033c05b00cd11d60f381d8880f02bc47a8630844f01d4108822709150c2604c8475091e04220bdc40708a90026004800f00ad00d601a849082eb02840ba817b079507ee0fd830888cb008c232423f83fa08fa0e8c1bd03a11c1e3d5870705621a423d5c2af0e0d052e0a5814f06e906d60cc81b4814f094405347738262042c08c475f80c622a2398c0d511511b5e03b87308c670cbc36b463180fe0292317c62f0c660cbc31846f98ebe1be43b947a982e204523b4c07900b601923b0c0c3051d1d7e09a81330ed1125608584948e4f01e403d87268ebb05dc2bd47598eb21ea417287ac8eb30bbc17387b48e6b03140f9828e896b13f425a819c8cef0de448b458f8db60cac3714583921612322bdc2f905fe0482293c3030eb1142605880a6863f00e401a874880ab0a6c3b080550ebd0a6e14d82ef05da1eca14dc7ab05d61ea2131c2bf04860a6a10cc2f905fa073a0bcc7bb0f620bbc3b3408f843207dc0e6405585d21d7200ec39307d2226a00dc2c70ced006601a87d7006e1f840c480390fce006413187eb04d21fbc17287dc8033023c01b87e100721f9c00e87f1063e1fac00d8055015a0064284858f04f615ea00dc0390fce00dc3f0801d0fe2006c05e80ac8037023c00d80190a12149c1f281cf0fca160c18181790fbd149e01b890d0fc1142601c87e707be21ac1ee81210fca1f7c1818582863f00e43f3808f017e07cc20c828c811f00dc3f080390fce1cd43998509017e098c0f98189015a006c047831f03c114263ee87eb00721f9c17788870fd105a605d888c828705a40a181a0860b0f44182416b81be0ad40b54107807a00ec083414581ca0dcc0728145034d0dce1e48526828b0dcc0a181450a1124e61fa889a923b247428b4937919a111a269c2f709a52246157886388662244285441187da0abc13d843310c61042432c39505ee0cbc43245278552083429344f187e613c245cc8b901ca0dcc0d3493586621042499c0e5034524c625c853d11351416262850488d313f4234492f83ae2294168853909a208a2496c2af0a16138c297843692570e4c1be8235074524a609c819a922f0e4c1f48331122e226a493c91f0a7118863108536924b0cc418384ef08250c16198830489df13bc28c492387460ba4208492190d2226a48fc4f907492476434844692370f5c0d684349233227c2234917913e0e8a48ac5e3055e17aa048c0ad011f024404783ca922701fc04d491183ca06dc04c84790381243e18a8128921b02f40c48194921711ec052490982ee028247ec20111f9241e1f28312890b13242424905873a110a481c2ef10b9240606c82a291ff17a413d85e088f312f423c48fd88360d0a47dc40b073e04b419148f987c610ea47bc20108360d122bec569059e15f2184c309039d024e04983ca91eb11f4479c4750131126e24d849289170164245447188d611c2245c07111e611c223fc083019a029c23f848a91e711ac03348f1913621bc0cd48ef80be01b2310c4c5082513961ec83d10c41118e1a3889a866f118c272833691db131429b4115821604521b5c1a3034a0f0c1b5845291d70fa422548e98d8609ec374418b825a062a0b1c1630341237608983d9060d10a646e84290879239e203845891cb0f8c21e48e390fa0a72441c433111e112a204c40907950d5e1ab829882bb05740d1413f827e220a470c4670a491246248810891bf090c361442986ba0d9421448dd876e0ef4229836b0341236e10482b5054d236629a845d0865235e1c083d50865233e1ff88ce90db21b414c834b06a610cc447844691ab21a414c8353088d234e194841c91a30ca40ea8320919f0ce41cf8320919b223c21a48cb81be05aa40dc81d103608943ee48c3916a0a62453c1c1097a012a43fc38b07c210ea432c4d3082213b627685168ffb207c40d82510ff907261c681c906150ed627183b48a530e2c294486388ba14623c2c3d1065a104a25fc255097e137a35cc13f034114ce08984a68a530f84185452387fa110a290c2ad040a13d2288c2ad0a2114761d084568a37101422c451585720e3c2204513871e0ae421d4511840a0a62285c2070531139e13d8410899f133c25f8254894f0f6425340218042139a18bc2f7062d)) (q (ReplayFast.packedGroup 6 0xd261c188dc866b115422b83b706ba10f2186c40312b10a961a4891a854706ac30241cd81b2236a0e3c38b12a906ee1bc83310cee14140cfc395115906160df83290a51057e1ca8231129104f613d86be826f06ec0e6411b84f61b1a00ec2a3003a04dc08d81590366057c29b84ad0a7213e400e82a307de164c375881707260dfc1d383a5030a08e411b8335006904de00e82a303660fbc478842502b214dc09b82f507de0f44287813d0a71057e00e82a30bd504f6120801d05460fbc09e82b50412112c09c82a50c0104f600e82a3084a0a943008139038d04de00e82a307de04dc186815f04120ad429a84b10a7213dc0d98159033e112c0638245027a1b1c26986aa861b04dc29c84f9003a0a8c34d892b0dd50a861c983a2826f0c34104842b003a0a8c1508137027218042fe832f05f20e343d685fe85430a8c00e830d056a14d425881b302b2067c06382a1065e04f6104842b0dba16542cb86e5071a0e7c09e431986fa1752186c2a3003a0a8449a869a85430a8c00e86ea838f0ecc300869f0d760e6c43e415f827217aa08dc6b709f5007618c801d079e0aac0d9834c803b257c0d68319079e06cc1f7801d02360c340e383e5070a0a841b1820d041625541aa842b1106112416482c70a8217740af84090bb1071e00e8319038e046c1e781b307de05641c284511106090415e8900870b0c6400e82b10b950c362d883850562220c16485b28237007418c83cf03660fbc08d830d06ab0e142e5430d86aa220c185c2c90bb5071e1c283810b9d046e15782b10b9900764af81ad06320f3c0d983ef02b210942598209054210c428685b50a8a0e341f2895505f210ac20785e70726007429c853709f213144918329061a0c2c08d81c71276038443c824107920914287895711fe1ee2150c1b302b20a82286c3190bca0a942f344b3879e0c640d982a3122a0d360b085e685431144120844b05420d34482435985921a2a1aac2c3055e220a18cc1af12bd0a8e1ac82a3058612cc1f0887f12ce144c15585cb02b20fbc0d9801d0a6a12c41aa853907260a5c18c868a896706cc1ac893909660a942f244b383661434259861d01ba1a4a259c1b3003a14e41c9837f12c90d6615181b307de12cc1f0887f0a260aac34b83590bcd12ce0d9891712d21a5c06e861f0966179a4b4c5150d25245e2f382a3055a06cc1f7835986b21a9a47ac3e3087d12ce1e88159022624a40d5896309650a8e15188f5122e0f84289869112cf06cc49cc01d126b14e427c8393124f0df411a83a6922f0a9436548f987361a8a47ac2a30d9d0ace1e98916852f0ecc14b842502720dfc27e42a58366249a151c2b3121a0adc0d980d9019e0a8c152844f86c60a9c1dd843e854b007429b84c507de23e421d844f079a24e420a827b0d810a8e15b83ef054a10ec1dd83cd05460af427d8537098a1b0c13d8414854b0d8c15282bd09f614e434b86d90d4e0bd41cd88b90bcd19de1e88934889f185433b861c86b30e6c227831912ce14e218cc44f059e0c621aac19f06aa0d6447a4967876622e24afc3ef079e225233bc2350ced23c600e889b07361aea466c13912bd113e1cd82cf089d22560ac81b311e210d444a88cc92bf0e4c46c40d581aa01cc08140bb817602b2466c8f1119922562928355095e2252204c2fb0811118e008895e88a3118c1a4834f08a210ca140c39305012596198891e92c712a40b9496186f610ca4afc04d01410dae06b836a91c30bd447088d6924300f401d80fe8a1b248400e4409848a1022225c1b302b20a8415382bd018e14342254947827206ac46c48d18746234411443578a56149428788bd06ad05861c98160925f0ad4067436986d224ba45cc425027221f610189468a1b21bc0cf437381ca0b541b988b888c7107c286850f0a6a14ac23144ff87d222aa278c4ff10fa13c24aec39309e113b621184470a6e13b429a44a389462322159c0d90565256e28784df053105060a08150924314d4258892888c7118c219488785aa036443b438f85ee0e3a145c45d1235037e06f828a82cf0de427e416582ca059a067c0d9019d0b4e443836905a5033e16a80ce920b0af44414785805a00ac0be44ed8a1e22d41ab413d90ce04f415344519242149218cc87d0a1509be196878509da0c620fac1f504dd091e138826f048e077a169c2d308a10dd616b80d91209092610482b511b6219c09ec249049604f41ba4959873a0c820e9c1f903a5255e12f828692ab00bc016831292a70304050495181be05724a7c2f70732081c27e494d820605a447780ee92970db41e5449f82be0f2a0e1c3030385102e1ff8320864f00fc0208326824f049c24f8480827b050409e801e871f0e6445b416782ce007a192c40b064903761c780dc92930de419883a2928f0e2427e494589f20e9a492c3791249250e1ae8369043d233e1ee8339119e0c3418881ef03760e340e5471386561c4a0c5c40b03151c261978708928300f401d8104927f035c0d248c389e2090c16688c30a691f4e41481470fa524f61f483f50c9d24ee49d80e105460a94125820d003d24ee124820b0541162617d8589115112d621284b4924f0e4c1bc801d0662249a49cc3d90662245a497c0d9055113be1c183d90662245c27788dc925b186c1028614919b233444d492982ae06ac49446338662) (q (ReplayFast.packedGroup 6 0x173c076810b036e242433682a7000e127204dc2fb05fa2232001c05501160c0c02f803b005222a40a683bf078a0f1c17c82fb0772086407e80a9055211541ef834100061cfc39c809b0e75000e02f83bf08aa0d041e383b9078a0aa402a8303007600a4454807d029a0be417d800302e21e443bb878901371ac418a86fe8007011402382f9013611cc23b848709321dcc08c87510f06000c35880cc81170cfc3e3400780aa009c17c82fb02160c0c00380c90dfd002e0db81d8800b0bfc17c811f00be00ec01488a900fa0f141e380a3012e03b4093814d008e002c241800509421d443a781290fd5002e03e814d0076011428480a5049a0f7c00581810f32029c06087b30f39002e03e877b014e002c3bf400580be00ec01488a900fa053417f82f9023e01240238055090611f42508489098206d409487790eee066404580cb055a00140e0412985fe0be408f8029008e06043b6810b067e030409480570f4207c418a8798836b12ec25081eb036a1db43f5877883d71ddc3f5876a824f053402280470ee21e04085879f0302049c05241e783ce0342047c1eb01a101563d189310f4601540478178806f00dc238831e88cb02042324219807a18d202ac7a30432015201bc039006e1dea327c07b0dad18460698730843307dc10c44718312184221cc1af0871019623880648c6f0d7c1dc843a891f02c4041848e8b7311ec2dc4635810a22a200fc03b003d0f7e17d82fd07bd180e0b8809a822b051c08a45dd831e18421c0c36706de021e01d803f02a1018e1d288a10701007e01582ff05fa018c043801e8bb701dc03785d988de16e62468108854716e434482a30c6d173e3a3874d062a1d221a0c3410f8e173c2ec81910bb917661e3836f03420ee41af843d05f215ec2ec870b0d0e18d40d684ab0c05173e2e781910c9e0ee41af843d0bb616e43ca464f878e1ae2310c6210eb5023e17c82fd011d18863aa83150ec9181630287c68c230bec17f812e8c0b1e1c18a87a68bb70be417d85da8c031f1c3d183030ee9036e1b783c701b5176617c86370bb21a2219fc2f905f60cfa1a0c2fb05f20cfc0ffc1ff083605e20ffc2fb05f207fc1a0820102f116e62dc81b1035e18422fec2b10d39177617c86df05f61b9c19686f081b7036c0d345278a4e1d4a2edc7130e1d17662ec860503561daa2ecc70f02261812035c36d06be01aa2eac2ff05fa17520b9c157035a05ca2e7c2fb0b9d175607088668b9f173c198832b0e21173e17c82fb0e121c32255c15707b204e408988c9095605ca046c08d0ebd164e0fe823c83ff07fc1e645058dda1bc419886de89eb208442a82e710bd12ce410885b05de2152252c2ed05d6214a24fc401051d1146026804f051110ce1cd8432864f0e742018326889f0b1c16186f4888315c42b7801e88230364445440980821ec21f2c2c5045a08ec428431b840e13d444c831a829314e42528383027206ac0a443df83e2078218dc3f7063508360dd842b06da083424f42a98856252c154422381b20adc227844082cf0bd40b3406b80d6088a1e6c2fb05f20d021d0c1af03350e061bd843486370e6418d42cd84860b341f9886c86d30b5443b430d87da1052140c037081106ee0dd83cd07420a0418683df06d204fc337838107c706343264381855e107c1f7815911c2146c46f436983760c341dd83b706d21b3a0ddc3df05020e84198838103760abc46b852d09f2067c1e68411061a146c35041bb861a0a041d083b70966115416c86a3027a1afc1f681ba87bf0f7c18683b708a90f7e186828107420f941ef83e3079a0b6437584510d561b1c1bc819f0a0a139a186c5930bda164c37683e30742164c18686f30b9e06bc09f86748b9f0e04463852d09f20e941ca86ac8b9b19d40d785ec89cf0fb4273430d85020e8419885930dd9075619481d5061916c616482c70cbd164e2c98281077a0b0c2d8818d0c92007435c86688b63164c16483bd0b9a164c16485b105011736499865c8b6722f446a45b1803a063432145938b260a0409f818d0b2f19bc00e864c8b270a041d083cd0b1f0cc424a450d87d213fc476867688af03ac10f444381f203ba140c50d08860f7c37486d10726115c14086710b1e037c49e458f87be19c41d083e30dde16342c8889b0a6a117446b82ab11950a0622b844307be1ba41f186ef079a063432782810a5306bc2f4445788860f7c22b818d0c9d115e0d984568a1b110c1ef850d07420e04290c2af10ea1aa2286c3df07c61bba226c3930899115e09f867088870f7c1f186ef07420f941ef83cd0702110c28686d10dd21aa415782c111ae218c296824309f21b140cf87ef08ad14361ef86f088870f7c37883bb076e0da616b836908850e861ef83e507421b6a27dc3f5112913a612182cb11210e860c683e50c960e8436584e90dbe00744a8866a89d30f9432583b707421b2c259c2d708a90e861f784b307ca0f341db84e90dbe0e8428d84430d820af412186a5055e09ec28584df098a1052274c01d027e19aa259c3e507c61b7224ac3e90c4213fa22bc6330b1d114637586ef06621b72225c225100d110615b844088930b1c1f988aa88670fa4223433f83fe0cfa218c3ad086510260988494876b016403743b38846148412183b4870b258c295435584860b2c285434d89d20bc20e1c1ed0385) (ReplayFast.packedGroup 6 0x44e21486df02c6044c0ec84290de20fbc08b41d9885222fc3294163885217b208bc1170dd9037606e816283a3251429c41cf8b6e06bc307401f803e11220e5c4e50db5071e10d81ca838b0fa4161844682cb0d4c1a7895a8283030c245412d858614ec226812d118219ba096c12d058614ec22681410bce06ac0c8861e82830b0c29d844d025a12dc2f3818f03361932096c2c30a7623ac29886a8800b00140e881d304d901ce0558861025a0e7c0c581dd02ca01cc0a041c18f5205c424c8477026d06f61fb81d707320b2c1038243099e08a2003c007111106ee003861081b7001c06d41b5800e17520d4c0070419069e003840882d7001c0b54145800e05120b2c00702c9068e00383728343001c1244061800e01820c3c0070b1105f600388ca81c3001c070417b800e22a202bc00700ad05ce10783e4820b00e4082415b804a0a020a4c1ab0955050e1c38438826f02bc489400b83ca002a094c1310fd5049e0dd817c8243108c1ab411787a22492082c07b03cd038e1088066802f038c41988810a2a048c41487d300da005c306817112a61fda071c8331102050c43d81210fa603ac0d181a5077a03761b2843c81a701fc0578910819b010401e824504e9032600380e2814f06dc0f281c4814b030c05081bb0a0e07e41468583082e073c0de817481470f3c368406780f2019a021c6df0272010c05280a30dbd02962828427065206ac36f811307b6063c32980a5014e0ffc373832b0dd9029e0ab842507b20bd41a084a7083a0f2c120846707f20fec37386c9073e096c19040a5800e0ca436f83c3077a1bb4282832b0dce10741cf83230642064c0f9888881471bcc08983d910e214ac2548172813b0f6c194832b083a0ffc336409b800e2312046c007007a22c2045c3fd08a5014e4948113095e129a028c25d051100ce1fe83db087a0d74229402f856208d442a402d87d21052015c3f3058e24da014c8ab003f223c4b0400d87260e92003c00d031e001a006c01f000e0034016802f0b0200cc1ee85950b160c441bd83930652150c014854d10e2247c29640298322001a00fc00d0aa2007c2a88569005223042ae40298a8600341cd8535096214e417a8149074222e42a6859501ba159a00fc3f50052007c2234029859215a200fc39b0ad1001e00680290b1a0f3c2a1801f000e154400e855d027e153443881b1022605541c2401f8b020144015852510d214ac26284ad003e001c00680290b1a0f3c016802f00a60c4418783b707760d741f485510b0e15342c5832302aa13fc0928415057a061c13b80a3049e09c42bc405380a200ac29584c5000e1634194855105661532028c02b0a5a13e400380290a860e1c006858d005a00bc0dd813f0b02241c188838d065201442b0855707260e8c117855880a300742a8402b8052150c1c3858d079e00aa00fc0290a860e1c2c683cf003e00ae21a81af005604fc2ae402b805216341e78543070e2304045401f8b1a007c197858a803f14ac262800d005216341e783e90825001e00f852510d2001a00fc0290a860e1c2c683cf117e007c045400780a2014c003800d0b1a13fc219856e80531654014800d0b1a154400e855d027e153401985810a8613bc2c54029803e15342a188bf0aba06ac019858102260144029800702fe00ac014802d104a1fcc20384430ffd022e4388435035e152203ec3b1115501d616184fe80cb0b24219405f85ea1bda02cc27b06190126121890e801b00344428598808f0adc1ed843e801b1664028800d00a61634147851b0af2227413d858703c215a40eb884c808b016403a80650769001e003805700be15f415e800700ae003403e80ab008a00b4017889303be062c02383bd0092104203ec05f000e015c2b482d10af1017e0038057057a05ec2cc404991f60d8c1898344808f106c47d4045881a02ac13882470792062a021c3490356128a019c3e1038d007e0dd815b0f09001e01d803d057a0412002c1ef026d000e3b3804900aa01e403b80030e4e1c5419f814d0e5a1c7c04d8725036e0c540038719003e1c6c04180050066076c24285088067026c392824d04a21ca40fe80c3051100160018079000e1c64024872700ee1c540a6871f067e1cb404d8725062a001402a81b700761c5c01982510e5207f4462401f80aa026c39281b7003e03ec38b872b04a600ce26c8032800f01e40018727067e1cb403b8715029a1c7c04d8725062a001401d808d000d001602a82f905f600b400285a2800f000c03c80770e2a053438f8727067e1cb404d8725062a0dbc1e382fb0e361c840d3866d03321c8a002c3030e39000e03d805505f20bec17f811f0006193c3b7805f000a0c0c3d78043000e03f447e8758808701540df836d06be115c036400780f6000c02a82ff05f2047c3b7800506061ebc327803b0052017c45483c5078e025c04e80ed00ae080414d400580f60bfc17c811f00061dbc327814d0efa00ec014805f115201f43c5804506de0f1c3cd81a1000a124c24c8477000e1d2c10c86030e79001e022818112150016085804705f20ee43b98117036206ac03685130d09000e03b8733000600ec014805f01a622a2001c03b0052017c454814d067e0bfc17c811f00860f1c00281a90116026c00380030ee9001e03e805506da0f141e382fb0e86025c3a287470e92)))) (q (q (ReplayFast.packedGroup 6 0xe7c20541458da20074324411b879e19c2083c6ef003a1942081c01d0c8503de103889706a903ce198834881cb0394083814480c70cbc03140f182361bba06dc6a904f61a8204fc09f0d1d030606080da806700cc40440c181ee030206dc0f7103d030641182e31039027e13d8698802f030406d81b500aa06fc1dc835f0876096c0dd80f101e6040c035817b013e005c16d824a820723bc16d810284971ef43b182eb0f6906d60da80c084130f442c7414f80f6123a060c24701820b6a00bc6bd029e05340d68016829f006c35e81ad029903fe104823a8183030412440438086111a060c42b0476036443c80f101e60eec1e0824b043a0304050818d012203fc0a781a080e301dc038426d8bfa1bca12fc1af0362183212ec3e9123a104a12dc78d0f1e0bac3ab42538f821eec1758766849f0e4c2784249849212ca123c247049d078609a81e0849f208442d82e510bd0926252881f05d22072123c2470491054e03b81528493208c175885c848f0b74170881e845f007437642278da20ab434c41ed80aa07b40f287a484430f4c31140cd853e033210fc2b50369086e30285a4843313d410c881d05c2215a10cc2df05da208a10ac36106e208820edc1b703ca076a0a4c0b101060522108c0830a11083631b820b8f8206d438340a5926202920fac423129d067e1bd819e838f07dc0e3409b83fa026a0d0c42b034107be336832b0d09077e1c9804303a324641d341c586f20dfc2f241a580ee01e43e44195910a0a1a0c9c35f06da087a04bc3c7078a025a05dc085017506261f683ef07d619520c2c0c50329060e09c84b482db0dec1bf831882ab02d4232415380ba01c204bc09702f505262dc850881ef03dc0a4406d80f6054a004c00900d9054e03b87e8821b21241768844812b07dc04a406386f60f3c031408b8116043409340ad817a062405640718bb201c204ac0090129023e01c808e829b060c0aa412f804e229a096c1f30511048e23c80a6822f0b0c47181c4821f0b0413d84db06a9035612184bf06a902761be84f9099608540c283a2812704e40d788d88117043c097405380a60b0c16385ee80a717ec15f85f2808f13e4495404387ea0fc41f9865480670bbc40640178cf60afc3414005808e00cc4408005002e2214381401781aa22040198005022e063c0b64005802e00cc06a80050299005e02188810bca00cc2fb8017000a0f6c21e837706ba10fc155823500a6022c2fd4053889a048c29c827709f20a84194832b083a0ffc2fa404380660f6c21e835d057a148c18585fa8067024c1ed843d06ca06940218033002e035400283db087e0aac029812d013a19ba096c03300a62204335409d858608d42268123013a14e2029c00501aa220449484b90a7a055c161844d00a61b62019c18f000a005c01982c3040a0f6c21e8377087e0aac2df83f503a20a642f38193115608d42008539024613e413b88d3054100ce01985ec81ab03540c885b481ab064430d809307b610f41b281a50322187c0c8860d002e08142118191000a220409c804307260b0c30e844d02ce14e200bc3db0a26064400280170c29024e0a98093018e064400283db087e0aac2898043058604b427180d482a7024c0f5412390e61132049c1911102054c091809282a70f6c21e804305860014440819106ca24fc0c7815302da19a402985e282db179433e86590e0206ac466415382ae077a029c1ab00a5024e049883f07b610fc049815301d2220428981d301d620ac0b887cb0ff223dc02287fa8127045c0a9841707b6010c2228153087a0d7c213809302da097c16d416d87b6064421e818f01f605b408780dc82a70014440815303d6178c365814d829a045c33441eb8322186a0a9c3db087e144c0a982bd018e0644002804303d6081410380170c2507ae155829d03a3138c096404387b610f41ae808b0226064444080428327090c2f0418385860b1c31341558c5a0afc314415387b6144c11d81530292208a0a9c3db0a2608ec00280f7102d05360d581ea8293240c42b40dd86ca0d740a840d5925a0a7430d4045828e0c0c2f24005910200140c88122800b0f6c2898881087a0ddc1ae808b0322063c0028365127e011402181b301aa19ba021c6250bda010c33a40d5872606cc1fa865b115608d40e840458c76192c2df81490c1100161ed851304760f6c2898881087a0d741b28047010e037415e81930116035403681e700ae05342008005050603dc0a987db102620443e681470089054e40c87cf044e1f7207bc2e705ca214a06ec1930322022c0a888ef00ae03740b480f701dd037615e81e708020a0c0fa841c810f0d941ae8086802f07bc29a8017096224a42e54017802e054c0aa86b9031e18e200bc1ef002e170c06e83c30d71037608980dd0b7a0f6c21e837706ba22042e985e5072614dc256853909f2060c092820b06461744195884a8417174c19483a4802f05bc00b418387ea060a04ec27709e602741a440dd87b603720f7c5cb02de0f6c00b8157035624a425781ef0a66082c34641ef83de0b24226869684170e2c21e41ef910a1a720f5c15700a5079e35a86ae806b079401a41e1860607b419b41df8c1e055431e41dd87ae06b427d41d9875a0c5a0d4c20b0351044e09f8113085218920b1c3ef0829044e4408113022f0f6c21e8365127d) (q (ReplayFast.packedGroup 6 0x1b54037806d0da101be460866900a2221436a406d8a3604f4367851b0d7e147444e82bd0d9a1a8c197839903ae0764432406986520cbc47d86cc80a31b4c02881af0bc5014602886d300de01a403683f10d9901be36983870bc501b602886d300da063c051406d91f2013c49b406991f200040c686bf0c360f5c0154051832e1b4c32480cd03ba07aa027c2c90d4500060008072808300040b1403f80020a0201ec001034500ee000831c802f000400b401b800205aa00ac0010341004e000817c80230004064400f821a205a004c39303a10006000804f047900060048011001e004c00a80010881002600d80018132023c01d80090082206c03680b102121234237847b012a0604000806e8037006c4a082bd00760024020803f007a15dc1c980510ab6248406380690a9e06342a5818f0ae60f4c24a8329065e0c942b64069836610b44018817027602c4038401b80d2147400d82d9032a010401e856b04e21ff2034c01b008200ec04a80088037014400d40638462216200dc3270082013c0438459076e10141fe8343087a006c2d585a90aea167403185ac80370c9c027845907fa0d0c2028041014e006c2b1866d0aca157c031c32f109d006e28e82bd08b20ff420283e711ce0c9c03185a70b3601a400d85a080c702cc03e839900c502ce2a9808f03020262031c3cf00c615542a38159028601a42cf40a78ae215b42b9855b0a820e440d78062813300ec0048041007a112c4024095908a0894421408f80760024020803f105e089441840318ee6126c094401b83ae0fdc1cc820700620abc18d835500361384271827d04f2134427b852f0452134c46b8231046604cc29f833680fb06bc2a2406981b22482028c0d7124101361ca88ae80970b042854045855e048201ac5af035e182a012c2c309c214e403e8298804709c440b402183e60142004c7e300121f7200cc123013100260098023001204743ef4009804600f43eb80b100821f9c01f87e1009a009409880090fca006423187d5008a11dc04a81050fd1006601f87e1004600f43eb87c9028e07040534009807e1f840988025007a1f5c05880410fce00640f280090f9206940a3802108b60704109846b0faa1fb43b480e90fb1002600487d50046118a004c03d0fae01043f3804d009e002410780d2804701043f3803d0fae013402780350faa008c0d2806d012a002410780d30fc9008e0b7803d0fae00d43ea813708ee130c01180b100821f9c01f87e1002a023c3f880690fbe07ec3f2804b0026047a034c16f007a1f5c01a87d5026e11dc24c8023016201043f3803f0fc2013400c81310216045408c810501a21f2418087e903ca02cc3f2403582de00f43eb80b100821f9c01f87e1002a013c0bb87df01ce00d43e48147022a056c24b81e508da1f943188068806b039c01f87e102ee1f7c0988025007a1f5c02087e7002a03b43f682ed0fd2071c01a87e481cf06940738920814f118c3ea404b8602029a022c171026d009e0db8027007204d402584c9097a070c11a822d008a11d4207824d050d05d615d885482cb05940e781b1035a171a0b2c6810bf206ac315414387320bdc1038425070e04e40c1824b08d21494149814282c709140d4888a829f1a3c00281630d2e1a6413d82c702fe0fcc455850d0a761a4c486887f0d220aac0a74163800a1a3c32086990d2e09ec00e83f3058e22ac29b84c502c6196c09f861482bb0bd4198835a829f138c22f84d704c60bcc178814f04ad0546198892a829b0e5445b414b8cf219fc330866d03ae006a0a2c25f0b8a06b42da412781ae04040ae894c81c3190c06ac0930bad03360a286688123015c37440038006024204dc0030295025e00181748113000c3d5406b80060222030c3a912c1015e326822f0cdd01561e7822080a70ebc1864037806e13b2022c02503c100de1a8816480370b2c06a4003800601540df82f905f60bfc022803f008209d400d86210eca169408f85268037011401b8003008a09d4026804f00360a3c14140458036000c02a81bf00a601140c981fd0ec2006c0228055037e01ac029819303fa000c14780bf0376025a029c01b04a5011600d820c806f0044007800305f2061c2c8832d0b09006e01b833f003500de0ff801b806e0be417f811f0f8e000c02a81bf078e0be417d8601024e0a343174007829a014c0d5801a800705e4062841b00061d7402281fd000e026c0d38055037e0be417d8601043501160c883b906be10f4001804500aa06fc0c98463041501160018179083600de3ae80ed0089000e0c881790836031402a8027037e15ec02b80610326069c0fe8007006e07b404686f900061d9a030c06100af015c066400380060a14248405782f20efc22c8381043e015c0f382db0f85011602a82f90f2a1f1c39780450ee903361af83b902f210f42ee8151019a1144070415186ce0dbc4778150851b1e543a081710ee9033615d80e1019a03ba070c2ff05fa0aec07080ee850b02d4058873685071efc17587b682f30efc1dc841d067e05e2140c287002d09d602783cc84e321141778846820f041c33940338066203a047c133011d061639a88930309015e142828300ad096e0628288849704e4212838e821f08c408741d583aa139a090c243057e04820b1c3d302c507261ee833b039106d61e7896082f7) (ReplayFast.packedGroup 6 0x1bf200ec157083e14dc29a850f08ba0a92008c3ab04f60fb426a851f03aa0952001c0bf000500160d9819b10de13aa000c8c10062000430680010cde001428983e10002004402b82c300a10016000801300ae009433740018042004402b80310586007400280230f2600dc01380010066082430e403380ea14d425885370a720e4c1f4842102ae143c01985e5006a175a019c139052e0672000c0050062007402b80210022008c01b80270f26111430f85e70db20004009851305720ef401f8273009e049413786e080030fa41c18157040a0ecc01986c3072e000437040378022008416183e907c221fc28982ab0026017c30f85e707a6055c09c8389006e237c00086a700b61b82011c01105860084002802300ba017c1f0806880bb009c2c7805c80af088c0234051804200441f488ab0a7213cc335802101e61712018c18d003b088c023801100a2008403a8535116a14e41618393003a230400280130062081401282ad0a220a5c08b4051804200444608596803b23040108011088a144c1f0805700a2192c00e866a80a300d402840258022008410282ad00be009433584f902a10146081865c806704e40ab82f507a60fa4210818308d213f414a88a2802300443768881002201440898021046a19d42f686df084a04e4356837d040601aa008c033002223d202ec5e503561872019c0511102001410781130042146c44e823b050e0cf407a8063004719bc30f81ab0bcd0046028805d0522220400282ad041e044c010818d11ca146c44e823b050e06240088335004600cc031c2350c662162019c0f511d2052c0cc803301d203ec04580dc80bb01441078005008e0adc169823b050e092202dc1f50a7222ca010c0050dd2016c11185150041016e00288c10ce1008600286a9000a089c44081c5002617a4440813904060e5421280050db6011c17a816700420094362851b0de1014628a80128077041c379403987e6090c2d98525086e0d1c1a588c2806b019444f815e806301442e24011800a0042013c0630395001e22280068043108c07b4019804210bc00c81b1035a16ea010c5c10c7e06ac3054019806a181a008c8810679002e01880111002002c3fa807f015e0c2440a400b902a002c00c880b004220f4008880101da1f4403c8149001620ec07a80111002094441b81f100750086175883a8033002c41d881501d20bac41e400b8186017440a8797001620f4176883903fa0a24047828f04b2022404b400b902a0064061805d002220040588797004220dc005828902820a1c04381e3040220d441c8841004e00e4413400b902a004440080e91016020c02e80c3004220dc1558277057a02c4126821108fa1204076846b0912131c3e8805b00ce1da423f80cb041e0e241488139057622040e988350016076c07181f50699017640a8011100220fc17382e105ca20e441e883b03fa03a406182891016093410880ed08fa1f442358067041e08fa01cc0890a0d00c600c881480232054008883f00620b9441d4031902a004441f82e70b2620e200cc07900f61f42008c815002220ec07c880b01fa02e43f1805d0bb5004607e80f9101620543f18011106e00643fa80b50b2620e41128152802302fc008812c803300443cb8085017605fc0568169014a20b40b78177106a160c4138841060600c2008c0bd012a1fd4130883b04d220dc0f48039102a02e4126807701f2202c04080f5011a004441a88410032055419980b6812b09ac1338797010a025a03bc07701fa1f8a03dc0770fc623bc03b87e300f620e43cb8217043a026a047c49f051102360fb808c810f07f4144407d86fa01ce168807187e60022030c52d0a720184455406f86fa13e4026406d809a14042118207029901ae1ca815c80bf0e4c10282ad00be0092034c5130025018e1e983d10c3900f6200806c8057113c38282bf0df5007e03580a08027004c34e801f0a361a3a00fc0130d3a1a2c00f8697047608c4162885705ae1c1c0ba401f8d2e004c34e824d032a0014345823b0462027c4294013803e004c34c813f0cb600740c68640803f004c34c861507a61a5c1c9801f008e00ac0348695065e1a2c167825c80571a5c347814f12ba1a6c29a845d10d6018a00fc0130d321a5c26e80d90cb60074345864106d21a3c0a788a50d3614d41bd828a80271a5c1c980050d360dec00f82ab0e0e004c32d81910c2a0f5c0d6802b019e1a3a00fc0050d36007c34a83f1007a0f5c0c88614807b1a6c34b83590051007e002869b0d2e007c19483390d26235c29684f9033e1a2a00fc0050d361a5c47d864107ea01bc34983d502c2007c01481b30d1e0b0c32d803d008d01be1cf83ff064604ac47d8641000a1a6c34b8393119e04742e5813f0126196a009c2ab00261c1a036c0d9008101a60008641003a018e460865a80bf0ab41028235013901462df801d0bd1013e055818a808f011c03786d4808f011c46080510cd1011e03186d5008e1b3c00286d110fe1b2c198837907a2230433484250afe03341f4818d0c36055c02785390a6e13cc27c84c500be0c14183892b054219dc0dc8111047208dc13f812e809f013c27f4047918201b4002806f0daa033436886cf009e01a427f82b90a72011c348406f80da018e44080050da222743678515067a18cc351823b00c501b6460866900a2))) (q (ReplayFast.packedGroup 5 0x9c36282d504760304080802b015602a41328040804f007c00980370d51007e011892f056a007a011c04706f61482003c0070b99008600380208003001c000401f800e00fa00bc007002d006600380628023001c378400f800e1892006c675000f001400382d70a39001e1b58007004e22140084007910a00e2001c005050e2304001807b002603140d38087032a160c0bd8191031e002c00c8079046a21140ef81b30045000e12d81f9018a064420c8417001a021c1558195056a07240e28003042a007c07780c7001601e400380850726093c230803280070ad4075818f0832105c0ca82db03ce04043e28002801b06541438191118201140078393050e06440c7802f018a160c12d81a703f207f40e489430432102c15e81c50086002c29c84f9001a051403f400f850e06440c7819704b607f4007800b03660062026c02d11da13fa017c013032a08d4143823f031e00bc10c82bd10aa004c11a837d010200241fa804e809724bc02e404988220b5407f80c0804716c4011404580f2002a008c0470072146c0418011004a08c401981bd006900461ce84030072146c02380490066009412182bf040e043c03b837f027201b40088231072a134427c88d08073011c024851b0072036c15781b50a5613141e786a107da014c0224049808e146c024805106f61b1415f86a9040e0e540258231099a08a40eb86e28093011c3f786c500a20dec1b586a909d20124294811a80730dec02685030096011a00ec3d7003900de116807c8057061414340058056146c37685e7000a00dc1c385c90d4d00ae01588850dd200dc00282af00721b0c1aa86a6807300dc26f84c50d860f3c02c402b8dda001401b82af00560b34361402b800a0a440158037055e0f5c30f813f0d8619bc01c81af0bcd00164608005011623a414386c3008e02240bf809105ae1a9c0b983750d2d0016460808b0112023444286c30cde1bb416380050bcd023601b81910c3e06b4337408b808e022416a80e50a3605fc01b86ed0cde02440ee803d0c3d022602383e30c9a022406f866e811300dc30f81ad001501a61f9806880970abc45a845d0862012a01dc2c3055e00a2000c001007500660008018810b00040b24083800203c2040c00104d90156000805480ff00040f7407b800205b203cc001054501de000891480eb000435b406b80021aca034c0010cad019e000866280cb000430c406380021bca02fc0010c89017600085f080b700042ef4057800217fa028c0010ddd013e0008650806f0004375403580021b92019c0010d8d00c600085ea804f0004339402580021aaa011c665058a19ea010c0010d66) (q (ReplayFast.packedGroup 4 0x3c33385e10126063c323400f801a0734120801b00060dec1c983f30892003c1188072801f1974070801d031a185a006c01300060ac40048393124e140427c886900c2112416486a08013002c000892f01b200f416a894d0201000e005800f00220054004892f0042003400140098022005c01940038006002200bc013002e002c1c98001110e00f416a8127003e019c032894700bd007e164806f0a7222ec02740178022002c02e8887125e16fc009805b07ea0b24455806f0a7100561bf804b00f5004600580d9001e00441bb834b06fe01ec00a805b073e23cc02b4011801e0b1c038400b8016011a007c2310049002e006800b11820dec1c985c90c86035432e400d831e0002005c001031e00c4012829100ea013c1bf823107ea0022001c3f500d1000600688c10006002c000818d00aa003c02382c3092a0ca419788fb0069003e00688c10006002c000818d00aa03641b4800f01060132007c0d906d201aa006c00300a1002e00c80038016000c008800707d20e4c1e7837b002e0aac0da80290a5a0af427c822b0181002e00380110016146428b845d10d206d427f82ab057a08642c982468017001c00883cf005a09dc0088007079e0fa401d8049008d001e00580071182003c0d6800c800f002c09f80068023004400f802301b2) (ReplayFast.packedGroup 0 0x50006000400c4003800e0006005800d0036002400183930002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13586 : (runProg 6 (evenMask 217) (s13586,get4 s13586 0) p13586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h87 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u23 := (R u87 Z1129 87)
  have u95 := (R u96 (R u87 (R u79 Z1587 79) 87) 96)
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u84 := (R u92 (R u88 (R u68 Z1013 68) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u96 (R u88 (R u87 Z1210 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1216 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1217 87) 88) 96)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s13586 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u68 Z1864 68),(R u121 Z3028 121),(R (R Z5188 u86 86) u120 120)⟩,⟨(R u1 Z392 1),(R Z2266 u42 42),Z3427,Z5564⟩,⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z2560,Z3826,(R Z5824 u120 120)⟩,⟨Z1358,(R u53 Z2758 53),(R (R Z4566 u42 42) u106 106),Z6434⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1973,(R u57 (R u53 Z3116 53) 57),(R (R Z5379 u42 42) u106 106)⟩,⟨(R Z490 u106 106),Z2342,Z3505,(R (R (R Z5708 u42 42) u103 103) u106 106)⟩,⟨(R Z915 u86 86),Z2660,Z3866,(R Z5990 u94 94)⟩,⟨(R (R Z1495 u94 94) u95 95),(R u117 (R u87 Z2847 87) 117),Z4640,(R Z6594 u95 95)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z2083,(R (R Z3208 u94 94) u128 128),(R (R Z5444 u42 42) u106 106)⟩,⟨(R u92 (R u68 Z586 68) 92),(R u48 Z2403 48),Z3633,(R (R Z5755 u42 42) u106 106)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z2716 u84 84),(R (R Z4148 u86 86) u103 103),(R (R Z6166 u64 64) u128 128)⟩,⟨(R Z1734 u42 42),(R u121 Z2937 121),(R Z5100 u86 86),(R (R Z6698 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z2222,Z3341,(R (R Z5538 u103 103) u120 120)⟩,⟨(R u79 Z638 79),(R u48 Z2458 48),Z3738,(R (R (R Z5779 u42 42) u106 106) u120 120)⟩,⟨(R u121 Z1271 121),(R u117 Z2739 117),(R Z4406 u120 120),(R Z6334 u80 80)⟩,⟨Z1815,(R u121 Z2977 121),(R (R (R Z5148 u42 42) u86 86) u106 106),(R (R Z6970 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u117 Z1905 117),(R u121 Z3039 121),(R (R Z5317 u42 42) u106 106)⟩,⟨(R u65 Z421 65),(R (R Z2290 u106 106) u112 112),Z3443,Z5586⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z2602,Z3830,Z5856⟩,⟨(R u92 Z1375 92),(R u53 Z2763 53),(R (R Z4572 u42 42) u106 106),(R Z6542 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1998,(R u121 (R u117 Z3142 117) 121),Z5389⟩,⟨(R u79 Z532 79),Z2347,Z3566,(R (R (R Z5714 u42 42) u103 103) u106 106)⟩,⟨(R Z940 u23 23),Z2666,Z3875,Z6010⟩,⟨(R Z1499 u95 95),(R u57 Z2914 57),Z4704,Z6654⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z7793 u64 64) u95 95) u128 128),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u121 Z2126 121),(R Z3233 u64 64),(R (R Z5465 u42 42) u106 106)⟩,⟨Z619,(R u48 Z2409 48),Z3651,(R (R Z5760 u42 42) u106 106)⟩,⟨(R Z1098 u24 24),(R u53 Z2722 53),Z4258,Z6206⟩,⟨Z1750,(R u121 Z2944 121),(R Z5114 u86 86),(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨(R Z254 u14 14),Z2233,Z3359,(R (R Z5543 u42 42) u106 106)⟩,⟨(R u78 Z685 78),(R u48 Z2465 48),Z3761,(R (R (R Z5783 u42 42) u106 106) u120 120)⟩,⟨(R u121 Z1279 121),(R u117 Z2744 117),(R (R (R Z4514 u42 42) u103 103) u106 106),Z6350⟩,⟨(R u4 Z1827 4),(R u57 Z3000 57),(R (R (R Z5154 u42 42) u86 86) u106 106),(R (R Z7026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7405 u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1937,(R Z3073 u64 64),Z5339⟩,⟨(R u65 Z428 65),Z2295,Z3472,(R (R Z5664 u42 42) u106 106)⟩,⟨Z879,Z2610,Z3839,Z5867⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u53 Z2807 53),(R (R Z4580 u42 42) u106 106),(R Z6558 u94 94)⟩⟩,⟨⟨⟨Z88,(R (R Z7622 u64 64) u128 128),Z88,Z88⟩,(R u48 Z2038 48),Z3178,(R Z5404 u120 120)⟩,⟨(R u4 Z551 4),(R u48 Z2362 48),Z3591,(R Z5719 u103 103)⟩,⟨(R u4 Z973 4),Z2677,Z3880,Z6078⟩,⟨Z1518,(R u57 Z2921 57),(R Z5076 u86 86),(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z7834,(R u68 Z165 68),(R u68 Z165 68)⟩,Z2198,(R Z3258 u128 128),(R (R Z5471 u42 42) u106 106)⟩,⟨(R (R Z623 u14 14) u15 15),Z2418,Z3684,(R (R Z5765 u42 42) u106 106)⟩,⟨(R (R u87 Z1181 87) u95 95),(R u53 Z2727 53),(R (R Z4330 u42 42) u106 106),Z6242⟩,⟨(R Z1763 u106 106),(R u57 Z2948 57),(R Z5133 u86 86),(R (R (R Z6847 u64 64) u94 94) u128 128)⟩⟩,⟨⟨(R Z303 u15 15),Z2238,Z3384,(R (R Z5548 u42 42) u106 106)⟩,⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R u48 Z2475 48) u64 64),Z3778,(R (R Z5787 u42 42) u106 106)⟩,⟨Z1305,(R u117 Z2749 117),(R (R Z4540 u103 103) u120 120),Z6386⟩,⟨(R u68 Z1851 68),(R u57 Z3010 57),(R Z5163 u86 86),(R (R Z7036 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1961,(R u92 Z3094 92),(R Z5371 u103 103)⟩,⟨(R (R Z462 u14 14) u42 42),Z2316,Z3493,(R (R Z5669 u42 42) u106 106)⟩,⟨Z888,Z2635,Z3859,Z5962⟩,⟨Z1450,(R u53 Z2818 53),(R (R Z4586 u42 42) u106 106),(R Z6574 u95 95)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u48 Z2050 48),Z3183,Z5419⟩,⟨(R u4 Z564 4),(R u78 Z2394 78),Z3596,(R Z5731 u103 103)⟩,⟨(R u53 Z1032 53),Z2694,Z3884,Z6118⟩,⟨(R u1 Z1668 1),(R u121 Z2932 121),(R Z5087 u86 86),(R (R Z6685 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7842 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,Z2216,(R Z3263 u95 95),Z5482⟩,⟨(R u79 (R u78 Z629 78) 79),(R u79 Z2446 79),Z3726,(R (R (R Z5775 u42 42) u106 106) u120 120)⟩,⟨(R u57 Z1248 57),(R u53 Z2735 53),(R Z4378 u103 103),(R Z6318 u80 80)⟩,⟨Z1787,(R u57 Z2955 57),(R (R Z5139 u86 86) u103 103),(R (R Z6931 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R u48 Z2247 48),Z3420,(R Z5555 u120 120)⟩,⟨(R u79 Z744 79),(R u121 (R u117 Z2538 117) 121),Z3799,Z5795⟩,⟨(R u92 Z1329 92),(R u53 Z2754 53),(R (R Z4554 u42 42) u106 106),(R Z6414 u95 95)⟩,⟨(R u68 Z1859 68),(R u57 Z3014 57),(R Z5170 u86 86),Z7149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u53 Z1874 53),(R u121 Z3036 121),(R (R Z5189 u86 86) u120 120)⟩,⟨(R u1 Z398 1),Z2276,Z3428,Z5565⟩,⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z2576,Z3827,Z5827⟩,⟨(R Z1363 u28 28),(R u53 Z2760 53),(R (R Z4567 u42 42) u106 106),Z6438⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1975,(R u57 (R u53 Z3122 53) 57),(R (R Z5380 u42 42) u106 106)⟩,⟨Z493,Z2344,Z3530,(R (R (R Z5709 u42 42) u103 103) u106 106)⟩,⟨(R (R Z916 u84 84) u86 86),Z2661,Z3868,(R Z5994 u95 95)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z2880 u64 64),Z4674,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u4 Z144 4),(R u4 Z144 4)⟩,(R u57 Z2095 57),(R Z3209 u94 94),(R (R (R Z5454 u42 42) u103 103) u106 106)⟩,⟨(R u68 Z587 68),(R u48 Z2404 48),Z3637,(R (R (R Z5757 u42 42) u106 106) u120 120)⟩,⟨(R u117 Z1067 117),(R (R Z2717 u84 84) u120 120),(R (R (R Z4150 u42 42) u86 86) u106 106),Z6170⟩,⟨Z1735,(R u121 Z2938 121),(R Z5103 u86 86),(R (R Z6706 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z2224,Z3352,(R Z5540 u103 103)⟩,⟨(R u79 Z640 79),(R u48 Z2459 48),Z3739,(R (R Z5780 u42 42) u106 106)⟩,⟨(R u121 Z1274 121),(R u117 Z2740 117),(R Z4408 u120 120),(R Z6338 u80 80)⟩,⟨Z1818,(R u121 Z2979 121),(R (R (R Z5149 u42 42) u86 86) u106 106),(R (R (R Z7000 u64 64) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u117 Z1914 117),(R u121 Z3040 121),Z5325⟩,⟨(R u65 Z422 65),(R (R Z2291 u106 106) u112 112),Z3445,(R (R (R Z5653 u42 42) u103 103) u106 106)⟩,⟨(R u1 Z814 1),Z2607,Z3833,(R Z5859 u120 120)⟩,⟨(R Z1393 u95 95),(R u117 Z2784 117),(R (R (R Z4574 u42 42) u106 106) u120 120),(R Z6546 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7565 u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z2030,(R u121 (R u117 Z3148 117) 121),Z5395⟩,⟨(R u79 Z538 79),Z2348,Z3568,(R (R (R Z5715 u42 42) u103 103) u106 106)⟩,⟨(R u87 Z956 87),Z2667,Z3876,Z6018⟩,⟨Z1505,(R u57 Z2916 57),(R Z4716 u120 120),Z6658⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u121 Z2128 121),(R Z3234 u64 64),(R (R Z5467 u42 42) u106 106)⟩,⟨(R (R Z620 u14 14) u15 15),Z2412,Z3675,(R (R Z5762 u42 42) u106 106)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R u53 Z2724 53),(R Z4272 u103 103),Z6210⟩,⟨(R Z1760 u106 106),(R u121 Z2945 121),(R (R (R Z5128 u42 42) u86 86) u106 106),Z6745⟩⟩,⟨⟨(R u78 Z263 78),Z2234,Z3373,(R (R Z5545 u42 42) u106 106)⟩,⟨(R u78 Z687 78),(R u48 Z2467 48),Z3762,(R (R (R Z5784 u42 42) u106 106) u120 120)⟩,⟨(R u121 Z1280 121),(R u117 Z2745 117),(R Z4520 u103 103),(R Z6362 u94 94)⟩,⟨(R u4 Z1828 4),(R u57 Z3001 57),(R (R (R Z5155 u42 42) u86 86) u106 106),(R (R Z7030 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7447 u80 80) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1942,(R (R Z3074 u28 28) u64 64),(R Z5352 u103 103)⟩,⟨(R u65 Z430 65),Z2302,Z3488,(R (R Z5666 u42 42) u106 106)⟩,⟨Z882,Z2611,Z3840,Z5868⟩,⟨(R u96 (R u92 Z1439 92) 96),(R u53 Z2808 53),(R (R Z4581 u42 42) u106 106),(R (R (R Z6565 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z7740 u64 64) u94 94) u95 95) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u48 Z2039 48),(R Z3179 u64 64),Z5405⟩,⟨(R u4 Z555 4),Z2382,Z3593,(R Z5723 u103 103)⟩,⟨(R u4 Z980 4),Z2681,Z3881,(R (R Z6098 u64 64) u128 128)⟩,⟨Z1566,(R u57 Z2926 57),(R (R Z5077 u86 86) u103 103),Z6674⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7836 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,Z2207,(R (R Z3259 u95 95) u128 128),(R (R Z5472 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z626 78) 79),Z2439,Z3719,(R (R Z5766 u42 42) u106 106)⟩,⟨Z1235,(R u53 Z2728 53),Z4352,(R Z6294 u80 80)⟩,⟨(R Z1764 u106 106),(R u57 Z2950 57),(R (R Z5134 u86 86) u120 120),(R (R (R Z6855 u64 64) u95 95) u128 128)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z2240,Z3412,(R (R Z5549 u42 42) u106 106)⟩,⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R u48 Z2477 48) u64 64),Z3780,(R (R Z5788 u42 42) u106 106)⟩,⟨(R Z1310 u28 28),(R u117 Z2751 117),(R Z4544 u103 103),Z6394⟩,⟨(R u68 Z1853 68),(R u57 Z3011 57),(R Z5164 u86 86),(R Z7085 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1963,(R u92 Z3098 92),(R (R Z5374 u42 42) u106 106)⟩,⟨(R Z464 u42 42),Z2318,Z3498,(R (R Z5670 u42 42) u106 106)⟩,⟨Z899,Z2639,Z3860,Z5966⟩,⟨Z1469,(R u53 Z2820 53),Z4612,(R Z6578 u95 95)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z3205 u128 128),(R (R Z5421 u42 42) u106 106)⟩,⟨(R u68 Z574 68),(R (R Z2395 u106 106) u112 112),Z3611,(R (R Z5748 u103 103) u120 120)⟩,⟨(R u53 Z1043 53),Z2706,Z3885,Z6142⟩,⟨(R u65 Z1689 65),(R u121 Z2933 121),(R Z5088 u86 86),(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7845 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,Z2217,Z3319,(R (R Z5522 u42 42) u106 106)⟩,⟨(R u78 Z631 78),(R (R Z2448 u103 103) u112 112),Z3733,(R (R Z5776 u42 42) u106 106)⟩,⟨(R u121 Z1265 121),(R u53 Z2736 53),(R Z4380 u103 103),(R Z6322 u80 80)⟩,⟨Z1789,(R u121 Z2973 121),(R (R Z5140 u86 86) u103 103),(R Z6940 u80 80)⟩⟩,⟨⟨(R u4 Z352 4),(R u48 Z2248 48),Z3422,Z5558⟩,⟨(R u79 Z746 79),(R u121 (R u117 Z2544 117) 121),Z3801,(R Z5813 u120 120)⟩,⟨(R u92 Z1330 92),(R u53 Z2755 53),(R (R Z4555 u42 42) u106 106),Z6422⟩,⟨(R u68 Z1860 68),(R u57 Z3015 57),(R Z5171 u86 86),Z7170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7277 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u53 Z1879 53),(R u121 Z3037 121),(R Z5192 u86 86)⟩,⟨(R u65 Z415 65),Z2278,Z3430,Z5575⟩,⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z2581,Z3828,(R Z5834 u120 120)⟩,⟨(R Z1364 u28 28),(R u53 Z2761 53),(R (R Z4568 u42 42) u106 106),Z6442⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7528 u94 94),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1984,(R u57 (R u53 Z3123 53) 57),(R (R Z5381 u42 42) u106 106)⟩,⟨(R Z514 u15 15),Z2345,Z3531,(R (R (R Z5711 u42 42) u103 103) u106 106)⟩,⟨Z917,Z2663,Z3873,Z6002⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z2881 u24 24) u64 64),Z4676,Z6646⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u121 Z2121 121),Z3211,(R Z5462 u103 103)⟩,⟨(R u92 (R u68 Z592 68) 92),(R u48 Z2406 48),Z3641,(R (R Z5758 u42 42) u106 106)⟩,⟨(R u117 Z1069 117),(R (R Z2718 u84 84) u120 120),(R (R (R Z4152 u42 42) u86 86) u106 106),Z6178⟩,⟨(R Z1736 u42 42),(R u121 Z2942 121),(R (R (R Z5105 u42 42) u86 86) u106 106),(R (R Z6708 u64 64) u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z2225,Z3355,(R Z5541 u103 103)⟩,⟨(R u79 Z641 79),(R u48 Z2461 48),Z3756,(R (R Z5781 u42 42) u106 106)⟩,⟨(R u121 Z1276 121),(R u117 Z2741 117),Z4412,(R Z6342 u80 80)⟩,⟨(R u4 Z1822 4),(R u121 Z2981 121),(R (R (R Z5151 u42 42) u86 86) u106 106),(R (R Z7015 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7387 u64 64) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u117 Z1917 117),(R u121 Z3041 121),(R (R Z5330 u42 42) u106 106)⟩,⟨(R u65 Z424 65),(R Z2292 u106 106),Z3469,(R Z5657 u103 103)⟩,⟨(R u65 Z840 65),Z2608,Z3835,Z5861⟩,⟨(R u96 (R u92 Z1421 92) 96),(R u117 Z2785 117),(R (R Z4578 u42 42) u106 106),(R Z6550 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u48 Z2032 48),(R u121 (R u117 Z3149 117) 121),Z5396⟩,⟨Z543,(R u48 Z2350 48),Z3575,(R (R (R Z5716 u42 42) u103 103) u106 106)⟩,⟨(R u87 Z961 87),Z2668,Z3877,Z6022⟩,⟨Z1507,(R u57 Z2917 57),Z4724,Z6662⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7826 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,Z2189,(R Z3235 u64 64),(R (R (R Z5469 u42 42) u106 106) u120 120)⟩,⟨(R (R Z621 u14 14) u15 15),Z2413,Z3682,(R (R Z5763 u42 42) u106 106)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R u53 Z2725 53),(R (R Z4274 u42 42) u106 106),Z6226⟩,⟨Z1761,Z2946,(R Z5130 u86 86),(R Z6787 u80 80)⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),Z2236,Z3375,(R (R Z5546 u42 42) u106 106)⟩,⟨(R u78 Z696 78),(R u48 Z2469 48),Z3763,(R (R (R Z5785 u42 42) u106 106) u120 120)⟩,⟨Z1282,(R u117 Z2747 117),(R Z4536 u103 103),(R Z6366 u95 95)⟩,⟨(R u4 Z1834 4),(R u57 Z3002 57),(R (R (R Z5156 u42 42) u86 86) u106 106),(R (R Z7033 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1945,(R (R Z3075 u28 28) u64 64),(R (R Z5353 u42 42) u106 106)⟩,⟨(R u65 Z431 65),Z2308,Z3489,(R (R Z5667 u42 42) u106 106)⟩,⟨Z885,Z2623,Z3854,Z5954⟩,⟨(R u92 (R Z1444 u84 84) 92),(R u53 Z2809 53),(R (R Z4582 u42 42) u106 106),(R (R (R Z6566 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u48 Z2044 48),(R Z3180 u64 64),(R Z5414 u120 120)⟩,⟨(R u4 Z557 4),(R u78 Z2383 78),Z3594,(R Z5724 u103 103)⟩,⟨(R u4 Z986 4),Z2684,Z3882,(R (R Z6100 u64 64) u128 128)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R u57 Z2929 57),(R (R (R Z5078 u42 42) u86 86) u106 106),Z6678⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7839 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,Z2210,(R (R Z3260 u95 95) u128 128),Z5476⟩,⟨(R u79 (R u78 Z627 78) 79),(R u79 Z2440 79),Z3721,(R (R Z5767 u42 42) u106 106)⟩,⟨(R u57 Z1239 57),(R u53 Z2729 53),(R Z4356 u120 120),(R Z6298 u80 80)⟩,⟨Z1765,(R u57 Z2951 57),(R Z5136 u86 86),(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z2241,Z3413,(R (R Z5550 u42 42) u106 106)⟩,⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R u57 (R u53 Z2512 53) 57),Z3784,(R Z5792 u120 120)⟩,⟨(R u92 Z1317 92),(R u117 Z2752 117),(R Z4548 u103 103),(R (R Z6398 u64 64) u128 128)⟩,⟨(R u68 Z1854 68),(R u57 Z3012 57),(R Z5167 u86 86),(R (R (R Z7136 u64 64) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1966,(R Z3099 u128 128),(R (R Z5376 u42 42) u106 106)⟩,⟨(R u78 Z467 78),Z2319,Z3500,(R (R Z5671 u42 42) u106 106)⟩,⟨(R (R Z911 u84 84) u86 86),Z2649,Z3861,Z5974⟩,⟨Z1472,(R u117 Z2843 117),Z4616,(R Z6582 u95 95)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R Z3206 u94 94) u128 128),Z5423⟩,⟨(R u92 (R u68 Z580 68) 92),Z2401,Z3613,(R Z5752 u103 103)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z2714 u84 84) u120 120),Z3886,Z6146⟩,⟨(R u65 Z1694 65),(R u121 Z2934 121),(R Z5090 u86 86),Z6690⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7847 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,Z2220,Z3331,(R (R (R Z5532 u42 42) u103 103) u106 106)⟩,⟨(R u78 Z633 78),(R u48 Z2455 48),Z3735,(R (R Z5777 u42 42) u106 106)⟩,⟨(R u121 Z1268 121),(R u117 Z2737 117),(R (R Z4382 u42 42) u106 106),(R Z6326 u80 80)⟩,⟨Z1805,(R u121 Z2974 121),(R (R Z5143 u86 86) u103 103),(R (R (R Z6945 u64 64) u80 80) u128 128)⟩⟩,⟨⟨Z387,(R u48 Z2249 48),Z3424,Z5560⟩,⟨(R u79 Z749 79),(R u121 (R u117 Z2550 117) 121),Z3806,Z5816⟩,⟨(R Z1339 u94 94),(R u53 Z2756 53),(R (R Z4558 u42 42) u106 106),Z6426⟩,⟨(R u68 Z1862 68),(R u121 Z3026 121),(R Z5181 u86 86),(R (R (R Z7201 u64 64) u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7282 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u53 Z1885 53),(R u121 Z3038 121),Z5313⟩,⟨(R u65 Z418 65),(R (R Z2289 u106 106) u112 112),Z3441,(R Z5583 u120 120)⟩,⟨(R (R u79 Z757 79) u95 95),Z2582,Z3829,Z5837⟩,⟨(R Z1365 u28 28),(R u53 Z2762 53),(R (R Z4570 u42 42) u106 106),(R (R Z6446 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1986,(R u121 (R u117 Z3136 117) 121),Z5382⟩,⟨(R Z515 u15 15),Z2346,Z3563,(R (R (R (R Z5713 u42 42) u103 103) u106 106) u120 120)⟩,⟨(R Z938 u23 23),Z2665,Z3874,Z6006⟩,⟨(R Z1498 u94 94),(R (R Z2883 u24 24) u64 64),Z4700,(R (R Z6650 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u121 Z2123 121),(R Z3232 u64 64),(R (R Z5464 u42 42) u106 106)⟩,⟨Z599,(R u48 Z2407 48),Z3647,(R (R Z5759 u42 42) u106 106)⟩,⟨Z1093,(R u53 Z2721 53),(R (R Z4176 u86 86) u120 120),Z6182⟩,⟨Z1744,(R u121 Z2943 121),(R Z5107 u86 86),(R (R Z6710 u64 64) u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z2228,Z3357,(R (R Z5542 u42 42) u106 106)⟩,⟨(R u78 Z683 78),(R u48 Z2463 48),Z3758,(R (R Z5782 u42 42) u106 106)⟩,⟨(R u121 Z1277 121),(R u117 Z2742 117),(R (R Z4474 u42 42) u106 106),(R (R (R Z6346 u64 64) u80 80) u128 128)⟩,⟨(R u4 Z1825 4),Z2999,(R (R (R (R Z5153 u42 42) u86 86) u106 106) u120 120),(R (R Z7021 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7391 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1924,Z3052,Z5332⟩,⟨(R u65 Z427 65),(R (R Z2294 u106 106) u112 112),Z3470,(R (R Z5663 u42 42) u106 106)⟩,⟨(R u65 Z851 65),Z2609,Z3837,Z5862⟩,⟨(R u96 (R u92 Z1427 92) 96),(R u117 Z2787 117),(R (R Z4579 u42 42) u106 106),(R Z6554 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7617 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z2033,Z3158,Z5403⟩,⟨(R u4 Z548 4),(R u48 Z2351 48),Z3589,(R Z5717 u103 103)⟩,⟨(R Z967 u84 84),Z2671,Z3878,(R (R Z6026 u64 64) u128 128)⟩,⟨Z1509,(R u57 Z2918 57),(R Z5073 u86 86),Z6666⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7832 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,Z2196,Z3237,(R (R Z5470 u42 42) u106 106)⟩,⟨(R (R Z622 u14 14) u15 15),Z2415,Z3683,(R (R (R Z5764 u42 42) u106 106) u120 120)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R u53 Z2726 53),(R Z4328 u103 103),Z6238⟩,⟨(R Z1762 u106 106),(R u57 Z2947 57),(R Z5132 u86 86),(R (R (R Z6792 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z2237,Z3382,(R (R (R Z5547 u42 42) u106 106) u120 120)⟩,⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R u48 Z2472 48),Z3776,(R (R Z5786 u42 42) u106 106)⟩,⟨Z1288,(R u117 Z2748 117),(R (R Z4538 u103 103) u120 120),Z6378⟩,⟨(R u68 Z1848 68),(R u57 Z3003 57),(R Z5157 u86 86),(R (R Z7035 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1954,(R u92 Z3088 92),(R (R (R Z5363 u42 42) u103 103) u106 106)⟩,⟨Z436,Z2313,Z3491,(R (R (R Z5668 u42 42) u106 106) u120 120)⟩,⟨Z887,Z2634,Z3858,Z5958⟩,⟨Z1447,(R u53 Z2817 53),(R (R Z4584 u42 42) u106 106),(R (R (R Z6568 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u48 Z2047 48),(R Z3182 u64 64),Z5417⟩,⟨(R u4 Z561 4),(R u78 Z2384 78),Z3595,(R Z5730 u103 103)⟩,⟨Z1023,Z2692,Z3883,Z6102⟩,⟨(R u1 Z1663 1),(R u121 Z2930 121),(R Z5080 u86 86),Z6682⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R (R Z7841 u64 64) u128 128),(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,Z2212,(R (R Z3261 u95 95) u128 128),Z5479⟩,⟨(R u79 (R u78 Z628 78) 79),(R u79 Z2443 79),Z3722,(R (R Z5774 u42 42) u106 106)⟩,⟨(R u57 Z1242 57),(R u53 Z2731 53),Z4374,(R (R Z6310 u80 80) u94 94)⟩,⟨Z1782,(R u57 Z2953 57),(R (R (R (R Z5138 u42 42) u86 86) u103 103) u106 106),(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z2242,Z3417,Z5551⟩,⟨(R u79 Z742 79),(R u57 (R u53 Z2518 53) 57),Z3789,Z5794⟩,⟨(R u92 Z1328 92),Z2753,(R Z4552 u103 103),(R Z6410 u94 94)⟩,⟨(R u68 Z1857 68),(R u57 Z3013 57),(R (R Z5168 u86 86) u120 120),(R (R (R Z7144 u64 64) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1971,(R u57 (R u53 Z3110 53) 57),(R (R (R Z5378 u42 42) u106 106) u120 120)⟩,⟨(R u78 Z472 78),Z2325,Z3503,(R Z5703 u120 120)⟩,⟨(R (R Z913 u84 84) u86 86),Z2659,Z3862,Z5978⟩,⟨Z1473,(R u117 (R u87 Z2845 87) 117),(R Z4636 u120 120),(R Z6586 u95 95)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z3207 u94 94) u128 128),Z5429⟩,⟨(R u68 Z581 68),(R u48 Z2402 48),Z3620,(R (R Z5753 u42 42) u106 106)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z2715 u84 84) u120 120),(R Z3958 u120 120),Z6158⟩,⟨Z1712,(R u121 Z2936 121),(R (R (R Z5092 u42 42) u86 86) u106 106),Z6694⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7850 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,Z2221,Z3337,(R Z5533 u103 103)⟩,⟨(R u78 Z635 78),(R u48 Z2456 48),Z3737,(R (R Z5778 u42 42) u106 106)⟩,⟨(R u121 Z1270 121),(R u117 Z2738 117),Z4388,(R Z6330 u80 80)⟩,⟨(R Z1814 u103 103),(R u121 Z2976 121),(R (R Z5146 u86 86) u103 103),(R (R Z6958 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R u48 Z2261 48),Z3425,(R Z5562 u120 120)⟩,⟨(R (R (R u79 Z752 79) u80 80) u95 95),(R u121 (R u117 Z2551 117) 121),Z3823,Z5823⟩,⟨Z1341,(R u53 Z2757 53),(R (R Z4559 u42 42) u106 106),Z6430⟩,⟨(R u68 Z1863 68),(R u121 Z3027 121),(R Z5185 u86 86),(R Z7205 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13586 ok13586)
